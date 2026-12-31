module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Quartic

/-!
# Pair splitting via sum and difference
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

open ED.Code

variable [Division] [TorsionData] [Phases]

abbrev Word₂ := Word 4 × Word 4

def box : Submodule K0 (P → P → K0) where
  carrier := {f | (∀ x, f x ∈ code 16 0) ∧ (∀ y, (fun x => f x y) ∈ code 16 0)}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => (code 16 0).zero_mem⟩
  add_mem' := fun hf hg => ⟨fun x => Submodule.add_mem _ (hf.1 x) (hg.1 x),
    fun y => Submodule.add_mem _ (hf.2 y) (hg.2 y)⟩
  smul_mem' := fun _ _ hf => ⟨fun x => Submodule.smul_mem _ _ (hf.1 x),
    fun y => Submodule.smul_mem _ _ (hf.2 y)⟩

lemma box_mul {f g} (hf : f ∈ code 16 0) (hg : g ∈ code 16 0) :
    (fun x y => f x * g y) ∈ box := by
  refine ⟨fun x => (code 16 0).smul_mem (f x) hg, fun y => ?_⟩
  simp_rw [mul_comm _ (g y)]
  exact (code 16 0).smul_mem _ hf

variable [UnaryLaws]

lemma inj_grid :
    ∃ t : Fin 16 → P, Function.Bijective (Code.eval 16 0 t) := by
  obtain ⟨t,ht,h⟩ := exists_generic_sum (Fin 16) gen_not_period
  have hi := (eval_injective_iff (d := 16) 0 ht (by decide)).mpr (by simpa)
  exact ⟨t, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [UnaryLaws.finrank (by decide : (0:ℤ)<16)])).mp hi⟩

omit [UnaryLaws] in
lemma box_ext {t : Fin 16 → P} (ht : Function.Injective (Code.eval 16 0 t))
    {f g} (hf : f ∈ box) (hg : g ∈ box) (h : ∀ i, f (t i) = g (t i)) :
    f = g := by
  funext x y
  have he : (⟨_,hf.2 y⟩ : code 16 0) = ⟨_,hg.2 y⟩ :=
    ht (funext fun i => congrFun (h i) y)
  exact congrFun (congrArg Subtype.val he) x

section

variable [Quartic] [QuarticLaws]

def mon₂ (w : Word₂) (x y : P) : K0 := mon w.1 x * mon w.2 y

lemma mon₂_mem (w) : mon₂ w ∈ box := box_mul (mon_mem w.1) (mon_mem w.2)

lemma normal₂ {f} (hf : f ∈ box) : ∃ c : Word₂ → K0, ∑ w, c w • mon₂ w = f := by
  obtain ⟨t,ht⟩ := inj_grid
  choose h eh using fun i => ht.surjective (Pi.single i 1)
  have e : f = ∑ i, (fun x y => (h i).val x * f (t i) y) := by
    refine box_ext ht.1 hf
      (box.sum_mem (fun i _ => box_mul (h i).property (hf.1 _))) ?_
    have he j i : (h j).val (t i) = (Pi.single j 1 : Fin 16 → K0) i := congrFun (eh j) i
    intro i; funext y
    simp [he,Pi.single_apply]
  rw [e, ← Submodule.mem_span_range_iff_exists_fun]
  refine Submodule.sum_mem _ (fun i _ => (Submodule.mem_span_range_iff_exists_fun _).mpr ?_)
  obtain ⟨a,ha⟩ := normal (d := 4) (by decide) (h i).property
  obtain ⟨b,hb⟩ := normal (d := 4) (by decide) (hf.1 (t i))
  refine ⟨fun w => a w.1 * b w.2, ?_⟩
  funext x y
  rw [← ha,← hb]
  simp only [Finset.sum_apply, Pi.smul_apply, mon₂, smul_eq_mul,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

end

namespace Pair

abbrev U := Grid 2
abbrev η := grid 2 0
def twist (k : U) := 0 - ((2 : ℤ):P) * η k

def wave (k : U) (h g : P → K0) (x y : P) : K0 :=
  phase (twist k) x * h (x+y) * g (x-y)

lemma wave_mem (k : U) {h g} (hh : h ∈ code 8 (η k)) (hg : g ∈ code 8 (η k)) :
    wave k h g ∈ box := by
  constructor
  · intro x
    have h' := (code _ _).smul_mem (phase (twist k) x)
      (code_add_mul (code_shift hh x) (code_scale (code_shift hg x) (-1)))
    norm_num at h'
    convert h' using 1
    funext y
    simp [wave, mul_assoc,add_comm,sub_eq_add_neg]
  · intro y
    have hp : Period (twist k) := phase_period k
    have h' := code_phase (code_add_mul (code_shift hh y) (code_shift hg (-y))) hp
    rw [show η k + _ + _ + twist k = 0 from ?_] at h'
    · convert h' using 1
      · rfl
      funext x
      simp [wave,sub_eq_add_neg]
      ring
    · unfold twist; push_cast; ring

abbrev Dom := ∀ k : U, Fin 8 → code 8 (η k)
abbrev Cod := Fin 16 → code 16 0

def basis (k : U) : Module.Basis (Fin 8) K0 (code 8 (η k)) :=
  Module.finBasisOfFinrankEq K0 _ (UnaryLaws.finrank (by decide) _)

def sum (g : Dom) : P → P → K0 := ∑ k, ∑ i, wave k (g k i).val (basis k i).val

lemma sum_mem (g : Dom) : sum g ∈ box :=
  box.sum_mem (fun k _ => box.sum_mem (fun i _ => wave_mem k (g k i).property (basis k i).property))

def mat (t : Fin 16 → P) : Dom →ₗ[K0] Cod where
  toFun g i := ⟨_,(sum_mem g).1 (t i)⟩
  map_add' g h := by
    ext i y
    simp [sum,wave,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a g := by
    ext i y
    simp [sum,wave,Finset.mul_sum,mul_left_comm,mul_assoc]

variable [PhaseLaws]

lemma kernel {g : Dom} (h : sum g = 0) : g = 0 := by
  funext k i
  apply Subtype.ext
  funext s
  let a l j := phase (twist l) (s/2) * (g l j).val s
  let w (l : U) : code 8 (η l) := ∑ j, a l j • basis l j
  have null : (fun l => (w l).val) = 0 := by
    apply (code_deck (d := 8) (by decide : (2:ℤ) ≠ 0) (grid_injective 0)
      grid_card phase_period (Submodule.zero_mem _)).unique
    · refine ⟨fun l => (w l).property, fun t => ?_⟩
      rw [Pi.zero_apply, show (0 : K0) = sum g (s/2+t) (s/2-t) by rw [h]; rfl]
      simp only [sum, wave, Finset.sum_apply,
        show s/2+t+(s/2-t)=s by ring,
        show s/2+t-(s/2-t)=2*t by ring, phase_add_right]
      simp only [w,a,Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [twist,η]
      push_cast
      ring
    · exact ⟨fun _ => Submodule.zero_mem _,by simp⟩
  have hz : w k = 0 := Subtype.ext (congrFun null k)
  have he := Fintype.linearIndependent_iff.mp (basis k).linearIndependent _ hz i
  exact (mul_eq_zero.mp he).resolve_left (phase_ne _ _)

lemma span {f} (hf : f ∈ box) : ∃ g, sum g = f := by
  obtain ⟨t,ht⟩ := inj_grid
  have surj : Function.Surjective (mat t) := by
    have hc : Fintype.card U = 4 := by exact_mod_cast grid_card (n := 2)
    have hd : Module.finrank K0 Dom = Module.finrank K0 Cod := by
      simp [Dom,Cod,Module.finrank_pi_fintype,
        UnaryLaws.finrank (by decide : (0:ℤ)<16), UnaryLaws.finrank (by decide : (0:ℤ)<8),hc]
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    apply (injective_iff_map_eq_zero _).mpr
    intro g hg
    exact kernel (box_ext ht.1 (sum_mem g) box.zero_mem
      (fun i => congrArg Subtype.val (congrFun hg i)))
  obtain ⟨g,hg⟩ := surj (fun i => ⟨_, hf.1 (t i)⟩)
  exact ⟨g,box_ext ht.1 (sum_mem g) hf (fun i => congrArg Subtype.val (congrFun hg i))⟩

end Pair

open Pair

lemma plus_split [PhaseLaws] [Quartic] [QuarticLaws] {f} (hf : f ∈ box) :
    ∃ g : Vec → P → P → K0, (∀ x y, f x y = ∑ i, coords (x+y) i * g i x y) ∧
      ∀ i j, (fun x y => coords (x+y) i * g j x y) ∈ box := by
  obtain ⟨h,rfl⟩ := Pair.span hf
  choose g hg eg using fun k i => peel (d := 4) le_rfl (h k i).property
  refine ⟨fun j x y => ∑ k, ∑ i, wave k (g k i j) (basis k i).val x y, ?_, ?_⟩
  · intro x y
    simp only [Pair.sum,eg,wave,Finset.sum_apply, Pi.mul_apply, Finset.mul_sum,
      Finset.sum_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => ?_)))
    unfold coord; ring
  · intro j l
    have hm (k) (i) : coord j * g k i l ∈ code 8 (η k) := by
      simpa using code_add_mul (coord_mem j) (hg k i l)
    convert box.sum_mem (t := Finset.univ) (fun k _ =>
      box.sum_mem (t := Finset.univ) (fun i _ => wave_mem k (hm k i) (basis k i).property)) using 1
    funext x y
    simp only [Finset.mul_sum, Finset.sum_apply, wave,Pi.mul_apply,coord]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
