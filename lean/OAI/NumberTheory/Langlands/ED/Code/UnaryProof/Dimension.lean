module

public import OAI.NumberTheory.Langlands.ED.Code.Grid
public import OAI.NumberTheory.Langlands.ED.Width.WidthBasic
public import OAI.NumberTheory.Langlands.ED.Code.Phases
public import OAI.NumberTheory.Langlands.ED.Code.Lagrange

/-!
# Basic unary code operations and dimension
-/

@[expose] public section

noncomputable section

/-!
## Finite levels of unary sections

A unary tower section of rational width can be pulled back by
multiplication to give an honest integral-width section on E.
We use a filter on levels to find common pullbacks.
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

def levels : Filter ℤ where
  sets := {s | ∃ m : ℤ, m ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 → m ∣ n → n ∈ s}
  univ_sets := ⟨1,one_ne_zero,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨m,h,hm⟩ e
    exact ⟨m,h,fun n hn hd => e (hm n hn hd)⟩
  inter_sets := by
    rintro _ _ ⟨m,h,hm⟩ ⟨m',h',hm'⟩
    exact ⟨_,mul_ne_zero h h',fun n hn hd =>
      ⟨hm n hn ((dvd_mul_right _ _).trans hd), hm' n hn ((dvd_mul_left _ _).trans hd)⟩⟩

instance : levels.NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨m,h',hm⟩ : ∅ ∈ levels := by simp [h]
  exact hm _ h' dvd_rfl

lemma levels_ne : ∀ᶠ n : ℤ in levels, n ≠ 0 :=
  ⟨1,one_ne_zero,fun _ hn _ => hn⟩

lemma levels_clear (x : P) : ∀ᶠ n : ℤ in levels, Period (n*x) := by
  obtain ⟨m,h,hm⟩ := clear x
  refine ⟨m,by exact_mod_cast h.ne',?_⟩
  rintro _ _ ⟨k,rfl⟩
  change Period (_ * x)
  rw [Int.cast_mul, Int.cast_natCast, mul_comm (m:P), mul_assoc]
  exact (period_intCast _).mul hm

lemma levels_rat (r : ℚ) : ∀ᶠ n : ℤ in levels, ∃ d : ℤ, (d:ℚ) = n^2*r := by
  refine ⟨r.den,by exact_mod_cast r.den_ne_zero,?_⟩
  rintro _ _ ⟨k,rfl⟩
  refine ⟨(r.den*k^2)*r.num,?_⟩
  push_cast
  rw [← Rat.den_mul_eq_num]
  ring

variable [Division] [TorsionData] [TorsionLaws]

lemma tower_mul {r s f g} (hf : f ∈ unary r) (hg : g ∈ unary s) : f*g ∈ unary (r+s) := by
  obtain ⟨a,ha⟩ := (mem_unary _ _).mp hf
  obtain ⟨b,hb⟩ := (mem_unary _ _).mp hg
  rw [mem_unary,gamma,add_smul]
  let W := (0 : Width Unit)
  have h : ∃ c : Division.Arrow (W+W) (r • 1 + s • 1), arEval c = arEval a * arEval b :=
    ⟨_,TorsionLaws.eval_tensor a b⟩
  unfold W at h
  rw [add_zero,ha,hb] at h
  exact h

lemma tower_scale {r f} (hf : f ∈ unary r) (q : ℚ) :
    (fun x => f (q*x)) ∈ unary (q^2*r) := by
  obtain ⟨a,ha⟩ := (mem_unary _ _).mp hf
  let T : Matrix Unit Unit P := of (fun _ _ => q)
  have hw : Width.pull (r • (1 : Width Unit)) T = (q^2*r) • (1 : Width Unit) := by
    apply Width.ext
    rintro ⟨⟩ ⟨⟩
    simp [Width.pull_val, Matrix.mul_apply, T, Rat.smul_def]
    ring
  have h : ∃ c : Division.Arrow (Width.pull 0 T) (Width.pull (r • (1 : Width Unit)) T),
      arEval c = fun x => f (q*x ()) := by
    refine ⟨Division.pull T a, funext fun x => ?_⟩
    rw [TorsionLaws.eval_pull, ha]
    simp [T,mulVec,dotProduct]
  rw [Width.zero_pull,hw] at h
  exact h

lemma tower_scale_iff {q : ℚ} (hq : q ≠ 0) {r f} :
    (fun x => f (q*x)) ∈ unary (q^2*r) ↔ f ∈ unary r := by
  refine ⟨fun h => ?_, fun h => tower_scale h q⟩
  simpa only [Rat.cast_inv, mul_inv_cancel_left₀ (by exact_mod_cast hq : (q:P) ≠ 0),
    inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hq)] using tower_scale h q⁻¹

lemma tower_int {d f} (hf : f ∈ unary (d : ℤ)) (n : ℤ) :
    (fun x => f (n*x)) ∈ unary ((n^2*d : ℤ) : ℚ) := by
  push_cast
  simpa only [Rat.cast_intCast] using tower_scale hf n

lemma tower_of_level {n : ℤ} (hn : n ≠ 0) {d : ℤ} {r : ℚ} {f}
    (he : (d:ℚ) = n^2*r)
    (hf : (fun x => f (n*x)) ∈ sectionSpace d) : f ∈ unary r := by
  apply (tower_scale_iff (by exact_mod_cast hn : (n:ℚ) ≠ 0)).mp
  simp only [Rat.cast_intCast, ← he]
  exact TorsionLaws.tower _ hf

lemma tower_levels {r f} (hf : f ∈ unary r) :
    ∀ᶠ n : ℤ in levels, ∃ d : ℤ, (d:ℚ) = n^2*r ∧
      (fun x => f (n*x)) ∈ sectionSpace d := by
  obtain ⟨n,hn,d,hd⟩ := (levels_ne.and (levels_rat r)).exists
  have h : (fun x => f (n*x)) ∈ unary d := by
    rw [hd]
    simpa only [Rat.cast_intCast] using tower_scale hf n
  obtain ⟨m,hm,g⟩ := TorsionLaws.descend h
  refine ⟨n*m,mul_ne_zero hn (by exact_mod_cast hm.ne'),?_⟩
  rintro _ _ ⟨k,rfl⟩
  refine ⟨k^2 * ((m:ℤ)^2*d),?_,?_⟩
  · push_cast; rw [hd]; ring
  · push_cast
    simpa only [mul_assoc] using TorsionLaws.scale g k

lemma tower_levels_int {d : ℤ} {f} (hf : f ∈ unary d) :
    ∀ᶠ n : ℤ in levels, (fun x => f (n*x)) ∈ sectionSpace (n^2*d) := by
  filter_upwards [tower_levels hf] with n h
  obtain ⟨e,he,hf⟩ := h
  rwa [← show e = n^2*d by exact_mod_cast he]

lemma tower_neg {r : ℚ} (hr : r < 0) : unary r = ⊥ := by
  apply bot_unique
  intro f hf
  obtain ⟨n,hn,d,hd,h⟩ := (levels_ne.and (tower_levels hf)).exists
  have hd' : (d:ℚ) < 0 := hd ▸ mul_neg_of_pos_of_neg
    (sq_pos_of_ne_zero (by exact_mod_cast hn)) hr
  rw [TorsionLaws.neg (by exact_mod_cast hd' : d < 0), Submodule.mem_bot] at h
  rw [Submodule.mem_bot]
  exact ((divp n hn).injective_comp_right) h
where
  divp (n : ℤ) (hn : n ≠ 0) : Function.Surjective (fun x : P => n*x) :=
    fun x => ⟨_,mul_div_cancel₀ x (by exact_mod_cast hn)⟩

lemma tower_zero : unary 0 = Submodule.span K0 ({1} : Set (P → K0)) := by
  apply le_antisymm
  · intro f hf
    rw [← Int.cast_zero] at hf
    obtain ⟨n,hn,h⟩ := (levels_ne.and (tower_levels_int hf)).exists
    rw [mul_zero,TorsionLaws.zero,Submodule.mem_span_singleton] at h
    obtain ⟨c,hc⟩ := h
    refine Submodule.mem_span_singleton.mpr ⟨c,funext fun x => ?_⟩
    simpa only [Pi.smul_apply,Pi.one_apply,mul_div_cancel₀ x (by exact_mod_cast hn : (n:P) ≠ 0)]
      using congrFun hc (x/n)
  · simpa only [TorsionLaws.zero,Int.cast_zero] using TorsionLaws.tower 0

lemma tower_one : (1 : P → K0) ∈ unary 0 := by
  rw [tower_zero]
  exact Submodule.subset_span rfl


lemma tower_prod {ι : Type} {s : Finset ι} {r : ι → ℚ} {f : ι → P → K0}
    (hf : ∀ i ∈ s, f i ∈ unary (r i)) :
    (∏ i ∈ s, f i) ∈ unary (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tower_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact tower_mul (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Elementary theta code operations
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

variable [Phases] [PhaseLaws]

lemma untwist_mul (u v f g) : untwist (u+v) (f*g) = untwist u f * untwist v g := by
  funext x
  simp [phase_add_left,mul_div_mul_comm]

@[simp] lemma untwist_zero (f) : untwist 0 f = f := by
  funext x; simp

lemma phase_int_mul (n : ℤ) (x y) : phase (n*x) y = phase x (n*y) := by
  rw [phase_balanced,star_intCast]

lemma untwist_scale (n : ℤ) (u f) :
    untwist (n*u) (fun x => f (n*x)) = fun x => untwist u f (n*x) := by
  funext x
  simp [phase_int_mul]

lemma untwist_phase (u) : untwist u (phase u) = 1 := by
  funext x
  exact div_self (phase_ne u x)

lemma untwist_injective (u) : Function.Injective (untwist u) := by
  intro f g e
  funext x
  exact (div_left_inj' (phase_ne u x)).mp (congrFun e x)

lemma multiplier_scale (n : ℤ) (d u) {l} (hl : Period l) (x) :
    multiplier d u (n*l) (n*x) = multiplier (n^2*d) (n*u) l x := by
  unfold multiplier
  rw [phase_int_mul, ← zsmul_eq_mul l n, delta_zsmul hl, zpow_mul, delta_zpow_sq,
    Int.cast_mul, Int.cast_pow]
  congr 2
  ring

variable [Division] [TorsionData] [TorsionLaws]

lemma mul {d e u v f g} (hf : f ∈ code d u) (hg : g ∈ code e v) :
    f*g ∈ code (d+e) (u+v) := by
  rw [mem_code] at *
  constructor
  · intro x l hl
    rw [Pi.mul_apply, hf.1 _ _ hl, hg.1 _ _ hl, multiplier_mul]
    exact mul_mul_mul_comm ..
  · rw [Int.cast_add, untwist_mul]
    exact tower_mul hf.2 hg.2

lemma scale {d u f} (hf : f ∈ code d u) (n : ℤ) :
    (fun x => f (n*x)) ∈ code (n^2*d) (n*u) := by
  rw [mem_code] at *
  constructor
  · intro x l hl
    dsimp only
    rw [mul_add, hf.1 _ _ ((period_intCast _).mul hl), multiplier_scale _ _ _ hl]
  · rw [untwist_scale]
    exact tower_int hf.2 n

lemma descend {d u f} (hf : HasMultiplier d u f) {n : ℤ} (hn : n ≠ 0)
    (hf' : (fun x => f (n*x)) ∈ code (n^2*d) (n*u)) : f ∈ code d u := by
  rw [mem_code,untwist_scale] at hf'
  refine ⟨hf,(tower_scale_iff (by exact_mod_cast hn : (n:ℚ) ≠ 0)).mp ?_⟩
  simpa only [Rat.cast_intCast,Int.cast_mul,Int.cast_pow] using hf'.2

lemma phase_mem {u} (hu : Period u) : phase u ∈ code 0 u := by
  rw [mem_code,untwist_phase,Int.cast_zero]
  refine ⟨?_, tower_one⟩
  intro x l hl
  rw [phase_add_right,multiplier,zpow_zero,Int.cast_zero,zero_mul,zero_add,one_mul,
    phase_period_symm hu hl,mul_comm]

lemma mul_phase {d u f} (hf : f ∈ code d u) {v} (hv : Period v) :
    f * phase v ∈ code d (u+v) := by
  simpa only [add_zero] using mul hf (phase_mem hv)

omit [Division] [TorsionData] [TorsionLaws] in
lemma phase_zero : phase 0 = 1 := funext phase_zero_left

lemma one_mem : (1 : P → K0) ∈ code 0 0 := by simpa [phase_zero] using phase_mem period_zero

lemma prod_mem {ι : Type} {s : Finset ι} {d : ι → ℤ} {u : ι → P} {f : ι → P → K0}
    (hf : ∀ i ∈ s, f i ∈ code (d i) (u i)) :
    (∏ i ∈ s, f i) ∈ code (∑ i ∈ s, d i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact mul (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

lemma neg {d} (hd : d < 0) (u) : code d u = ⊥ := by
  apply bot_unique
  intro f hf
  have h := (mem_code.mp hf).2
  rw [tower_neg (by exact_mod_cast hd : (d:ℚ) < 0), Submodule.mem_bot] at h
  rw [Submodule.mem_bot]
  exact untwist_injective u (by rw [h,map_zero])

lemma degree_zero {u f} (hf : f ∈ code 0 u) : ∃ c : K0, c • phase u = f := by
  have h := (mem_code.mp hf).2
  rw [Int.cast_zero,tower_zero,Submodule.mem_span_singleton] at h
  obtain ⟨c,h⟩ := h
  exact ⟨c,untwist_injective u (by rw [map_smul,untwist_phase,h])⟩

lemma zero {u} (hu : Period u) : code 0 u = Submodule.span K0 ({phase u} : Set (P → K0)) :=
  le_antisymm (fun _ hf => Submodule.mem_span_singleton.mpr (degree_zero hf))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (phase_mem hu)))

lemma theta_mem [Compatible] : thetaFn ∈ code 1 0 := by
  rw [mem_code,untwist_zero]
  refine ⟨fun x l hl => ?_,TorsionLaws.tower _ TorsionLaws.theta_mem⟩
  rw [theta_deck x hl,multiplier,zpow_one,add_zero,Int.cast_one,one_mul]

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Translating unary codes

The normal phase correction makes translation act on tower sections.
At finite level this follows from the theta-product spanning description,
absorbing the total shift into one factor by a period. Passing to a
common level gives the assertion at infinite level. This in turn
allows shifting coded sections (with the corresponding twist change).
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

variable [Phases] [PhaseLaws] [Division] [TorsionData] [TorsionLaws] [Compatible]

lemma thetaProd_untwist {ι : Type} [Fintype ι] [Nonempty ι] (t : ι → P)
    {l} (ht : ∑ i, t i = l) (hl : Period l) :
    untwist l (thetaProd t) ∈ sectionSpace (Fintype.card ι) := by
  classical
  let i := Classical.ofNonempty (α := ι)
  let s j := t j - if j = i then l else 0
  have hs : ∑ j, s j = 0 := by simp [s,Finset.sum_sub_distrib,ht]
  have hi : t i = s i + l := by simp [s]
  let c := delta l * phase l (s i)
  have e : untwist l (thetaProd t) = c • thetaProd s := by
    funext x
    have ei : thetaFn (x+t i) = (c * phase l x) * thetaFn (x+s i) := by
      rw [hi, ← add_assoc, theta_deck _ hl, phase_add_right]
      unfold c
      ring
    have eq : ∏ j ∈ Finset.univ.erase i, thetaFn (x+t j) =
        ∏ j ∈ Finset.univ.erase i, thetaFn (x+s j) :=
      Finset.prod_congr rfl (fun j hj => by simp [s,(Finset.mem_erase.mp hj).1])
    rw [untwist_apply, div_eq_iff (phase_ne _ _), Pi.smul_apply, smul_eq_mul,
      thetaProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ei, eq]
    conv_rhs => rw [thetaProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    ring
  rw [e]
  exact Submodule.smul_mem _ c (TorsionLaws.shifts s hs)

lemma section_shift {d f} (hf : f ∈ sectionSpace d) {a : P} (ha : Period (d*a)) :
    untwist (d*a) (fun x => f (x+a)) ∈ sectionSpace d := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · rw [TorsionLaws.neg hd, Submodule.mem_bot] at hf
    subst f
    simpa only [show (fun x => (0 : P → K0) (x+a)) = 0 from rfl, map_zero] using
      (sectionSpace d).zero_mem
  · rw [TorsionLaws.zero, Submodule.mem_span_singleton] at hf
    obtain ⟨c,rfl⟩ := hf
    rw [Int.cast_zero,zero_mul,untwist_zero,TorsionLaws.zero,Submodule.mem_span_singleton]
    exact ⟨c,rfl⟩
  have : NeZero d.toNat := ⟨by omega⟩
  let ι := Fin d.toNat
  have hc : d = Fintype.card ι := by rw [Fintype.card_fin]; omega
  let L : (P → K0) →ₗ[K0] P → K0 :=
    (untwist (d*a)).comp (⟨⟨fun f x => f (x+a), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (P → K0) →ₗ[K0] P → K0)
  suffices h : sectionSpace d ≤ (sectionSpace d).comap L from h hf
  conv_lhs => rw [(section_full hd).eq_span hc, thetaSpan]
  rw [Submodule.span_le]
  rintro g ⟨s,hs,rfl⟩
  let t i := a + s i
  have e : (fun x => thetaProd s (x+a)) = thetaProd t := by
    funext x
    simp [thetaProd,t,add_assoc]
  have ht : ∑ i, t i = d*a := by
    conv_rhs => rw [hc]
    simp [t,Finset.sum_add_distrib,hs,nsmul_eq_mul]
  change untwist (d*a) (fun x => thetaProd s (x+a)) ∈ sectionSpace d
  rw [e]
  simpa only [← hc] using thetaProd_untwist t ht ha

lemma tower_shift {r f} (hf : f ∈ unary r) (a : P) :
    untwist (r*a) (fun x => f (x+a)) ∈ unary r := by
  obtain ⟨n,hn,hl,d,hd,hf'⟩ :=
    (levels_ne.and ((levels_clear (r*a)).and (tower_levels hf))).exists
  have hn' : (n:P) ≠ 0 := by exact_mod_cast hn
  have ha : (d:P) * (a/n) = n*(r*a) := by
    have e := congrArg (fun x : ℚ => (x:P)) hd
    push_cast at e
    rw [e]
    field_simp
  have h := section_shift hf' (a := a/n) (ha.symm ▸ hl)
  apply tower_of_level hn hd
  simpa only [← untwist_scale, ha, mul_add, mul_div_cancel₀ _ hn'] using h

lemma shift {d u f} (hf : f ∈ code d u) (a) :
    (fun x => f (x+a)) ∈ code d (u+d*a) := by
  rw [mem_code] at *
  constructor
  · intro x l hl
    dsimp only
    rw [add_right_comm,hf.1 _ _ hl,multiplier,multiplier,mul_add,add_assoc,add_comm _ u]
  · have h := tower_shift hf.2 a
    rw [Rat.cast_intCast] at h
    convert Submodule.smul_mem _ (phase u a) h using 1
    funext x
    simp only [untwist_apply, Pi.smul_apply, smul_eq_mul, phase_add_left, phase_add_right]
    field_simp [phase_ne]

lemma theta_shift (u) : (fun x => thetaFn (x+u)) ∈ code 1 u := by
  simpa only [Int.cast_one,one_mul,zero_add] using shift theta_mem u

lemma thetaProd_mem {ι : Type} [Fintype ι] {s : ι → P} {u} (hs : ∑ i, s i = u) :
    thetaProd s ∈ code (Fintype.card ι) u := by
  have h := prod_mem (s := Finset.univ) (d := fun _ => 1)
    (f := fun i x => thetaFn (x + s i)) (u := s) (fun _ _ => theta_shift _)
  have e : (∏ i, fun x => thetaFn (x+s i)) = thetaProd s := by
    funext x
    rw [Finset.prod_apply,thetaProd]
  simpa [e,hs] using h

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Finite theta code dimension

The untwisted code equals the section space at finite level. Indeed,
for a codeword lifted to level n, interpolate it at d points by an
honest section. Equality holds also on all multiplication preimages,
an interpolating set at the higher degree provided the points were
generic. Shifting now handles all twists. As a consequence, the square
of the phase against periods detects point classes (otherwise we would
have too many sections in degree 1).
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

variable [Phases] [PhaseLaws] [Division] [TorsionData] [TorsionLaws] [Compatible]

lemma no_twist_pos {d} (hd : 0 < d) : code d 0 = sectionSpace d := by
  let ι := Fin d.toNat
  have : NeZero d.toNat := ⟨by omega⟩
  have hc : d = Fintype.card ι := by rw [Fintype.card_fin]; omega
  have hs : sectionSpace d ≤ code d 0 := by
    rw [(section_full hd).eq_span hc, thetaSpan, Submodule.span_le]
    rintro _ ⟨s,h,rfl⟩
    show thetaProd s ∈ code d 0
    conv_lhs => rw [hc]
    exact thetaProd_mem h
  apply le_antisymm _ hs
  intro f hf
  rw [mem_code,untwist_zero] at hf
  obtain ⟨n,hn,hf'⟩ := (levels_ne.and (tower_levels_int hf.2)).exists
  have : NeZero n := ⟨hn⟩
  have hn' : (n:P) ≠ 0 := by exact_mod_cast hn
  obtain ⟨t,ht,hg⟩ := exists_generic_sum ι ((gen_mul hn').eventually gen_not_period)
  have hg' : ¬Period (0 + ∑ i, t i) := by
    rw [zero_add]
    exact fun h => hg ((period_intCast n).mul h)
  obtain ⟨⟨g,hg₀⟩,e⟩ := (section_full hd).surj ht hg' hc (f ∘ t)
  have e' (i) : g (t i) = f (t i) := congrFun e i
  have hm := (mem_code.mp (hs hg₀)).1
  have he : (fun x => f (n*x)) = (fun x => g (n*x)) := by
    have p := mul_pos (sq_pos_of_ne_zero hn) hd
    have hi := grid_family_injective (n := n) ht
    have pc : n^2*d = Fintype.card (ι × Grid n) := by
      rw [Fintype.card_prod,Nat.cast_mul,grid_card,← hc,mul_comm]
    have pg : ¬ Period (0 + ∑ z : ι × Grid n, grid n (t z.1) z.2) := by
      rwa [zero_add, ← red_eq_zero, grid_family_sum, ← map_zsmul, zsmul_eq_mul, red_eq_zero]
    refine (section_full p).eq hi pg pc hf' (TorsionLaws.scale hg₀ n) ?_
    rintro ⟨i,j⟩
    let l := n * grid n (t i) j - t i
    have hl : Period l := red_eq_iff.mp (grid_red_mul ..)
    have h : n * grid n (t i) j = t i + l := (add_sub_cancel ..).symm
    dsimp only
    rw [h,hf.1 _ _ hl,hm _ _ hl,e']
  have hfg : f = g := by
    funext x
    simpa only [mul_div_cancel₀ _ hn'] using congrFun he (x/n)
  exact hfg.symm ▸ hg₀

lemma no_twist (d) : code d 0 = sectionSpace d := by
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · rw [neg hd,TorsionLaws.neg hd]
  · rw [zero period_zero,TorsionLaws.zero,phase_zero]
  · exact no_twist_pos hd

lemma full {d} (hd : 0 < d) (u) : Full (code d u) d u := by
  let a := -(u / d)
  have hd' : (d:P) ≠ 0 := by exact_mod_cast hd.ne'
  have e : u + d*a = 0 := by unfold a; rw [mul_neg,mul_div_cancel₀ _ hd',add_neg_cancel]
  let L : code d u →ₗ[K0] sectionSpace d :=
    { toFun := fun f => ⟨fun x => f.val (x+a), by
        simpa only [e,no_twist] using shift f.property a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    intro f g h
    apply Subtype.ext
    funext x
    rw [← sub_add_cancel x a]
    exact congrFun (congrArg Subtype.val h) (x-a)
  have := (section_full hd).finite
  exact ⟨hd,fun s hs hc => by rw [hc]; exact thetaProd_mem hs,
    FiniteDimensional.of_injective L hL,
    (LinearMap.finrank_le_finrank_of_injective hL).trans (section_full hd).finrank_le⟩

lemma span {ι : Type} [Fintype ι] [Nonempty ι] (u : P) :
    code (Fintype.card ι) u = Submodule.span K0
      {f | ∃ v : ι → P, (∑ i, v i) = u ∧ ∀ x, f x = ∏ i, thetaFn (x + v i)} := by
  have hd : (0:ℤ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [(full hd u).eq_span (ι := ι) rfl,thetaSpan]
  simp only [funext_iff,thetaProd_apply]

lemma vanish_one {f} (hf : f ∈ code 1 0) : f 0 = 0 := by
  have hs := span (ι := Unit) 0
  simp only [Fintype.card_unit, Nat.cast_one, Fintype.sum_unique, Fintype.prod_unique] at hs
  rw [hs] at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨v,hv,e⟩ := h
    rw [e,hv,add_zero,theta_zero_iff]
    exact period_zero
  | zero => rfl
  | add f g _ _ hf hg => rw [Pi.add_apply,hf,hg,zero_add]
  | smul c f _ hf => rw [Pi.smul_apply,hf,smul_zero]

lemma detect (u : P) : Period u ↔ ∀ l, Period l → phase l u ^ 2 = 1 := by
  refine ⟨fun hu _ hl => phase_period_sq hl hu,fun h => ?_⟩
  let f (x) := thetaFn (x+u)
  obtain ⟨hf,hf'⟩ := mem_code.mp (theta_shift u)
  change HasMultiplier 1 u f at hf
  have hg : untwist u f ∈ code 1 0 := by
    rw [mem_code,untwist_zero]
    refine ⟨fun x l hl => ?_,hf'⟩
    have e : phase u l = phase l u := by
      apply mul_right_cancel₀ (phase_ne l u)
      rw [phase_comm_mul,← sq,h l hl]
    rw [untwist_apply,untwist_apply,hf _ _ hl,phase_add_right,e,multiplier,multiplier,add_zero,
      phase_add_right]
    field_simp [phase_ne]
  simpa [f,theta_zero_iff] using vanish_one hg

lemma zero_not {u} (hu : ¬Period u) : code 0 u = ⊥ := by
  apply bot_unique
  intro f hf
  obtain ⟨c,rfl⟩ := degree_zero hf
  by_cases hc : c = 0
  · rw [hc,zero_smul]; exact Submodule.zero_mem _
  exfalso
  apply hu
  refine (detect u).mpr (fun l hl => ?_)
  have h := (mem_code.mp hf).1 0 l hl
  have e : phase u l = phase l u := by
    apply mul_left_cancel₀ hc
    simpa [multiplier,mul_comm] using h
  rw [sq]
  nth_rw 1 [← e]
  exact phase_comm_mul ..

lemma finite (d u) : FiniteDimensional K0 (code d u) := by
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · rw [neg hd]; infer_instance
  · by_cases hu : Period u
    · rw [zero hu]; infer_instance
    · rw [zero_not hu]; infer_instance
  · exact (full hd u).finite

omit [Compatible] in
lemma finrank_zero {u} (hu : Period u) : Module.finrank K0 (code 0 u) = 1 := by
  rw [zero hu]
  exact finrank_span_singleton (fun e => phase_ne u 0 (congrFun e 0))

open scoped Classical in
lemma finrank (d u) :
    Module.finrank K0 (code d u) = d.toNat + if d = 0 ∧ Period u then 1 else 0 := by
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · rw [neg hd]; simp [ne_of_lt hd]; omega
  · by_cases hu : Period u
    · rw [finrank_zero hu]; simp [hu]
    · rw [zero_not hu]; simp [hu]
  · simp [hd.ne',(full hd u).finrank]

lemma euler (d u) :
    (Module.finrank K0 (code d u) : ℤ) - Module.finrank K0 (code (-d) (-u)) = d := by
  classical
  simp only [finrank, neg_eq_zero, period_neg]
  omega

lemma eq_of_gen {d u f g} (hf : f ∈ code d u) (hg : g ∈ code d u)
    (he : f =ᶠ[gen] g) : f = g := by
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · rw [neg hd,Submodule.mem_bot] at hf hg
    exact hf.trans hg.symm
  · obtain ⟨a,rfl⟩ := degree_zero hf
    obtain ⟨b,rfl⟩ := degree_zero hg
    obtain ⟨x,hx⟩ := he.exists
    have : a = b := mul_right_cancel₀ (phase_ne u x) hx
    rw [this]
  · exact (full hd u).eq_of_gen hf hg he

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code
