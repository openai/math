module

public import OAI.NumberTheory.BSD.C11.D.Grid.Map
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Dimension of grid codes

With a finite partition of parameter space on which dimensions are constant,
the rank of the vector code in the category is the integral of the
dimensions against the projection weights.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {k I T : Type} [Field k]

namespace Grid

variable {C : Stage} {X : C.Obj} (g : Grid k I X)

public lemma vol_eq (L : Code k I T) {T' : Type} (L' : Code k I T')
    (e : ∀ i, Module.finrank k (L i) = Module.finrank k (L' i)) :
    (g.obj L).vol = (g.obj L').vol := by
  let f := fun i => LinearEquiv.ofFinrankEq (L i) (L' i) (e i)
  exact Hom.vol_eq (f := g.map L L' fun i => (f i).toLinearMap)
    ⟨g.map_injective _ _ _ (fun i => (f i).injective),
      g.map_surjective _ _ _ (fun i => (f i).surjective)⟩

section coord
variable [Fintype T] (S : T → Set I)

private def coord (k : Type) [Field k] : Code k I T where
  fiber i :=
    { carrier := {s | ∀ t, i ∉ S t → s t = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb t h => by rw [Pi.add_apply, ha t h, hb t h, add_zero]
      smul_mem' := fun c _ ha t h => by rw [Pi.smul_apply, ha t h, smul_zero] }
  detect := ⟨Finset.univ, fun _ _ _ h => funext fun _ => h _ (Finset.mem_univ _)⟩

private lemma dim_coord (i : I) :
    Module.finrank k (coord S k i) = Nat.card {t // i ∈ S t} := by
  classical
  let f : coord S k i →ₗ[k] ({t // i ∈ S t} → k) :=
    { toFun := fun s t => s.val t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have fi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    apply Subtype.ext
    funext t
    by_cases h : i ∈ S t
    · exact congrFun hs ⟨t,h⟩
    · exact s.property t h
  have fs : Function.Surjective f := by
    intro u
    refine ⟨⟨fun t => if h : i ∈ S t then u ⟨t,h⟩ else 0, fun _ h => dite_eq_right h⟩,
      funext fun t => dite_eq_left t.property⟩
  rw [(LinearEquiv.ofBijective f ⟨fi,fs⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

private lemma vol_coord :
    (g.obj (coord S k)).vol = ∑ t, g.weight (S t) := by
  classical
  let L := coord S k
  let Y := C.pi (fun _ : T => X)
  let f : g.obj L ⟶ₒ Y := Hom.pi (g.eval L)
  have fi : Function.Injective f := fun _ _ h => g.ext_word _ (congrFun h)
  have e : f.range = Cut.pi (fun t => (g.proj (S t)).range) := by
    apply le_antisymm
    · intro y hy
      obtain ⟨w,rfl⟩ := Hom.mem_range.mp hy
      intro t
      have he : g.eval L t w ∈ (g.proj (S t)).range := by
        refine g.induction L w (fun s x => ?_) ?_
        · rw [eval_col]
          have es : (S t).indicator 1 * L.coeff s t = L.coeff s t := by
            funext i
            by_cases h : i ∈ S t
            · simp [h]
            · have hs : L.coeff s t i = 0 := (s i).property t h
              simp [hs]
          exact Hom.mem_range.mpr ⟨g.act (L.coeff s t) x, by
            rw [proj, ← Hom.mul_apply, ← map_mul, es]⟩
        · intro _ _ a b
          rw [map_add]; exact Cut.add_mem _ a b
      exact he
    · intro y hy
      choose x hx using fun t => Hom.mem_range.mp (Cut.mem_pi.mp hy t)
      let U (t : T) : I → k := (S t).indicator 1
      have hoff (t : T) (i) : Pi.single t (U t i) ∈ L i := by
        intro j h
        by_cases h' : j = t
        · subst j; simp [U, h]
        · simp [h']
      let s (t : T) : L.Sec := fun i => ⟨Pi.single t (U t i), hoff t i⟩
      apply Hom.mem_range.mpr
      refine ⟨∑ t, g.col L (s t) (x t), ?_⟩
      funext t
      change g.eval L t _ = _
      simp only [map_sum, eval_col]
      rw [Finset.sum_eq_single t]
      · rw [show L.coeff (s t) t = U t by funext i; simp [s, Code.coeff]]
        exact hx t
      · intro j _ h
        rw [show L.coeff (s j) t = 0 from funext fun i => Pi.single_eq_of_ne h.symm _, map_zero]
        rfl
      · simp
  have : len f.range = (g.obj L).vol := Hom.len_map_of_injective fi _
  rw [← this, e, Cut.len_pi]; rfl
end coord

public lemma vol_of_partition (L : Code k I T) {P : Type} [Fintype P]
    (p : I → P) (d : P → ℕ) (hd : ∀ i, Module.finrank k (L i) = d (p i)) :
    (g.obj L).vol = ∑ j, (d j : ℝ) * g.weight {i | p i = j} := by
  classical
  let S (t : Σ j, Fin (d j)) := {i | p i = t.1}
  have e (i) : Module.finrank k (L i) = Module.finrank k (coord S k i) := by
    let f : Fin (d (p i)) → {t // i ∈ S t} := fun t => ⟨⟨p i, t⟩, rfl⟩
    have fi : Function.Bijective f := by
      constructor
      · exact fun _ _ h => Fin.ext (congrArg (fun u : {t // i ∈ S t} => u.1.2.1) h)
      · rintro ⟨⟨j,t⟩, h⟩
        change p i = j at h
        subst j
        exact ⟨_, rfl⟩
    rw [hd, dim_coord, ← Nat.card_congr (Equiv.ofBijective f fi), Nat.card_fin]
  rw [g.vol_eq _ _ e, vol_coord, Fintype.sum_sigma]
  simp [S]

public section

lemma weight_nonneg (S : Set I) : 0 ≤ g.weight S := Cut.len_nonneg _

@[simp] lemma proj_empty : g.proj ∅ = 0 := by simp [proj]; exact map_zero g.act

@[simp] lemma proj_univ : g.proj .univ = 1 := by simp [proj]

@[simp] lemma weight_empty : g.weight ∅ = 0 := by
  simp [weight, Hom.range, -Hom.map_top]

@[simp] lemma weight_univ : g.weight .univ = X.vol := by
  simp [weight, Hom.range, -Hom.map_top]

lemma proj_mul_proj (S T : Set I) : g.proj S * g.proj T = g.proj (S ∩ T) := by
  unfold proj
  rw [← map_mul]
  congr 1
  ext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [h,h']

lemma ortho_proj {P : Type} (p : I → P) :
    Ortho (fun j => g.proj {i | p i = j}) where
  sq _ := by rw [proj_mul_proj, Set.inter_self]
  mul := by
    intro a b h
    have e : {i | p i = a} ∩ {i | p i = b} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨ha,hb⟩ => h (Eq.trans (Eq.symm ha) hb)
    rw [proj_mul_proj, e, proj_empty]

lemma sum_proj {P : Type} [Fintype P] (p : I → P) :
    ∑ j, g.proj {i | p i = j} = 1 := by
  classical
  simp only [proj, ← map_sum, ← map_one g.act]
  congr 1
  ext i
  simp [Set.indicator]

lemma sum_weight {P : Type} [Fintype P] (p : I → P) :
    ∑ j, g.weight {i | p i = j} = X.vol :=
  ((g.ortho_proj p).len_eq_sum (g.sum_proj p) (fun _ => le_top)).symm

lemma vol_of_constant (L : Code k I T) (d : ℕ) (hd : ∀ i, Module.finrank k (L i) = d) :
    (g.obj L).vol = (d : ℝ) * X.vol := by
  simpa using g.vol_of_partition L (fun _ => ()) (fun _ => d) hd

lemma vol_le (L : Code k I T) (d : ℕ) (hd : ∀ i, Module.finrank k (L i) ≤ d) :
    (g.obj L).vol ≤ (d : ℝ) * X.vol := by
  let p (i) : Fin (d+1) := ⟨_, Nat.lt_succ_of_le (hd i)⟩
  rw [g.vol_of_partition L p Fin.val (fun _ => rfl), ← g.sum_weight p, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) (g.weight_nonneg _)

lemma vol_of_partition_real (L : Code k I T) {P : Type} [Fintype P]
    (p : I → P) (d : P → ℝ) (hd : ∀ i, Module.finrank k (L i) = d (p i)) :
    (g.obj L).vol = ∑ j, d j * g.weight {i | p i = j} := by
  classical
  let d' (j : P) := if h : ∃ i, p i = j then Module.finrank k (L h.choose) else 0
  have e (i) : Module.finrank k (L i) = d' (p i) := by
    let h : ∃ i', p i' = p i := ⟨_,rfl⟩
    unfold d'; rw [dite_eq_left h]
    exact_mod_cast (show (Module.finrank k (L i) : ℝ) = Module.finrank k (L h.choose)
      by rw [hd, hd, h.choose_spec])
  rw [g.vol_of_partition L p d' e]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ∃ i, p i = j
  · rcases h with ⟨i,rfl⟩; rw [← e, hd]
  · rw [show {i | p i = j} = ∅ from Set.eq_empty_iff_forall_notMem.mpr (not_exists.mp h)]
    simp

end
end Grid
end OAI.NumberTheory.BSD.C11
