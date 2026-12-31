module

public import OAI.NumberTheory.Langlands.AG.CArt.Solid
public import OAI.NumberTheory.Langlands.PerfModule.Perf
public import OAI.NumberTheory.Langlands.PerfModuleExtension

/-!
# Generation from one module
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands

open LinearMap Function

lemma PerfLength.retract {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {n} (h : PerfLength R n N) (i : M →ₗ[R] N) (p : N →ₗ[R] M)
    (e : ∀ x, p (i x) = x) : PerfLength R n M := by
  induction n generalizing M N with
  | zero =>
    rw [PerfLength] at *
    exact h.retract i p (LinearMap.ext e)
  | succ n ih =>
    have h' := h
    rw [PerfLength] at h'
    obtain ⟨K, F, _, _, _, _, j, f, _, _, sur, fp, _⟩ := h'
    let g := p.comp f
    let b := (i.comp g).coprod (f - i.comp g)
    have sb : Surjective b := by
      intro y
      obtain ⟨x, rfl⟩ := sur y
      exact ⟨(x, x), by simp [b]⟩
    have sg : Surjective g := fun x => by
      obtain ⟨y, hy⟩ := sur (i x)
      exact ⟨y, by simp [g, hy, e]⟩
    have s : ShortSeq (ker b).subtype b :=
      ⟨Subtype.val_injective, exact_subtype_ker_map _, sb⟩
    have t : ShortSeq (ker g).subtype g :=
      ⟨Subtype.val_injective, exact_subtype_ker_map _, sg⟩
    let u : ker g →ₗ[R] ker b := (inl R F F).restrict fun x hx => by
      simp only [mem_ker] at *
      simp [b, hx]
    let v : ker b →ₗ[R] ker g := (fst R F F).restrict fun x hx => by
      simp only [mem_ker] at *
      simpa [b, e, g] using congrArg p hx
    exact intro t fp (ih (syzygy s (fp.prod fp) h) u v (fun _ => rfl))

namespace AG
open Function

namespace CArt

open BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C P Q D : BComplex R}

variable {M N L : ModuleCat.{0} R}

abbrev pairM (M N : ModuleCat.{0} R) := ModuleCat.of R (M × N)

/-- Closure under finite sums and retracts. -/
inductive Band (M : ModuleCat.{0} R) : ModuleCat.{0} R → Prop
| root : Band M M
| pair {N L : ModuleCat.{0} R} : Band M N → Band M L → Band M (pairM N L)
| retract {N L : ModuleCat.{0} R} : Band M L → (i : N →ₗ[R] L) → (p : L →ₗ[R] N) →
    (∀ x, p (i x) = x) → Band M N

lemma Band.perf (h : PerfLength R 1 M) (d : Band M N) : PerfLength R 1 N := by
  induction d with
  | root => exact h
  | @pair U V _ _ u v =>
    have s : ShortSeq (inl R U V) (snd R U V) := by
      refine ⟨fun _ _ e => congrArg Prod.fst e, ?_, fun y => ⟨(0, y), rfl⟩⟩
      rintro ⟨x, y⟩
      refine ⟨fun (e : y = 0) => ⟨x, Prod.ext rfl e.symm⟩, ?_⟩
      rintro ⟨z, e⟩
      rw [←e]; rfl
    exact (s.perf_one v).mpr u
  | retract _ i p e ih => exact ih.retract i p e

structure Stable (p : BComplex R → Prop) : Prop where
  eqv {A B : BComplex R} {f : Hom A B} (e : f.IsEqv) : p A ↔ p B
  co {A B : BComplex R} (f : Hom A B) : p A → p B → p (cone f)
  shf {A : BComplex R} : p A.shift ↔ p A

variable {p : BComplex R → Prop}

lemma Stable.right (h : Stable p) (D : BComplex R) : Stable (fun A => p (A.tensor D)) where
  eqv e := h.eqv (e.tensor (isEqv_id _))
  co f a b := (h.eqv (tc_eqv ..)).mpr (h.co (f.tensor D.id) a b)
  shf {A} := (h.eqv (isEqv_of_bijective (f := sh A D) bijective_id)).trans h.shf

lemma Stable.pair (h : Stable p) (a : p (single M 0)) (b : p (single N 0)) :
    p (single (pairM M N) 0) := by
  let q : Hom (single N 1).shift (single N 0) :=
    ⟨LinearMap.id, by simp [shift, BComplex.single], by simp [shift, BComplex.single]⟩
  have z : p (single N 1) :=
    h.shf.mp ((h.eqv (isEqv_of_bijective (f := q) bijective_id)).mpr b)
  let f : Hom (single N 1) (single M 0) := 0
  let g : Hom (cone f) (single (pairM M N) 0) :=
    ⟨LinearMap.id, by
      intro i x
      rw [cone_p, single_p, single_p, single_p]
      split_ifs <;> first | rfl | omega, fun x => by
        rw [cone_d, single_d, single_d, single_d]
        simp [f]; rfl⟩
  exact (h.eqv (isEqv_of_bijective (f := g) bijective_id)).mp (h.co f z a)

lemma Stable.single_step (h : Stable p) (m : p (single M 0)) (n : ℤ) : p (single M n) := by
  have step (i : ℤ) : p (single M (i+1)) ↔ p (single M i) := by
    let f : Hom (single M (i+1)).shift (single M i) :=
      ⟨LinearMap.id, by simp [shift, BComplex.single], by simp [shift, BComplex.single]⟩
    exact h.shf.symm.trans (h.eqv (isEqv_of_bijective (f := f) bijective_id))
  induction n using Int.induction_on with
  | zero => exact m
  | succ i hi => exact (step i).mpr hi
  | pred i hi =>
    rw [←step, sub_add_cancel]
    exact hi

lemma band_term (d : Band M P.M) (n : ℤ) : Band M (P.term n) :=
  .retract d (P.piece n).subtype (P.proj n) proj_incl

lemma Stable.of_band (h : Stable p) (m : p (single M 0))
    (ret : ∀ {N L}, Band M N → p (single L 0) →
      ∀ {i : Hom (single N 0) (single L 0)} {j : Hom (single L 0) (single N 0)},
        j.comp i ≈ₕ (single N 0).id → p (single N 0))
    (d : Band M P.M) : p P := by
  have all {N} (t : Band M N) : p (single N 0) := by
    induction t with
    | root => exact m
    | pair _ _ x y => exact h.pair x y
    | retract t i j e ih =>
      exact ret (.retract t i j e) ih (i := singleMap i _) (j := singleMap j _) (rel_ext e)
  exact generate p (fun _ s => (h.eqv (isEqv_of_bijective s)).mp) h.co _
    (fun n => h.single_step (all (band_term d n)) _)

lemma solid_stable (D : BComplex R) : Stable (Solid D) where
  shf := solid_shift
  co := solid_cone
  eqv e := ⟨fun h => h.of_eqv e, fun h => by
    obtain ⟨_, u, v⟩ := e
    exact h.of_eqv ⟨_, v, u⟩⟩

lemma solid_band (m : Solid D (single M 0)) (l : PerfLength R 1 M) (d : Band M P.M) :
    Solid D P :=
  (solid_stable D).of_band m (fun t h _ _ e =>
    h.retract e ((t.perf l).perfModule.res 0)) d

lemma solid_band_tensor (m : Solid D (A.tensor (single M 0)))
    (r : ∀ ⦃N⦄, Band M N → (A.tensor (single N 0)).Res) (d : Band M P.M) :
    Solid D (A.tensor P) := by
  apply Solid.of_eqv (isEqv_comm ..)
  refine ((solid_stable D).right A).of_band (m.of_eqv (isEqv_comm ..)) ?_ d
  intro N L t h i j e
  exact h.retract (tensor_retract e A) ((isEqv_comm ..).qi.res.mp (r t))

lemma acyclic_stable : Stable (Acyclic (R := R)) where
  eqv e := e.qi.acyclic
  co := acyclic_cone
  shf {A} := by
    constructor
    · intro h i
      rw [←show i - 1 + 1 = i by omega]
      exact fun x => (hs A (i-1)).symm.injective (by rw [map_zero]; exact h _ _)
    · intro h i
      exact fun x => (hs A i).injective (by rw [map_zero]; exact h _ _)

lemma acyclic_retract {i : Hom A B} {j : Hom B A} (e : j.comp i ≈ₕ A.id)
    (h : B.Acyclic) : A.Acyclic := by
  intro n x
  rw [←id_H x, ←e.H, comp_H, h _ (i.H n x), map_zero]

lemma qi_band {f : Hom A B} (m : (f.tensor (single M 0).id).QI) (d : Band M P.M) :
    (f.tensor P.id).QI := by
  have crit (X : BComplex R) : (f.tensor X.id).QI ↔ (X.tensor (cone f)).Acyclic :=
    qi_iff.trans ((tc_eqv ..).qi.acyclic.symm.trans (acyclic_comm ..))
  refine (crit P).mpr ((acyclic_stable.right (cone f)).of_band ((crit _).mp m) ?_ d)
  intro N L _ h i j e
  exact acyclic_retract (tensor_retract e (cone f)) h

end CArt
end AG
end OAI.NumberTheory.Langlands
