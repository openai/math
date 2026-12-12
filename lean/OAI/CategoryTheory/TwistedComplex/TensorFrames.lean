import OAI.CategoryTheory.TwistedComplex.MatrixDecomposition

/-!
Matrix components and twists of a finite frame are computed under functors and tensor products of
shifted summands.
-/

/-! Matrix calculus on frames based on atoms. -/

namespace OAI.CategoryTheory.TwistedComplex

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

variable {S T U : Morita.BundledCategory}

lemma concentratedInZero_singleton {x y : S} (h : ConcentratedInZero (S.homComplex x y)) :
    ConcentratedInZero ((twisted S).homComplex (singleton x) (singleton y)) := by
  intro d f hf hne
  apply h _ (homogeneous_inverseMap hf)
  intro he
  apply hne
  rw [← inclusionMap_inverseMap f, he, map_zero]

abbrev EnvelopeFrame (u : twisted S) {I : Type*} [Fintype I] (x : I → S) (p : I → Degree) :=
  Decomposition u (fun i => singleton (x i)) p

section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {p : I → Degree} {q : J → Degree} {r : K → Degree}
  {u v w : twisted S} {x : I → S} {y : J → S} {z : K → S}
  (A : EnvelopeFrame u x p) (B : EnvelopeFrame v y q) (C : EnvelopeFrame w z r)

def component (j : J) (i : I) : (twisted S).homComplex u v →ₗ[ℂ] S.homComplex (x i) (y j) :=
  inverseMap.comp (A.entry B j i)

def twist (j i : I) : S.homComplex (x i) (x j) :=
  inverseMap (A.twist j i)

def assemble (M : ∀ j i, S.homComplex (x i) (y j)) : (twisted S).homComplex u v :=
  A.matrix B fun j i => inclusionMap (M j i)

lemma inclusionMap_component (j i) (f : (twisted S).homComplex u v) :
    inclusionMap (component A B j i f) = A.entry B j i f := inclusionMap_inverseMap _

lemma inclusionMap_twist (j i) : inclusionMap (twist A j i) = A.twist j i :=
  inclusionMap_inverseMap _

lemma component_assemble (M : ∀ j i, S.homComplex (x i) (y j)) (j i) :
    component A B j i (assemble A B M) = M j i := by
  apply inclusionMap_bij.1; rw [inclusionMap_component, assemble, A.entry_matrix]

lemma component_ext {f g : (twisted S).homComplex u v}
    (h : ∀ j i, component A B j i f = component A B j i g) : f = g :=
  A.entry_ext B fun j i => by rw [← inclusionMap_component,← inclusionMap_component,h]

lemma homogeneous_component_iff {f : (twisted S).homComplex u v} {d} :
    Homogeneous d f ↔ ∀ j i, Homogeneous (d + p i - q j) (component A B j i f) := by
  simp_rw [A.homogeneous_entry_iff B, ← inclusionMap_component, homogeneous_inclusionMap_iff]

lemma component_mul (k i) (f : (twisted S).homComplex v w) (g : (twisted S).homComplex u v) :
    component A C k i (f ⊚₀ g) =
      ∑ j, component B C k j f ⊚₀ component A B j i g := by
  apply inclusionMap_bij.1
  simp_rw [map_sum, inclusionMap_mul, inclusionMap_component, A.entry_mul B]

lemma homogeneous_d {X : Cochain} {f : X} {d} (h : Homogeneous d f) :
    Homogeneous (d + step) (∂₀ f) :=
  X.cx.d_mem h

lemma homogeneous_twist (j i) : Homogeneous (step + p i - p j) (twist A j i) := by
  rw [← homogeneous_inclusionMap_iff, inclusionMap_twist, sub_eq_add_neg, add_comm step, add_comm]
  exact homogeneous_mul (A.degreeProj j) (homogeneous_d (A.degree i))

lemma component_d (j i) {f : (twisted S).homComplex u v} {d} (hf : Homogeneous d f) :
    component A B j i (∂₀ f) =
      ((∑ k, twist B j k ⊚₀ component A B k i f) +
        sign ℂ (q j) • ∂₀ (component A B j i f)) -
      sign ℂ d • (∑ k, component A B j k f ⊚₀ twist A k i) := by
  apply inclusionMap_bij.1
  simp_rw [map_sub, map_add, map_smul, map_sum, ← d_inclusionMap, inclusionMap_mul,
    inclusionMap_component, inclusionMap_twist, A.entry_d B j i hf]

lemma inclusionMap_component_unit (j i) :
    inclusionMap (component A A j i (unit _ u)) = A.proj j ⊚₀ A.incl i := by
  rw [inclusionMap_component, A.entry_eq, left]

lemma component_unit (i) :
    component A A i i (unit _ u) = unit _ _ := by
  apply inclusionMap_bij.1; rw [inclusionMap_component_unit, A.proj_incl_self, inclusionMap_unit]

lemma component_unit_ne {j i} (h : j ≠ i) :
    component A A j i (unit _ u) = 0 := by
  apply inclusionMap_bij.1; rw [inclusionMap_component_unit, A.proj_incl_ne h, map_zero]

def envelopeFrameMap (F : S ⥤₀ T) :
    EnvelopeFrame ((extendFunctor F).obj u) (fun i => F.obj (x i)) p :=
  (A.push (extendFunctor F)).rebase (fun _ => componentIso F _)

lemma component_map (F : S ⥤₀ T) (j i) (f : (twisted S).homComplex u v) :
    component (envelopeFrameMap A F) (envelopeFrameMap B F) j i (map (extendFunctor F) f) =
      map F (component A B j i f) := by
  apply inclusionMap_bij.1
  rw [inclusionMap_component (envelopeFrameMap A F) (envelopeFrameMap B F), envelopeFrameMap,
      envelopeFrameMap, Decomposition.entry_rebase, Decomposition.entry_push,
      ← inclusionMap_component,
    ← componentIso_map, ChainIso.inv_val_assoc]

end

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p : I → Degree} {q : J → Degree} {r : K → Degree} {s : L → Degree}
  {u v : twisted S} {w a : twisted T}
  {x : I → S} {y : J → S} {z : K → T} {b : L → T}
  (F : S.tensorProduct T ⥤₀ U)
  (A : EnvelopeFrame u x p) (B : EnvelopeFrame v y q) (C : EnvelopeFrame w z r)
    (D : EnvelopeFrame a b s)

def envelopeFrameBox :
    EnvelopeFrame ((extendFunctor₂ F).obj (u, w))
      (fun i : I × K => F.obj (x i.1, z i.2))
      (fun i => p i.1 + r i.2) :=
  ((A.box C).push (extendFunctor₂ F)).rebase (fun _ => componentIso₂ F _ _)

lemma twist_box (j i : I × K) (h : ConcentratedInZero (S.homComplex (x i.1) (x j.1))) :
    twist (envelopeFrameBox F A C) j i =
      map F (twist A j.1 i.1 ⊗₀ component C C j.2 i.2 (unit _ _)) +
      sign ℂ (p i.1) • map F (component A A j.1 i.1 (unit _ _) ⊗₀ twist C j.2 i.2) := by
  apply inclusionMap_bij.1
  rw [inclusionMap_twist (envelopeFrameBox F A C), envelopeFrameBox, Decomposition.twist_rebase,
      Decomposition.twist_push,
    A.twist_box C j i (concentratedInZero_singleton h), ← inclusionMap_twist A, ← inclusionMap_twist C,
    ← inclusionMap_component_unit A, ← inclusionMap_component_unit C,
    map_add, map_smul, map_add mul, LinearMap.add_apply, smul_mul,
    ← componentIso₂_map, ← componentIso₂_map, map_add, map_smul,
    ChainIso.inv_val_assoc, ChainIso.inv_val_assoc, map_add, map_smul]

lemma component_box (j : J × L) (i : I × K) (f : (twisted S).homComplex u v)
    {g : (twisted T).homComplex w a} {d} (hg : Homogeneous d g)
    (h : ConcentratedInZero (S.homComplex (x i.1) (y j.1))) :
    component (envelopeFrameBox F A C) (envelopeFrameBox F B D) j i
        (map (extendFunctor₂ F) (f ⊗₀ g)) =
      koszulSign d (p i.1) • map F (component A B j.1 i.1 f ⊗₀ component C D j.2 i.2 g) := by
  apply inclusionMap_bij.1
  rw [inclusionMap_component (envelopeFrameBox F A C) (envelopeFrameBox F B D), envelopeFrameBox,
      envelopeFrameBox,
    Decomposition.entry_rebase, Decomposition.entry_push,
    A.entry_box C B D j i f hg (concentratedInZero_singleton h), ← inclusionMap_component A, ← inclusionMap_component C,
    map_smul, smul_mul, map_smul, ← componentIso₂_map, ChainIso.inv_val_assoc, map_smul]

end

end OAI.CategoryTheory.TwistedComplex

/-! Two-term twisted complexes. -/

namespace OAI.CategoryTheory.TwistedComplex

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

open DGCat.TwistedComplex

variable {S : Morita.BundledCategory} (x : Bool → S) (p : Bool → Degree)

private def shiftedSummand (i) := chooseShift (singleton (x i)) (p i)

private abbrev up (i) : (twisted S).homComplex (singleton (x i)) (shiftedSummand x p i).1 :=
  (shiftedSummand x p i).2.hom

private abbrev down (i) : (twisted S).homComplex (shiftedSummand x p i).1 (singleton (x i)) :=
  (shiftedSummand x p i).2.inv

private def corners {T : Morita.BundledCategory} {a : Bool → T} {z : T}
    {f : T.homComplex (a false) (a true)}
    (h : ExtensionData T.underlying.toCategory (a false) (a true) z f) : Decomposition z a
      (fun _ => 0) where
  incl
    | false => h.inl
    | true => h.inr
  proj
    | false => h.fst
    | true => h.snd
  degree
    | false => h.inl_degree
    | true => h.inr_degree
  degreeProj i := by rw [neg_zero]; cases i; exact h.fst_degree; exact h.snd_degree
  proj_incl_self
    | false => h.inl_fst
    | true => h.inr_snd
  proj_incl_ne {i j} w := match i,j,w with
    | false, true, _ => h.inr_fst
    | true, false, _ => h.inl_snd
    | false, false, h => (h rfl).elim
    | true, true, h => (h rfl).elim
  sum_id := by rw [Fintype.sum_bool,add_comm]; exact h.total

lemma pair_envelopeFrame (f : S.homComplex (x false) (x true))
    (gr : Homogeneous (step + p false - p true) f) (df : ∂₀ f = 0) :
    ∃ (z : twisted S) (A : EnvelopeFrame z x p),
      twist A true false = f ∧ ∀ j i, (j = false ∨ i = true) → twist A j i = 0 := by
  have ug i : Homogeneous (p i) (up x p i) := (shiftedSummand x p i).2.hom_degree
  have dg i : Homogeneous (-p i) (down x p i) := (shiftedSummand x p i).2.inv_degree
  have ud i : ∂₀ (up x p i) = 0 := (shiftedSummand x p i).2.hom_closed
  have dd i : ∂₀ (down x p i) = 0 := (shiftedSummand x p i).2.inv_closed
  have du i : down x p i ⊚₀ up x p i = unit _ _ := (shiftedSummand x p i).2.hom_inv
  have un i : up x p i ⊚₀ down x p i = unit _ _ := (shiftedSummand x p i).2.inv_hom
  let g := up x p true ⊚₀ inclusionMap f ⊚₀ down x p false
  have gg : Homogeneous step g := by
    rw [show step = p true + (step + p false - p true + -p false) by abel]
    exact homogeneous_mul (ug _) (homogeneous_mul (homogeneous_inclusionMap gr) (dg _))
  have gd : ∂₀ g = 0 := by
    unfold g
    rw [d_mul (ug _), d_mul (homogeneous_inclusionMap gr), ud, zero_mul, d_inclusionMap, df,
        map_zero,
      zero_mul, dd, map_zero, smul_zero, add_zero, map_zero, smul_zero, add_zero]
  obtain ⟨z, h⟩ := cone g gg gd
  let B := corners (T := twisted S) (a := fun i => (shiftedSummand x p i).1) h
  let A : EnvelopeFrame z x p := {
    incl i := B.incl i ⊚₀ up x p i
    proj i := down x p i ⊚₀ B.proj i
    degree i := by simpa using homogeneous_mul (B.degree i) (ug i)
    degreeProj i := by simpa using homogeneous_mul (dg i) (B.degreeProj i)
    proj_incl_self i := by rw [assoc,← assoc (B.proj i),B.proj_incl_self,left,du]
    proj_incl_ne := by
      intro i j h
      rw [assoc, ← assoc (B.proj i), B.proj_incl_ne h, zero_mul, map_zero]
    sum_id := by
      refine Eq.trans ?_ B.sum_id
      exact Finset.sum_congr rfl fun i _ => by rw [assoc,← assoc (up ..),un,left]
  }
  have dB : ∂₀ (B.incl false) = B.incl true ⊚₀ g := h.d_inl
  have dB' : ∂₀ (B.incl true) = 0 := h.d_inr
  have dA : ∂₀ (A.incl false) = A.incl true ⊚₀ inclusionMap f := by
    change ∂₀ (B.incl _ ⊚₀ _) = (B.incl _ ⊚₀ _) ⊚₀ _
    rw [d_mul (B.degree false), ud, map_zero, smul_zero, add_zero, dB]
    simp only [g, assoc, du, right]
  have dA' : ∂₀ (A.incl true) = 0 := by
    change ∂₀ (B.incl _ ⊚₀ _) = _
    rw [d_mul (B.degree true), ud, map_zero, smul_zero, add_zero, dB', zero_mul]
  refine ⟨z, A, ?_, fun j i h => ?_⟩
  · apply inclusionMap_bij.1
    rw [inclusionMap_twist, Decomposition.twist, dA, ← assoc, A.proj_incl_self, left]
  · apply inclusionMap_bij.1
    rw [inclusionMap_twist, Decomposition.twist, map_zero]
    cases i
    · simp at h
      subst j
      rw [dA, ← assoc, A.proj_incl_ne (by decide : false ≠ true), zero_mul]
    · rw [dA', map_zero]

end

end OAI.CategoryTheory.TwistedComplex
