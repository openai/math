module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.SmoothCube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Smooth cubical cochains.
We use the generic operations in namespace `Shape`, but name the
most important ones here.
-/

open Shape

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Stage X} {B : Stage Y} {C : Stage Z} {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R : Type} [CommRing R]

theorem sm_cMap (hf : A.Smooth B f) : (smShape A).CMap (smShape B) f :=
  ⟨hf.continuous, sm_map hf⟩

theorem sm_cforget (A : Stage X) : (smShape A).CMap (space X) id :=
  ⟨continuous_id, sm_forget A⟩

/-- Smooth cubical cochains. -/
abbrev SmRaw (A : Stage X) (M : Type) [AddCommGroup M] :=
  (smShape A).raw M

/-- Smooth cubical cochains modulo locally zero. -/
abbrev SmCo (A : Stage X) (M : Type) [AddCommGroup M] :=
  (smShape A).co M

/-- The quotient map. -/
abbrev smQ (A : Stage X) (M : Type) [AddCommGroup M] :
    (SmRaw A M).Hom (SmCo A M) := (smShape A).cq M

theorem smQ_qi (A : Stage X) (M : Type) [AddCommGroup M] :
    (smQ A M).QI := cq_qi M (sm_forget A)

abbrev smPull (hf : A.Smooth B f) (M : Type) [AddCommGroup M] :
    (SmCo B M).Hom (SmCo A M) :=
  cPull (sm_cMap hf) M

theorem smPull_linear (hf : A.Smooth B f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (smPull hf M).Linear R := cPull_linear _ _ _

theorem smPull_id (A : Stage X) (M : Type) [AddCommGroup M] :
    smPull A.smooth_id M = (SmCo A M).id := cPull_id _ _

theorem smPull_smPull (hf : A.Smooth B f) (hg : B.Smooth C g) (a : SmCo C M) :
    smPull hf M (smPull hg M a) = smPull (hf.trans hg) M a := cPull_cPull ..

/-- Restrict cochains from continuous to smooth cubes. -/
abbrev toSm (A : Stage X) (M : Type) [AddCommGroup M] :
    (Co X M).Hom (SmCo A M) :=
  cPull (sm_cforget A) M

theorem toSm_linear (A : Stage X) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (toSm A M).Linear R := cPull_linear _ _ _

theorem toSm_surjective (A : Stage X) (M : Type) [AddCommGroup M] :
    Function.Surjective (toSm A M) := cPull_surjective _ _ Function.injective_id

theorem smPull_toSm (hf : A.Smooth B f) (a : Co Y M) :
    smPull hf M (toSm B M a) = toSm A M (pull hf.continuous M a) := by
  unfold smPull toSm pull
  rw [cPull_cPull, cPull_cPull]

abbrev smRawPull (hf : A.Smooth B f) (M : Type) [AddCommGroup M] :
    (SmRaw B M).Hom (SmRaw A M) :=
  rPull (sm_map hf) M

theorem smRawPull_linear (hf : A.Smooth B f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (smRawPull hf M).Linear R := rPull_linear _ _ _

theorem smRawPull_id (A : Stage X) (M : Type) [AddCommGroup M] :
    smRawPull A.smooth_id M = (SmRaw A M).id := rPull_id _ _

theorem smRawPull_smRawPull (hf : A.Smooth B f) (hg : B.Smooth C g) (a : SmRaw C M) :
    smRawPull hf M (smRawPull hg M a) = smRawPull (hf.trans hg) M a := rPull_rPull ..

/-- Restrict cochains from continuous to smooth cubes. -/
abbrev toSmRaw (A : Stage X) (M : Type) [AddCommGroup M] :
    (Raw X M).Hom (SmRaw A M) :=
  rPull (sm_forget A) M

theorem toSmRaw_linear (A : Stage X) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (toSmRaw A M).Linear R := rPull_linear _ _ _

theorem toSmRaw_surjective (A : Stage X) (M : Type) [AddCommGroup M] :
    Function.Surjective (toSmRaw A M) := rPull_surjective _ _ Function.injective_id

theorem smRawPull_toSmRaw (hf : A.Smooth B f) (a : Raw Y M) :
    smRawPull hf M (toSmRaw B M a) = toSmRaw A M (rPull (space_map hf.continuous) M a) := by
  unfold smRawPull toSmRaw
  rw [rPull_rPull, rPull_rPull]

theorem smPull_smQ (hf : A.Smooth B f) (a : SmRaw B M) :
    smPull hf M (smQ B M a) = smQ A M (smRawPull hf M a) :=
  cPull_cq ..

theorem toSm_q (A : Stage X) (a : Raw X M) :
    toSm A M (q X M a) = smQ A M (toSmRaw A M a) :=
  cPull_cq ..

theorem smRawPull_apply (hf : A.Smooth B f) (a : SmRaw B M) (z) :
    smRawPull hf M a z = a (smPush hf z) := rfl

theorem toSmRaw_apply (A : Stage X) (a : Raw X M) (z) :
    toSmRaw A M a z = a (forgetCh A z) := rfl

theorem smRaw_ext {a b : SmRaw A M}
    (h : ∀ n f (hf : (boxRoom n).Smooth A f), a (sCube hf) = b (sCube hf)) :
    a = b := by
  ext z
  induction z using SmCh_induction with
  | zero => simp
  | cube => exact h ..
  | neg _ ih => simp [ih]
  | add _ _ ih jh => simp [ih,jh]

theorem exists_smRaw
    (p : ∀ k f, (boxRoom k).Smooth A f → M)
    (same : ∀ k f g hf hg, Set.EqOn f g (Set.Icc 0 1) → p k f hf = p k g hg)
    (degenerate : ∀ k f (hf : (boxRoom k).Smooth A f) i,
      p (k+1) _ ((delRoom i).trans hf) = 0)
    (bound : ∃ t : Finset ℤ, ∀ (k : ℕ) f hf, (k : ℤ) ∉ t → p k f hf = 0) :
    ∃ a : SmRaw A M, ∀ k f hf, a (sCube hf) = p k f hf := by
  obtain ⟨u,hu⟩ := exists_sCube_lift p same degenerate
  obtain ⟨t,ht⟩ := bound
  refine ⟨DG.dual.mk u ⟨t.image Neg.neg, ?_⟩, hu⟩
  intro i hi x hx
  rw [← hx]
  clear hx
  induction x using SmCh_induction with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih jh => simp [ih,jh]
  | cube k f hf =>
    rw [(deg_sCube hf).part]
    split_ifs with h
    · rw [hu]
      exact ht _ _ _ (fun hk => hi (h ▸ Finset.mem_image_of_mem _ hk))
    · simp

theorem rCnst_sCube (m : M) {n : ℕ} {u : (Fin n → ℝ) → X} (hu : (boxRoom n).Smooth A u) :
    (smShape A).rCnst M m (sCube hu) = if n = 0 then m else 0 := by
  rw [rCnst_apply,sCube,aug_gen]
  split <;> simp

theorem rZeroOn_sm_iff {a : SmRaw A M} {v : Set X} :
    rZeroOn v a ↔ ∀ n u (hu : (boxRoom n).Smooth A u),
      Set.MapsTo u (Set.Icc 0 1) v → a (sCube hu) = 0 := by
  rw [rZeroOn_iff]
  constructor
  · intro h n u hu hv
    apply h
    rintro _ ⟨x,rfl⟩
    exact hv x.toReal_mem
  · intro h n c hc
    obtain ⟨u,hu,e⟩ := c.good
    have ee : sCube hu = c.gen := congrArg _ (Shape.Cube.ext e)
    rw [← ee]
    apply h
    rw [← Box.range_toReal]
    rintro _ ⟨x,rfl⟩
    exact hc ⟨x,(e x).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
