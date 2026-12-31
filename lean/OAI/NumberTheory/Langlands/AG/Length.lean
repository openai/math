module

public import OAI.NumberTheory.Langlands.AG.QC.Length
public import OAI.NumberTheory.Langlands.AG.GAPI
public import OAI.NumberTheory.Langlands.AG.QC.PushDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-!
# Dimension filtration on G
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k] {X : Space k}

/-- Reduced point closure in X. -/
abbrev redPt (x : X.Pt) := X.red (closure {x})

/-- Structure sheaf of a point closure. -/
def pointSheaf (x : X.Pt) : QC X :=
  (QC.push (redPt x).ι).obj (QC.unit _)

namespace G

/-- Grothendieck group with supports of dimension at most i. -/
abbrev filt (X : Space k) (i : ℤ) := G (dimLE X i)

/-- Associated cycle. -/
def cycle (X : Space k) (i : ℤ) : filt X i →ₗ[ℚ] Cy X :=
  K0.lift _ (fun M => M.cycle i)

end G

variable (k)

/-- Length API. -/
class GLengthAPI : Prop where
  length_zero {X : Space k} [FTSep X] {M : QC X} (hm : M.IsFinite) (x : X.Pt) :
    M.stalkLength x = 0 ↔ x ∉ M.smallSupport
  length_ses {X : Space k} [FTSep X] {M N P : QC X} {a : M ⟶ N} {b : N ⟶ P}
      (hs : SEPair a b) (x : X.Pt) :
    N.stalkLength x = M.stalkLength x + P.stalkLength x
  length_finite {X : Space k} [FTSep X] {M : QC X} (hm : M.IsFinite) {x : X.Pt}
      (h : ∀ y ∈ M.smallSupport, ¬ y < x) :
    M.stalkLength x ≠ ⊤
  point_coh {X : Space k} [FTSep X] (x : X.Pt) :
    (pointSheaf x).CohOn (closure {x})
  point_length {X : Space k} [FTSep X] (x : X.Pt) :
    (pointSheaf x).stalkLength x = 1
  finite_coeff {X : Space k} [FTSep X] {M : QC X} {i : ℤ}
      (hm : M.CohOn (dimLE X i)) :
    (Function.support (M.coeff i)).Finite
  cycle_cl {X : Space k} [FTSep X] {M : QC X} {i : ℤ}
      (hm : M.CohOn (dimLE X i)) :
    G.cycle X i (G.cl _ M) = M.cycle i
  dim_finite (X : Space k) [FTSep X] : dim X ≠ ⊤
  t0 (X : Space k) [FTSep X] : T0Space X.Pt

namespace QC.CohOn

open GLengthAPI
variable {k} [FTSep X] [GLengthAPI k] {M : QC X} {i : ℤ} {x : X.Pt}

lemma length_ne_top (hm : M.CohOn (dimLE X i)) (h : iDim x = i) :
    M.stalkLength x ≠ ⊤ :=
  length_finite hm.finite fun _ hy hx =>
    (iDim_lt (dim_finite X) hx).not_ge (h.symm ▸ hm.support hy)

lemma cycle_apply (hm : M.CohOn (dimLE X i)) (h : iDim x = i) :
    M.cycle i x = M.qLength x := by
  rw [cycle_apply_of_finite (finite_coeff hm), coeff, ite_eq_left h]

lemma cycle_support (hm : M.CohOn (dimLE X i)) (x : X.Pt) :
    x ∈ (M.cycle i).support ↔ x ∈ M.smallSupport ∧ iDim x = i := by
  rw [Finsupp.mem_support_iff, cycle_apply_of_finite (finite_coeff hm), coeff]
  split
  · rename_i h
    simp [qLength, h, ENat.toNat_eq_zero, hm.length_ne_top h, length_zero hm.finite]
  · rename_i h; simp [h]

lemma cycle_supported (hm : M.CohOn (dimLE X i)) {s : Set X.Pt} (h : M.smallSupport ⊆ s) :
    M.cycle i ∈ Cy.supported s :=
  fun x hx => h ((hm.cycle_support x).mp hx).1

lemma cycle_zero (hm : M.CohOn (dimLE X (i-1))) : M.cycle i = 0 := by
  rw [← Finsupp.support_eq_empty]
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have hi : i-1 ≤ i := by omega
  obtain ⟨hx,e⟩ := ((hm.mono (dimLE_mono hi)).cycle_support _).mp hx
  have : iDim x ≤ i-1 := hm.support hx
  omega

end QC.CohOn

namespace G

open GLengthAPI
export GLengthAPI (cycle_cl)
variable {k} [FTSep X] [GLengthAPI k] {i : ℤ} {x : X.Pt}

lemma point_cohDim (h : iDim x ≤ i) : (pointSheaf x).CohOn (dimLE X i) :=
  (point_coh x).mono ((dimLE_closurePt (dim_finite X) x).trans (dimLE_mono h))

lemma cycle_point (h : iDim x = i) :
    cycle X i (cl _ (pointSheaf x)) = Cy.gen x := by
  have hm := point_cohDim h.le
  rw [cycle_cl hm]
  ext y
  by_cases e : y = x
  · simp [e, hm.cycle_apply h, QC.qLength, point_length]
  · rw [Cy.gen_of_ne e]
    by_contra hy
    obtain ⟨hy,hd⟩ := (hm.cycle_support _).mp (Finsupp.mem_support_iff.mpr hy)
    have := t0 X
    have hxy := pt_le_iff.mpr ((point_coh x).support hy)
    exact (iDim_lt (dim_finite X) (hxy.lt_of_ne (Ne.symm e))).ne (hd.trans h.symm)

lemma cycle_range (X : Space k) [FTSep X] (i : ℤ) :
    (cycle X i).range = Cy.graded X i := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using K0.induction with
    | zero => rw [map_zero]; exact (Cy.graded X i).zero_mem
    | add a b ha hb => rw [map_add]; exact (Cy.graded X i).add_mem ha hb
    | smul r a ha => rw [map_smul]; exact (Cy.graded X i).smul_mem _ ha
    | cl M hm => rw [cycle_cl hm]; exact M.cycle_graded i
  · intro z hz
    exact Cy.maps_supported LinearMap.id (fun x h => ⟨_,cycle_point h⟩) hz

lemma cycle_incl (x : filt X (i-1)) :
    cycle X i (incl _ _ x) = 0 := by
  induction x using K0.induction with
  | cl M hm =>
    have hi := dimLE_mono (X := X) (show i-1 ≤ i by omega)
    rw [incl_cl hi hm, cycle_cl (hm.mono hi)]
    exact hm.cycle_zero
  | _ => simp [*]

end G

/-- Exactness at cycle map. -/
class GLengthExact : Prop extends GLengthAPI k where
  cycle_exact (X : Space k) [FTSep X] (i : ℤ) (z : G.filt X i) (hz : G.cycle X i z = 0) :
    ∃ w : G.filt X (i-1), G.incl _ _ w = z

end OAI.NumberTheory.Langlands.AG
