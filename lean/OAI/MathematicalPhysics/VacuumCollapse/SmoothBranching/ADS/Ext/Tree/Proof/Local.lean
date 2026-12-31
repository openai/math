module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Folio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core

/-!
# Plane-wave coefficients, variational identities and solution

F supplement A3, “The action coefficient and its cuts”.
See also AdS (off conservation).

We work locally through a label $L$, consistently under ambient
label embeddings. We extract the conservation and Euler Ward
identities, **without** assuming total momentum zero.
Together with symbol algebra these give the recursive solution,
missing-leg results and amplitude invariance. Finally prove
frame covariance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Matrix Classical
open Finset

/-! ## Matching labels -/

variable {R σ : Type} [Field R] [CharZero R] [Finite σ]

omit [CharZero R] [Finite σ] in
theorem series_mark (Y : Finset σ → M R) (I : Finset σ) (a b : Fin 4) :
    series Y a b (MI.mark I) = Y I a b := by
  unfold series
  simp

/-- Single-label Euler derivation. -/
def scale (i : σ) : Derivation ℚ (Series σ R) (Series σ R) :=
  Series.weightD fun j => if i = j then 1 else 0

theorem scale_mark [inst : DecidableEq σ] (i : σ) (x : Series σ R) (I : Finset σ) :
    scale i x (MI.mark I) = if i ∈ I then x (MI.mark I) else 0 := by
  obtain rfl : inst = Classical.typeDecidableEq σ := Subsingleton.elim _ _
  rw [scale, Series.weightD_apply, MI.weight_mark, sum_ite_eq I i (fun _ => (1 : R))]
  by_cases hi : i ∈ I <;> simp [hi]

section Match

variable {τ : Type} [Finite τ]

omit [CharZero R] [Finite σ] in
theorem mark_eq_zero (I : Finset σ) :
    MI.mark I = 0 ↔ I = ∅ := by rw [← MI.mark_empty, MI.mark_inj]

omit [CharZero R] in
theorem C_match (e : σ ↪ τ) (a : R) (I : Finset σ) :
    Series.C a (MI.mark I) = Series.C a (MI.mark (I.map e)) := by
  simp [Series.C_apply, mark_eq_zero]

/-- Identify the squarefree boxes on two label types. -/
def matchRel (R : Type) [Field R] [CharZero R]
    (e : σ ↪ τ) (L : Finset σ) : EE.Rel (Series σ R) (Series τ R) where
  r _ a b := ∀ I, I ⊆ L → a (MI.mark I) = b (MI.mark (I.map e))
  mono h _ := h
  zero _ _ := rfl
  add ha hb I hI := congrArg₂ (·+·) (ha I hI) (hb I hI)
  neg ha I hI := congrArg Neg.neg (ha I hI)
  one I _ := by simpa only [map_one] using C_match e (1 : R) I
  half I _ := by simpa only [EE.map_half] using C_match e (EE.half : R) I
  mul ha hb I hI := by
    rw [Series.mul_mark, Series.mul_mark]
    refine sum_bij (fun J _ => J.map e) (by simp) (fun _ _ _ _ h => map_injective e h) ?_ ?_
    · intro K hK
      obtain ⟨J, hJ, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hK)
      exact ⟨J, mem_powerset.mpr hJ, rfl⟩
    · intro J hJ
      rw [ha J ((mem_powerset.mp hJ).trans hI), hb _ (sdiff_subset.trans hI), map_sdiff]

variable {e : σ ↪ τ} {L : Finset σ}

theorem diagonal_match {a : ℕ → Series σ R} {b : ℕ → Series τ R}
    (h : ∀ n, (matchRel R e L).r 0 (a n) (b n)) :
    (matchRel R e L).r 0 (Series.diagonal a) (Series.diagonal b) := by
  intro I hI
  unfold Series.diagonal
  simp only [MI.size_mark, card_map]
  exact h _ I hI

theorem roots_match {a : Series σ R} {b : Series τ R}
    (h : (matchRel R e L).r 0 a b) :
    (matchRel R e L).r 0 a.inv1 b.inv1 ∧
      (matchRel R e L).r 0 (Series.sqrt1 EE.half a) (Series.sqrt1 EE.half b) := by
  let Q := matchRel R e L
  constructor
  · unfold Series.inv1
    refine diagonal_match fun n => ?_
    induction n with
    | zero => rw [Series.inv1It_zero, Series.inv1It_zero]; exact Q.one
    | succ n ih =>
      rw [Series.inv1It_succ, Series.inv1It_succ]
      exact Q.sub Q.one (Q.mul h ih)
  · unfold Series.sqrt1
    refine Q.add Q.one (diagonal_match fun n => ?_)
    induction n with
    | zero => rw [Series.sqrt1Tail_zero, Series.sqrt1Tail_zero]; exact Q.zero
    | succ n ih =>
      rw [Series.sqrt1Tail_succ, Series.sqrt1Tail_succ]
      exact Q.mul Q.half (Q.sub h (Q.mul ih ih))

variable {p : σ → V R} {p' : τ → V R} {Y : Finset σ → M R} {Y' : Finset τ → M R}

omit [CharZero R] [Finite σ] [Finite τ] in
theorem mom_match (hp : ∀ i ∈ L, p i = p' (e i)) {I} (hI : I ⊆ L) :
    mom p I = mom p' (I.map e) := by
  unfold mom
  rw [sum_map]
  exact sum_congr rfl fun i hi => hp i (hI hi)

theorem dm_match (hp : ∀ i ∈ L, p i = p' (e i))
    {g : M (Series σ R)} {g' : M (Series τ R)} (hg : (matchRel R e L).mat 0 g g') (a : Fin 4) :
    (matchRel R e L).mat 0 ((planeD p).dm g a) ((planeD p').dm g' a) := by
  intro b c I hI
  simp only [EE.CoordD.dm, Matrix.map_apply]
  rw [planeD_apply, planeD_apply, mom_match hp hI, hg b c I hI]

-- Keep the series expressions small at defeq/inference steps. Mismatched
-- arguments inside a coefficient projection can be very expensive.

private theorem boundary_match
    {w : Series σ R} {w' : Series τ R} {u h : M (Series σ R)} {u' h' : M (Series τ R)}
    {dg dh : Fin 4 → M (Series σ R)} {dg' dh' : Fin 4 → M (Series τ R)}
    (hv : (matchRel R e L).r 0 w w')
    (hu : (matchRel R e L).mat 0 u u')
    (hdg : ∀ i, (matchRel R e L).mat 0 (dg i) (dg' i))
    (hh : (matchRel R e L).mat 0 h h')
    (hdh : ∀ i, (matchRel R e L).mat 0 (dh i) (dh' i))
    (a : Fin 4) :
    -EE.boundary w u dg h dh a (MI.mark L) =
      -EE.boundary w' u' dg' h' dh' a (MI.mark (L.map e)) :=
  congrArg Neg.neg ((matchRel R e L).boundary hv hu hdg hh hdh a L Subset.rfl)

theorem match_outputs (hp : ∀ i ∈ L, p i = p' (e i)) (hy : ∀ I, I ⊆ L → Y I = Y' (I.map e)) :
    current p Y L = current p' Y' (L.map e) ∧
    action p Y L = action p' Y' (L.map e) ∧
    ∀ i, flux p Y i L = flux p' Y' (e i) (L.map e) := by
  let Q := matchRel R e L
  have hg : Q.mat 0 (series Y) (series Y') := by
    intro a b I hI
    rw [series_mark, series_mark, hy I hI]
  have hd : Q.r 0 (di Y) (di Y') := by
    intro I _
    unfold di
    rw [hy ∅ (empty_subset _), map_empty, C_match e]
  have det : Q.r 0 (series Y).det (series Y').det := Q.det hg
  obtain ⟨hi, hs⟩ := roots_match (Q.sub (Q.mul hd det) Q.one)
  have hv : Q.r 0 (vol Y) (vol Y') := Q.mul Q.one hs
  have hu : Q.mat 0 (inv Y) (inv Y') := Q.smul_mat (Q.mul hd hi) (Q.adjugate hg)
  have hdg := dm_match hp hg
  have hddg : ∀ a b, Q.mat 0 ((planeD p).ddm (series Y) a b)
      ((planeD p').ddm (series Y') a b) := fun a b => dm_match hp (hdg b) a
  refine ⟨Matrix.ext fun a b => ?_, ?_, fun i => funext fun a => ?_⟩
  · have e1 := congrArg Neg.neg (Q.density Q.zero hv hg hu hdg hddg a b L Subset.rfl)
    unfold current
    simp only [Matrix.neg_apply]
    exact e1
  · have e2 := congrArg Neg.neg (Q.lagr Q.zero hv hu hdg hddg L Subset.rfl)
    unfold action
    exact e2
  · have hh : Q.mat 0 ((series Y).map (scale i)) ((series Y').map (scale (e i))) := by
      intro b c I hI
      simp only [Matrix.map_apply, scale_mark, hg b c I hI]
      simp
    dsimp only [flux]
    refine boundary_match hv hu hdg ?_ ?_ a
    · exact hh
    · exact dm_match hp hh

end Match

variable {p : σ → V R} {L : Finset σ} {Y Z : Finset σ → M R}

theorem outputs_congr {q : σ → V R} (hp : ∀ i ∈ L, p i = q i)
    (hy : ∀ I, I ⊆ L → Y I = Z I) :
    current p Y L = current q Z L ∧ action p Y L = action q Z L ∧
      ∀ i, flux p Y i L = flux q Z i L := by
  simpa using match_outputs (e := .refl σ) (p' := q) (Y := Y) (Y' := Z) hp
    (fun I hI => by rw [hy I hI]; simp)

theorem current_congr (p : σ → V R) (hy : ∀ I, I ⊆ L → Y I = Z I) :
    current p Y L = current p Z L :=
  (outputs_congr (fun _ _ => rfl) hy).1

/-! ## Locality of build -/

/-- The three cases of the recursion. -/
@[elab_as_elim]
theorem by_count {σ : Type} {motive : Finset σ → Prop} (L : Finset σ)
    (empty : motive ∅) (single : ∀ i : σ, motive {i}) (many : ∀ I, 2 ≤ I.card → motive I) :
    motive L := by
  by_cases h : L = ∅
  · subst L; exact empty
  by_cases h' : L.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h'
    exact single i
  · have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    exact many L (by omega)

omit [Finite σ] in
theorem manyNE (hn : 2 ≤ L.card) : L.Nonempty :=
  card_pos.mp (by omega)

/-- Keep the strict subcoefficients. -/
def bud (Y : Finset σ → M R) (L I : Finset σ) : M R :=
  if I ⊂ L then Y I else 0

omit [CharZero R] [Finite σ] in
theorem bud_strict {I} (hi : I ⊂ L) : bud Y L I = Y I :=
  ite_eq_left hi

omit [CharZero R] [Finite σ] in
theorem bud_self : bud Y L L = 0 :=
  ite_eq_right (by simp)

variable {g : M R} {h : σ → M R} {D : Set (Finset σ)} {v : Finset σ → V R}

theorem build_in (hn : 2 ≤ L.card) (hd : L ∈ D) :
    build g p h D v L =
      propagator g (mom p L) (v L) (current p (bud (build g p h D v) L) L) := by
  rw [build_eq, ite_eq_right (manyNE hn).ne_empty, ite_eq_right (by omega), ite_eq_left hd]
  rfl

theorem build_out (hn : 2 ≤ L.card) (hd : L ∉ D) :
    build g p h D v L = 0 := by
  rw [build_eq, ite_eq_right (manyNE hn).ne_empty, ite_eq_right (by omega), ite_eq_right hd]

section Match
variable {τ : Type} [Finite τ]
variable {p' : τ → V R} {h' : τ → M R} {D' : Set (Finset τ)} {v' : Finset τ → V R}

theorem build_match (g : M R) (e : σ ↪ τ)
    (hp : ∀ i ∈ L, p i = p' (e i)) (hh : ∀ i ∈ L, h i = h' (e i))
    (hd : ∀ I, I ⊆ L → (I ∈ D ↔ I.map e ∈ D'))
    (hv : ∀ I, I ⊆ L → v I = v' (I.map e)) (I : Finset σ) (hi : I ⊆ L) :
    build g p h D v I = build g p' h' D' v' (I.map e) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    cases I using by_count with
    | empty => simp
    | single i =>
      simpa using hh i (singleton_subset_iff.mp hi)
    | many I hn =>
      have hn' : 2 ≤ (I.map e).card := by simpa
      by_cases hm : I ∈ D
      · rw [build_in hn hm, build_in hn' ((hd I hi).mp hm), mom_match hp hi, hv I hi]
        apply congrArg
        refine (match_outputs (e := e) (p' := p') (fun i hi' => hp i (hi hi')) ?_).1
        intro J hj
        rcases subset_iff_ssubset_or_eq.mp hj with hj' | rfl
        · rw [bud_strict hj', bud_strict (map_ssubset_map.mpr hj'), ih J hj' (hj.trans hi)]
        · rw [bud_self, bud_self]
      · rw [build_out hn hm, build_out hn' ((hd I hi).not.mp hm)]

theorem amp_match (g : M R) (e : σ ↪ τ)
    (hp : ∀ i ∈ L, p i = p' (e i)) (hh : ∀ i ∈ L, h i = h' (e i)) :
    amp g p h L = amp g p' h' (L.map e) := by
  unfold amp
  refine (match_outputs (e := e) (p' := p') hp ?_).2.1
  exact build_match g e hp hh (fun _ _ => by simp [channel]) (fun _ _ => rfl)

end Match

theorem build_congr {h' : σ → M R} {D' : Set (Finset σ)}
    (hh : ∀ i ∈ L, h i = h' i) (hd : ∀ I, I ⊆ L → (I ∈ D ↔ I ∈ D')) :
    build g p h D v L = build g p h' D' v L := by
  simpa using build_match (p := p) (p' := p) (h' := h') (v := v) (v' := v) (D' := D')
    (D := D) g (.refl σ) (fun _ _ => rfl) hh (by simpa) (by simp) L Subset.rfl

/-! ## Metric background identities -/

omit [CharZero R] [Finite σ] in
theorem ok_mono (hy : FieldOK Y L) {I} (hi : I ⊆ L) : FieldOK Y I :=
  ⟨hy.metric, fun J hj => hy.symm J (hj.trans hi)⟩

/-- Global metric field. -/
structure Whole (Y : Finset σ → M R) : Prop where
  metric : EE.IsMetric (Y ∅)
  symm : ∀ I, (Y I).IsSymm

omit [CharZero R] [Finite σ] in
theorem extend (hy : FieldOK Y L) :
    ∃ Z, (∀ I, I ⊆ L → Y I = Z I) ∧ Whole Z := by
  let Z (I) := if I ⊆ L then Y I else 0
  refine ⟨Z, fun I hi => (ite_eq_left hi).symm, ⟨?_, ?_⟩⟩
  · simpa [Z] using hy.metric
  · intro I
    unfold Z
    split
    · exact hy.symm I ‹_›
    · exact Matrix.isSymm_zero

omit [CharZero R] in
theorem series_head : Series.head.mapMatrix (series Y) = Y ∅ := by
  ext a b
  change series Y a b 0 = _
  rw [← MI.mark_empty, series_mark]

omit [CharZero R] in
theorem det_head : (series Y).det 0 = (Y ∅).det := by
  change Series.head (series Y).det = _
  rw [RingHom.map_det Series.head (series Y), series_head]

theorem weightD_C (w : σ → R) (r : R) : Series.weightD w (Series.C r) = 0 := by
  ext n
  rw [Series.weightD_apply, Series.C_apply]
  split
  · subst n; simp
  · simp

theorem vol_unit : IsUnit (vol Y) := by
  simp [Series.isUnit_iff, vol]

namespace Whole

variable (hy : Whole Y)
include hy

omit [CharZero R] in
theorem seriesMetric : EE.IsMetric (series Y) where
  isSymm := by
    ext a b n
    change Series.squarefree Y n b a = Series.squarefree Y n a b
    by_cases hn : ∃ I, MI.mark I = n
    · obtain ⟨I, rfl⟩ := hn
      rw [Series.squarefree_mark]
      exact (hy.symm I).apply _ _
    · simp [Series.squarefree, hn]
  isUnit_det := by
    rw [Series.isUnit_iff, det_head]
    exact hy.metric.isUnit_det

omit [CharZero R] in
theorem normalized : di Y 0 * (series Y).det 0 = 1 := by
  simp [di, det_head, hy.metric.isUnit_det.ne_zero]

omit [CharZero R] in
theorem inv_eq : inv Y = (series Y)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  unfold inv
  exact Series.invM_mul hy.normalized

theorem vol_sq : vol Y ^ 2 = di Y * (series Y).det := by
  rw [pow_two, vol, Series.volM_sq hy.normalized EE.half_add_half]
  simp

theorem deriv_vol (w : σ → R) :
    Series.weightD w (vol Y) =
      EE.linVol (vol Y) (series Y)⁻¹ ((series Y).map (Series.weightD w)) :=
  EE.deriv_eq_linVol_of_sq _ hy.seriesMetric (weightD_C ..) vol_unit hy.vol_sq

theorem volume (p : σ → V R) : (planeD p).IsVolume (series Y) (vol Y) :=
  fun a => hy.deriv_vol (fun i => p i a)

end Whole

/-- Plane-wave sign and extraction of a labelled coefficient. -/
def read (f : Series σ R) (I : Finset σ) : R := - f (MI.mark I)
def readM (f : M (Series σ R)) (I : Finset σ) : M R := - Series.mat f (MI.mark I)
def readV (f : V (Series σ R)) (I : Finset σ) : V R := fun a => read (f a) I

theorem read_flux (i : σ) :
    flux p Y i L =
      readV (EE.boundary (vol Y) (inv Y) ((planeD p).dm (series Y))
        ((series Y).map (scale i)) ((planeD p).dm ((series Y).map (scale i)))) L := by
  dsimp only [flux]
  refine Eq.trans (finish ..) ?_
  rfl
where
  finish (m : Series σ R) (u : M (Series σ R)) (dg : Fin 4 → M (Series σ R))
      (h : M (Series σ R)) (dh : Fin 4 → M (Series σ R)) :
      (fun a => -EE.boundary m u dg h dh a (MI.mark L)) =
        readV (EE.boundary m u dg h dh) L := rfl

namespace Whole

variable (hy : Whole Y)
include hy

theorem read_current :
    current p Y L =
      readM ((planeD p).density 0 (vol Y) (series Y)) L := by
  unfold EE.CoordD.density
  rw [← hy.inv_eq]
  rfl

theorem read_action :
    action p Y L = read ((planeD p).lagr 0 (vol Y) (series Y)) L := by
  unfold EE.CoordD.lagr
  rw [← hy.inv_eq]
  rfl

theorem read_flux' (i : σ) :
    flux p Y i L =
      readV ((planeD p).boundary (vol Y) (series Y) ((series Y).map (scale i))) L := by
  unfold EE.CoordD.boundary
  rw [read_flux, hy.inv_eq]

end Whole

/-! ## Conservation -/

omit [Finite σ] [CharZero R] in
theorem readM_symm {A : M (Series σ R)} (ha : A.IsSymm) : (readM A L).IsSymm := by
  ext a b
  exact congrArg (fun f : Series σ R => - f (MI.mark L)) (ha.apply a b)

theorem current_symm (hy : FieldOK Y L) (p : σ → V R) :
    (current p Y L).IsSymm := by
  obtain ⟨Z, e, hz⟩ := extend hy
  rw [current_congr _ e, hz.read_current]
  apply readM_symm
  exact ((planeD p).isMetricJet hz.seriesMetric).density_isSymm hz.seriesMetric.inv_isSymm _ _

private theorem christ_head (A : M (Series σ R)) (i j k : Fin 4) :
    (planeD p).christ A i j k 0 = 0 := by
  have dz (a b c) : ((planeD p).dm A a b c) 0 = 0 := by
    change planeD p a _ _ = _
    rw [← MI.mark_empty, planeD_apply]
    simp [mom]
  simp [EE.CoordD.christ, EE.christ, Series.sum_apply, dz]

private theorem read_divDen {A H : M (Series σ R)}
    (e : (planeD p).divDen A H = 0) (eqs : ∀ I, I ⊂ L → readM H I = 0) :
    mom p L ᵥ* readM H L = 0 := by
  funext i
  have hz (a b) :
      ((planeD p).christ A i a b * H a b) (MI.mark L) = 0 := by
    rw [Series.mul_mark]
    refine sum_eq_zero fun I hI => ?_
    by_cases hn : I = ∅
    · rw [hn, MI.mark_empty, christ_head, zero_mul]
    · have h := Matrix.ext_iff.mpr (eqs _ (sdiff_ssubset (mem_powerset.mp hI)
        (nonempty_iff_ne_empty.mpr hn))) a b
      change - H _ _ _ = 0 at h
      rw [neg_eq_zero.mp h, mul_zero]

  have ez : ((planeD p).divDen A H i) (MI.mark L) = 0 := by rw [e]; rfl
  simp only [EE.CoordD.divDen, EE.divDen, Series.add_apply, Series.sum_apply, hz,
    sum_const_zero, add_zero, EE.CoordD.dm, Matrix.map_apply, planeD_apply] at ez
  change ∑ a, mom p L a * -(H a i (MI.mark L)) = 0
  simp only [mul_neg, sum_neg_distrib, ez, neg_zero]

theorem current_conserved [EE.Theory] (hy : FieldOK Y L)
    (eqs : ∀ I, I ⊂ L → current p Y I = 0) :
    mom p L ᵥ* current p Y L = 0 := by
  obtain ⟨Z, e, hz⟩ := extend hy
  rw [current_congr _ e, hz.read_current]
  apply read_divDen (((planeD p).facts hz.seriesMetric).divDen_density
    (fun _ => map_zero _) (hz.volume p))
  intro I hi
  rw [← hz.read_current, ← current_congr _ (fun _ hj => e _ (hj.trans hi.1)), eqs _ hi]

/-! ## The Ward identity

Euler (scale one leg) followed by first variation.
Boundary divergence gives a total momentum factor. -/

private theorem read_pair [DecidableEq σ] (Y : Finset σ → M R) (i : σ) (L : Finset σ)
    (B : M (Series σ R)) :
    read (EE.pair B ((series Y).map (scale i))) L =
      ∑ I ∈ L.powerset with i ∈ I, EE.pair (Y I) (readM B (L \ I)) := by
  rw [EE.pair_comm]
  simp only [read, EE.pair, Series.sum_apply, Series.mul_mark, Matrix.map_apply,
    scale_mark, series_mark]
  symm
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_filter, ← sum_neg_distrib]
  refine sum_congr rfl fun I _ => ?_
  split
  · exact mul_neg ..
  · simp

private theorem read_div (X : V (Series σ R)) :
    read ((planeD p).div X) L = mom p L ⬝ᵥ readV X L := by
  simp only [read, EE.CoordD.div, Series.sum_apply, planeD_apply, dotProduct, readV,
    mul_neg, sum_neg_distrib]

omit [CharZero R] [Finite σ] in
private theorem read_add (x y : Series σ R) :
    read (x + y) L = read x L + read y L := neg_add ..

private theorem read_euler (x : Series σ R) {i} (hi : i ∈ L) :
    read (scale i x) L = read x L := by simp [read, scale_mark, hi]

private theorem vary (hy : Whole Y) (i : σ) :
    scale i ((planeD p).lagr 0 (vol Y) (series Y)) =
      (planeD p).linLagr 0 (vol Y) (series Y) ((series Y).map (scale i)) :=
  (planeD p).deriv_lagr_row (scale i) (fun _ _ => Series.weightD_commute ..)
    hy.seriesMetric.isUnit_det (map_zero _) (hy.deriv_vol _)

section Ward
variable [EE.Theory] [DecidableEq σ]

theorem Whole.ward (hy : Whole Y) {i} (hi : i ∈ L) :
    action p Y L =
      (∑ I ∈ L.powerset with i ∈ I, EE.pair (Y I) (current p Y (L \ I)))
        + mom p L ⬝ᵥ flux p Y i L := by
  rw [hy.read_action, ← read_euler _ hi, vary hy,
    ((planeD p).facts hy.seriesMetric).first_variation _ (hy.volume p)
      (hy.seriesMetric.isSymm.map (scale i)),
    read_add, read_pair, read_div, hy.read_flux']
  simp_rw [hy.read_current]

theorem ward (hy : FieldOK Y L) {i} (hi : i ∈ L) :
    action p Y L =
      (∑ I ∈ L.powerset with i ∈ I, EE.pair (Y I) (current p Y (L \ I)))
        + mom p L ⬝ᵥ flux p Y i L := by
  obtain ⟨Z, e, hz⟩ := extend hy
  obtain ⟨_, ha, hf⟩ := outputs_congr (p := p) (fun _ _ => rfl) e
  rw [ha, hf, hz.ward hi]
  refine congrArg (· + _) (sum_congr rfl fun I hI => ?_)
  rw [e I (mem_powerset.mp (mem_filter.mp hI).1),
    current_congr p (L := L \ I) (fun J hj => e J (hj.trans sdiff_subset))]

omit [Finite σ] [EE.Theory] in
theorem complement_strict {I J : Finset σ} (h : I ⊂ J) (hj : J ⊆ L) :
    L \ J ⊂ L \ I := by
  refine ⟨sdiff_subset_sdiff Subset.rfl h.1, fun h' => h.2 ?_⟩
  simpa only [Finset.sdiff_sdiff_eq_self hj, Finset.sdiff_sdiff_eq_self (h.1.trans hj)] using
    sdiff_subset_sdiff (show L ⊆ L from Subset.rfl) h'

theorem missing (hy : FieldOK Y L) {i} (hi : i ∈ L)
    (eqs : ∀ I, I ⊂ L.erase i → current p Y I = 0) :
    action p Y L =
      EE.pair (Y {i}) (current p Y (L.erase i)) + mom p L ⬝ᵥ flux p Y i L := by
  rw [ward hy hi, sum_eq_single_of_mem {i} (by simp [hi]), sdiff_singleton_eq_erase]
  intro I hI hn
  obtain ⟨hs, hm⟩ := mem_filter.mp hI
  have hs' : L \ I ⊂ L.erase i := by
    rw [← sdiff_singleton_eq_erase]
    exact complement_strict (Finset.ssubset_iff_subset_ne.mpr
      ⟨singleton_subset_iff.mpr hm, Ne.symm hn⟩) (mem_powerset.mp hs)
  rw [eqs _ hs', EE.pair_zero]

theorem single_change (hy : FieldOK Y L) (hz : FieldOK Z L) (hc : mom p L = 0)
    {I : Finset σ} (hi : I ⊆ L) (hn : I.Nonempty)
    (e : ∀ J, J ⊆ L → J ≠ I → Y J = Z J) :
    action p Y L - action p Z L = EE.pair (Y I - Z I) (current p Z (L \ I)) := by
  obtain ⟨i, hm⟩ := hn
  have he J (hj : i ∈ J) : current p Y (L \ J) = current p Z (L \ J) :=
    current_congr _ (fun K hk => e K (hk.trans sdiff_subset) (by
      rintro rfl
      exact (mem_sdiff.mp (hk hm)).2 hj))
  rw [ward hy (hi hm), ward hz (hi hm), hc, zero_dotProduct, zero_dotProduct, add_zero, add_zero,
    ← sum_sub_distrib, sum_eq_single_of_mem I (by simp [hi, hm]), he I hm, EE.sub_pair]
  intro J hj hne
  obtain ⟨hs, hj⟩ := mem_filter.mp hj
  rw [he J hj, e J (mem_powerset.mp hs) hne, sub_self]

end Ward

/-! ## Top symbol -/
open Solo (Coffer Rod)

/-- Lower orders vanish at a flat background (also immediate from
the explicit jets); use rescaling of derivatives by $0$ then by $-1$. -/
theorem flat_lower (g u h : M R) (dh : Fin 4 → M R) :
    EE.linDensity 0 1 g u 0 0 h dh 0 = 0 := by
  have sc := EE.linDensity_rescale (ι := Fin 4) (one_mul (1 : R))
  have z : EE.linDensity 0 1 g u 0 0 (h + h) 0 0 = 0 := by
    simpa using sc 0 1 0 1 g u 0 0 (h + h) 0 0
  have n : EE.linDensity 0 1 g u 0 0 h (-dh) 0 = EE.linDensity 0 1 g u 0 0 h dh 0 := by
    simpa using sc (-1) 1 0 1 g u 0 0 h dh 0
  have e := (EE.linDensity_linear 0 1 g u 0 0).add h dh 0 h (-dh) 0
  rw [add_neg_cancel, add_zero, z, n] at e
  ext a b
  rw [Matrix.zero_apply]
  apply self_eq_neg.mp
  exact Matrix.ext_iff.mpr (eq_neg_of_add_eq_zero_left e.symm) a b

theorem flat_linear (g : M R) {u h : M R} (hu : u.IsSymm) (hh : h.IsSymm)
    (k : V R) (dh : Fin 4 → M R) :
    EE.linDensity 0 1 g u 0 0 h dh (-EE.plane k h) = -EE.symbol g u k h := by
  have e := (EE.linDensity_linear 0 1 g u 0 0).add
    h dh (-EE.plane k h) 0 0 (EE.plane k h)
  rw [neg_add_cancel, flat_lower, EE.linDensity_plane _ _ _ hu _ _ k hh, one_smul] at e
  exact eq_neg_of_add_eq_zero_left e.symm

section Top
variable [Solo.FolioTheory]

theorem change_top (hn : L.Nonempty) (hy : FieldOK Y L) (hz : FieldOK Z L)
    (he : ∀ I, I ⊂ L → Y I = Z I) (p : σ → V R) :
    current p Y L - current p Z L =
      EE.symbol (Y ∅) (Y ∅)⁻¹ (mom p L) (Y L - Z L) := by
  have hg : EE.IsMetric (Coffer.flat p Y).root := by
    rw [Coffer.flat_root]
    exact hy.metric
  have e := (Coffer.flat p Y).facts.density_top (d := Coffer.flat p Z) hn rfl rfl
    (fun I hi => by rw [Coffer.flat_jet, Coffer.flat_jet, he _ hi]) hg one_ne_zero
  have dd :
      (Rod.plane (mom p L) (Y L)).ddg - (Rod.plane (mom p L) (Z L)).ddg =
        -EE.plane (mom p L) (Y L - Z L) := by
    funext a b
    simp [Rod.plane, Rod.ddg, EE.plane, ← smul_sub]
  have head : (Coffer.flat p Y).jet ∅ = (Y ∅, 0, 0) := by
    rw [Coffer.flat_jet]
    simp [Rod.plane, mom]
    exact ⟨rfl, rfl⟩

  rw [Coffer.flat_density, Coffer.flat_density, Coffer.flat_root, head,
    Coffer.flat_jet, Coffer.flat_jet, dd] at e
  apply neg_injective
  rw [neg_sub', e]
  exact flat_linear _ hy.metric.inv_isSymm ((hy.symm L Subset.rfl).sub (hz.symm L Subset.rfl)) _ _

private theorem vacuum (p : σ → V R) (hy : ∀ I, I ⊆ L → I ≠ ∅ → Y I = 0) :
    current p Y L = 0 := by
  have rot : (Coffer.flat p Y).Rotation (Coffer.flat p Y) L 0 1 (fun _ => 1) := by
    refine ⟨(mul_zero _).symm, (one_mul _).symm, ?_⟩
    intro I hI
    rw [Coffer.flat_jet, prod_const_one, one_smul]
    by_cases hn : I = ∅
    · simp [hn, mom, Rod.plane, Rod.scale, Rod.g, Rod.dg, Rod.ddg]
      exact ⟨rfl, rfl⟩
    · simp [hy I hI hn, Rod.plane, Rod.scale, Rod.g, Rod.dg, Rod.ddg]
      exact ⟨rfl, rfl⟩
  simpa [Coffer.flat_density] using rot.facts.density

theorem current_empty : current p Y ∅ = 0 :=
  vacuum _ fun _ hi hn => (hn (subset_empty.mp hi)).elim

omit [Solo.FolioTheory] [CharZero R] [Finite σ] in
theorem budField (hn : L.Nonempty) (hm : EE.IsMetric (Y ∅))
    (hsym : ∀ I, I ⊂ L → (Y I).IsSymm) : FieldOK (bud Y L) L where
  metric := by
    rw [bud_strict (empty_ssubset.mpr hn)]
    exact hm
  symm I hI := by
    rcases subset_iff_ssubset_or_eq.mp hI with hs | rfl
    · rw [bud_strict hs]
      exact hsym I hs
    · rw [bud_self]
      exact Matrix.isSymm_zero

omit [Solo.FolioTheory] [CharZero R] [Finite σ] in
theorem budOk (hn : L.Nonempty) (hy : FieldOK Y L) : FieldOK (bud Y L) L :=
  budField hn hy.metric (fun I hi => hy.symm I hi.1)

theorem bud_symbol (hn : L.Nonempty) (hy : FieldOK Y L) (p : σ → V R) :
    current p Y L =
      EE.symbol (Y ∅) (Y ∅)⁻¹ (mom p L) (Y L) + current p (bud Y L) L := by
  rw [← sub_eq_iff_eq_add, change_top hn hy (budOk hn hy) (fun _ h => (bud_strict h).symm),
    bud_self, sub_zero]

theorem current_singleton {i} (hy : FieldOK Y {i}) :
    current p Y {i} = EE.symbol (Y ∅) (Y ∅)⁻¹ (p i) (Y {i}) := by
  rw [bud_symbol (by simp) hy, mom, sum_singleton, vacuum, add_zero]
  intro I hi hn
  rcases subset_singleton_iff.mp hi with rfl | rfl
  · contradiction
  · exact bud_self

end Top

/-! ## The virtual inverse -/

section Propagator

variable {k : V R} {J : M R}

theorem revLower_symm (hg : g.IsSymm) (hj : J.IsSymm) : (revLower g J).IsSymm := by
  unfold Matrix.IsSymm revLower
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, hg.eq, hj.eq, mul_assoc]

omit [CharZero R] in
theorem congr_symm (hj : J.IsSymm) (A : M R) : (Aᵀ * J * A).IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hj.eq, mul_assoc]

theorem prop_symm (hg : g.IsSymm) (hj : J.IsSymm) (w : V R) :
    (propagator g k w J).IsSymm :=
  (congr_symm (revLower_symm hg hj) _).smul _

private theorem prop_cut (hg : g.IsSymm) (hj : J.IsSymm) (w : V R) :
    propagator g k w J = -(sq g k)⁻¹ • SW.cut k w (revLower g J) := by
  rw [SW.cut, SW.symm, (revLower_symm hg hj).eq, smul_add, ← add_smul, EE.half_add_half, one_smul]
  rfl

omit [CharZero R] in
private theorem setup (hg : EE.IsMetric g) (hk : sq g k ≠ 0) :
    ∃ w, SW.Setup g g⁻¹ k w :=
  ⟨(sq g k)⁻¹ • (g⁻¹ *ᵥ k), hg.isSymm, hg.mul_inv, by rw [dotProduct_smul]; exact inv_mul_cancel₀ hk⟩

variable [SW.Theory]

theorem prop_solution (hg : EE.IsMetric g) (hk : sq g k ≠ 0) (hj : J.IsSymm)
    (ec : k ᵥ* J = 0) (w : V R) :
    EE.symbol g g⁻¹ k (propagator g k w J) = -J := by
  -- Use any normalized vector to check that applying the symbol to
  -- the projected trace reversal gives k² J, then projection independence.
  obtain ⟨z, hs⟩ := setup hg hk

  have ec' : J *ᵥ k = 0 := by rw [← Matrix.vecMul_transpose, hj.eq, ec]
  have et : SW.test k z J = J := by
    have := SW.Theory.test_decomp k z J hj
    rw [SW.sq, ec', dotProduct_zero, mul_zero, zero_smul, sub_zero, (SW.lin_sym _).map_zero,
      add_zero] at this
    exact this
  have eq := SW.Theory.symbol_virtualTop hs J
  unfold SW.virtualTop at eq
  rw [et] at eq
  change EE.symbol _ _ _ (SW.cut k z (revLower g J)) = sq g k • J at eq
  have cut (u : V R) :=
    SW.Theory.symbol_cut hg.isSymm hg.mul_inv k u (revLower_symm hg.isSymm hj)
  rw [cut] at eq
  rw [prop_cut hg.isSymm hj, (EE.symbol_linear ..).map_smul, cut, eq, smul_smul, neg_mul,
    inv_mul_cancel₀ hk, neg_smul, one_smul]

theorem prop_slice (hg : g.IsSymm) (hj : J.IsSymm) {w : V R} (hw : k ⬝ᵥ w = 1) :
    propagator g k w J *ᵥ w = 0 := by
  rw [prop_cut hg hj]
  exact ((SW.Theory.slice_cut hw _).smul _).2

variable {A B : M R}

private theorem cut_zero {w : V R} (hs : SW.Setup g g⁻¹ k w) (hk : sq g k ≠ 0)
    (ha : A.IsSymm) (e : EE.symbol g g⁻¹ k A = 0) : SW.cut k w A = 0 := by
  have := SW.Theory.virtual_symbol hs (show (sq g k)⁻¹ * _ = 1 from inv_mul_cancel₀ hk) ha
  rw [e, (SW.lin_virtual ..).map_zero] at this
  exact this.symm

theorem slice_unique (hg : EE.IsMetric g) (hk : sq g k ≠ 0) {w : V R} (hw : k ⬝ᵥ w = 1)
    (ha : SW.Slice w A) (hb : SW.Slice w B) (e : EE.symbol g g⁻¹ k (A - B) = 0) :
    A = B := by
  apply sub_eq_zero.mp
  rw [← SW.Theory.cut_slice k (ha.sub hb)]
  exact cut_zero ⟨hg.isSymm, hg.mul_inv, hw⟩ hk (ha.sub hb).1 e

theorem kernel_gauge (hg : EE.IsMetric g) (hk : sq g k ≠ 0) (ha : A.IsSymm)
    (e : EE.symbol g g⁻¹ k A = 0) : ∃ z, A = EE.sym k z := by
  obtain ⟨w, hs⟩ := setup hg hk
  have h := SW.Theory.cut_decomp k w A ha
  rw [cut_zero hs hk ha e, zero_add] at h
  exact ⟨_, h.symm⟩

end Propagator

section
omit [CharZero R]

theorem pair_outer (v w : V R) (A : M R) :
    EE.pair (Matrix.vecMulVec v w) A = v ⬝ᵥ (A *ᵥ w) := by
  unfold EE.pair Matrix.mulVec
  simp only [Matrix.vecMulVec_apply, dotProduct, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_comm (w j)]

theorem pair_gauge {k : V R} {A : M R} (ha : A.IsSymm) (e : k ᵥ* A = 0) (z : V R) :
    EE.pair (EE.sym k z) A = 0 := by
  have e' : A *ᵥ k = 0 := by rw [← Matrix.vecMul_transpose, ha.eq, e]
  change EE.pair (Matrix.vecMulVec k z + Matrix.vecMulVec z k) _ = _
  rw [EE.add_pair, pair_outer, pair_outer, e', dotProduct_zero,
    Matrix.dotProduct_mulVec, e, zero_dotProduct, add_zero]

theorem optic_gauge {k u : V R} (hu : k ⬝ᵥ u = 0) (z : V R) :
    u ⬝ᵥ (EE.sym k z *ᵥ u) = 0 := by
  rw [← pair_outer, EE.pair_comm]
  apply pair_gauge
  · rw [Matrix.IsSymm, Matrix.transpose_vecMulVec]
  · rw [Matrix.vecMul_vecMulVec, hu, zero_smul]

end

/-! ## Recursive solution -/

theorem build_field (hg : EE.IsMetric g) (hh : ∀ i ∈ L, (h i).IsSymm) :
    FieldOK (build g p h D v) L where
  metric := by rw [build_empty]; exact hg
  symm I hi := by
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      cases I using by_count with
      | empty => rw [build_empty]; exact hg.isSymm
      | single i => rw [build_singleton]; exact hh i (singleton_subset_iff.mp hi)
      | many I hn =>
        by_cases hd : I ∈ D
        · rw [build_in hn hd]
          apply prop_symm hg.isSymm
          apply current_symm
          exact budField (manyNE hn) (by rw [build_empty]; exact hg)
            (fun J hj => ih J hj (hj.1.trans hi))
        · rw [build_out hn hd]
          exact Matrix.isSymm_zero

theorem built_field (hx : Inputs g p h L) : FieldOK (build g p h D v) L :=
  build_field hx.metric hx.symm

theorem built_slice [SW.Theory] (hx : Inputs g p h L)
    {I} (hi : I ⊆ L) (hn : 2 ≤ I.card) (e : mom p I ⬝ᵥ v I = 1) :
    build g p h D v I *ᵥ v I = 0 := by
  by_cases hd : I ∈ D
  · rw [build_in hn hd]
    exact prop_slice hx.metric.isSymm
      (current_symm (budOk (manyNE hn) (ok_mono (built_field hx) hi)) p) e
  · rw [build_out hn hd, Matrix.zero_mulVec]

omit [Finite σ] in
theorem strict_lower : IsLowerSet {I | I ⊂ L} :=
  fun _ _ hi hj => lt_of_le_of_lt hi hj

omit [Finite σ] in
theorem channel_lower : IsLowerSet (channel L) :=
  fun _ _ hi hj => ⟨Subset.trans hi hj.1, le_trans (Nat.add_le_add_right (card_le_card hi) _) hj.2⟩

section Solve

variable [EE.Theory] [SW.Theory] [Solo.FolioTheory]

theorem built_solve (hx : Inputs g p h L) (hd : IsLowerSet D) (hard : Hard g p L D) :
    Solved p (build g p h D v) L D := by
  intro I hi hm
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have hy : FieldOK (build g p h D v) I := ok_mono (built_field hx) hi
    cases I using by_count with
    | empty => exact current_empty
    | single i =>
      rw [current_singleton hy, build_empty, build_singleton]
      exact hx.symbol i (singleton_subset_iff.mp hi)
    | many I hn =>
      have ok := budOk (manyNE hn) hy
      rw [bud_symbol (manyNE hn) hy, build_empty, build_in hn hm, prop_solution hx.metric
        (hard I hi hm hn) (current_symm ok p), neg_add_cancel]
      apply current_conserved ok
      intro J hj
      rw [current_congr p (fun _ hk => bud_strict (lt_of_le_of_lt hk hj))]
      exact ih J hj (hj.1.trans hi) (hd hj.1 hm)

theorem tip_conserved (hx : Inputs g p h L) (hard : Hard g p L {I | I ⊂ L}) :
    mom p L ᵥ* tip g p h v L = 0 := by
  unfold tip
  apply current_conserved (built_field hx)
  exact fun I hi => built_solve hx strict_lower hard I hi.1 hi

theorem identify (hx : Inputs g p h L) (ok : FieldOK Y L) (head : Y ∅ = g)
    (sing : ∀ i ∈ L, Y {i} = h i) (hd : IsLowerSet D) (hard : Hard g p L D)
    (eqs : Solved p Y L D) (v : Finset σ → V R)
    (slice : ∀ I, I ⊆ L → I ∈ D → 2 ≤ I.card →
      mom p I ⬝ᵥ v I = 1 ∧ Y I *ᵥ v I = 0) :
    ∀ I, I ⊆ L → I ∈ D → Y I = build g p h D v I := by
  intro I hi hm
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    cases I using by_count with
    | empty => rw [build_empty, head]
    | single i => rw [build_singleton, sing _ (singleton_subset_iff.mp hi)]
    | many I hn =>
      obtain ⟨ev, es⟩ := slice I hi hm hn
      have hz : FieldOK (build g p h D v) I := ok_mono (built_field hx) hi
      have e := change_top (manyNE hn) (ok_mono ok hi) hz
        (fun J hj => ih J hj (hj.1.trans hi) (hd hj.1 hm)) p
      rw [eqs I hi hm, built_solve hx hd hard I hi hm, sub_zero, head] at e
      exact slice_unique hx.metric (hard I hi hm hn) ev ⟨ok.symm I hi, es⟩
        ⟨hz.symm I Subset.rfl, built_slice hx hi hn ev⟩ e.symm

theorem optic_eq (hx : Inputs g p h L) (hn : 2 ≤ L.card) (hard : Hard g p L Set.univ)
    (ok : FieldOK Y L) (head : Y ∅ = g) (sing : ∀ i ∈ L, Y {i} = h i)
    (eqs : Solved p Y L Set.univ)
    {u} (inc : mom p L ⬝ᵥ u = 0)
    (sep : ∀ I, I ⊂ L → 2 ≤ I.card → mom p I ⬝ᵥ u ≠ 0)
    (sl : ∀ I, I ⊂ L → 2 ≤ I.card → Y I *ᵥ u = 0) :
    optic g p h u L = -(u ⬝ᵥ (Y L *ᵥ u)) := by
  have hard' : Hard g p L {I | I ⊂ L} := fun I hi _ => hard I hi trivial
  have small : ∀ I, I ⊂ L → Y I = build g p h {S | S ⊂ L} (ray p u) I := by
    intro I hi
    refine identify hx ok head sing strict_lower hard' (fun J hj _ => eqs J hj trivial)
      _ ?_ I hi.1 hi
    intro J _ hj hn'
    unfold ray
    rw [Matrix.mulVec_smul, sl J hj hn', smul_zero, dotProduct_smul]
    exact ⟨inv_mul_cancel₀ (sep J hj hn'), rfl⟩
  have top : EE.symbol g g⁻¹ (mom p L) (Y L) = -tip g p h (ray p u) L := by
    have e := change_top (manyNE hn) ok (built_field hx) small p
    rw [eqs L Subset.rfl trivial, zero_sub, head, build_out hn (by simp), sub_zero] at e
    unfold tip
    exact e.symm

  have st : (tip g p h (ray p u) L).IsSymm := by
    unfold tip
    exact current_symm (built_field hx) p
  have hk := hard L Subset.rfl trivial hn
  have gauge : ∃ z, propagator g (mom p L) 0 (tip g p h (ray p u) L) - Y L =
      EE.sym (mom p L) z := by
    apply kernel_gauge hx.metric hk ((prop_symm hx.metric.isSymm st _).sub (ok.symm L Subset.rfl))
    rw [(EE.symbol_linear g g⁻¹ (mom p L)).map_sub, top, prop_solution hx.metric hk st (tip_conserved hx hard'),
      sub_self]
  obtain ⟨z, ez⟩ := gauge
  unfold optic
  rw [sub_eq_iff_eq_add.mp ez, Matrix.add_mulVec, dotProduct_add, optic_gauge inc, zero_add]

theorem inputFacts (hx : Inputs g p h L) : InputFacts g p h L where
  field _ _ := built_field hx
  solve hd hard _ := built_solve hx hd hard
  slice _ _ := built_slice hx Subset.rfl
  identify ok head sing _ hd hard eqs := identify hx ok head sing hd hard eqs
  tip_conserved _ hard _ := tip_conserved hx hard
  optic_eq hn hard _ ok head sing eqs _ inc := optic_eq hx hn hard ok head sing eqs inc

end Solve

/-! ## Completing partial solutions

On a shell, singletons need only agree with prescribed inputs up to gauge.
We'll sew partial solutions given on lower ideals. Only the equations on
channels are claimed; non-channel fields held in the ideal are still copied.
-/

section Sew

structure Patch (g : M R) (p : σ → V R) (h : σ → M R) (L : Finset σ)
    (Y : Finset σ → M R) (D : Set (Finset σ)) : Prop where
  ok : FieldOK Y L
  head : Y ∅ = g
  sing : ∀ i ∈ L, ∃ z, Y {i} = h i + EE.sym (p i) z
  eqs : ∀ I ∈ channel L, I ∈ D → current p Y I = 0

def Cover [DecidableEq σ] (L : Finset σ) (D : Set (Finset σ)) :=
  ∀ I, I ⊆ L → I ∈ D ∨ L \ I ∈ D

omit [Finite σ] in
theorem compl_channel [DecidableEq σ] {I : Finset σ} (hi : I ⊆ L) (hn : 2 ≤ I.card) :
    L \ I ∈ channel L := by
  refine ⟨sdiff_subset, ?_⟩
  rw [card_sdiff_of_subset hi]
  have := card_le_card hi
  omega

namespace Patch
variable [SW.Theory] [Solo.FolioTheory]

private theorem singleton (hx : Shell g p h L) (hy : Patch g p h L Y D)
    {i} (hi : i ∈ L) : current p Y {i} = 0 := by
  obtain ⟨z, e⟩ := hy.sing i hi

  rw [current_singleton (ok_mono hy.ok (singleton_subset_iff.mpr hi)), hy.head, e,
    (EE.symbol_linear ..).map_add, hx.symbol i hi,
    SW.Theory.symbol_gauge hx.metric.isSymm hx.metric.mul_inv, add_zero]

omit [SW.Theory] [Solo.FolioTheory] in
private theorem trivial_extension (hy : Patch g p h L Y D)
    {I} (e : current p Y I = 0) : Patch g p h L Y (insert I D) where
  ok := hy.ok
  head := hy.head
  sing := hy.sing
  eqs J hj hm := by
    rcases hm with rfl | hm
    · exact e
    · exact hy.eqs J hj hm

variable [EE.Theory] [DecidableEq σ]

private theorem extend_one (hx : Shell g p h L) (hy : Patch g p h L Y D)
    (hd : IsLowerSet D) {I} (hc : I ∈ channel L)
    (hm : I ∉ D) (least : ∀ J, J ⊂ I → J ∈ D) :
    ∃ Z, Patch g p h L Z (insert I D) ∧ (∀ J ∈ D, Z J = Y J) ∧
      (Cover L D → action p Z L = action p Y L) := by
  cases I using by_count with
  | empty => exact ⟨Y, hy.trivial_extension current_empty, fun _ _ => rfl, fun _ => rfl⟩
  | single i =>
    exact ⟨Y, hy.trivial_extension (hy.singleton hx (singleton_subset_iff.mp hc.1)),
      fun _ _ => rfl, fun _ => rfl⟩
  | many I hn =>
    let b := propagator g (mom p I) 0 (current p Y I)
    let Z (J) := if J = I then Y I + b else Y J
    have ok := ok_mono hy.ok hc.1
    have sym := current_symm ok p

    have copy : ∀ J ∈ D, Z J = Y J := fun _ hj => ite_eq_right (by rintro rfl; exact hm hj)
    have head : Z ∅ = g := (ite_eq_right (Ne.symm (manyNE hn).ne_empty)).trans hy.head
    have oz : FieldOK Z L := by
      refine ⟨by rw [head]; exact hx.metric, fun J hj => ?_⟩
      unfold Z
      split
      · exact (hy.ok.symm I hc.1).add (prop_symm hx.metric.isSymm sym _)
      · exact hy.ok.symm J hj
    refine ⟨Z, ⟨oz, head, ?_, ?_⟩, copy, ?_⟩
    · intro i hi
      have ne : {i} ≠ I := by rintro rfl; simp at hn
      rw [show Z {i} = Y {i} from ite_eq_right ne]
      exact hy.sing i hi
    · intro J hj e
      rcases e with rfl | hD
      · have conserved := current_conserved ok (fun K hk =>
          hy.eqs K (channel_lower hk.1 hc) (least K hk))
        have t := change_top (manyNE hn) (ok_mono oz hc.1) ok
          (fun K hk => copy K (least K hk)) p
        rw [head, show Z J - Y J = b by simp [Z],
          prop_solution hx.metric (hx.hard J hc.1 hc hn) sym conserved] at t
        rw [sub_eq_iff_eq_add.mp t, neg_add_cancel]
      · rw [current_congr p (fun K hk => copy K (hd hk hD)), hy.eqs J hj hD]
    · intro cover
      apply sub_eq_zero.mp
      have ez := hy.eqs _ (compl_channel hc.1 hn) ((cover I hc.1).resolve_left hm)
      rw [single_change oz hy.ok hx.conserve hc.1 (manyNE hn) (fun _ _ ne => ite_eq_right ne),
        ez, EE.pair_zero]

/-- Complete to a full channel solution, preserving the ideal.
Preserves action in case of coverage (each newly solved label is then
paired against an already solved complement). -/
theorem fill (hx : Shell g p h L) (hy : Patch g p h L Y D) (hd : IsLowerSet D) :
    ∃ Z, Patch g p h L Z Set.univ ∧ (∀ J ∈ D, Z J = Y J) ∧
      (Cover L D → action p Z L = action p Y L) := by
  induction D using (measure (fun D : Set (Finset σ) => Dᶜ.ncard)).wf.induction generalizing Y with
  | _ D ih =>
    by_cases hfull : channel L ⊆ D
    · exact ⟨Y, ⟨hy.ok, hy.head, hy.sing, fun I hi _ => hy.eqs I hi (hfull hi)⟩,
        fun _ _ => rfl, fun _ => rfl⟩
    obtain ⟨I, ⟨hc, hm⟩, first⟩ :=
      wellFounded_lt.has_min (channel L \ D) (Set.sdiff_nonempty.mpr hfull)
    have least J (hj : J ⊂ I) : J ∈ D := by
      by_contra hj'
      exact first J ⟨channel_lower hj.1 hc, hj'⟩ hj
    obtain ⟨Z, hz, e, a⟩ := extend_one hx hy hd hc hm least
    have hdz : IsLowerSet (insert I D) := by
      intro K J hj hk
      rcases hk with rfl | hk
      · rcases lt_or_eq_of_le hj with hj' | rfl
        · exact Or.inr (least J hj')
        · exact Or.inl rfl
      · exact Or.inr (hd hj hk)

    have lt : (insert I D)ᶜ.ncard < Dᶜ.ncard := by
      let := Fintype.ofFinite σ
      refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
      exact ⟨fun _ hj h => hj (Or.inr h), fun h => h hm (Or.inl rfl)⟩
    obtain ⟨Z', hz', e', a'⟩ := ih (insert I D) lt hz hdz
    refine ⟨Z', hz', fun J hj => (e' J (Or.inr hj)).trans (e J hj), fun cover => ?_⟩
    exact (a' (fun J hj => (cover J hj).imp Or.inr Or.inr)).trans (a cover)

end Patch

variable [DecidableEq σ]

omit [Finite σ] in
theorem erased_channel {i} (hi : i ∈ L) {I} (hI : I ⊂ L.erase i) : I ∈ channel L := by
  refine ⟨hI.1.trans (erase_subset _ _), ?_⟩
  have := card_lt_card hI
  rw [card_erase_of_mem hi] at this
  omega

namespace Patch

omit [CharZero R] [Finite σ] in
theorem mom_erase (hc : mom p L = 0) {i} (hi : i ∈ L) : mom p (L.erase i) = -p i := by
  apply eq_neg_of_add_eq_zero_left
  exact (sum_erase_add _ p hi).trans hc

variable [EE.Theory]

/-- A completed solution's action depends only on the prescribed singleton
and the face omitting it. -/
theorem readFace (hx : Shell g p h L) (hy : Patch g p h L Y Set.univ)
    {i} (hi : i ∈ L) :
    action p Y L = EE.pair (h i) (current p Y (L.erase i)) := by
  have eqs := fun I hI => hy.eqs I (erased_channel hi hI) trivial
  obtain ⟨z, e⟩ := hy.sing i hi
  have ok := ok_mono hy.ok (erase_subset i L)
  have con := current_conserved ok eqs
  rw [mom_erase hx.conserve hi, Matrix.neg_vecMul, neg_eq_zero] at con
  rw [missing hy.ok hi eqs, hx.conserve, zero_dotProduct, add_zero, e,
    EE.add_pair, pair_gauge (current_symm ok p) con, add_zero]

variable [SW.Theory] [Solo.FolioTheory]

/-- Two completed solutions that agree when omitting all legs in $S$ have
the same action. Reduce the number of omitted legs by one by splicing
the solutions. -/
private theorem splice (hx : Shell g p h L) (hy : Patch g p h L Y Set.univ)
    (hz : Patch g p h L Z Set.univ)
    {S : Finset σ} (hs : S ⊆ L) (e : ∀ I, I ⊆ L → Disjoint I S → Y I = Z I) :
    action p Y L = action p Z L := by
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    exact (outputs_congr (p := p) (fun _ _ => rfl)
      (fun I hi => e I hi (by simp))).2.1
  | @insert i S _ ih =>
    -- Copy Y on the face omitting i; copy Z on the face omitting S.
    obtain ⟨hi, hs⟩ := insert_subset_iff.mp hs
    let W (I) := if i ∈ I then Z I else Y I
    have y I (h : i ∉ I) : W I = Y I := ite_eq_right h
    have z I (hI : I ⊆ L) (hd : Disjoint I S) : W I = Z I := by
      unfold W
      split
      · rfl
      · exact e I hI (by simp [‹i ∉ I›, hd])
    let D := {I | i ∉ I ∨ Disjoint I S}
    have ld : IsLowerSet D := by
      intro I J hJ hI
      rcases hI with hn | hd
      · exact Or.inl (fun hj => hn (hJ hj))
      · exact Or.inr (disjoint_of_subset_left hJ hd)

    have head : W ∅ = g := (y ∅ (by simp)).trans hy.head
    have hw : Patch g p h L W D := by
      refine ⟨⟨by rw [head]; exact hx.metric, fun I hI => ?_⟩, head, fun j hj => ?_, ?_⟩
      · unfold W
        split
        · exact hz.ok.symm I hI
        · exact hy.ok.symm I hI
      · unfold W
        split
        · exact hz.sing j hj
        · exact hy.sing j hj
      · intro I hc hd
        rcases hd with hn | hd
        · exact (current_congr _ (fun J hJ => y J (fun hj => hn (hJ hj)))).trans
            (hy.eqs I hc trivial)
        · exact (current_congr _ (fun J hJ => z J (hJ.trans hc.1)
            (disjoint_of_subset_left hJ hd))).trans (hz.eqs I hc trivial)
    obtain ⟨W', hw', copy, -⟩ := hw.fill hx ld
    have reduce := ih hw' hs (fun I hI hd => (copy I (Or.inr hd)).trans (z I hI hd))
    have face (I) (hI : I ⊆ L.erase i) : W' I = Y I := by
      have hn : i ∉ I := fun h => notMem_erase _ _ (hI h)
      exact (copy I (Or.inl hn)).trans (y I hn)
    rw [← reduce, hy.readFace hx hi, hw'.readFace hx hi, current_congr p face]

omit [DecidableEq σ] in
theorem built (hx : Shell g p h L) (v : Finset σ → V R) :
    Patch g p h L (build g p h (channel L) v) Set.univ where
  ok := built_field hx.toInputs
  head := build_empty ..
  sing i _ := ⟨0, by rw [build_singleton, (SW.lin_sym _).map_zero, add_zero]⟩
  eqs I hi _ := built_solve hx.toInputs channel_lower hx.hard I hi.1 hi

omit [DecidableEq σ] in
/-- The action is independent of solution and gauge; start splicing
with the empty face, on which the metrics agree. -/
theorem amplitude (hx : Shell g p h L) (hy : Patch g p h L Y Set.univ) :
    action p Y L = amp g p h L := by
  classical
  unfold amp
  refine splice hx hy (built hx 0) Subset.rfl ?_
  intro I hI hd
  have hemp : I = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ hi => disjoint_left.mp hd hi (hI hi)
  rw [hemp, hy.head, build_empty]

theorem partial_action (hx : Shell g p h L) (hy : Patch g p h L Y D)
    (hd : IsLowerSet D) (hc : Cover L D) : action p Y L = amp g p h L := by
  obtain ⟨Z, hz, _, e⟩ := hy.fill hx hd
  rw [← e hc, hz.amplitude hx]

theorem missing_input (hx : Shell g p h L) {i} (hi : i ∈ L)
    (ok : FieldOK Y (L.erase i)) (head : Y ∅ = g)
    (sing : ∀ j ∈ L.erase i, ∃ z, Y {j} = h j + EE.sym (p j) z)
    (eqs : ∀ I, I ⊂ L.erase i → current p Y I = 0) :
    EE.pair (h i) (current p Y (L.erase i)) = amp g p h L := by
  -- Insert the solution given just on this one face, then complete.
  let Z := build g p h (channel L) 0
  have hz : Patch g p h L Z Set.univ := built hx 0
  let W (I) := if I ⊆ L.erase i then Y I else Z I
  have wh : W ∅ = g := (ite_eq_left (empty_subset _)).trans head
  have hw : Patch g p h L W {I | I ⊆ L.erase i} := by
    refine ⟨⟨by rw [wh]; exact hx.metric, fun I hI => ?_⟩, wh, fun j hj => ?_, ?_⟩
    · unfold W
      split
      · exact ok.symm I ‹_›
      · exact hz.ok.symm I hI
    · unfold W
      split
      · exact sing j (singleton_subset_iff.mp ‹_›)
      · exact hz.sing j hj
    · intro I hc hI
      have hs : I ⊂ L.erase i := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hI, ?_⟩
        have := hc.2
        exact fun e => by rw [e, card_erase_of_mem hi] at this; omega
      exact (current_congr _ (Y := W) (fun J hj => ite_eq_left (hj.trans hs.1))).trans (eqs I hs)

  obtain ⟨W', hw', e, -⟩ := hw.fill hx (fun _ _ hi => Subset.trans hi)
  have face (I) (hI : I ⊆ L.erase i) : W' I = Y I := (e I hI).trans (ite_eq_left hI)
  rw [← hw'.amplitude hx, hw'.readFace hx hi, current_congr p face]

theorem tip_input (hx : Shell g p h L) {i} (hi : i ∈ L) (v : Finset σ → V R) :
    EE.pair (h i) (tip g p h v (L.erase i)) = amp g p h L := by
  unfold tip
  refine missing_input hx hi (ok_mono (built_field hx.toInputs) (erase_subset ..))
    (build_empty ..) (fun j _ => ⟨0, ?_⟩) (fun I hI => ?_)
  · rw [build_singleton, (SW.lin_sym _).map_zero, add_zero]
  · exact built_solve hx.toInputs strict_lower
      (fun J hj hJ => hx.hard J hj (erased_channel hi hJ)) I (erased_channel hi hI).1 hI

end Patch

end Sew

theorem shellFacts [EE.Theory] [SW.Theory] [Solo.FolioTheory]
    (hx : Shell g p h L) : ShellFacts g p h L where
  amplitude ok head sing eqs :=
    Patch.amplitude hx ⟨ok, head, sing, fun I hi _ => eqs I hi.1 hi⟩
  partial_solution ok head sing D hd eqs hc := by
    refine Patch.partial_action hx ⟨ok, head, ?_, fun I hi => eqs I hi.1⟩ hd hc
    exact fun i hi => ⟨0, by rw [sing i hi, (SW.lin_sym _).map_zero, add_zero]⟩
  missing hi Y ok head sing eqs := Patch.missing_input hx hi ok head sing eqs
  tip hi v := Patch.tip_input hx hi v

end

/-!
# Frame covariance of interaction trees

A linear frame change and two independent homogeneous scalings.
This uses covariance for a *whole* formal metric; finite-subset
versions then follow by locality.
-/

namespace Transform
open scoped Matrix Classical
open EE.Formal
open Finset

/-! ## Covariance at the series level

Transform the metric and momentum derivatives by an honest frame
change; then use homogeneity in the metric and momentum. To make this
step cheap to elaborate we prove abstractly over a ring.
-/

theorem covariance {S : Type} [CommRing S] [Algebra ℚ S] [EE.Theory]
    {D E F : EE.CoordD (Fin 4) S} {J g : M S} {a b c : S}
    (hJ : D.Jac E (.id S) J) (hg : EE.IsMetric g) (hb : a * b = 1)
    (hd : ∀ H, F.dm (a • H) = (a * c) • E.dm H)
    (hdd : ∀ H, F.ddm (a • H) = (a * c ^ 2) • E.ddm H) (μ : S) :
    J * F.density 0 μ (a • EE.pull J g) * Jᵀ =
        (b ^ 2 * c ^ 2) • D.density 0 μ g ∧
      F.lagr 0 μ (a • EE.pull J g) = b * c ^ 2 * D.lagr 0 μ g := by
  let q := EE.pull J g
  have h : D.JacFacts E (.id S) J g q := hJ.jacFacts hg
  have hi := EE.smul_inv_eq hb h.isMetric.isUnit_det
  constructor
  · have hd' : J * E.density 0 μ q * Jᵀ = D.density 0 μ g := by
      simpa only [RingHom.id_apply, one_mul, one_smul] using! h.density_pull 0 μ 1
    have e := EE.density_rescale hb c 1 0 μ q q⁻¹ (E.dm q) (E.ddm q)
    simp only [mul_zero, one_mul] at e
    rw [← hd']
    unfold EE.CoordD.density
    rw [hd, hdd, hi, e, Matrix.mul_smul, Matrix.smul_mul]
  · have hl : E.lagr 0 μ q = D.lagr 0 μ g := by
      simpa only [RingHom.id_apply, one_mul] using h.lagr_pull 0 μ 1
    rw [← hl]
    unfold EE.CoordD.lagr
    rw [hd, hdd, hi]
    simpa only [mul_zero, one_mul] using EE.lagr_rescale hb c 1 0 μ q⁻¹ (E.dm q) (E.ddm q)

variable {R σ : Type} [Field R] [CharZero R] [Finite σ]

theorem d_step (p : σ → V R) (i : Fin 4) (f : Series σ R) (a c : R) :
    planeD (fun j => c • p j) i (Series.C a * f) =
      Series.C (a * c) * planeD p i f := by
  ext n
  have e : MI.weight (fun j => (c • p j) i) n = c * MI.weight (fun j => p j i) n := by
    simp only [Pi.smul_apply, smul_eq_mul, MI.weight, Finset.mul_sum, mul_smul_comm]
  change MI.weight _ _ * _ = _
  rw [e, Series.C_mul_apply, Series.C_mul_apply]
  change _ = _ * (MI.weight _ _ * _)
  ring

theorem d_scale (p : σ → V R) (a c : R) (H : M (Series σ R)) :
    (planeD (fun j => c • p j)).dm (Series.C (σ := σ) a • H) =
      (Series.C (σ := σ) a * Series.C c) • (planeD p).dm H := by
  rw [← map_mul]
  exact funext fun i => Matrix.ext fun _ _ => d_step ..

theorem dd_scale (p : σ → V R) (a c : R) (H : M (Series σ R)) :
    (planeD (fun j => c • p j)).ddm (Series.C (σ := σ) a • H) =
      (Series.C (σ := σ) a * Series.C c ^ 2) • (planeD p).ddm H := by
  funext i j
  simp only [EE.CoordD.ddm, d_scale, Pi.smul_apply]
  rw [← map_mul, d_scale p (a * c), map_mul, Pi.smul_apply, pow_two, mul_assoc]

theorem jac (p : σ → V R) {J : M R} (hJ : J.det ≠ 0) :
    (planeD p).Jac (planeD fun j => Jᵀ *ᵥ p j) (.id _) (Series.C.mapMatrix J) where
  isUnit_det := by rw [← RingHom.map_det]; exact (Ne.isUnit hJ).map _
  mixed _ _ _ := (weightD_C ..).trans (weightD_C ..).symm
  chain i f := by
    ext n
    rw [Series.sum_apply]
    change MI.weight (fun j => (Jᵀ *ᵥ p j) i) n * f n =
      ∑ a, (Series.C (σ := σ) (J a i) * Series.weightD (fun j => p j a) f) n
    simp only [Series.C_mul_apply, Series.weightD_apply, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    simp only [MI.weight, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
      Finset.smul_sum, mul_smul_comm]
    rw [Finset.sum_comm]

/-! ## Transformation laws of current and action -/

omit [CharZero R] [Finite σ] in
def moved (a : R) (J : M R) (Y : Finset σ → M R) (I : Finset σ) : M R :=
  a • EE.pull J (Y I)

variable {a c : R} {J : M R} {p p' : σ → V R} {L : Finset σ}
  {Y Y' : Finset σ → M R}

section Elementary

omit [CharZero R]

theorem moved_series :
    series (moved a J Y) = Series.C (σ := σ) a • EE.pull (Series.C.mapMatrix J) (series Y) := by
  refine Coeff.ext fun n => ?_
  rw [Coeff.smul, Coeff.pull]
  simp only [series, Series.mat_unmat]
  by_cases hn : ∃ I, MI.mark I = n
  · obtain ⟨I, rfl⟩ := hn
    rw [Series.squarefree_mark, Series.squarefree_mark]; rfl
  · simp [Series.squarefree, hn, EE.pull]

theorem transform_det {S : Type} [CommRing S] (a : S) (J g : M S) :
    (a • EE.pull J g).det = (a ^ 4 * J.det ^ 2) * g.det := by
  rw [EE.pull, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring

omit [Finite σ] in
theorem moved_whole (ha : a ≠ 0) (hJ : J.det ≠ 0) (hy : Whole Y) :
    Whole (moved a J Y) := by
  have symm I : (moved a J Y I).IsSymm :=
    (congr_symm (hy.symm I) J).smul _
  refine ⟨⟨symm _, ?_⟩, symm⟩
  rw [moved, transform_det]
  exact (((Ne.isUnit ha).pow _).mul ((Ne.isUnit hJ).pow _)).mul hy.metric.isUnit_det

end Elementary

theorem moved_vol (ha : a ≠ 0) (hJ : J.det ≠ 0) :
    vol (moved a J Y) = vol Y := by
  have e : di (moved a J Y) * (series (moved a J Y)).det =
      di Y * (series Y).det := by
    rw [moved_series, transform_det, ← RingHom.map_det, ← map_pow, ← map_pow, ← map_mul,
      di, moved, transform_det, ← mul_assoc, ← map_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hJ)), mul_one]
    rfl
  simp only [vol, Series.volM, e]

omit [CharZero R] in
theorem push_read {X X' : M (Series σ R)} {b : R}
    (h : Series.C.mapMatrix J * X' * (Series.C.mapMatrix J)ᵀ =
      Series.C (σ := σ) b • X) :
    J * readM X' L * Jᵀ = b • readM X L := by
  have e := congrArg (fun X => Series.mat X (MI.mark L)) h
  rw [Coeff.map_transpose, Coeff.right, Coeff.left, Coeff.smul] at e
  rw [readM, readM, mul_neg, neg_mul, smul_neg, e]

omit [CharZero R] in
theorem factor_read {x x' : Series σ R} {b : R}
    (h : x' = Series.C b * x) :
    read x' L = b * read x L := by
  rw [h, read, Series.C_mul_apply, read, mul_neg]

section
variable [EE.Theory]

theorem pull_moved (ha : a ≠ 0) (hJ : J.det ≠ 0) (hy : Whole Y) :
    PullFacts a c J L p (fun i => c • (Jᵀ *ᵥ p i)) Y (moved a J Y) := by
  have hz := moved_whole ha hJ hy
  have hb : Series.C (σ := σ) a * Series.C a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  let q := fun i => Jᵀ *ᵥ p i
  have h := covariance (jac p hJ) hy.seriesMetric hb (d_scale q a c) (dd_scale q a c) (vol Y)
  constructor
  · rw [hz.read_current, hy.read_current, moved_vol ha hJ, moved_series]
    apply push_read
    rw [div_eq_inv_mul, ← inv_pow, map_mul, map_pow, map_pow]
    exact h.1
  · rw [hz.read_action, hy.read_action, moved_vol ha hJ, moved_series]
    apply factor_read
    rw [div_eq_inv_mul, map_mul, map_pow]
    exact h.2

theorem pull (ha : a ≠ 0) (hJ : J.det ≠ 0) (hy : FieldOK Y L)
    (hp : ∀ i ∈ L, p' i = c • (Jᵀ *ᵥ p i))
    (hy' : ∀ I, I ⊆ L → Y' I = a • (Jᵀ * Y I * J)) :
    PullFacts a c J L p p' Y Y' := by
  obtain ⟨Z, e, hz⟩ := extend hy
  have e' I (hi : I ⊆ L) : Y' I = moved a J Z I := by
    rw [hy' I hi, e I hi]
    rfl
  have e₁ := outputs_congr (fun i _ => (rfl : p i = _)) e
  have e₂ := outputs_congr hp e'
  constructor
  · rw [e₁.1, e₂.1]
    exact (pull_moved ha hJ hz).current
  · rw [e₁.2.1, e₂.2.1]
    exact (pull_moved ha hJ hz).action

end

/-! ## Covariance of a propagator -/

variable {g g' : M R}

section
variable {k k' w w' : V R} {H H' : M R}

section
omit [CharZero R]

theorem dot_left (u v : V R) (J : M R) :
    (Jᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (J *ᵥ v) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

omit [Finite σ] in
theorem sq_move (hf : Frame a c J L g g' p p')
    (hk : k' = c • (Jᵀ *ᵥ k)) :
    sq g' k' = c ^ 2 / a * sq g k := by
  have hj := Ne.isUnit hf.det_ne
  have hj' : IsUnit (Jᵀ).det := J.det_transpose.symm ▸ hj
  have hu : IsUnit (Jᵀ * g * J).det := by
    rw [Matrix.det_mul, Matrix.det_mul]; exact (hj'.mul hf.metric.isUnit_det).mul hj
  have hi : J * g'⁻¹ * Jᵀ = a⁻¹ • g⁻¹ := by
    rw [hf.pull, EE.smul_inv_eq (mul_inv_cancel₀ hf.ne_factor) hu, Matrix.mul_inv_rev,
      Matrix.mul_inv_rev, Matrix.mul_smul, Matrix.smul_mul,
      ← mul_assoc J, J.mul_nonsing_inv hj, one_mul, mul_assoc, (Jᵀ).nonsing_inv_mul hj', mul_one]
  unfold sq dot
  rw [hk, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, dot_left,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hi, Matrix.smul_mulVec, dotProduct_smul]
  simp only [div_eq_mul_inv, smul_eq_mul, pow_two, mul_assoc]

theorem move_pair (J g H : M R) :
    EE.pair (Jᵀ * g * J) H = EE.pair g (J * H * Jᵀ) := by
  rw [EE.pair_eq_trace, EE.pair_eq_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem through {P P' : M R} (e : J * P' = P * J) (A : M R) :
    P'ᵀ * (Jᵀ * A * J) * P' = Jᵀ * (Pᵀ * A * P) * J := by
  calc
    _ = (J * P')ᵀ * A * (J * P') := by simp only [Matrix.transpose_mul, mul_assoc]
    _ = _ := by rw [e]; simp only [Matrix.transpose_mul, mul_assoc]

theorem move_projection (hk : k' = c • (Jᵀ *ᵥ k)) (hw : w = c • (J *ᵥ w')) :
    J * (1 - Matrix.vecMulVec w' k') = (1 - Matrix.vecMulVec w k) * J := by
  rw [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    hk, hw, Matrix.mulVec_transpose, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]

end

theorem move_rev (ha : a ≠ 0) (hg : g' = a • (Jᵀ * g * J))
    (hh : J * H' * Jᵀ = (c ^ 2 / a ^ 2) • H) :
    revLower g' H' = c ^ 2 • (Jᵀ * revLower g H * J) := by
  have e : Jᵀ * g * J * H' * (Jᵀ * g * J) =
      Jᵀ * (g * (J * H' * Jᵀ) * g) * J := by simp only [mul_assoc]
  rw [hg, revLower, revLower, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, e,
    EE.smul_pair, move_pair, hh, EE.pair_smul]
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
  refine congrArg₂ (· - ·) ?_ ?_ <;> congr 1 <;> field_simp

omit [Finite σ] in
theorem move_prop (hf : Frame a c J L g g' p p') (hk : k' = c • (Jᵀ *ᵥ k))
    (hw : w = c • (J *ᵥ w')) (hh : J * H' * Jᵀ = (c ^ 2 / a ^ 2) • H) :
    propagator g' k' w' H' = a • (Jᵀ * propagator g k w H * J) := by
  dsimp only [propagator]
  rw [move_rev hf.ne_factor hf.pull hh, sq_move hf hk, Matrix.mul_smul, Matrix.smul_mul,
    through (move_projection hk hw), Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
  congr 1
  rw [neg_mul, mul_neg, mul_inv_rev, inv_div, mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ hf.ne_freq), mul_comm]

end

/-! ## Covariance of trees -/

variable (hf : Frame a c J L g g' p p')
include hf

omit [Finite σ] [CharZero R] in
theorem move_mom {I} (hi : I ⊆ L) : mom p' I = c • (Jᵀ *ᵥ mom p I) := by
  rw [mom, mom, Matrix.mulVec_sum, Finset.smul_sum]
  exact sum_congr rfl fun i h => hf.covector i (hi h)

omit [Finite σ] [CharZero R] in
theorem move_ray {u u' : V R} (hu : J *ᵥ u' = u) {I} (hi : I ⊆ L) :
    ray p u I = c • (J *ᵥ ray p' u' I) := by
  rw [ray, ray, Matrix.mulVec_smul, move_mom hf hi,
    smul_dotProduct, dot_left, hu, smul_smul, smul_eq_mul,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ hf.ne_freq, one_mul]

variable {h h' : σ → M R} [EE.Theory]
  (hs : ∀ i ∈ L, (h i).IsSymm) (he : ∀ i ∈ L, h' i = a • (Jᵀ * h i * J))
  {v v' : Finset σ → V R} {D : Set (Finset σ)}
include hs he

theorem move_build
    (hv : ∀ I, I ⊆ L → I ∈ D → 2 ≤ I.card → v I = c • (J *ᵥ v' I))
    (I) (hi : I ⊆ L) :
    build g' p' h' D v' I = a • (Jᵀ * build g p h D v I * J) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    cases I using by_count with
    | empty => simpa using hf.pull
    | single i => simpa using he i (singleton_subset_iff.mp hi)
    | many I hn =>
      by_cases hd : I ∈ D
      · rw [build_in hn hd, build_in hn hd]
        apply move_prop hf (move_mom hf hi) (hv I hi hd hn)
        refine (pull hf.ne_factor hf.det_ne
          (budOk (manyNE hn) (ok_mono (build_field hf.metric hs) hi))
          (fun i h => hf.covector i (hi h)) ?_).current
        intro T ht
        rcases subset_iff_ssubset_or_eq.mp ht with ht' | rfl
        · rw [bud_strict ht', bud_strict ht', ih T ht' (ht.trans hi)]
        · simp [bud_self]
      · simp [build_out hn hd]

theorem built_pull
    (hv : ∀ I, I ⊆ L → I ∈ D → 2 ≤ I.card → v I = c • (J *ᵥ v' I)) :
    PullFacts a c J L p p' (build g p h D v) (build g' p' h' D v') :=
  pull hf.ne_factor hf.det_ne (build_field hf.metric hs) hf.covector (move_build hf hs he hv)

theorem frameFacts : FrameFacts a c J L g g' p p' h h' where
  build _ _ _ hv := move_build hf hs he hv
  amp := by
    unfold amp
    exact (built_pull hf hs he (by simp)).action
  optic {u u'} hu _ := by
    unfold optic tip
    rw [move_prop hf (move_mom hf Subset.rfl) (w := 0) (by simp)
      (built_pull hf hs he (fun I hi _ _ => move_ray hf hu hi)).current]
    rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec _ Jᵀ, Matrix.vecMul_transpose, hu, mul_neg, smul_eq_mul]

end Transform

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Proof
