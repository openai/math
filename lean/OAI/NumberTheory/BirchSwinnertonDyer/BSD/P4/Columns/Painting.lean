module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.GBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.GridCriteria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division.GridEstimates


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open Interp Common Common.OneMotive

local notation "Ω" => AlgebraicClosure ℚ

lemma loc_sum {X Y ι : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    (s : Finset ι) (f : ι → LocallyConstant X Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (LocallyConstant.evalAddMonoidHom x) f s

abbrev Sector (α : Type*) := LocallyConstant ArchSector α


lemma sector_bound {ι : Type*} [Finite ι] {α : Type*}
    (f : ι → Sector α) (b : α → ℝ) :
    ∃ B, 1 ≤ B ∧ ∀ i γ, b (f i γ) ≤ B := by
  obtain ⟨B,hB⟩ := (Set.finite_iUnion (fun i => (f i).range_finite.image b)).bddAbove
  exact ⟨max 1 B, le_max_left .., fun i γ =>
    (hB (Set.mem_iUnion.mpr ⟨i,_,⟨γ,rfl⟩,rfl⟩)).trans (le_max_right ..)⟩

variable {Y : GS ℚ} {a : Shape}

lemma pts_emb (γ : ArchSector) (x : Y.pts Ω) :
    Y.mapPts γ.emb x = Y.mapPts qbarComplex (γ.gal • x) := by
  rw [GS.smul_pts, GS.mapPts_mapPts]; rfl

def sectorPts [Y.IsSemiAV] (x : Y.pts Ω) : Sector (Y.pts ℂ) where
  toFun γ := Y.mapPts γ.emb x
  isLocallyConstant := (IsLocallyConstant.iff_eventually_eq _).mpr fun γ => by
    have h := (continuous_subtype_val.tendsto γ).eventually (Inputs.gal_pts Y γ.gal x)
    filter_upwards [h] with τ hτ
    rw [pts_emb, pts_emb]
    exact congrArg _ hτ

/-- A logarithm of a point on every sector. -/
structure Arc (Y : GS ℚ) (y : Y.pts Ω) where
  z : Sector (Y.LieOver ℂ)
  exp (γ) : Y.expOver ℂ (z γ) = Y.mapPts γ.emb y



namespace Arc

variable {y : Y.pts Ω}

def zero (Y : GS ℚ) : Arc Y 0 where
  z := 0
  exp _ := (map_zero _).trans (map_zero _).symm

def canonical [Y.IsSemiAV] (y : Y.pts Ω) : Arc Y y where
  z := (sectorPts y).map fun pt => (HasEndpoints.exp_surjective pt).choose
  exp _ := (HasEndpoints.exp_surjective _).choose_spec

def sum {ι : Type*} [Fintype ι] {x : ι → Y.pts Ω}
    (L : ∀ i, Arc Y (x i)) (h : ∑ i, x i = y) : Arc Y y where
  z := ∑ i, (L i).z
  exp γ := by rw [loc_sum, map_sum, ← h, map_sum]; simp_rw [exp]

variable (L : Arc Y y) (A : GBridge Y y) [Y.IsSemiAV]

open Classical in
/-- Sector logarithms for all table basepoints, using L for last-table
and zero for eligible initial indices. -/
def offset (e : Entry) (i : (A.B.table e).I) : Sector (Y.LieOver ℂ) :=
  if e = .last then L.z
  else if A.div.target i = 0 then 0
  else (canonical (A.div.target i)).z

lemma offset_exp (e : Entry) (i : (A.B.table e).I) (γ) :
    Y.expOver ℂ (L.offset A e i γ) = Y.mapPts γ.emb (A.div.target i) := by
  unfold offset
  split
  · subst e; rw [L.exp]; exact congrArg _ (A.anchors.last i).symm
  split
  · rename_i h; rw [h]; exact (map_zero _).trans (map_zero _).symm
  exact exp ..


variable (e : Entry) (n : ℕ+) (γ : ArchSector)

lemma exists_grid :
    ∃ G : A.div.Grid Y.bettiBasis γ.emb (A.B.table e) n,
      G.offset = fun i => L.offset A e i γ :=
  A.div.exists_grid _ HasEndpoints.exp_surjective _ _ _ (fun i => L.offset_exp _ _ i _)

def grid := (L.exists_grid A e n γ).choose

lemma grid_offset (i) : (L.grid A e n γ).offset i = L.offset A e i γ :=
  congrFun (L.exists_grid A e n γ).choose_spec i

lemma grid_offset_last (i) : (L.grid A .last n γ).offset i = L.z γ := by
  rw [grid_offset, offset, _root_.ite_eq_left rfl]

lemma grid_offset_first {s i} (hi : A.B.ok s i) :
    (L.grid A (.first s) n γ).offset i = 0 := by
  rw [grid_offset, offset, _root_.ite_eq_right (by simp), _root_.ite_eq_left (A.anchors.first s i hi)]
  rfl

variable {e n γ}

/-- Grid label, locally constant in sector. -/
def label (i : A.B.Index e n) : Sector (Y.bettiShape → ℕ) where
  toFun γ := (L.grid A e n γ).label i
  isLocallyConstant := (IsLocallyConstant.iff_eventually_eq _).mpr fun γ => by
    filter_upwards [(L.offset A e i.base).isLocallyConstant.eventually_eq γ,
      (sectorPts (A.div.divPoint i)).isLocallyConstant.eventually_eq γ] with τ h₁ h₂
    refine Division.Grid.label_congr _ _ _ _ ?_ h₂
    rwa [grid_offset, grid_offset]

lemma label_lt (i : A.B.Index e n) (γ t) : L.label A i γ t < n :=
  (L.grid A e n γ).lt i t


lemma label_hit {s} (i : A.B.Index (.first s) n) (j : A.B.Index .last n)
    (hi : A.B.ok s i.base)
    (h : Y.mapPts γ.emb (A.div.divPoint j - A.div.divPoint i) =
      Division.phase Y n (L.z γ)) :
    L.label A j γ = L.label A i γ := by
  apply Division.Grid.label_sub (L.grid A .last n γ) (L.grid A (.first s) n γ)
  rw [grid_offset_last, grid_offset_first _ _ _ _ hi, sub_zero, ← map_sub, h]

structure Coupler (s : Bool) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  coupled {n : ℕ+} {w : ℚ} (hw : 0 < w) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (γ : ArchSector) (v : P2.AbsPlace) (hv : ∀ x, ‖γ.emb x‖ = v.abs x)
    {q : ℕ} (hq : 0 < q) (t : Set (Y.bettiShape → ℕ))
    {η : ℝ} (hη : C * (1 + (d+c)/w) * (q:ℝ)^(-(1/8:ℝ)) ≤ η) :

    ((A.B.table (.first s)).table A.B.S n w).Coupled
      ((A.B.table .last).table A.B.S n w) v.abs
      {i | (fun k => L.label A i γ k / q) ∈ t}
      {j | (fun k => L.label A j γ k / q) ∈ t} d c η

lemma exists_coupler (s : Bool) : ∃ C, L.Coupler A s C := by
  obtain ⟨B,_,hb⟩ := sector_bound
    (fun i : Σ e, (A.B.table e).I => L.offset A i.1 i.2) (‖·‖)
  have hb' (e n γ) : (L.grid A e n γ).Bounded B := by
    intro i; rw [grid_offset]; exact hb ⟨e,i⟩ γ
  obtain ⟨C,hC,h⟩ := A.div.exists_coupling Y.bettiBasis A.B.S
    (A.B.table (.first s)) (A.B.table .last) B
  exact ⟨C,hC, fun hw _ _ hd hc γ _ hv _ hq t _ hη =>
    ⟨ℂ,inferInstance,inferInstance,γ.emb.toRingHom,hv,
      h hw hd hc (hb' _ _ γ) (hb' _ _ γ) hq t hη⟩⟩

def coupling (s : Bool) := (L.exists_coupler A s).choose

lemma coupling_spec (s : Bool) : L.Coupler A s (L.coupling A s) :=
  (L.exists_coupler A s).choose_spec

end Arc


/-! ## Sector labeling law -/

variable (M : OneMotive Y a)

/-- The label α for a division point p gives period coordinates
on sectors, relative to origin L. -/
structure Tracks {y : Y.pts Ω} (L : Arc Y y) (n : ℕ+) (p : Y.pts Ω)
    (α : Sector (M.shape → ℤ)) : Prop where
  mul : (n : ℕ) • p = y
  proj (γ) : M.proj (α γ) = 0
  phase (γ) :
    Division.phase Y n (L.z γ + M.perZ (α γ)) = Y.mapPts γ.emb p

namespace Tracks

variable {M} {y : Y.pts Ω} {L : Arc Y y} {n : ℕ+} {p p' : Y.pts Ω}
  {α β : Sector (M.shape → ℤ)}

lemma sub (h : Tracks M L n p α) (h' : Tracks M (.zero Y) n p' β) :
    Tracks M L n (p - p') (α - β) where
  mul := by rw [smul_sub, h.mul, h'.mul, sub_zero]
  proj γ := by
    change M.proj (α γ - β γ) = 0
    rw [map_sub, h.proj, h'.proj, sub_zero]
  phase γ := by
    change Division.phase Y n (_ + M.perZ (α γ - β γ)) = _
    rw [map_sub, ← add_sub_assoc, map_sub, h.phase, map_sub, ← h'.phase]
    rw [show (Arc.zero Y).z γ = 0 from rfl, zero_add]

lemma down (h : Tracks M L n p α) {m : ℕ+} (hd : (m : ℕ) ∣ n) :
    Tracks M L m (((n : ℕ)/m) • p) α where
  mul := by rw [← mul_smul, Nat.mul_div_cancel' hd, h.mul]
  proj := h.proj
  phase γ := by rw [map_nsmul, ← h.phase, Division.phase_down hd]


lemma sum {ι : Type*} [Fintype ι] {x : ι → Y.pts Ω}
    {L : ∀ i, Arc Y (x i)} {p : ι → Y.pts Ω} {α : ι → Sector (M.shape → ℤ)}
    (h : ∀ i, Tracks M (L i) n (p i) (α i)) (hy : ∑ i, x i = y) :
    Tracks M (Arc.sum L hy) n (∑ i, p i) (∑ i, α i) where
  mul := by
    rw [Finset.smul_sum, ← hy]
    exact Finset.sum_congr rfl (fun i _ => (h i).mul)
  proj γ := by
    rw [loc_sum, map_sum]
    exact Finset.sum_eq_zero (fun i _ => (h i).proj _)
  phase γ := by
    change Division.phase Y n ((∑ i, (L i).z) γ + _) = _
    rw [loc_sum, loc_sum, map_sum, ← Finset.sum_add_distrib, map_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => (h i).phase _)

end Tracks

/-- Coordinates from absolute grid indices. -/
def gridVec (x : Y.bettiShape → ℕ) : M.shape → ℤ :=
  Sum.elim (fun i => x i) (fun _ => 0)

lemma proj_gridVec (x) : M.proj (gridVec M x) = 0 := rfl

variable [Y.IsSemiAV]

lemma perZ_gridVec (x) :
    M.perZ (gridVec M x) = ∑ i, x i • (Y.bettiBasis i).val := by
  rw [M.perZ_blocks, proj_gridVec, map_zero, add_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Y.bettiCol_eq]
  exact natCast_zsmul ..

namespace Arc

variable {y : Y.pts Ω} (L : Arc Y y) (A : GBridge Y y)
  {n : ℕ+}


def index {e} (i : A.B.Index e n) : Sector (M.shape → ℤ) :=
  (L.label A i).map (gridVec M)

lemma index_apply {e} (i : A.B.Index e n) (γ) :
    L.index M A i γ = gridVec M (L.label A i γ) := rfl

lemma tracks_first {s} (i : A.B.Index (.first s) n) (hi : A.B.ok s i.base) :
    Tracks M (.zero Y) n (A.div.divPoint i) (L.index M A i) where
  mul := A.nsmul_first _ hi
  proj _ := rfl
  phase γ := by
    have h := (L.grid A _ n γ).label_spec i
    rw [grid_offset_first _ _ _ _ hi] at h
    rw [index_apply, perZ_gridVec]
    exact h

lemma tracks_last (j : A.B.Index .last n) :
    Tracks M L n (A.div.divPoint j) (L.index M A j) where
  mul := A.nsmul_last _
  proj _ := rfl
  phase γ := by
    have h := (L.grid A _ n γ).label_spec j
    rw [grid_offset_last] at h
    rw [index_apply, perZ_gridVec]
    exact h

end Arc

/-! ## From labels to translates -/

/-- After multiplying displacement by m, it corresponds to
boundary h of the target motive. -/
structure Origin (m : ℕ) (y : Y.pts Ω) where
  arc : Arc Y y
  h : a → ℤ
  mul : m • y = Y.extend ℚ Ω (M.points h)


namespace Origin

def zero (m : ℕ) : Origin M m 0 where
  arc := .zero Y
  h := 0
  mul := by rw [map_zero, map_zero, smul_zero]

variable {M} {m : ℕ} {y : Y.pts Ω} (O : Origin M m y)

/-- Integral vector chosen as a function of the division point upstairs. -/
def vector (n : ℕ+) (p : Y.pts Ω) : M.shape → ℤ :=
  Classical.epsilon fun x => M.proj x = O.h ∧ M.endpoint n x = m • p

lemma vector_spec {n : ℕ+} {p : Y.pts Ω} (hp : (n : ℕ) • p = y) :
    M.proj (O.vector n p) = O.h ∧ M.endpoint n (O.vector n p) = m • p :=
  Classical.epsilon_spec (M.exists_endpoint n.ne_zero _ _ (by rw [smul_comm, hp, O.mul]))

omit [Y.IsSemiAV] in
lemma base_exp (γ) :
    Y.expOver ℂ (m • O.arc.z γ) = Y.extend ℚ ℂ (M.points O.h) := by
  rw [map_nsmul, O.arc.exp, ← map_nsmul, O.mul, GS.mapPts_extend]

/-- Offset for archimedean vectors. -/
def base : Sector (M.shape → ℤ) :=
  O.arc.z.map (fun z => M.vec O.h (m • z))

lemma proj_base (γ) : M.proj (O.base γ) = O.h :=
  M.proj_vec (O.base_exp γ)

lemma perZ_base (γ) : M.perZ (O.base γ) = m • O.arc.z γ :=
  M.perZ_vec (O.base_exp γ)

/-- Archimedean vectors. -/
def coloring (α : Sector (M.shape → ℤ)) : Sector (M.shape → ℤ) :=
  O.base + m • α


omit [Y.IsSemiAV] in
lemma coloring_apply (α γ) : O.coloring α γ = O.base γ + m • α γ := rfl

/-- Compatibility of archimedean vectors with the arithmetic vectors. -/
lemma transform {n : ℕ+} {p : Y.pts Ω} {α : Sector (M.shape → ℤ)}
    (hp : Tracks M O.arc n p α) (γ : ArchSector) :
    M.Transform γ.gal n (O.vector n p) (O.coloring α γ) := by
  obtain ⟨h₁,h₂⟩ := O.vector_spec hp.mul
  constructor
  · rw [coloring_apply, map_add, map_nsmul, hp.proj, proj_base, h₁, smul_zero, add_zero]
  apply HasEndpoints.injective
  rw [h₂, ← pts_emb, map_endpoint]
  change Division.phase Y n (M.perZ _) = _
  rw [coloring_apply, map_add, perZ_base, map_nsmul, ← smul_add, map_nsmul, hp.phase, map_nsmul]

omit [Y.IsSemiAV] in
lemma bounded : ∃ C, 1 ≤ C ∧ ∀ γ i, |(O.base γ i : ℝ)| ≤ C := by
  obtain ⟨C,hC,h⟩ := sector_bound
    (fun i => O.base.map fun v => v i) (fun x => |(x : ℝ)|)
  exact ⟨C,hC,fun γ i => h i γ⟩

end Origin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
