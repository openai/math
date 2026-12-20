module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Stem
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Clouds

/-!
# Triangle witness

One specified cut which passes all the desired incidences.
Inclusion from Kill applied to the three walls hit by each queried
label pair; size from Fill with independent small triangles.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter OAI.NumberTheory.HeckeWeil.AR Jet FA First QMat

variable {s : Study} {x : TI}

lemma diag (f : Finset ℕ) : (HMat.diagId f).Diagonal := by
  intro i j h
  rw [HMat.mat_diagId]
  simp [diagId_apply, h]

lemma diagonal {f g : Finset ℕ} {i} (hf : i ∈ f) (hg : i ∈ g) :
    (HMat.diagId f + (3 : ℝ) • HMat.diagId g).diagonal i = 4 := by
  norm_num [HMat.diagonal, diagId_apply, hf, hg]

lemma steps {v w : QRow ℕ} (hne : v ≠ w) (i j : ℤ)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (TI.wall v i t ⊔ TI.wall w j u) = TI.wall v i t + TI.wall w j u := by
  classical
  refine Prod.ext ?_ (by simp)
  ext l
  simp only [Prod.fst_sup, Prod.fst_add, TI.wall_fst, Finsupp.sup_apply, Finsupp.add_apply,
    Finsupp.single_apply]
  by_cases he : (w, j) = l
  · subst l; simp [hne, hu]
  simp [he]
  split <;> simp [ht]

structure Corner (s : Study) (x : TI) where
  live : s.p.Live s.E x
  i : s.Ax
  j : s.Ax
  ne : i ≠ j
  z : ℤ

namespace Corner
variable (c : Corner s x)

lemma ne' : c.i.val ≠ c.j.val :=
  fun e => c.ne (Fin.ext e)

abbrev v := unitRow c.i.val
abbrev w := unitRow c.j.val

lemma vw : c.v ≠ c.w := by
  intro e
  have := congrArg (fun r : QRow ℕ => r () c.i.val) e
  simp [v, w, unitRow_apply, c.ne'] at this

abbrev L : Wall := (c.v, c.z)
abbrev R : Wall := (c.w, -c.z)
abbrev S : Wall := (c.v + c.w, 0)

abbrev Nodes (k) := s.Drops c.L k × s.Drops c.R k

abbrev mask (k) (n : c.Nodes k) : s.Patch :=
  .pair c.i c.j n.1 n.2

abbrev q (k) (n : c.Nodes k) : s.Addr := .axis (c.mask k n)

def detector : Detector s where
  band := default
  ι := c.Nodes
  q := c.q
  charge k n := s.bill x.1 k (c.q k n) + 1

lemma valid : c.detector.Valid where
  test _ n := Query.test_pair (cloud_label n.1.prop) (cloud_label n.2.prop) ..
  pos _ _ := add_pos_of_nonneg_of_pos (through_nonneg c.live.index.wi.nonneg) zero_lt_one
  bound := ⟨max 0 (total x.1 + 1), le_max_left .., fun _ _ =>
    (add_le_add (through_le_total c.live.index.wi.nonneg) le_rfl).trans (le_max_right ..)⟩

lemma hitL (k) (n : c.Nodes k) : Hit (spread k) (badge s.E k) (c.q k n) c.L :=
  Hit.axis_unit (m := c.mask k n) (by simp [mask]) (by
    rw [mask, Mask.label_pair_left]; exact mem_cloud.mp n.1.prop)

lemma hitR (k) (n : c.Nodes k) : Hit (spread k) (badge s.E k) (c.q k n) c.R :=
  Hit.axis_unit (m := c.mask k n) (by simp [mask]) (by
    rw [mask, Mask.label_pair_right c.ne]; exact mem_cloud.mp n.2.prop)

lemma hitS (k) (n : c.Nodes k) : Hit (spread k) (badge s.E k) (c.q k n) c.S :=
  Hit.axis_add (m := c.mask k n) (by simp [mask]) (by simp [mask]) (by
    rw [mask, Mask.label_pair_left, Mask.label_pair_right c.ne]
    exact mem_cloud.mp (cloud_add c.ne' n.1.prop n.2.prop))

def witness : s.L := s.stem x ⊔ c.detector.cut

section
variable [GeometryAPI] [ProjectionAPI]

omit [ProjectionAPI] in
lemma tagged : Tagged s.Z c.witness :=
  .sup (s.stem_tagged c.live.index) (.level c.valid.listed _)

lemma cover (y : TI) (hy : s.p.Index s.E y) (hxy : x ≤ y)
    (hc : ∀ k n, s.bill x.1 k (c.q k n) + 1 = s.bill y.1 k (c.q k n)) :
    c.witness ≤ s.stem y :=
  sup_le (s.stem_mono c.live.index hy hxy)
    (s.le_stem hy (fun h => c.valid.kill h (.of_forall fun k n => (hc k n).le)))

lemma le_sum : c.witness ≤ s.stem (x + TI.wall (c.v + c.w) 0 1) := by
  have hr := ray_add c.ne
  have hd : s.p.Index s.E (TI.wall (c.v + c.w) 0 1) :=
    TI.legal_wall hr.toNormed hr.cols _ zero_le_one .one
  apply c.cover _ (c.live.index.add hd) (le_add_of_nonneg_right hd.nonneg)
  intro k n
  unfold Study.bill
  rw [Prod.fst_add, TI.wall_fst, map_add, (c.hitS k n).through_single]

lemma le_split (t) (ht : RatReal t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    c.witness ≤ s.stem (x + TI.wall c.v c.z t) ⊔ s.stem (x + TI.wall c.w (-c.z) (1-t)) := by
  have hv : s.p.Index s.E (TI.wall c.v c.z t) :=
    TI.legal_wall (ray_unit c.i).toNormed (ray_unit c.i).cols _ ht0 ht
  have h1 := sub_nonneg.mpr ht1
  have hw : s.p.Index s.E (TI.wall c.w (-c.z) (1-t)) :=
    TI.legal_wall (ray_unit c.j).toNormed (ray_unit c.j).cols _ h1 (RatReal.one.sub ht)
  rw [← s.stem_sup (c.live.index.add hv) (c.live.index.add hw), ← add_sup,
    steps c.vw _ _ ht0 h1]
  apply c.cover _ (c.live.index.add (hv.add hw)) (le_add_of_nonneg_right (hv.add hw).nonneg)
  intro k n
  unfold Study.bill
  rw [Prod.fst_add, Prod.fst_add, TI.wall_fst, TI.wall_fst, map_add, map_add,
    (c.hitL k n).through_single, (c.hitR k n).through_single, add_sub_cancel]

end

variable [GeometryAPI]

def mass (h : Hatch s x) (B : Box) (t : ℝ) : h.Y.L :=
  h.Y.cone.lim (fun u => ⨆ n, (c.mask (s.k u) n).pure (h.page u)
    (s.p.w x) B Set.univ (s.layer u t))

lemma len_mass (h : Hatch s x) {B : Box} (hw : B.mass ≤ s.p.w x)
    {t} (ht : 0 ≤ t) (hi : t ≤ h.r.a c.i) (hj : t ≤ h.r.a c.j) :
    len (c.mass h B t) = s.p.ρ x * B.mass * (t * t / (2 * h.r.a c.i * h.r.a c.j)) := by
  apply tendsto_nhds_unique (h.Y.cone.tendsto_len' _)
  apply tendsto_const_nhds.congr'
  filter_upwards [s.known c.L, s.known c.R] with u hL hR
  let P (a : s.Drops c.L (s.k u)) (b : s.Drops c.R (s.k u)) (_ : (s.tape u).Color) :=
    (c.mask _ (a, b)).label
  have hP (a b) : Named (s.tape u) (P a b) :=
    named_const (Mask.all_pair (s.E.rational _).zero_mem (hL a) (hR b) c.i c.j)
  rw [iSup_prod]
  simp only [Mask.pure, mask, Mask.coef_pair c.ne]
  rw [(h.valid u).geo.len_triangle hw c.ne hP _ _ _ (s.layer_nonneg u ht)
    (h.layer_le u c.L hi) (h.layer_le u c.R hj),
    s.layer_total, s.layer_total, h.span, Page.scale_univ, h.rho]
  · simp [P, mask]
  · intro _ _ _
    simp only [P, mask, Mask.label_pair_left]
    exact Subtype.val_injective
  · intro _ _ _
    simp only [P, mask, Mask.label_pair_right c.ne]
    exact Subtype.val_injective

lemma gain [ProjectionAPI]
    (h : Hatch s x) (hid : h.r.φ = 1) (hi : h.r.a c.i = 4) (hj : h.r.a c.j = 4) :
    s.p.ρ x * s.p.w x / 32 ≤ len c.witness - len (s.stem x) := by
  obtain ⟨B, hb, hw⟩ := box_of_mass c.detector.band c.live.pos.le
  have hh (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
      s.p.ρ x * s.p.w x * (t * t / (2 * 4 * 4)) ≤ len (h.p.map c.detector.cut) := by
    have hl : c.mass h B t ≤ h.p.map c.detector.cut :=
      c.valid.fill h c.mask (fun _ _ => .inl ⟨rfl, .inr hid⟩)
        (.of_forall (fun _ _ => le_rfl)) hw.le hb ht1
    have ht4 := ht1.le.trans (by norm_num : (1 : ℝ) ≤ 4)
    have := len_mono hl
    rwa [c.len_mass h hw.le ht (ht4.trans hi.ge) (ht4.trans hj.ge),
      hw, hi, hj] at this
  have hc : Continuous (fun t : ℝ => s.p.ρ x * s.p.w x * (t * t / (2 * 4 * 4))) := by
    fun_prop
  rw [witness, ← h.len_join]
  exact (show s.p.ρ x * s.p.w x / 32 = _ by ring).le.trans
    (len_at_left hc zero_lt_one hh)

end Corner

public lemma Study.triangle [GeometryAPI] [ProjectionAPI] (s : Study)
    (hx : s.p.Live s.E x) {i j : ℕ} (z : ℤ)
    (hi : i ∈ s.p.axes) (hj : j ∈ s.p.axes) (hne : i ≠ j)
    (hd : s.p.A x = HMat.diagId s.p.axes + (3 : ℝ) • HMat.diagId {i,j}) :
    ∃ y, Tagged s.Z y ∧ s.stem x ≤ y ∧ s.p.ρ x * s.p.w x / 32 ≤ len y - len (s.stem x) ∧
      y ≤ s.stem (x + TI.wall (unitRow i + unitRow j) 0 1) ∧
      ∀ t, RatReal t → 0 ≤ t → t ≤ 1 →
        y ≤ s.stem (x + TI.wall (unitRow i) z t) ⊔
          s.stem (x + TI.wall (unitRow j) (-z) (1-t)) := by
  let c : Corner s x :=
    ⟨hx, ⟨i, Finset.mem_range.mp hi⟩, ⟨j, Finset.mem_range.mp hj⟩,
      fun e => hne (congrArg Fin.val e), z⟩
  obtain ⟨h, hid, ha⟩ := s.hatch_diag hx (by rw [hd]; exact (diag _).add ((diag _).smul _))
  refine ⟨c.witness, c.tagged, le_sup_left, c.gain h hid ?_ ?_, c.le_sum, c.le_split⟩
  · rw [ha, hd]; exact diagonal hi (by simp [c])
  · rw [ha, hd]; exact diagonal hj (by simp [c])

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
