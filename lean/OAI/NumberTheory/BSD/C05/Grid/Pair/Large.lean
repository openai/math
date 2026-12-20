module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Cap
import OAI.NumberTheory.BSD.C04.Herm.Topology
import Mathlib.Algebra.Order.Star.Real

/-!
# Large point completions

A point extension is large when, for each new wall, the curve obtained
by erasing that wall has zero capacity after subtracting its cost. The
condition only tests the width in dimension one; e.g. at a coordinate
point it only bounds diagonal entries on the newly added axes.

In particular a critical completion is large, and has capacity equal to
that of the original face.
-/

public section

namespace OAI.NumberTheory.BSD.Face

variable {ι : Type*} [Finite ι] {F P : Face ι ℝ}

theorem cap_cost_eq_val (F P : Face ι ℝ) : F.cap P.cost = F.val P.cost :=
  cap_eq_val_of_nonneg (F.eff_nonneg P.cost_nonneg)

theorem cap_cost_zero (hs : F.support ⊆ P.support) (hd : 0 < P.dim) :
    F.cap P.cost = 0 := by
  refine cap_of_not fun h => ?_
  have h' := h.of_subset hs
  rw [PD, eff_cost] at h'
  exact lt_irrefl _ (h'.diag_pos ⟨0, hd⟩)

theorem Subset.val_cost (h : F.Subset P) :
    F.val P.cost = P.cost.det := by
  induction F using Face.induction with
  | empty => simp
  | append F w t ih hw ht =>
    have hf := (F.subset_add w t).trans h
    rw [← ih hf]
    have hm := (hw.mem_support_add ht).mpr (.inl rfl)
    have hp := h.support hm
    have hc := (free_erase hp).cost_add (P.nonneg w)
    rw [add_erase, h w hm, hw.add_self ht.le] at hc
    have hs : F.support ⊆ (P.erase w).support :=
      fun v hv => mem_support_erase.mpr ⟨by rintro rfl; exact hw.notMem hv, hf.support hv⟩
    have hz : F.val (P.erase w).cost = 0 := by
      rw [← cap_cost_eq_val]
      exact cap_cost_zero hs (by rw [dim_erase hp]; omega)
    rw [hc, val_congr (hw.eff_add ht ..), hw.val_add ht, hz, sub_zero]

theorem Subset.cap_cost (h : F.Subset P) :
    F.cap P.cost = P.cost.delta := by
  rw [cap_cost_eq_val, h.val_cost, Herm.delta_of_nonneg P.cost_nonneg]

theorem delta_cost_dim_zero (hp : P.dim = 0) : P.cost.delta = P.b := by
  rw [← Subset.cap_cost (show P.Subset P from fun _ _ => rfl), cap_dim_zero hp]

theorem pd_cost_dim_zero (hp : P.dim = 0) : P.cost.PD :=
  Herm.delta_pos_iff.mp ((delta_cost_dim_zero hp).symm ▸ P.b_pos)

end OAI.NumberTheory.BSD.Face

namespace OAI.NumberTheory.BSD.C05.DFace

variable {ι κ σ : Bool → Type}
variable [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] [∀ i, Finite (σ i)]
variable {f g p : DFace ι} {U W : DWidth ι} {w : DWall ι}

theorem Subset.cap_cost (h : f.Subset p) :
    f.cap p.cost = p.cost.delta :=
  congrArg₂ (· * ·) (subset_iff.mp h false).cap_cost (subset_iff.mp h true).cap_cost

theorem Point.delta_cost (hp : p.Point) : p.cost.delta = p.b := by
  rw [← (Subset.refl p).cap_cost, hp.cap]

theorem Point.pd_cost (hp : p.Point) : p.cost.PD :=
  fun i => Face.pd_cost_dim_zero (point_iff.mp hp i)

theorem Critical.cap (h : f.Critical W p) : f.cap W = p.b := by
  rw [cap_congr h.eff, h.subset.cap_cost, h.point.delta_cost]

theorem Critical.cap_eq (h : f.Critical W p) : f.cap W = p.cap W := by
  rw [h.cap, h.point.cap]

theorem Critical.pd (h : f.Critical W p) : f.PD W :=
  cap_pos_iff.mp (h.cap.symm ▸ p.b_pos)

/-- A large point completion of `f`. -/
structure Large (f : DFace ι) (W : DWidth ι) (p : DFace ι) : Prop where
  subset : f.Subset p
  point : p.Point
  nil (w : DWall ι) : w ∈ p.support → w ∉ f.support →
    (p.erase w).cap (W - p.thick w • w.cost) = 0

theorem Large.le (h : f.Large W p) : f ≤ p := h.subset.le

omit [∀ i, Finite (ι i)] in
theorem Subset.erase (h : f.Subset p) (hn : w ∉ f.support) :
    f.Subset (p.erase w) := by
  intro v hv
  rw [erase_of_ne _ (show v ≠ w from by rintro rfl; exact hn hv), h v hv]

theorem Cuts.cap_sub_zero_iff {t} (h : g.Cuts p w t) (hp : p.Point) :
    g.cap (W - t • w.cost) = 0 ↔ g.cap W ≤ p.b := by
  rw [h.cap_sub, hp.cap, max_eq_right_iff, sub_nonpos]

theorem Cuts.val_sub (W) {t} (h : g.Cuts p w t) (hp : p.Point) :
    g.val (W - t • w.cost) = g.val W - p.b := by
  rw [(h.curve hp).val_sub, h.val_cost (h.curve hp)]

theorem Cuts.cap_le_iff_val_le {t} (h : g.Cuts p w t) (hp : p.Point) :
    g.cap W ≤ p.b ↔ g.val W ≤ p.b := by
  rw [(h.curve hp).cap_eq, max_le_iff, and_iff_left p.b_pos.le]

theorem Cuts.cap_le_iff_eff_le {t} (h : g.Cuts p w t) (hp : p.Point) :
    g.cap W ≤ p.b ↔ g.eff W ≤ g.eff p.cost := by
  rw [h.cost, DFace.eff_add, eff_cost, zero_add, (h.curve hp).eff_le_iff,
      h.val_cost (h.curve hp), h.cap_le_iff_val_le hp]

theorem Cuts.large_iff {t} (h : g.Cuts p w t) (hp : p.Point) :
    g.Large W p ↔ g.cap W ≤ p.b := by
  classical
  constructor
  · intro hL
    rw [← h.cap_sub_zero_iff hp]
    have hz := hL.nil w h.mem h.free.notMem
    rwa [h.erase, h.thick] at hz
  · intro he
    refine ⟨h.subset, hp, fun v hv hn => ?_⟩
    rw [h.support, Finset.mem_insert] at hv
    rw [hv.resolve_right hn, h.erase, h.thick, h.cap_sub_zero_iff hp]
    exact he

theorem large_iff_cap_le (hs : f.Subset p) (hp : p.Point) :
    f.Large W p ↔
      ∀ w ∈ p.support, w ∉ f.support → (p.erase w).cap W ≤ p.b :=
  ⟨fun h w hw hn => ((cuts_erase hw).cap_sub_zero_iff hp).mp (h.nil w hw hn),
    fun h => ⟨hs, hp, fun w hw hn =>
      ((cuts_erase hw).cap_sub_zero_iff hp).mpr (h w hw hn)⟩⟩

theorem large_iff_val_le (hs : f.Subset p) (hp : p.Point) :
    f.Large W p ↔
      ∀ w ∈ p.support, w ∉ f.support → (p.erase w).val W ≤ p.b :=
  (large_iff_cap_le hs hp).trans (forall_congr' fun _ => forall_congr' fun hw =>
    imp_congr_right fun _ => (cuts_erase hw).cap_le_iff_val_le hp)

theorem large_iff_eff_le (hs : f.Subset p) (hp : p.Point) :
    f.Large W p ↔
      ∀ w ∈ p.support, w ∉ f.support →
        (p.erase w).eff W ≤ (p.erase w).eff p.cost :=
  (large_iff_cap_le hs hp).trans (forall_congr' fun _ => forall_congr' fun hw =>
    imp_congr_right fun _ => (cuts_erase hw).cap_le_iff_eff_le hp)

theorem large_of_eff_le (hs : f.Subset p) (hp : p.Point) (hle : f.eff W ≤ f.eff p.cost) :
    f.Large W p :=
  (large_iff_eff_le hs hp).mpr fun _ _ hn => eff_le_mono (hs.erase hn).support hle

theorem large_of_le (hs : f.Subset p) (hp : p.Point) (hle : W ≤ p.cost) : f.Large W p :=
  large_of_eff_le hs hp (f.eff_mono hle)

/-- Sufficient for largeness: in each color no new walls, or width ≤ cost. -/
theorem large_of_le_color (hs : f.Subset p) (hp : p.Point)
    (h : ∀ i, f i = p i ∨ W i ≤ (p i).cost) : f.Large W p := by
  refine large_of_eff_le hs hp (fun i => ?_)
  rw [eff_apply, eff_apply, cost_apply]
  rcases h i with he | hle
  · have hd : (f i).dim = 0 := he.symm ▸ point_iff.mp hp i
    exact (Face.eff_eq_dim_zero hd _ _).le
  · exact (f i).eff_mono hle

theorem Critical.large (h : f.Critical W p) : f.Large W p :=
  large_of_eff_le h.subset h.point h.eff.le

namespace Large

theorem refl (hp : p.Point) (W) : p.Large W p := (Critical.refl hp W).large

variable (h : f.Large W p)
include h

theorem erase_eff_le (hw : w ∈ p.support) (hn : w ∉ f.support) :
    (p.erase w).eff W ≤ (p.erase w).eff p.cost :=
  (large_iff_eff_le h.subset h.point).mp h w hw hn

theorem erase_cap_le (hw : w ∈ p.support) (hn : w ∉ f.support) :
    (p.erase w).cap W ≤ p.b :=
  (large_iff_cap_le h.subset h.point).mp h w hw hn

theorem mono (hfg : f.support ⊆ g.support) (hs : g.Subset p) :
    g.Large W p :=
  ⟨hs, h.point, fun w hw hn => h.nil w hw (fun h' => hn (hfg h'))⟩

theorem anti_eff (hle : f.eff U ≤ f.eff W) : f.Large U p :=
  (large_iff_eff_le h.subset h.point).mpr fun _ hw hn =>
    (eff_le_mono (h.subset.erase hn).support hle).trans (h.erase_eff_le hw hn)

theorem anti (hle : U ≤ W) : f.Large U p := h.anti_eff (f.eff_mono hle)

theorem thicken {q : DFace ι} (hs : f.Subset q) (he : p.support = q.support)
    (ht : ∀ w ∈ p.support, p.thick w ≤ q.thick w) : f.Large W q := by
  refine ⟨hs, (dim_eq_of_support_eq he.symm).trans h.point, fun w hw hn => ?_⟩
  have hm : w ∈ p.support := he.symm ▸ hw
  refine cap_eq_zero_iff.mpr (fun hp => ?_)
  have hs' : (q.erase w).support ⊆ (p.erase w).support := by
    classical
    rw [support_erase, support_erase, he]
  refine cap_eq_zero_iff.mp (h.nil w hm hn) ((hp.of_subset hs').mono (sub_le_sub_left ?_ _))
  exact fun i => smul_le_smul_of_nonneg_right (ht w hm) (w.cost_nonneg i)

theorem lift (e : DIso ι κ) :
    (f.lift e.toEmb).Large (W.lift e.toEmb) (p.lift e.toEmb) := by
  refine (large_iff_eff_le (h.subset.lift _) (h.point.lift_iso e)).mpr ?_
  intro w hw hn
  obtain ⟨v, hv, rfl⟩ := mem_support_lift.mp hw
  rw [push_mem_support_lift] at hn
  rw [← lift_erase, cost_lift]
  exact eff_le_lift (h.erase_eff_le hv hn) _

omit h in
theorem join {g q : DFace κ} {V : DWidth κ}
    (hf : f.Large U p) (hg : g.Large V q) (s : DIso (DSum ι κ) σ) :
    (s.joinFace f g).Large (s.joinWidth U V) (s.joinFace p q) := by
  refine (large_iff_eff_le (s.joinFace_subset hf.subset hg.subset)
    (s.point_joinFace.mpr ⟨hf.point, hg.point⟩)).mpr ?_
  intro w hw hn
  rw [DIso.cost_joinFace]
  rcases (s.mem_support_joinFace ..).mp hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · rw [← s.joinFace_erase_left]
    rw [DIso.push_mem_support_joinFace_left] at hn
    exact s.eff_le_join (hf.erase_eff_le hv hn) (hg.point.eff_eq ..).le
  · rw [← s.joinFace_erase_right]
    rw [DIso.push_mem_support_joinFace_right] at hn
    exact s.eff_le_join (hf.point.eff_eq ..).le (hg.erase_eff_le hv hn)

omit h in
theorem block {g q : DFace κ} {V : DWidth κ}
    (hf : f.Large U p) (hg : g.Large V q) :
    (f.block g).Large (U.block V) (p.block q) := by
  rw [← DIso.id_joinFace, ← DIso.id_joinFace, ← DIso.id_joinWidth]
  exact hf.join hg _

end Large

open Filter in
theorem exists_large (f : DFace ι) (W) : ∃ p, f.Large W p := by
  have h : ∀ᶠ t : ℝ in atTop, W ≤ t • (1 : DWidth ι) :=
    eventually_all.mpr fun i => Herm.pd_one.eventually_le_smul (W i)
  obtain ⟨n, hn, hle⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (tendsto_natCast_atTop_atTop.eventually h)).exists
  obtain ⟨q, hq⟩ := (f.pd_one.smul (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).exists_critical (by
    simpa only [Rat.cast_natCast] using (DWidth.rational_one (ι := ι)).smul n)
  exact ⟨q, hq.large.anti hle⟩

omit [∀ i, Finite (ι i)] in
/-- The first new wall in a strict extension. -/
theorem Subset.step (h : f.Subset p) (hne : f ≠ p) :
    ∃ g w t, f.Cuts g w t ∧ g.Subset p := by
  obtain ⟨w, hw, hn⟩ := Finset.not_subset.mp (mt h.eq_of_support hne)
  have hf := free_of_extension h.support hw hn
  have hc := hf.cuts (thick_pos hw)
  refine ⟨_, _, _, hc, fun v hv => ?_⟩
  rcases (hf.mem_support_add hc.pos).mp hv with rfl | hf'
  · rw [hc.thick]
  · rw [hc.subset v hf', h v hf']

theorem Large.cut_zero {t} (h : f.Large W p) (hc : f.Cuts g w t) (hs : g.Subset p) :
    f.cap (W - t • w.cost) = 0 := by
  have hz := h.nil w (hs.support hc.mem) hc.free.notMem
  rw [hs w hc.mem, hc.thick] at hz
  exact cap_eq_zero_iff.mpr fun hp =>
    cap_eq_zero_iff.mp hz (hp.of_le (h.subset.erase hc.free.notMem).le)

/-- Induct down from a large completion via cuts with zero lower capacity. -/
theorem Large.descend (h : f.Large W p) (P : DFace ι → Prop) (base : P p)
    (step : ∀ f g w t, f.Cuts g w t → f.cap (W - t • w.cost) = 0 → P g → P f) :
    P f := by
  induction hd : f.dim using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases he : f = p
    · exact he.symm ▸ base
    obtain ⟨g, w, t, hc, hs⟩ := h.subset.step he
    exact step _ _ _ _ hc (h.cut_zero hc hs)
      (ih _ (hc.dim.trans hd).le (h.mono hc.subset.support hs) rfl)

theorem Large.cap_le (h : f.Large W p) : f.cap W ≤ p.b := by
  refine h.descend (fun g => g.cap W ≤ p.b) (h.point.cap W).le ?_
  intro f g w t hc hz hg
  rw [hc.cap_sub, max_eq_right_iff, sub_nonpos] at hz
  exact hz.trans hg

end OAI.NumberTheory.BSD.C05.DFace
