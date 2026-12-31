module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape.EnergyAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Energy
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.FarYCap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeStokes
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlowProbe
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarThread
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Energy gain

Generic estimate (`gain`). For any prefix, Stokes involves bulk and slice
probes and boundary terms. We localize by a screen supported at infinity.
It must cover both the bulk and slice estimates (be lit where we might
still need to prove smallness). By the slow cutoff principle, we can do
this for the individual prefix and field. Thus no cost needs to be paid
in the cutoff region. Now the pointwise estimates of the current show
that all terms are nonnegative to leading order. Since they sum to zero,
all leading orders vanish. So the densities we're estimating are small.

Main estimate (`improve`). We apply this inductively on word length
to iterated rotating derivatives; finally, return to the ordinary
conormal costs.

We apply this general estimate to get `system` (for the main symmetric
system) and `transport`. Only these are exported.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped SmoothBranching.Ultra.Grow
section
namespace Energy
open SmoothBranching.Ultra Filter
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {s : Shape E} {K : Option Axis → Jet d.zone (End E)}
variable {m : V 4 → ℝ} {W : Jet d.zone ℝ} {ε : Hy ℝ}

/-! ## The screen -/

lemma screen (d : Drum) {δ : Hy ℝ} (hδ : Ev (0 < δ)) (ht : δ ≺ 1) :
    Screen (d.jx.hood δ) where
  radial z a ha := by
    refine d.jx.D_hood_zero δ _ z ?_
    change d.jx.Z a z = 0
    rw [Drum.Z_jx, ite_eq_right ha]
    rfl
  range z := ⟨d.jx.hood_nonneg .., d.jx.hood_bound ..⟩
  support {z} hx := by
    have h := d.jx.hood_zero hδ (show δ ≺ x z by ugrow [ht, hx])
    exact h.1.and (h.2 _)
  bound z := by
    by_cases hx : d.jx z ≲ δ
    · apply (d.jx.D_hood_bound δ z _).trans
      change δ⁻¹ * d.jx.Z .radial z ≲ 1
      rw [Drum.Z_jx, ite_eq_left rfl]
      ugrow [hx]
    · exact (Bound.of_ev_eq ((d.jx.hood_zero hδ hx).2 _)).trans .zero

/-- Restriction to far region. -/
abbrev Gate (p : Probe d.zone) := Ev (x p.x ≤ 1/8)

lemma gate {p : Probe d.zone} (hx : x p.x ≺ 1) : Gate p :=
  show Ev _ from by ugrow [hx]

section

variable (m ε)

/-- Local scale of squares. -/
def price (p : Probe d.zone) : Hy ℝ := (ε * p.A / √(m p.x))^2

lemma Admissible.scale {m : V 4 → ℝ} (hW : Admissible s m W)
    (ε : Hy ℝ) (p : Probe d.zone) : W p.x * price m ε p ≐ ε^2 * p.A^2 := by
  unfold price
  have he : Ev (W p.x = m p.x) := .of_forall (hW.run p.x)
  ugrow [he, hW.ev_pos p.x]

def Away (μ : Test d.zone) (F : ∀ [UIdx], d.zone.Loc → ℝ) : Prop :=
  ∀ᶠ p in μ.probes, Gate p → 1 ≲ x p.x → F p.x ≺₀ price m ε p

def Small (μ : Test d.zone) (F : ∀ [UIdx], d.zone.Loc → ℝ) : Prop :=
  ∀ᶠ p in μ.probes, Gate p → F p.x ≺₀ price m ε p

variable {m ε} {μ : Test d.zone} {F : ∀ [UIdx], d.zone.Loc → ℝ}

lemma Away.small (h : Away m ε μ F)
    (near : ∀ᶠ p in μ.probes, x p.x ≺ 1 → F p.x ≺₀ price m ε p) :
    Small m ε μ F := by
  filter_upwards [h, near] with p ha hn using
    fun g => Classical.byCases (ha g) hn

lemma Away.cover (h : Away m ε μ F) :
    ∀ᶠ (δ : Hy ℝ) in Slow, ∀ᶠ p in μ.probes,
      x p.x ≺ 1 → Lit (d.jx.hood δ) p.x ∨ F p.x ≺₀ price m ε p := by
  -- Spill the away estimate, so it applies also at x of order δ.
  have spill := Slow.spill_probe (μ := μ) (fun r z A =>
    x z ≤ 1/8 → Slow.test 1 r (x z) (F z) ((ε * A / √(m z))^2)) (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [h] with p hp
      exact ev_imp.mpr fun g => Slow.test_std _ hr (hp g))
  filter_upwards [Slow.pos, Slow.tiny, spill] with δ hδ ht spill
  filter_upwards [spill] with p hp
  intro hx
  by_cases h : δ ≲ x p.x
  · have h' : F p.x ≺₀ δ^1 * price m ε p :=
      Slow.test_soft hδ ht (ev_imp.mp hp (gate hx)) (by simpa only [pow_one])
    right
    ugrow [h', ht]
  · have H := d.jx.hood_one (δ := δ) (u := p.x) h
    exact .inl ⟨H.1, H.2 _⟩

end

/-! ## Stokes for a single prefix -/

variable {t : d.Time} {v : Jet d.zone E}

def Gain (s : Shape E) (m : V 4 → ℝ) (ε : Hy ℝ) (t : d.Time) (v : Jet d.zone E) : Prop :=
  Small m ε t.bulk (fun z => density s (v z) z) ∧
  Small m ε t.slice (fun z => ‖v z‖^2)

lemma inner (s : Shape E) (K : Option Axis → Jet d.zone (End E))
    (W : Jet d.zone ℝ) {χ : Jet d.zone ℝ} (hχ : Screen χ)
    (v : Jet d.zone E) (t : d.Time) :
    ∀ᶠ p in t.innerWall.probes, Ev (0 ≤ (current s K W χ v).innerFlux p.x) := by
  filter_upwards [t.innerWall_mem] with p hp
  have hx : ¬ x p.x ≺ 1 := by
    have hl : Ev (0.5 ≤ x p.x) :=
      hp.mono fun h => d.good.inner.1.trans h.2.ge
    ugrow [hl]
  filter_upwards [hχ.support hx] with i h
  rw [Jet.run_innerFlux, current_zero s K W χ v p.x h.1, dotProduct_zero]

lemma gain [FiniteDimensional ℝ E]
    (hs : s.Good) (hW : Admissible s m W)
    (hK : ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ≤ t.val) → x z ≺ 1 → Compatible s K z)
    (hi : Small m ε (0 : d.Time).slice (fun z => ‖v z‖^2))
    (hb : Away m ε t.bulk (fun z => density s (v z) z))
    (hf : Away m ε t.slice (fun z => ‖v z‖^2))
    (hv : ∀ᶠ p in t.bulk.probes, x p.x ≺ 1 → Controlled s K W v p.x (price m ε p)) :
    Gain s m ε t v := by
  -- Choose a cutoff covering both estimates. Apply pointwise results.
  obtain ⟨δ, hδ, ht, cb, cf⟩ :=
    (Slow.pos.and (Slow.tiny.and (hb.cover.and hf.cover))).exists
  let χ := d.jx.hood δ
  have hχ : Screen χ := screen d hδ ht
  let J := current s K W χ v
  have bulk := (t.bulk_mem.and (hv.and cb)).mono fun p h =>
    hχ.bulk hs hW (hK p.x (h.1.mono fun hm => hm.1.2)) h.2.1 h.2.2 (hW.scale ε p)
  have face := (t.slice_mem.and cf).mono fun p h =>
    hχ.face (v := v) hW (hK p.x (h.1.mono fun hm => hm.1.le)) h.2 (hW.scale ε p)

  -- Signs for Stokes. In particular the initial term is negligible.
  obtain ⟨vb, vf, _⟩ := t.stokes_vanish (r := ε^2) J
    (bulk.mono fun _ h => h.1)
    (face.mono fun _ h => .of_nonneg h.1)
    (by
      filter_upwards [hi, (0 : d.Time).slice_mem] with p hi hm
      have hK' := hK p.x (hm.mono fun hm => hm.1.le.trans t.mem.1)
      have recovers := (hχ.face (v := v) hW hK'
        (fun hx => .inr (hi (gate hx))) (hW.scale ε p)).2
      exact .of_little ((neg_same _).1.trans_little (recovers.mpr fun hx => hi (gate hx))))
    ((inner s K W hχ v t).mono fun _ h => .of_nonneg h)
    (by
      filter_upwards [t.outerWall_mem] with p hm
      exact .of_nonneg (hχ.outer hW (hK p.x (hm.mono fun hm => hm.1.1.2)) v))

  -- Leading orders have vanished, so recover our estimates.
  refine ⟨hb.small ?_, hf.small ?_⟩
  · filter_upwards [bulk, vb] with p h hv using h.2 hv
  · filter_upwards [face, vf] with p h hv using h.2.mp hv

/-! ## Relate densities of words to the conormal costs -/

lemma scale_iff {X a r R : Hy ℝ} {θ : Bool}
    (hx : Ev (0 < X)) (hs : X * r^2 ≐ R) :
    a ≲{θ} r ↔ X * a^2 ≲{θ} R := by
  cases θ <;> simp only [Rel] <;> constructor <;> intro h <;> ugrow [hx, hs, h]

lemma sq_iff {a b : Hy ℝ} :
    a ≺₀ b ↔ a^2 ≺₀ b^2 := by
  constructor <;> intro h <;> ugrow [h]

variable {n : ℕ} {u : Jet d.zone E}

lemma slice_caps (hs : s.Good) (m : V 4 → ℝ) (ε : Hy ℝ) (p : Probe d.zone) :
    (Jet.ZCap p.x n true u (ε * p.A / √(m p.x)) ∧
      Jet.ZCap p.x n true (s.q u) (ε * p.A / √(m p.x))) ↔
    ∀ w : Word, w.length ≤ n → ‖s.spin.Ys w u p.x‖^2 ≺₀ price m ε p := by
  simp only [Jet.zcap_iff_Ys s.spin, hs.Ys_q, ← forall_and]
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  exact ⟨fun h => sq_iff.mp h.1, fun h =>
    ⟨sq_iff.mpr h, (s.Q_bound p.x _).trans_little (sq_iff.mpr h)⟩⟩

lemma bulk_caps (hs : s.Good) (m : V 4 → ℝ) (ε : Hy ℝ)
    (θ : Bool) (p : Probe d.zone) :
    (Jet.ZCap p.x n θ u (ε * p.A / √(bulkWeight m true p.x)) ∧
      Jet.ZCap p.x n θ (s.q u) (ε * p.A / √(bulkWeight m false p.x))) ↔
    ∀ w : Word, w.length ≤ n →
      density s (s.spin.Ys w u p.x) p.x ≲{θ} price m ε p := by
  simp only [Jet.zcap_iff_Ys s.spin, hs.Ys_q, ← forall_and]
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  have hx := (weight_x p.x).1
  have hxi : Ev (0 < (x p.x)⁻¹) := hx.mono fun h => inv_pos.mpr h
  refine (and_congr (scale_iff (R := price m ε p) hx ?_)
    (scale_iff (R := price m ε p) hxi ?_)).trans ?_
  · simp only [price, bulkWeight, ↓reduceIte]
    ugrow [hx]
  · simp only [price, bulkWeight, Bool.false_eq_true, ↓reduceIte]
    ugrow [hx]
  · have h := density_controls s (s.spin.Ys w u p.x) p.x
    exact ⟨fun h => h.1.add h.2, fun g => ⟨Rel.pre h.1 g, Rel.pre h.2 g⟩⟩

lemma bulk_all {ok : Word → Prop}
    (h : ∀ w : Word, ok w → Gain s m ε t (s.spin.Ys w u)) :
    ∀ᶠ p in t.bulk.probes, ∀ w : Word, ok w → Gate p →
      density s (s.spin.Ys w u p.x) p.x ≺₀ price m ε p :=
  eventually_countable_forall.mpr fun w => eventually_all.mpr fun hw => (h w hw).1

lemma recover_cost (hs : s.Good)
    (h : ∀ r : d.Time, r ≤ t → ∀ w : Word, w.length ≤ n →
      Gain s m ε r (s.spin.Ys w u)) :
    FarCost u m true n ε true t ∧ FarCost (s.q u) m false n ε true t := by
  have bulk := (bulk_all (h t le_rfl)).mono fun p hp g =>
    (bulk_caps hs m ε true p).mpr (fun w hw => hp w hw g)
  have slice_all (r : d.Time) (hr : r ≤ t) :
      ∀ᶠ p in r.slice.probes, ∀ w : Word, w.length ≤ n → Gate p →
        ‖s.spin.Ys w u p.x‖^2 ≺₀ price m ε p :=
    eventually_countable_forall.mpr fun w => eventually_all.mpr fun hw => (h r hr w hw).2
  have slice (r : d.Time) (hr : r ≤ t) := (slice_all r hr).mono fun p hp g =>
    (slice_caps hs m ε p).mpr (fun w hw => hp w hw g)
  exact ⟨⟨fun r hr => (slice r hr).mono fun _ hp g => (hp g).1,
      bulk.mono fun _ hp g => (hp g).1⟩,
    ⟨fun r hr => (slice r hr).mono fun _ hp g => (hp g).2,
      bulk.mono fun _ hp g => (hp g).2⟩⟩

/-! ## Induction -/

theorem improve [FiniteDimensional ℝ E]
    (hn : 0 < n) (hs : s.Good) (hW : Admissible s m W)
    (hu : EnergyData u m true n ε t)
    (hq : EnergyData (s.q u) m false n ε t)
    (hK : ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ≤ t.val) → x z ≺ 1 → Compatible s K z)
    (herr : ∀ᶠ p in t.bulk.probes, x p.x ≺ 1 →
      s.Polar K u p.x n (ε * p.A / √(m p.x))) :
    FarCost u m true n ε true t ∧ FarCost (s.q u) m false n ε true t := by
  apply recover_cost hs
  intro r hr w
  have mono := Drum.Time.bulk_mono hr
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    intro hw
    -- Fix the prefix and word. Check hypotheses of the individual estimate.
    refine gain hs hW (K := K) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      exact hK z ((hz.and (Drum.Time.le_iff.mp hr)).mono fun h => h.1.trans h.2)
    · filter_upwards [hu.init.slice _ le_rfl, hq.init.slice _ le_rfl] with p a b
      exact fun g => (slice_caps hs m ε p).mp ⟨a g, b g⟩ w hw
    · filter_upwards [hu.compactBulk.filter_mono mono, hq.compactBulk.filter_mono mono] with p a b
      exact fun g hx => (bulk_caps hs m ε true p).mp ⟨a g hx, b g hx⟩ w hw
    · filter_upwards [hu.compactSlice r hr, hq.compactSlice r hr] with p a b
      exact fun g hx => (slice_caps hs m ε p).mp ⟨a g hx, b g hx⟩ w hw
    · -- To pay errors: polarized estimate, bound, and induction on shorter words.
      have lower := bulk_all fun a (ha : a.length < w.length) => ih a ha (ha.le.trans hw)
      filter_upwards [herr.filter_mono mono, hu.bound.bulk.filter_mono mono,
        hq.bound.bulk.filter_mono mono, lower] with p hp a b hl
      intro hx
      have g := gate hx
      exact controlled hs (hp hx) hw
        ((bulk_caps hs m ε false p).mp ⟨a g, b g⟩ w hw)
        (fun a ha => hl a ha g) hn hW hx

end Energy
end

/-! ## Transport

We use a shape with vanishing P projection. The bounded part of the
radial coefficient is encoded as a perturbation; it is not itself
small but does not hurt any sign or polarized estimate.
-/

open SmoothBranching.Ultra Filter Energy
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Transport

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Shape -/

abbrev Pairing (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

lemma symmetrizer [FiniteDimensional ℝ E] :
    ∃ g : Pairing E, (∀ u v, g u v = g v u) ∧
      (∀ u, u ≠ 0 → 0 < g u u) := by
  let T := (toEuclidean (E := E)).toContinuousLinearMap
  refine ⟨(innerSL ℝ).bilinearComp T T, ?_, ?_⟩
  · exact fun u v => real_inner_comm (T v) (T u)
  · exact fun u hu => real_inner_self_pos.mpr (show toEuclidean u ≠ 0 by simpa)

variable (g : Pairing E)

def shape : Shape E where
  spin := 0
  g := g
  P _ := 0
  T _ := ContinuousLinearMap.id ℝ E
  A _ := (1/16 : ℝ) • ContinuousLinearMap.id ℝ E
  B _ _ := 0
  cdP := contDiff_const
  cdT := contDiff_const
  cdA := contDiff_const
  cdB _ := contDiff_const

lemma rot_const (L : End E) (i : Fin 3) (n : V 3) :
    ((shape g).spin.hom (shape g).spin).rotD i (fun _ => L) n = 0 := by
  simp [Rep.rotD, Rep.hom_rot, shape]

lemma good (hs : ∀ u v, g u v = g v u) (hp : ∀ u, u ≠ 0 → 0 < g u u) :
    (shape g).Good where
  valid := Rep.valid_zero
  symm := hs
  pos := hp
  skew _ _ _ := by simp [shape]
  sphere {n} _ := {
    symP := (shape g).sym_zero
    symT := (shape g).sym_id
    symA := (shape g).sym_id.smul _
    symB := fun _ => (shape g).sym_zero
    PP := fun _ => rfl
    TP := fun _ => rfl
    AP := fun _ => map_zero _
    posT := hp
    posA := fun u hu _ => by
      change 0 < g u ((1/16 : ℝ) • u)
      rw [map_smul, smul_eq_mul]
      exact mul_pos (by norm_num) (hp u hu)
    rotP := fun i => rot_const g 0 i n
    rotT := fun i => rot_const g _ i n
    rotA := fun i => rot_const g _ i n
    rotB := fun i _ => (rot_const g 0 i n).trans (by simp [shape])
  }

lemma q (u : Jet d.zone E) : (shape g).q u = u :=
  Jet.ext fun _ => sub_zero _

/-- Bounded part of the radial coefficient. -/
def coeff : Option Axis → End E
  | some .radial => (1/4 : ℝ) • ContinuousLinearMap.id ℝ E
  | _ => 0

def K (j : Option Axis) : Jet d.zone (End E) :=
  Jet.const d.zone (coeff j)

lemma operator_eq (u : Jet d.zone E) : (shape g).Lj K u = Jet.D d.thread u := by
  rw [Shape.Lj, Fintype.sum_option, Axis.sum, Jet.D_thread]
  refine Jet.ext fun z => ?_
  simp only [Rep.Y?_some, Rep.Y_time, Rep.Y_radial, Jet.run_add,
    Jet.run_ap, Shape.run_mainJ, Shape.main, K, Jet.run_const, coeff, shape, smul_zero,
    add_zero, zero_apply, ContinuousLinearMap.id_apply, zero_sub, add_apply, neg_apply,
    smul_apply, Jet.run_sum, Finset.sum_const_zero, zero_add, Jet.run_smul, Jet.run_sub,
    Jet.run_real_smul, Jet.run_one, smul_eq_mul, mul_one, Drum.jxi_apply, add_right_inj]
  rw [sub_smul, smul_smul, mul_comm, add_comm, sub_eq_add_neg]

lemma compatible_thread [FiniteDimensional ℝ E] (hs : (shape g).Good)
    (z : ∀ [UIdx], d.zone.Loc) (hx : x z ≺ 1) :
    Compatible (shape g) K z := by
  apply compatible hs hx _ _ (show (1/4 : ℝ) < 1 by norm_num)
  · simp only [K, coeff, shape, Jet.run_const, sub_self, norm_zero]
    ugrow []
  · intro a
    apply Ev.of_forall
    intro _
    cases a with
    | radial => exact (shape g).sym_id.smul _
    | _ => exact (shape g).sym_zero
  · simp only [K, coeff, Jet.run_const, norm_zero]
    ugrow []

/-! ### Estimates -/

variable {n : ℕ} {m : V 4 → ℝ} {ε : Hy ℝ} {t : d.Time} {u : Jet d.zone E}

lemma weaker (m : V 4 → ℝ) (ε : Hy ℝ) (p : Probe d.zone) :
    ε * p.A / √(bulkWeight m false p.x) ≲ ε * p.A / √(bulkWeight m true p.x) := by
  simp only [bulkWeight, Bool.false_eq_true, ↓reduceIte]
  ugrow [weight_x p.x]

lemma cost_weaker {θ : Bool} (h : FarCost u m false n ε θ t) :
    FarCost u m true n ε θ t :=
  ⟨h.slice, h.bulk.mono fun p hp g => (hp g).trans (weaker m ε p)⟩

lemma data_weaker (h : EnergyData u m false n ε t) :
    EnergyData u m true n ε t :=
  ⟨cost_weaker h.bound, cost_weaker h.init, h.compactSlice,
    h.compactBulk.mono fun p hp g hx => (hp g hx).trans (weaker m ε p)⟩

lemma polar (z : ∀ [UIdx], d.zone.Loc) (hx : x z ≺ 1)
    (a b : Hy ℝ)
    (hu : Jet.ZCap z n false u (a / √(b / x z)))
    (hf : Jet.ZCap z n true (Jet.D d.thread u) (a / √(b * x z))) :
    (shape g).Polar K u z n (a / √b) := by
  have small : (a / √(b / x z)) * (1 * (a / √(b / x z))) ≺₀ (a / √b)^2 := by
    ugrow [hx, (weight_x z).1]
  have cancel : (a / √(b / x z)) * (a / √(b * x z)) ≲ (a / √b)^2 := by
    ugrow [(weight_x z).1]
  constructor
  · intro w hw
    rw [operator_eq]
    refine ((shape g).pairing _ _).trans_little ?_
    exact (Bound.mul_little (hu.val_Ys _ w hw) (hf.val_Ys _ w hw)).trans_bound cancel
  · intro j w v v' hw hv hv' _
    have hK : Jet.ZCap z n false (K (E := E) j) 1 :=
      Jet.Cap.const (Bound.const _)
    refine ((shape g).pairing_op _ _ _).trans_little ?_
    exact Bound.trans_little
      (Bound.mul (hu.val_Ys _ w hw)
        (Bound.mul (hK.val_Ys _ v hv) (hu.val_Ys _ v' hv'))) small

end Transport

/-! ## Final theorems -/

namespace Energy

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Energy estimate at infinity. With small polarized errors on the far
region, and negligible initial and compact-region costs, both full and
projected energy costs become negligible. -/
public theorem system
    {s : Shape E} {K : Option Axis → Jet d.zone (End E)} {u : Jet d.zone E}
    {t : d.Time} {l : Level} {n : ℕ} {ε : Hy ℝ}
    (hn : 0 < n) (hs : s.Good)
    (hu : EnergyData u (farWeight l) true n ε t)
    (hq : EnergyData (s.q u) (farWeight l) false n ε t)
    (hK : ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ≤ t.val) → x z ≺ 1 →
      ∀ i : Axis, Ev (s.Sym (K (some i) z)) ∧ ‖K (some i) z‖ ≺ 1)
    (herr : ∀ᶠ p in t.bulk.probes, x p.x ≺ 1 →
      s.Polar K u p.x n (ε * p.A / √(farWeight l p.x))) :
    FarCost u (farWeight l) true n ε true t ∧
    FarCost (s.q u) (farWeight l) false n ε true t := by
  obtain ⟨W, hW⟩ := admissible_far d s l
  refine improve hn hs hW hu hq ?_ herr
  intro z hz hx
  have h := hK z hz hx
  refine compatible hs hx (fun a => (h a).1) (h _).2 zero_lt_one ?_
  simp only [zero_smul, sub_zero]
  exact (h _).2

/-- Analogous result for transport, using the strong bulk cost. -/
public theorem transport
    {u : Jet d.zone E} {t : d.Time} {w : V 4 → ℝ} {n : ℕ} {ε : Hy ℝ}
    (hn : 0 < n) (hu : EnergyData u w false n ε t)
    (hw : ∃ l, w = transportWeight l ∨ w = deepWeight l)
    (herr : ∀ᶠ p in t.bulk.probes, x p.x ≺ 1 →
      Jet.ZCap p.x n true (Jet.D d.thread u) (ε * p.A / √(w p.x * x p.x))) :
    FarCost u w false n ε true t := by
  obtain ⟨g, hg, hp⟩ := Transport.symmetrizer (E := E)
  have hs := Transport.good g hg hp
  obtain ⟨W, hW⟩ : ∃ W : Jet d.zone ℝ, Admissible (Transport.shape g) w W := by
    rcases hw with ⟨l, rfl | rfl⟩
    · exact admissible_transport d _ l
    · exact admissible_deep d _ l rfl
  rw [← Transport.q g u]
  refine (improve hn hs hW (Transport.data_weaker hu)
    (by rwa [Transport.q])
    (fun z _ hx => Transport.compatible_thread g hs z hx) ?_).2
  filter_upwards [hu.bound.bulk, herr] with p hu herr
  intro hx
  exact Transport.polar g p.x hx _ _ (hu (by ugrow [hx])) (herr hx)

end Energy

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
