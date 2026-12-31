module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BasicsAndNominalTransport
import OAI.Analysis.AsymptoticField.Signature.Sig.Panel
import OAI.Analysis.AsymptoticField.Hyperfinite.SumAnalysis
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Metric Function

open Stitch

variable [Scale]

namespace Knot

/-- Pointwise tests for knots. -/
def panel : Sig.Panel Knot :=
  .prod (.field univ Payload) Height.panel

theorem same_iff (x y : Knot) : panel.same x y ↔ x = y := by
  simp [panel, Height.panel, Prod.ext_iff, funext_iff]

theorem plot_iff {f} : panel.plot f ↔ Plot f := by
  simp only [panel, Sig.Panel.prod_plot, Sig.Panel.field_plot, Height.plot_iff, Sig.Plot,
    mem_univ, true_implies]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.data, h.height⟩⟩

namespace Plot
variable {x y : 𝓡 → Knot}

theorem const (x : Knot) : Plot (fun _ => x) :=
  plot_iff.mp (panel.plot_const _)

theorem add (h : Plot x) (k : Plot y) : Plot (fun z => x z + y z) :=
  plot_iff.mp ((plot_iff.mpr h).add (plot_iff.mpr k))

theorem sub (h : Plot x) (k : Plot y) : Plot (fun z => x z - y z) :=
  plot_iff.mp ((plot_iff.mpr h).sub (plot_iff.mpr k))

end Plot

theorem small_iff {x : Knot} {A} : panel.small A x ↔
    (∀ t, ‖x.1 t‖ ≤ A) ∧ ∀ b t, ‖x.2 b t‖ ≤ A := by
  simp [panel, Height.panel]

section
variable {I J : Type} {I₀ J₀ : ℕ → Type} [Model I I₀] [Model J J₀]
  {U : Set I} {V : Set J}

namespace Bulk
variable {x y : I → Knot}

theorem congr (h : Bulk U x) (e : EqOn y x U) : Bulk U y :=
  ⟨h.data.congr (fun _ ht => by simp only [uncurry, e ht.1]),
    fun b => (h.height b).congr (fun _ ht => by simp only [uncurry, e ht.1])⟩

theorem along (h : Bulk U x) {i : J → I} (hi : NearlyInternalOn i V) (hm : MapsTo i V U) :
    Bulk V (x ∘ i) :=
  ⟨h.data.along hi hm, fun b => (h.height b).along hi hm⟩

theorem mono (h : Bulk U x) {V} (hle : V ⊆ U) : Bulk V x :=
  h.along .id (fun _ hi => hle hi)

theorem zero : Bulk U 0 :=
  ⟨NearlyInternalOn.const _, fun _ => NearlyInternalOn.const _⟩

theorem add (h : Bulk U x) (k : Bulk U y) : Bulk U (x + y) :=
  ⟨h.data.add k.data, fun b => (h.height b).add (k.height b)⟩

theorem sub (h : Bulk U x) (k : Bulk U y) : Bulk U (x - y) :=
  ⟨h.data.sub k.data, fun b => (h.height b).sub (k.height b)⟩

theorem smul (h : Bulk U x) (a : 𝓡) : Bulk U (a • x) :=
  ⟨(NearlyInternalOn.const a).smul h.data, fun b => (NearlyInternalOn.const a).smul (h.height b)⟩

theorem split {p : I → Prop} (hp : NearlyInternalOn p U) (h : Bulk {i | i ∈ U ∧ p i} x)
    (k : Bulk {i | i ∈ U ∧ ¬ p i} x) :
    Bulk U x := by
  have key {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] (g : Model.Germ Y)
      {f : I → X → Y}
      (h : Many {i | i ∈ U ∧ p i} f) (k : Many {i | i ∈ U ∧ ¬ p i} f) :
      Many U f :=
    (hp.comp NearlyInternalOn.id.fst (fun _ ht => ht.1)).split g
      (h.mono (fun _ hi => ⟨⟨hi.1.1, hi.2⟩, trivial⟩))
      (k.mono (fun _ hi => ⟨⟨hi.1.1, hi.2⟩, trivial⟩))
  exact ⟨key .mv h.data k.data, fun b => key .mv (h.height b) (k.height b)⟩

theorem limit {u : ℕ → I → Knot} (h : ∀ n, Bulk U (u n))
    (he : (Sig.Panel.family U (fun _ => panel)).unif u x) :
    Bulk U x := by
  refine ⟨niOn_of_tendstoUniformlyOn (fun n => (h n).data) ?_,
    fun b => niOn_of_tendstoUniformlyOn (fun n => (h n).height b) ?_⟩
  all_goals
    refine Sig.Panel.field_unif.mp fun ε hε => (he ε hε).mono fun _ hn i => ?_
    have hp := small_iff.mp (Sig.Panel.family_small.mp hn _ i.property.1)
  · exact hp.1 _
  · exact hp.2 _ _

end Bulk
end

section
variable [Params] {s : Shape} {R : ℝ} {x y : Knot}

namespace Disk

theorem zero : Disk s R 0 :=
  ⟨Data.Fits.zero _ (by trop) (by trop), Height.Fits.zero (norm_nonneg _) (by trop)⟩

theorem add (h : Disk s R x) (k : Disk s R y) : Disk s R (x + y) :=
  ⟨h.1.add k.1, h.2.add k.2⟩

theorem smul (h : Disk s R x) {a : 𝓡} (ha : ‖a‖ ≤ 1) : Disk s R (a • x) :=
  ⟨h.1.smul_of_le_one ha, (h.2.smul a).mono (norm_nonneg _) (by trop [ha])⟩

theorem small (h : Disk s R x) : panel.small 1 x := by
  rw [small_iff]
  exact ⟨fun t => (h.1.le t).trans (by trop [d_big]),
    fun b t => ((h.2 b).bound t).trans (by trop [d_big])⟩

theorem box [FarApart] (hs : s.Good) : panel.Box (Disk s R) :=
  ((Data.box hs (by trop) (by trop)).panel.prod
    (Height.Fits.box (norm_nonneg _) (by trop)))

theorem constant {I : Type} {I₀ : ℕ → Type} [Model I I₀] {U : Set I} (h : Disk s R x) :
    Bulk U (fun _ => x) :=
  ⟨Many.fixed h.1.reg.ni, fun b => Many.fixed (h.2 b).ni⟩

end Disk

theorem Fine.add (h : Fine s R x) (k : Disk s R y) : Fine s R (x + y) :=
  ⟨h.secure.add_err k.1, h.height.add k.2⟩

end
end Knot

/-! ## Summing at natural hyperindices -/

variable {S : Hyper (Finset ℕ)}

omit [Scale] in
theorem Many.atPoint {I X Y : Type} {I₀ X₀ Y₀ : ℕ → Type}
    [Model I I₀] [Model X X₀] [Model Y Y₀] {U : Set I} {f : I → X → Y}
    (h : Many U f) (x) :
    NearlyInternalOn (fun i => f i x) U :=
  h.diag .id (fun _ hi => hi) (.const _)

namespace Stitch

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

theorem disc_sum (h : S.card.Poly) (A : ℝ) {f : 𝓡 → Hyper ℕ → Y}
    (hn : ∀ z, ‖z‖ < 1 → NearlyInternalOn (f z) S.carrier)
    (hd : ∀ i ∈ S, Disc (fun z => f z i))
    (hb : ∀ z, ‖z‖ < 1 → ∀ i ∈ S, ‖f z i‖ ≤ A) :
    Disc (fun z => S.sum (f z)) :=
  (BDisc.hyperSum h (fun i hi => (hd i hi).bdisc (fun z hz => hb z hz i hi)) hn).disc

end Stitch

theorem Level.sum (h : S.card.Small) {m R A : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ A)
    {f : Hyper ℕ → AsymptoticVector2 → 𝓡} (hf : ∀ i ∈ S, Level m R A (f i)) (hn : Many S.carrier f) :
    Level m R A (fun x => S.sum (fun i => f i x)) where
  ni := NearlyInternalOn.hyperSum h.poly
    (hn.diag NearlyInternalOn.id.snd (fun _ ht => ht.2) NearlyInternalOn.id.fst)
  rig x _ hd hb :=
    disc_sum h.poly A (fun _ _ => hn.atPoint _) (fun i hi => (hf i hi).rig x hd hb)
      (fun _ _ i hi => (hf i hi).bound _)
  radial x y e := Hyper.sum_congr h.poly (fun i hi => (hf i hi).radial x y e)
  bound x := h.norm_sum_le (hn.atPoint x) ha (fun i hi => (hf i hi).bound x)
  osc x := by
    rw [← Hyper.sum_sub h.poly (hn.atPoint x) (hn.atPoint 0)]
    exact h.norm_sum_le ((hn.atPoint x).sub (hn.atPoint 0)) (mul_nonneg hm ha)
      (fun i hi => (hf i hi).osc x)

namespace Knot

/-- Hyperfinite sum pointwise (in a jointly NI family). -/
def sum (S : Hyper (Finset ℕ)) (x : Hyper ℕ → Knot) : Knot :=
  (fun t => S.sum (fun i => (x i).1 t),
    fun b t => S.sum (fun i => (x i).2 b t))

variable {x y : Hyper ℕ → Knot}

theorem sum_sub (h : S.card.Poly) (hx : Bulk S.carrier x) (hy : Bulk S.carrier y) :
    sum S (x - y) = sum S x - sum S y :=
  Prod.ext
    (funext fun t => Hyper.sum_sub h (hx.data.atPoint t) (hy.data.atPoint t))
    (funext fun b => funext fun t =>
      Hyper.sum_sub h ((hx.height b).atPoint t) ((hy.height b).atPoint t))

theorem sum_smul (h : S.card.Poly) (hx : Bulk S.carrier x) (a : 𝓡) :
    sum S (a • x) = a • sum S x :=
  Prod.ext (funext fun t => Hyper.sum_smul h (hx.data.atPoint t) a)
    (funext fun b => funext fun t => Hyper.sum_smul h ((hx.height b).atPoint t) a)

theorem spike_data (h : S.card.Poly) {k} (hk : k ∈ S)
    (hx : ∀ i ∈ S, i ≠ k → (x i).1 = 0) :
    (sum S x).1 = (x k).1 := by
  funext t
  exact Hyper.sum_eq_single h hk (fun i hi e => congrFun (hx i hi e) t)

theorem sum_spike (h : S.card.Poly) {k} (hk : k ∈ S)
    (hx : ∀ i ∈ S, i ≠ k → x i = 0) :
    sum S x = x k := by
  refine Prod.ext (spike_data h hk (fun i hi e => by rw [hx i hi e]; rfl)) ?_
  funext b t
  exact Hyper.sum_eq_single h hk (fun i hi e => by rw [hx i hi e]; rfl)

theorem sum_nom (h : S.card.Poly) (hx : Bulk S.carrier x) (c : Course) (i : Hyper ℕ) :
    sum S (c.nom i ∘ x) = c.nom i (sum S x) := by
  refine Prod.ext rfl ?_
  funext b t
  exact Hyper.sum_smul h ((hx.height b).atPoint _) _

theorem disk_sum [Params] [FarApart] (h : S.card.Small)
    {s : Shape} (hs : s.Good) {R} (hx : ∀ i ∈ S, Disk s R (x i)) (hn : Bulk S.carrier x) :
    Disk s R (sum S x) :=
  ⟨Data.hyperSum hs (by trop) (by trop) h (fun i hi => (hx i hi).1) hn.data,
    fun b => Level.sum h (norm_nonneg _) (by trop) (fun i hi => (hx i hi).2 b) (hn.height b)⟩

theorem plot_sum (h : S.card.Poly) {x : 𝓡 → Hyper ℕ → Knot} {A : ℝ}
    (hn : ∀ z, ‖z‖ < 1 → Bulk S.carrier (x z))
    (hb : ∀ z, ‖z‖ < 1 → ∀ i ∈ S, panel.small A (x z i))
    (hp : ∀ i ∈ S, Plot (fun z => x z i)) :
    Plot (fun z => sum S (x z)) where
  data t := disc_sum h A (fun z hz => (hn z hz).data.atPoint t)
    (fun i hi => (hp i hi).data t) (fun z hz i hi => (small_iff.mp (hb z hz i hi)).1 t)
  height b t := disc_sum h A (fun z hz => ((hn z hz).height b).atPoint t)
    (fun i hi => (hp i hi).height b t) (fun z hz i hi => (small_iff.mp (hb z hz i hi)).2 b t)

theorem bulk_sum {I : Type} {I₀ : ℕ → Type} [Model I I₀] {U : Set I} (h : S.card.Poly)
    {x : I → Hyper ℕ → Knot} (hx : Bulk (U ×ˢ S.carrier) (uncurry x)) :
    Bulk U (fun i => sum S (x i)) where
  data := NearlyInternalOn.hyperSum h
    (hx.data.diag (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
    (fun _ ht => ⟨ht.1.1, ht.2⟩) NearlyInternalOn.id.fst.snd)
  height b := NearlyInternalOn.hyperSum h
    ((hx.height b).diag (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
    (fun _ ht => ⟨ht.1.1, ht.2⟩) NearlyInternalOn.id.fst.snd)

end Knot

/-! ## Linear model essentials -/

namespace Course

theorem nom_set (c : Course) (i) (d) :
    c.nom i (d, 0) = (c.pass i (i + 1) d, 0) := by
  refine Prod.ext rfl ?_
  funext b t
  exact mul_zero _

theorem nom_add (c : Course) (i) (x y) :
    c.nom i (x + y) = c.nom i x + c.nom i y := by
  refine Prod.ext rfl ?_
  funext b t
  exact mul_add _ _ _

theorem nom_plot {c : Course} {i} {x} (hx : Knot.Plot x) :
    Knot.Plot (fun z => c.nom i (x z)) :=
  ⟨pass_plot hx.data, lift_plot hx.height⟩

namespace Good

variable [Params] {c : Course} {i j k : Hyper ℕ}

theorem lift_refl (h : c.Good) (hi : i ≤ c.n) (u) :
    c.lift i i u = u := by
  funext b t
  rw [lift, h.seg.q_refl hi, h.seg.p_refl hi, one_mul]; rfl

theorem lift_trans (h : c.Good) (a : i ≤ j) (b : j ≤ k) (hk : k ≤ c.n) (u) :
    c.lift j k (c.lift i j u) = c.lift i k u := by
  funext p t
  rw [lift, lift, lift, h.seg.q_trans a b hk, h.seg.p_trans a b hk, mul_assoc]

theorem pass_refl (h : c.Good) (hi : i ≤ c.n) (d) :
    c.pass i i d = d := by
  funext t
  have e := (h.seg.maps le_rfl hi).left t
  rw [h.seg.f_refl hi] at e
  exact congrArg d e

/-- Nominal data transfer composes on supported data. -/
theorem pass_trans (h : c.Good) (a : i ≤ j) (b : j ≤ k) (hk : k ≤ c.n)
    {A B d} (hd : Data.Fits (c.s i) A B d) :
    c.pass j k (c.pass i j d) = c.pass i k d := by
  funext t
  change d _ = d _
  by_cases m : (c.s k).mark t
  · rw [h.shape.back_trans a b hk m]
  refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
  all_goals by_contra ne; apply m
  · exact ((h.shape.transfer b hk).mark _).mp
      (((h.shape.transfer a (b.trans hk)).mark _).mp (hd.support _ ne))
  · exact ((h.shape.transfer (a.trans b) hk).mark _).mp (hd.support _ ne)

theorem nom_bulk {I : Type} {I₀ : ℕ → Type} [Model I I₀] {U : Set I}
    (h : c.Good) {i : I → Hyper ℕ} (hi : NearlyInternalOn i U) {x} (hx : Knot.Bulk U x) :
    Knot.Bulk U (fun t => c.nom (i t) (x t)) := by
  have hn : NearlyInternalOn (fun t => i t + 1) U := NearlyInternalOn.hgmap₂ (· + ·) hi (.const _)
  exact ⟨h.many_pass hi hn hx.data, h.bulk_lift hi hn hx.height⟩

theorem m_anti (h : c.Good) (a : i ≤ j) (hj : j ≤ c.n) :
    ‖(c.s j).m‖ ≤ ‖(c.s i).m‖ := by
  rw [h.shape.m hj, h.shape.m (a.trans hj)]
  exact (h.seg.maps a hj).m_le

theorem m_ne (h : c.Good) (hi : i ≤ c.n) : (c.s i).m ≠ 0 :=
  norm_pos_iff.mp (m_pos (h.node hi))

theorem m_start (h : c.Good) : (c.s 0).m = 1 :=
  (h.shape.m (Hyper.zero_le_nat _)).trans h.seg.start

end Good

/-! ## Whole-array disk

For a perturbed solve, the initial perturbation must be very small to
pay for unstable growth in the vertical stretch. To accommodate it,
we use time-dependent weights, allowing the perturbation to grow like
m⁻³. For both main solves, the disk is unweighted.

`backward` (β) means prescribing *terminal* guide heights, in the
main vertical solve.
-/

/-- Array of knots for all nodes. -/
abbrev Line := Hyper ℕ → Knot

/-- Array tests, node by node. -/
def panel (c : Course) : Sig.Panel Line :=
  .family c.nodes (fun _ => Knot.panel)

theorem plot_iff (c : Course) (f) :
    c.panel.plot f ↔ ∀ i, i ≤ c.n → Knot.Plot (fun z => f z i) := by
  simp [panel, Knot.plot_iff, nodes]

variable [Params]

/-- Weight (scale factor for disk) depending on solve direction and node. -/
def wt (c : Course) (backward : Bool) (i : Hyper ℕ) : 𝓡 :=
  if backward = c.up then 1 else ds (-378) / (c.s i).m ^ 3

/-- Single-node disk with weight. -/
abbrev Local (c : Course) (β : Bool) (R : ℝ) (i) (x : Knot) :=
  Knot.Disk (c.s i) R ((c.wt β i)⁻¹ • x)

/-- Whole-array disk of impulses: joint near-internality and nodewise weighted bounds. -/
structure Whole (c : Course) (β : Bool) (R : ℝ) (x : Line) : Prop where
  bulk : Knot.Bulk c.nodes x
  node : ∀ ⦃i⦄, i ≤ c.n → c.Local β R i (x i)

/-- Valid course, solve direction (height backward only allowed in vertical), and rate. -/
structure Mode (c : Course) (β : Bool) (R : ℝ) : Prop extends c.Good where
  up : β = true → c.up = true
  rate : HRate R

namespace Mode

variable {c : Course} {β : Bool} {R : ℝ} (h : c.Mode β R) {i j : Hyper ℕ}
include h

theorem wt_pos (hi : i ≤ c.n) : 0 < ‖c.wt β i‖ := by
  rw [wt]; split
  · simp
  · trop [m_pos (h.node hi)]

theorem wt_ne (hi : i ≤ c.n) : c.wt β i ≠ 0 :=
  norm_pos_iff.mp (h.wt_pos hi)

theorem wt_le (hi : i ≤ c.n) : ‖c.wt β i‖ ≤ 1 := by
  rw [wt]; split
  · simp
  · rw [h.shape.m hi]
    trop [h.seg.m_ge hi, d_big]

theorem wt_next (hi : i < c.n) : ‖c.wt β (i + 1)‖ = ‖c.wt β i‖ := by
  rw [wt, wt]; split
  · rfl
  · simp only [norm_div, norm_pow, h.m_next hi]

theorem wt_mono (a : i ≤ j) (hj : j ≤ c.n) : ‖c.wt β i‖ ≤ ‖c.wt β j‖ := by
  rw [wt, wt]; split
  · exact le_rfl
  · trop [h.m_anti a hj, m_pos (h.node hj)]

theorem disk (hi : i ≤ c.n) {x} (hx : c.Local β R i x) : Knot.Disk (c.s i) R x :=
  smul_inv_smul₀ (h.wt_ne hi) x ▸ hx.smul (h.wt_le hi)

theorem box [FarApart] : c.panel.Box (c.Whole β R) where
  zero := ⟨.zero, fun _ _ => by simpa [Local] using Knot.Disk.zero⟩
  add _ _ hx hy := ⟨hx.bulk.add hy.bulk, fun _ hi => by
    rw [Local, Pi.add_apply, smul_add]
    exact (hx.node hi).add (hy.node hi)⟩
  smul _ _ ha hx := ⟨hx.bulk.smul _, fun _ hi => by
    rw [Local, Pi.smul_apply, smul_comm]
    exact (hx.node hi).smul ha⟩
  bound := ⟨1, fun _ hx => Sig.Panel.family_small.mpr fun _ hi =>
    (h.disk hi (hx.node hi)).small⟩
  closed _ _ hu he := ⟨Knot.Bulk.limit (fun n => (hu n).bulk) he, fun _ hi =>
    (Knot.Disk.box (h.node hi)).closed (fun n => (hu n).node hi) ((he.eval hi).smul _)⟩

end Mode
end Course

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
