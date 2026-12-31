module

public import OAI.MathematicalPhysics.NewtonianGravity.One.WorkSpec
public import OAI.MathematicalPhysics.NewtonianGravity.ChartMap
public import OAI.MathematicalPhysics.NewtonianGravity.One.ResetTame
public import OAI.MathematicalPhysics.NewtonianGravity.One.GeometryOps
public import OAI.MathematicalPhysics.NewtonianGravity.One.Inverse
import OAI.MathematicalPhysics.NewtonianGravity.One.Weight
import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge.ChartAPI
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import OAI.MathematicalPhysics.NewtonianGravity.Invariants

/-!
# Regularity of the seat base

Near a seat center the change of variables from (angular level,
seat) to actual processor base is locally bianalytic and tame,
including the explicit inverse. Indeed it is built from the
exterior shape chart of `Layout` and the internal spinor change.
The exterior angular correction in the latter is a shear of size
$1/L$ in moderate smooth units.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One
open Filter Problem Seating
open scoped Topology FastNormed FastBox FastBoxCLM

set_option maxSynthPendingDepth 3

-- Avoid costly unfolding of coordinate operations in defeq.
attribute [local irreducible] makeY readGr readXi Y.angular Spinor.J Spinor.mul Spinor.cayley

/-! ### Small analytic wrappers -/

public section

namespace Problem.Seating

/-- Analytic at centers and tame through order three. -/
structure Neat {E F α : Type} [FastBox E] [FastBox F] (l : Filter α)
    (s : α → ℝ) (x : α → E) (f : α → E → F) : Prop where
  tame : Tame 3 l s x f
  analytic : ∀ᶠ i in l, AnalyticAt ℝ (f i) (x i)

end Problem.Seating
end

namespace Problem.Seating.Neat
variable {E F G α : Type} [FastBox E] [FastBox F] [FastBox G]
  {l : Filter α} {s : α → ℝ} {x : α → E} {f : α → E → F}

@[elab_without_expected_type]
lemma ident (h : Moderate l s x) : Neat l s x (fun _ => id) :=
  ⟨Tame.id h, Eventually.of_forall fun _ => analyticAt_id⟩

@[elab_without_expected_type]
lemma const {y : α → F} (h : Moderate l s y) : Neat l s x (fun i _ => y i) :=
  ⟨Tame.const h, Eventually.of_forall fun _ => analyticAt_const⟩

variable (h : Neat l s x f)
include h

@[elab_without_expected_type]
lemma prod {g : α → E → G} (k : Neat l s x g) :
    Neat l s x (fun i z => (f i z, g i z)) :=
  ⟨h.tame.prod k.tame, (h.analytic.and k.analytic).mono fun _ hz => hz.1.prod hz.2⟩

@[elab_without_expected_type]
lemma add {g : α → E → F} (k : Neat l s x g) :
    Neat l s x (fun i z => f i z + g i z) :=
  ⟨h.tame.add k.tame, (h.analytic.and k.analytic).mono fun _ hz => hz.1.fun_add hz.2⟩

@[elab_without_expected_type]
lemma sub {g : α → E → F} (k : Neat l s x g) :
    Neat l s x (fun i z => f i z - g i z) :=
  ⟨h.tame.sub k.tame, (h.analytic.and k.analytic).mono fun _ hz => hz.1.fun_sub hz.2⟩

@[elab_without_expected_type]
lemma trans {g : α → F → G} (k : Neat l s (fun i => f i (x i)) g) :
    Neat l s x (fun i z => g i (f i z)) :=
  ⟨h.tame.trans k.tame, (h.analytic.and k.analytic).mono fun _ hz => hz.2.fun_comp hz.1⟩

@[elab_without_expected_type]
lemma scale {b : α → ℝ} (k : Moderate l s b) :
    Neat l s x (fun i z => b i • f i z) :=
  ⟨(Tame.const k).smul h.tame, h.analytic.mono fun _ hz => analyticAt_const.fun_smul hz⟩

@[elab_without_expected_type]
lemma map {g : α → E → F →L[ℝ] G} (k : Neat l s x g) :
    Neat l s x (fun i z => g i z (f i z)) :=
  ⟨k.tame.clm_apply h.tame,
    (h.analytic.and k.analytic).mono fun _ hz => AnalyticAt.ngClmApply hz.2 hz.1⟩

omit h
@[elab_without_expected_type]
lemma fst {g : α → E → F × G} (k : Neat l s x g) :
    Neat l s x (fun i z => (g i z).1) :=
  ⟨k.tame.fst, k.analytic.mono fun _ hz => AnalyticAt.ngFst hz⟩

@[elab_without_expected_type]
lemma snd {g : α → E → F × G} (k : Neat l s x g) :
    Neat l s x (fun i z => (g i z).2) :=
  ⟨k.tame.snd, k.analytic.mono fun _ hz => AnalyticAt.ngSnd hz⟩

open Spinor in
@[elab_without_expected_type]
lemma momentum {d : ℕ} {w : α → E → Spinor d} (k : Neat l s x w)
    (hd : d = 2 ∨ d = 3) :
    Neat l s x (fun i z => (w i z).J) := by
  refine ⟨?_, k.analytic.mono fun _ hz => (analyticAt_J hd _).fun_comp hz⟩
  simp only [J_eq hd]
  have t := k.tame
  exact (Tame.const (Moderate.const (4⁻¹ : ℝ))).smul
    (((t.clm halfTurnGen).bilin mul (t.clm bar)).clm im)

end Problem.Seating.Neat

@[expose] public def Gr.liftOp {d} (g : Gr d) : Spinor d →L[ℝ] Spinor d :=
  (Real.sqrt g.sigma)⁻¹ • Spinor.mul (Spinor.cayley g.rot)

public lemma Gr.analyticAt_liftOp {d} (hd : d = 2 ∨ d = 3) {g : Gr d} (hg : 0 < g.sigma) :
    AnalyticAt ℝ liftOp g := by
  have u : AnalyticAt ℝ sigma g := AnalyticAt.ngFst analyticAt_snd
  have c := (Spinor.analyticAt_cayley hd _).fun_comp_of_eq
    (show AnalyticAt ℝ rot g from analyticAt_fst) rfl
  have t := ((AnalyticAt.ngSqrt u hg.ne').fun_inv (Real.sqrt_pos.mpr hg).ne').fun_smul
    (AnalyticAt.ngClm c Spinor.mul)
  exact t

namespace Problem.Seating

lemma groupNeat {d} {F α : Type} [FastBox F] {l : Filter α} {s : α → ℝ}
    {g g' : α → Gr d} {f : Gr d → F}
    (hg : ∀ᶠ i in l, g i ∈ Gr.box d) (h : Tiny l s (fun i => g' i - g i))
    (hf : ∀ ⦃z : Gr d⦄, 0 < z.sigma → AnalyticAt ℝ f z) :
    Neat l s g' (fun _ => f) :=
  ⟨(Tame.of_compact (Gr.isCompact_box d) hg
      (fun _ hz => (hf (Gr.positive_of_mem_box hz).sigma).contDiffAt)).move h,
   ((Gauge.room_box hg).near h).pos.mono fun _ hz => hf hz.sigma⟩

end Problem.Seating

/-! ### The shear and the inverse identity -/

namespace Enc
open OAI.MathematicalPhysics.NewtonianGravity.One.Gauge

variable {D : Three.Dim} (r : Enc D)

/-- Gauge coordinates sent to the exterior chart. -/
@[expose] public def key (x : Biv D.d × Seat D.p D.d) : GaugeCoord D.p D.d :=
  (r.extAng x.1 x.2, x.2.1)

/-- Decode exterior part unflipped. -/
def exterior (b : D.Base) : GaugeCoord D.p D.d :=
  decode r.y₀ (r.sign • b.1)

lemma unbase_eq (hL : r.L ≠ 0) (hs : r.sign * r.sign = 1) :
    r.unbase = fun b =>
      let k := r.exterior b
      (k.1 + r.L⁻¹ • b.2.J, k.2, k.2.1.resetSpinor b.2 - r.w₀) := by
  funext b
  refine Prod.ext ?_ rfl
  change r.L⁻¹ • D.J _ b = Y.angular (r.sign • b.1) + _
  rw [← Y.scale_same, Y.angular_scale, hs, one_smul, Three.Dim.J, smul_add,
    smul_inv_smul₀ (inv_ne_zero hL)]

lemma beta_lt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E} (h : ‖v‖ < ‖u‖) :
    ‖v‖ < ‖-(u+v) - u‖ := by
  rw [sub_eq_add_neg, ← neg_add, norm_neg]
  have t : (2 : ℝ) * ‖u‖ ≤ ‖u+v+u‖ + ‖v‖ := by
    rw [← Real.norm_of_nonneg zero_lt_two.le, ← norm_smul, two_smul, add_right_comm u v]
    exact norm_le_add_norm_add _ _
  rw [two_mul] at t
  exact lt_of_add_lt_add_right ((add_lt_add h h).trans_le t)

lemma authentic_of {a : Biv D.d} {c : Seat D.p D.d}
    (hL : r.L ≠ 0) (hs : r.sign * r.sign = 1)
    (hd : r.exterior (r.base a c) = r.key (a, c))
    (hc : 0 < c.gr.sigma) (hb : ‖c.beta‖ < ‖r.w₀‖) :
    r.Authentic a c := by
  have hw := r.resetSpinor_w hc
  have hu : r.unbase (r.base a c) = (a, c) := by
    simp only [r.unbase_eq hL hs, hd]
    refine Prod.ext (sub_add_cancel _ _) (Prod.ext rfl ?_)
    change c.gr.resetSpinor (r.w c) - _ = _
    rw [hw, add_sub_cancel_left]
  refine ⟨hu, ?_⟩
  rw [show r.unseat (r.base a c) = c from congrArg Prod.snd hu]
  change _ < ‖(r.exterior (r.base a c)).2.1.resetSpinor (-(r.w c)) - r.w₀‖
  rw [hd, map_neg]
  change _ < ‖-(c.gr.resetSpinor (r.w c)) - r.w₀‖
  rw [hw]
  exact beta_lt hb

end Enc

namespace Problem.Seating

public section

/-! ### Input estimates -/

/-- Geometry inputs for base regularity. -/
structure Rooted (P : Problem) : Prop where
  layout : P.Layouts
  mark ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q : α → P.Query⦄ ⦃p g⦄ :
    Batch l q p g →
    InCompact l (fun i => (q i).o) (fun i => ((q i).enc (p i)).w₀) {w | w ≠ 0}

lemma sign_alts {P : Problem} (q : P.Query) : q.sign = 1 ∨ q.sign = -1 := by
  rw [Query.sign]
  cases q.flip
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma sign_self {P : Problem} (q : P.Query) : q.sign * q.sign = 1 := by
  rcases sign_alts q with h|h
  · rw [h, one_mul]
  · rw [h, neg_mul_neg, one_mul]

lemma tiny_lam (P : Problem) : Tiny P.queries Query.a (fun q => q.L⁻¹) := by
  simpa only [Real.rpow_neg_one] using P.tiny_neg zero_lt_one

end

variable {P : Problem} {α : Type} {l : Filter α} {q : α → P.Query} {p : α → Panel P.D}
  {g : α → Gr P.D.d} {e : α → ℝ} {a : α → Biv P.D.d} {c : α → Seat P.D.p P.D.d}

local notation "A" => fun i => Query.a (q i)
local notation "L" => fun i => Query.L (q i)
local notation "r" => fun i => Query.enc (q i) (p i)
local notation "c₀" => fun i => Seat.center P.D.p (g i)

public lemma Batch.center (h : Batch l q p g) :
    Visit l q p g (fun _ => 0) (fun _ => 0) c₀ :=
  ⟨h, Tiny.zero, Tiny.zero, by simp only [sub_self]; exact Tiny.zero⟩

namespace Visit
variable (v : Visit l q p g e a c)
include v

public lemma reindex {β : Type} {l' : Filter β} {f : β → α} (hf : Tendsto f l' l) :
    Visit l' (fun i => q (f i)) (fun i => p (f i)) (fun i => g (f i))
      (fun i => e (f i)) (fun i => a (f i)) (fun i => c (f i)) :=
  ⟨⟨v.query.comp hf, hf.eventually v.panel, hf.eventually v.box⟩,
   v.energy.comp_tendsto hf, v.angular.comp_tendsto hf, v.seat.comp_tendsto hf⟩

public lemma move {e' : α → ℝ} {a' : α → Biv P.D.d} {c' : α → Seat P.D.p P.D.d}
    (he : Tiny l A (fun i => e' i - e i))
    (ha : Tiny l A (fun i => a' i - a i))
    (hc : Tiny l A (fun i => c' i - c i)) :
    Visit l q p g e' a' c' :=
  ⟨v.toBatch, (he.add v.energy).congr (.of_forall fun _ => sub_add_cancel ..),
   (ha.add v.angular).congr (.of_forall fun _ => sub_add_cancel ..), hc.trans v.seat⟩

public lemma tiny_beta : Tiny l A (fun i => (c i).beta) :=
  v.seat.snd.congr (.of_forall fun _ => sub_zero _)

public lemma seat_moderate : Moderate l A c :=
  let m := (Gauge.room_box (a := A) v.box).mod
  have h : Moderate l A c₀ := (m.prod (Moderate.const 0)).prod (Moderate.const 0)
  (v.seat.moderate.add h).congr (.of_forall fun _ => sub_add_cancel ..)

public lemma lam : Tiny l A (fun i => (L i)⁻¹) :=
  (tiny_lam P).comp_tendsto v.query

public lemma above : Above l (fun i => (q i).o) A :=
  P.above_a.comp_tendsto v.query

end Visit

public lemma moderate_sign : Moderate l A (fun i => (q i).sign) :=
  Moderate.of_bounded 1 (.of_forall fun i => by
    rcases sign_alts (q i) with h|h
    · rw [h, norm_one]
    · rw [h, norm_neg, norm_one])

local notation "xc" => fun i => (a i, c i)
local notation "ys" => fun i => Query.y (q i)
local notation "base" => fun i => Function.uncurry (Enc.base (r i))

lemma Visit.identity (v : Visit l q p g e a c) : Neat l A xc (fun _ => id) :=
  Neat.ident (v.angular.moderate.prod v.seat_moderate)

namespace Rooted

variable (h : Rooted P) (v : Visit l q p g e a c)
include h v

public lemma mark_unit : ModUnit l A (fun i => (r i).w₀) :=
  (OuterUnit.of_lim (h.mark v.toBatch).fibers).modUnit v.above

public lemma neat_spin : Neat l A c (fun i => (r i).w) := by
  have i := Neat.ident v.seat_moderate
  have m := i.fst.fst.trans (groupNeat v.box v.group
    (fun _ hz => Gr.analyticAt_liftOp P.D.hd hz))
  have t := ((Neat.const (h.mark_unit v).1).add i.snd).map m
  exact t

lemma spin : Neat l A xc (fun i z => (r i).w z.2) :=
  v.identity.snd.trans (h.neat_spin v)

lemma key : Neat l A xc (fun i => (r i).key) := by
  have m := ((h.spin v).momentum P.D.hd).scale v.lam.moderate
  have t := (v.identity.fst.sub m).prod v.identity.snd.fst
  exact t

public lemma tiny_key :
    Tiny l A (fun i => (r i).key (xc i) - Gauge.center P.D.p (g i)) := by
  have m := ((h.spin v).momentum P.D.hd).tame.moderate
  have ta := v.angular.sub (v.lam.smul m)
  exact (ta.congr (.of_forall fun _ => (sub_zero _).symm)).prod v.seat.fst

public lemma fit : Gauge.Fit l A ys := h.layout.fit.reindex v.query

lemma patch : Gauge.Patch l A ys g := (h.fit v).patch v.box

public lemma neat_y : Neat l A xc (fun i => Function.uncurry (r i).y) :=
  (h.key v).trans
    ⟨((h.patch v).tame_encode 3).move (h.tiny_key v),
     (h.patch v).analytic_encode (h.tiny_key v)⟩

public lemma tiny_y :
    Tiny l A (fun i => (r i).y (a i) (c i) - (g i).act (ys i)) :=
  (((h.patch v).tame_encode 1).tiny (h.tiny_key v)).congr
    ((h.patch v).encode_center.mono fun _ hz => congrArg (_ - ·) hz)

public lemma neat_base : Neat l A xc base := by
  have t := ((h.neat_y v).scale moderate_sign).prod (h.spin v)
  exact t

omit v in
/-- Difference from the chart with no internal angular correction.
Use one more derivative on the chart to preserve the full error weight. -/
public lemma err (s : Batch l q p g) :
    Tame 3 l A (fun i => (0, c₀ i)) (fun i x =>
      (r i).y x.1 x.2 - makeY (ys i) x.2.xi x.2.gr x.1) (fun i => (L i)⁻¹) := by
  have i := s.center.identity.tame
  have m := ((h.spin s.center).momentum P.D.hd).tame
  have e := ((Tame.const_weight (ModLe.refl l A (fun i => (L i)⁻¹))).smul m).neg
  have d : Tame 3 l A (fun i => (0, c₀ i))
      (fun i x => (r i).key x - (x.1, x.2.1)) (fun i => (L i)⁻¹) := by
    simp only [Enc.key, Enc.extAng, Prod.mk_sub_mk, sub_self, sub_sub_cancel_left]
    exact e.prod Tame.zero
  have t := (i.fst.prod i.snd.fst).trans_sub
    ((h.patch s.center).tame_encode 4) (p := fun i => (r i).key) d s.center.lam
  exact t

public lemma decode :
    ∀ᶠ i in l, Gauge.decode (ys i) ((r i).y (a i) (c i)) = (r i).key (xc i) :=
  have t := (h.patch v).decode_encode (h.tiny_key v)
  t

/-! ### Inversion -/

local notation "b₀" => fun i => Enc.base (r i) (a i) (c i)

omit h v in
lemma unflip (i) :
    (q i).sign • (b₀ i).1 = (r i).y (a i) (c i) :=
  (smul_smul _ (q i).sign _).trans (by rw [sign_self, one_smul])

lemma decodeBase :
    ∀ᶠ i in l, (r i).exterior (b₀ i) = (r i).key (xc i) :=
  (h.decode v).mono fun i hd =>
    (congrArg (Gauge.decode (ys i)) (unflip i)).trans hd

public lemma authentic :
    ∀ᶠ i in l, (r i).Authentic (a i) (c i) := by
  have ht : ∀ᶠ i in l, ‖(c i).beta‖ < ‖(r i).w₀‖ := by
    growth [h.mark_unit v, v.tiny_beta]
  filter_upwards [h.decodeBase v, v.sigma_pos, ht] with i hd hc hb
  exact (r i).authentic_of (q i).L_pos.ne' (sign_self _) hd hc hb

lemma target : Neat l A b₀ (fun _ => id) := Neat.ident (h.neat_base v).tame.moderate

lemma read : Neat l A b₀ (fun i => (r i).exterior) := by
  have d : Tiny l A (fun i => (q i).sign • (b₀ i).1 - (g i).act (ys i)) := by
    simp only [unflip]
    exact h.tiny_y v
  have t := ((h.target v).fst.scale moderate_sign).trans
    (g := fun i => Gauge.decode (ys i))
    ⟨((h.patch v).tame_decode 3).move d, (h.patch v).analytic_decode d⟩
  exact t

/-- Inverse estimates. Evaluate the angular correction after decoding the
exterior, and use this same decoding for the seat variables in `unseat`. -/
lemma neat_unbase : Neat l A b₀ (fun i => (r i).unbase) := by
  have k := h.read v
  have w := (h.target v).snd
  have ang := k.fst.add ((w.momentum P.D.hd).scale v.lam.moderate)
  have tg : Tiny l A (fun i => ((r i).exterior (b₀ i)).2.1 - g i) :=
    v.group.congr ((h.decodeBase v).mono fun i hd => congrArg (fun t => t.2.1 - g i) hd.symm)
  have rot := k.snd.fst.trans (groupNeat v.box tg
    (fun _ hs => Gr.analyticAt_resetSpinor P.D.hd hs))
  have beta := (w.map rot).sub (Neat.const (h.mark_unit v).1)
  have t := ang.prod (k.snd.prod beta)
  rw [funext (fun i => (r i).unbase_eq (q i).L_pos.ne' (sign_self _))]
  exact t

omit h in
public lemma visit_base :
    Visit (micro l A xc) (fun z => q z.1) (fun z => p z.1) (fun z => g z.1)
      (fun z => e z.1) (fun z => z.2.1) (fun z => z.2.2) :=
  have d := tiny_micro (l := l) (a := A) (f := xc)
  (v.reindex micro_fst).move (by simp only [sub_self]; exact Tiny.zero) d.fst d.snd

lemma left :
    ∀ᶠ z in micro l A xc, (r z.1).unbase (base z.1 z.2) = z.2 :=
  (h.authentic (visit_base v)).mono fun _ hz => hz.unbase

omit h v in
open Module in
lemma dim :
    finrank ℝ (Biv P.D.d × Seat P.D.p P.D.d) = finrank ℝ (Desk P.D.p P.D.d) := by
  rw [finrank_prod, finrank_prod, ← add_assoc, ← finrank_prod,
    Gauge.finrank_coord P.hp P.D.hd, ← finrank_prod]

/-- Equal dimensions and a tame left inverse on the microscopic tube
now give a tame isomorphism (and similarly, right inverse). -/
public lemma iso : TameIso 3 l A xc base :=
  have t := (h.neat_base v).tame.iso_of_left_inv ((h.neat_unbase v).tame.of_le (by decide))
    dim (h.left v)
  t

lemma right :
    ∀ᶠ z in micro l A b₀, base z.1 ((r z.1).unbase z.2) = z.2 :=
  have t := (h.neat_base v).tame.right_inv_of_left_inv ((h.neat_unbase v).tame.of_le (by decide))
    dim (h.left v)
  t

/-- Full base regularity. -/
public lemma regular :
    ∀ᶠ i in l, BiAnalyticAt (base i) (r i).unbase (xc i) := by
  have lft := tendsto_micro_self.eventually (eventually_micro_nhds (h.left v))
  have rgt := tendsto_micro_self.eventually (eventually_micro_nhds (h.right v))
  filter_upwards [(h.neat_base v).analytic, (h.neat_unbase v).analytic, lft, rgt]
    with i hf hg h1 h2
  exact ⟨hf, hg, h1, h2⟩

/-- Even tinier shifts (encounter length scale). -/
public lemma shift {b : α → P.D.Base} (hb : Tiny l L (fun i => b i - b₀ i)) :
    Tiny l L (fun i => (r i).unbase (b i) - xc i) ∧
    ∀ᶠ i in l, base i ((r i).unbase (b i)) = b i := by
  have s : Subscale l A L := P.sep_a_L.subscale.comp_tendsto v.query
  have t := hb.scale s
  have d := ((h.neat_unbase v).tame.scale s).tiny hb
  exact ⟨d.congr ((h.authentic v).mono fun _ hi => congrArg (_ - ·) hi.unbase),
    t.along_micro.eventually (h.right v)⟩

end Rooted

public lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.One.Problem.GoodInput.rooted (h :
    P.GoodInput)
    (geom : P.Layouts) : Rooted P :=
  ⟨geom, fun _ _ _ _ _ ht => (h.tame ht).w₀⟩

end Problem.Seating
end OAI.MathematicalPhysics.NewtonianGravity.One
