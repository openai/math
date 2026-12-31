module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox.Meter
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Handshake.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Redeem
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Setting for day shots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

open Lightbox

abbrev till (d : Day S x) (p) (a : d.feasible p) :=
  (d.slipbook p a).till

lemma Ready.rated [Teller.AngleLaw] (u : d.Ready p) (a : d.feasible p) :
    (d.till p a).Valid d.stroke := by
  obtain ⟨-,_,_,g⟩ := u
  have e := g.valid .direct
  rw [← g.dim,g.sends.passbook] at e
  exact e.valid

variable [Teller.DepositLaw]

lemma Ready.richStroke (u : d.Ready p) : (d.tester p).Rich d.stroke := by
  obtain ⟨-,_,_,g⟩ := u
  have r := g.served.polished.rich
  rw [← g.dim] at r
  exact r

variable [ReliefAPI]

private theorem handshake (u : d.Ready p) :
    d.Q.Handshake (d.tester p) (d.Relief p) d.stroke := by
  have r := u.richStroke
  obtain ⟨-,_,_,g⟩ := u
  exact g.served.paid.toBond.handshake r

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

open Lightbox

/-- Rational framing for a shot. -/
structure Pose (d : Day S x) (e : d.Q.E) where
  k : ℕ
  w : d.F → ℚ
  g : d.Q.ι → ℚ
  ink : Direction.DyePowder d.F

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj Strict.h
set_option backward.isDefEq.lazyProjDelta false

namespace Pose

omit [Serre.Available]

variable {e : d.Q.E} (v : Pose d e)

@[instance_reducible]
def backdrop : Backdrop d.Q.dir where
  n := d.stroke
  k := v.k
  e := e
  H := d.hd
  w := v.w
  g := qr v.g
  powder := v.ink

def twist := d.Q.hor v.w - v.k • d.Q.relax e

lemma qr_twist : qr v.twist = v.backdrop.pitch := by
  rw [twist,map_sub,map_nsmul,Backdrop.pitch, Backdrop.stripe,
    d.Q.dir_old_vec,d.Q.hor_qr]
  rfl

structure Lit : Prop where
  live : d.Q.Live (qr v.twist)
  fresh : v.backdrop.Fresh

end Pose

namespace Festival
variable {K : Type} (t : d.Festival p q K)

private lemma lighting (k : ℕ) (p : 0 < k) :
    ∃ w g, ∀ ink, (Pose.mk (e := t.e) k w g ink).Lit := by
  obtain ⟨a,_,l⟩ := t.pitch
  obtain ⟨g,z⟩ := d.Q.cone.exists_qpos
  refine ⟨k • d.F.pack (a • d.boost), g, fun i => ?_⟩
  let v := Pose.mk (e := t.e) k (k • d.F.pack (a • d.boost)) g i
  have f : d.Q.Live (qr v.twist) := by
    have u := (d.Q.live_iff.mp l).2.smul (Nat.cast_pos (α := ℝ) |>.mpr p)
    have label : d.Q.ledger.label (a • d.boost) t.e.val =
        d.Q.hor (d.F.pack (a • d.boost)) - d.Q.relax t.e := by
      rw [← d.Q.label_zero,← d.Q.label_relax, ← Ledger.label_sub]
      simp
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul,label,smul_sub,← map_nsmul] at u
    exact u
  have h := t.twin.lhs.window.toPosted.healthy
  refine ⟨f,h.valid,t.twin.lhs.hd,z,
    h.nn.mpr (v.qr_twist ▸ f.1),p,?_⟩
  change qr (d.Q.relax (v.backdrop.rate • t.e)) = v.backdrop.rate • qr (d.Q.relax t.e)
  rw [map_nsmul,map_nsmul]

variable [Teller.AngleLaw] [Teller.DepositLaw] [Test.PushLaw] [ReliefAPI]

private lemma staged :
    ∃ v : d.Pose t.e, v.Lit ∧ v.backdrop.Pairing (d.till p t.a) t.s := by
  obtain ⟨_,u,f,h,N,l,r⟩ := t.spark
  have g := handshake t.twin.lhs
  obtain ⟨k,p,j⟩ := Joint.join (t.twin.lhs.rated t.a) u.sound l r h
    (g.over d.core.price t.a) (fun k X => by
      have a := g.flat d.core.price t.a (k : ℚ≥0) X
      rw [Nat.cast_smul_eq_nsmul] at a
      exact a)
  obtain ⟨_,_,s⟩ := t.lighting k p
  exact ⟨_,s N,j⟩

end Festival

variable [MintLaw] [Probe.PricingAPI] [Probe.MeshAPI]

abbrev base (d : Day S x) : Backdrop.Base d.core.C :=
  ⟨d.core.price,d.heart.master.metal.complete⟩

def Pose.Player {e} (v : Pose d e) (p) (a : d.feasible p) :=
  ∃ H J, v.backdrop.Meter (d.home p a) (d.mintmark p v.backdrop.fee) d.base H J

omit [MintLaw] [Probe.PricingAPI] [Probe.MeshAPI] in
private lemma backs {B : Enh (d.paid p) (d.paid q)} (f : Flight 0 B) (a : d.feasible p)
    (e : d.Q.dir.desk.E) :
    ((d.till p a).mark e).Backs (d.mintmark q e) B.h := f.backs _

variable [Teller.AngleLaw] [Teller.DepositLaw] [Test.PushLaw] [ReliefAPI]
    [Test.OperatorLaw] [Test.TariffLaw] [Test.RFLaw]
    [Probe.FundingAPI] [Collapse.DefectTheorem] [Collapse.DefectMeshTheorem]
    [DayLaw] [SealLaw] [BookLaw] [Price.InitialAPI]

theorem Festival.square {K : Type} (t : d.Festival p q K)
    (h : ∀ v : Pose d t.e, v.Lit → v.Player q t.b) :
    ∃ u, 0 < u ∧ t.Square u := by
  obtain ⟨v,g,j⟩ := t.staged
  obtain ⟨_,_,m⟩ := h v g
  refine ⟨v.backdrop.rate, Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) g.fresh.pos), ?_⟩
  intro B f F l _ w
  have price : (v.backdrop.rate : ℚ≥0) • t.e = v.backdrop.fee := Nat.cast_smul_eq_nsmul ..
  rw [price] at l
  refine Covers.refund (m.shoot g.fresh j ⟨B.exact, ?_, ?_⟩ (backs f _ _) _ l) w
  · intro z hz X
    exact f.fare t.twin t.a t.b (tube_subset_ctube _ hz) X
  · exact Venue.staffed (t.twin.rhs.rated t.b).bench

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Stencil for the shoot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

open Probe Lightbox

namespace Pose

variable {e : d.Q.E} (v : d.Pose e)

omit [Serre.Available]

open Euler

private lemma layer {σ ι : Type} [Fintype σ]
    (t : Stencil (Bands σ) ι)
    (f : (σ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (h : ∀ i : σ, qr (t.dir (.inr i)) = f (axis i))
    (z : Bands σ → ℝ) :
    rx t.mat z = z (.inl ()) • qr (t.dir (.inl ())) + f (z ∘ Sum.inr) := by
  rw [← map_axis_expansion,← map_axis_expansion f,Fintype.sum_sum_type]
  simp [h]

def dirs : Bands d.F → d.Q.ι → ℚ :=
  Sum.elim (fun _ => v.g) (fun i => d.Q.hor (axis i))

def joint : Stencil (Bands (Bands d.F)) d.Q.ι :=
  ⟨0, Sum.elim (fun _ => v.twist) v.dirs⟩

/-- Per-row stencil on the flattened level. -/
def pane (x : ℤ) : Stencil (Bands d.F) d.Q.ι :=
  ⟨x • d.Q.hor v.w, v.dirs⟩

lemma pane_rx (x z) :
    rx (v.pane x).mat z =
      z (.inl ()) • qr v.g + d.Q.dir.old.vec (z ∘ Sum.inr) :=
  layer _ d.Q.dir.old.vec (fun i => by
    change qr (d.Q.hor (axis i)) = _
    rw [← d.Q.hor_qr, d.Q.dir_old_vec, qr_axis]) z

lemma joint_rx (z) :
    rx v.joint.mat z =
      z (.inl ()) • qr v.twist + rx (v.pane 0).mat (z ∘ Sum.inr) :=
  layer _ _ (fun i => by rw [rx_axis,Stencil.mat_axis]; rfl) z

lemma pane_label (x y) :
    qr ((v.pane x).label y) =
      (x:ℝ) • v.backdrop.stripe + v.backdrop.band y := by
  rw [Stencil.label,map_add,← rx_qr,pane_rx]
  change qr (x • d.Q.hor v.w) + _ = _
  rw [map_zsmul,← d.Q.hor_qr, Int.cast_smul_eq_zsmul, Backdrop.stripe, Backdrop.band,d.Q.dir_old_vec]
  rfl

lemma joint_label (x y) :
    qr (v.joint.label (Sum.elim x y)) =
      (x ():ℝ) • v.backdrop.pitch + v.backdrop.band y := by
  rw [Stencil.label, show v.joint.origin = 0 from rfl,zero_add,
    ← rx_qr,joint_rx,pane_rx,v.qr_twist]
  rfl

lemma pane_origin (x) : qr (v.pane x).origin = (x:ℝ) • v.backdrop.stripe := by
  change qr (x • d.Q.hor v.w) = _
  rw [map_zsmul,← d.Q.hor_qr, Int.cast_smul_eq_zsmul, Backdrop.stripe,d.Q.dir_old_vec]
  rfl

lemma pane_route (x u ε) :
    (v.pane x).route (v.backdrop.colors u ε) = v.backdrop.shade x u ε := by
  rw [Route.formula,Backdrop.colors,Route.lin_ic,Stencil.route_zero,pane_origin,
    Stencil.route_vec,pane_rx,Backdrop.shade,Backdrop.hue, add_comm (d.Q.dir.old.vec (u • v.backdrop.H))]
  rfl

lemma joint_route (c u ε) :
    v.joint.route (Sum.elim (Lightbox.noon c) (v.backdrop.colors u ε)) =
      v.backdrop.glow c u ε := by
  rw [Backdrop.colors]
  have k (z : Bands d.F → ℝ) :
      Sum.elim (Lightbox.noon c) (ic z) = ic (Sum.elim (fun _ => c) z) := by
    funext i
    cases i with
    | inl _ => simp [Lightbox.noon,ic,rc,mul_comm]
    | inr _ => rfl
  rw [k, Route.formula,Route.lin_ic,Stencil.route_zero,
    show v.joint.origin = 0 from rfl,map_zero,map_zero,neg_zero,zero_add,
    Stencil.route_vec,joint_rx,pane_rx,v.qr_twist,
    Backdrop.glow,Backdrop.hue,add_comm (d.Q.dir.old.vec (u • v.backdrop.H))]
  rfl

namespace Lit

variable {v} (h : v.Lit)
include h

lemma pane_pos (x) {z} (p : (orthant _).Pos z) :
    d.Q.cone.Pos (rx (v.pane x).mat z) := by
  rw [pane_rx]
  rw [add_comm]
  exact (h.fresh.dir.safe.nn
    (Pos.nn (show (orthant _).Pos (z ∘ Sum.inr) from fun _ => p _))).add_pos
    (h.fresh.gold.smul (p _))

lemma pane_enters (x) {z} (p : z ∈ upper) :
    (v.pane x).route z ∈ d.Q.cone.tube := by
  rw [mem_tube,Stencil.im_route]
  exact h.pane_pos _ p

lemma enters {z} (p : z ∈ upper) :
    v.joint.route z ∈ d.Q.cone.tube := by
  rw [mem_tube,Stencil.im_route,joint_rx,v.qr_twist]
  exact (h.fresh.paid.smul (p _).le).add_pos (h.pane_pos _ (fun _ => p _))

lemma joint_live (q : d.Q.Healthy) (i) : d.Q.ledger.openAt (v.joint.dir i) := by
  rw [Ledger.openAt,d.Q.live_iff,Ledger.label_self]
  refine ⟨Ledger.supports_width _ _,?_⟩
  rcases i with _|(_|i)
  · exact h.live
  · exact q.gold_live (q.pos.mp h.fresh.gold)
  · change d.Q.Live (qr (d.Q.hor (axis i)))
    rw [← d.Q.hor_qr,qr_axis]
    exact q.hor_live (orthant_nn.mp (orthant_axis i)) (by
      classical
      intro e
      simpa [axis_eq_single] using congr_fun e i)

end Lit

abbrev sizes := Sum.elim v.backdrop.outer v.backdrop.inner

theorem twist_step (x : Row) (y : Bands d.F → ℚ) :
    qr ((v.pane (x ())).label y) =
      qr (v.joint.label (Sum.elim (fun _ => x ()) y)) +
      (x () : ℝ) • (v.k • d.Q.desk.v e) := by
  rw [pane_label,joint_label,Rat.cast_intCast,Backdrop.pitch,smul_sub]
  change _ = _ - ((x () : ℝ) • (v.k • d.Q.desk.v e)) + _ + _
  abel

theorem Lit.pencil [Forge.DialLaw] (h : v.Lit) (u : d.Ready p) :
    Nonempty ((d.tester p).Pencil v.sizes v.joint) := by
  rw [show v.sizes = (fun _ => d.stroke) from funext fun i => by cases i <;> rfl]
  exact u.pencil _ (h.joint_live u.window.toPosted.healthy)

end Pose
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
