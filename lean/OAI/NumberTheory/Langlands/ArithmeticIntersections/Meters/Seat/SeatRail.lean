module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat
public import OAI.NumberTheory.Langlands.LMS.RailPull

/-!
# Anchor at a seat
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith _root_.Filter Measurements Selection Lab Lantern
open scoped SG _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog] [VerticalSystem]
variable {U : UFrame ℕ} {p : Nat.Primes} {T : PlaceTower}
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}

namespace Seat
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
variable (r : Seat T U p S)
variable {K : LabelKit} {o : Loom K} {c : Crown U o.proto} {σ : Script K}
variable {E : Finset Nat.Primes} {sched : Story.Schedule}

@[implicit_reducible] def proto (o : Loom K) (c : Crown U o.proto) :
    SGFun o.proto.kit.groupoid (Row.core C) :=
  o.proto.enlarge.sg.seq (c.broad.seq r.rig)

@[implicit_reducible] def regs (o : Loom K) (c : Crown U o.proto) (t : PosReal) :
    SGFun K.groupoid (Row.core C) :=
  (o.grid.part t).sg.seq (r.proto o c)

lemma proto_gate {A B : Lab o.proto.kit} (g : Gate A B) :
    (r.proto o c).iso g = r.rig.iso (c.gate g) := rfl

lemma proto_mul (A B : Lab o.proto.kit) :
    (r.proto o c).mulIso A B =
      (r.rig.mulIso _ _).trans (r.rig.iso (c.mul A B)) := by
  let F := c.broad.seq r.rig
  change (F.mulIso (o.proto.enlarge A) (o.proto.enlarge B)).trans (F.iso (.id _)) = _
  rw [SGFun.iso_id, Row.Iso.trans_refl]
  rfl

lemma proto_zip {A B X : Lab o.proto.kit} (g : Gate (A.prod B) X) :
    ((r.proto o c).mulIso A B).trans ((r.proto o c).iso g) =
      (r.rig.mulIso _ _).trans (r.rig.iso (lace o c g)) := by
  erw [proto_mul,proto_gate,lace,SGFun.iso_seq]
  apply Row.Iso.ext; exact Mor.seq_assoc ..

def scarlet (A : Stock U) (z : ℝ) : S (r.rig.row A) :=
  r.read (Gleam.red p A z)

variable [TestAPI]

lemma afford_red (o : Loom K) {c : Crown U o.proto} (on : c.On) (A) (z) :
    Affordable U (Gleam.red p (c.shelf A) z) := by
  have h := Grant.sailed_warmer {p} _ _ z (c.tendsto_inertia on A)
  have v := h.affordable (Grant.listed_warmer _ _) (Finset.mem_singleton_self p) zero_le_one
  change Affordable U (Gleam.red p _ (1*z)) at v
  simpa using v

lemma sees_line (o : Loom K) {c : Crown U o.proto} (on : c.On) (A) (z) :
    r.Sees (Gleam.red p (c.shelf A) z) (r.scarlet (c.shelf A) z) :=
  r.sees (afford_red o on _ _)

lemma square_line (o : Loom K) {c : Crown U o.proto} (on : c.On) (A) (z z') :
    dist (r.scarlet (c.shelf A) z) (r.scarlet (c.shelf A) z') ^ 2 =
      o.proto.labScale.rate A * (z-z')^2 :=
  r.square (r.sees_line o on _ _) (r.sees_line o on _ _)
    ((red_square U p _ (c.tendsto_inertia on A) z z').mono_left r.sky)


omit [TestAPI] in
lemma snow_read {A} {a : Gleam p A} (h : Affordable U a) : Snow 0 (r.read a) :=
  r.snow (r.base _) (r.sees h) (r.sky h.snow)

lemma wire_red {A B : Stock U} {z x} (hx : r.Sees (Gleam.red p A z) x)
    (g : GA A B) :
    r.Sees (Gleam.red p B z) (S.act (r.rig.iso g) x) := by
  apply r.wire g hx
  apply r.sky
  filter_upwards [(sky_n U p).eventually (Stack.show_some g),
    red_wire U p A B z] with j hj k
  exact ⟨_,hj.choose_spec,k _⟩

lemma rail [S.Pure] (o : Loom K) {c : Crown U o.proto} (on : c.On) :
    S.Rail (r.proto o c) (fun A => r.scarlet (c.shelf A)) := by
  have h := r.sees_line o on
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    apply r.unique (h A 0)
    rw [red_zero]
    exact r.base _
  · intro A
    apply IsGeoLine.of_dist (√(o.proto.labScale.rate A))
    intro s t
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt (o.proto.labScale.rate_nonneg A), mul_comm]
    exact r.square_line o on _ _ _
  · intro A z
    apply LMS.IsGauss₀.centered
    have sn := r.snow_read (afford_red o on A z)
    unfold Snow at sn
    rw [dist_comm] at sn
    exact sn
  · intro A B g z
    exact r.unique (r.wire_red (h A z) (c.gate g)) (h B z)
  · intro A B z
    erw [proto_mul,LMS.act_trans]
    refine r.unique (r.wire_red ?_ (c.mul A B)) (h _ z)
    exact r.congr (r.duo (h A z) (h B z)) (r.sky (red_pair U p _ _ _))
  · intro A B g hg z z' hz
    have eq : c.mul A B ≫₉ c.gate g = c.paired g ≫₉ c.mul A B := by
      simp [Crown.paired]
    dsimp only
    erw [proto_mul, proto_gate, LMS.act_trans,
      ← LMS.act_trans S (r.rig.iso (c.mul A B)), ← SGFun.iso_seq, eq,
      SGFun.iso_seq, LMS.act_trans]
    congr 1
    have k := r.duo (h A z) (h B z')
    refine r.unique (r.wire _ k ?_) k
    apply r.sky
    filter_upwards [(sky_n U p).eventually (c.lock g hg),
      red_lock U p (c.shelf A) (c.shelf B) hz] with j hj hj'
    obtain ⟨_, ha, hb⟩ := hj
    exact ⟨_, ha, hj' _ hb⟩

end Seat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
