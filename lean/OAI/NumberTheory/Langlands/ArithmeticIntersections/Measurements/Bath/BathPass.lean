module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Bath
import OAI.NumberTheory.Langlands.WireSys.WireLevel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pieces.PiecesExtend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spin

/-!
# From a bath to a single recovered charge
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Bath

open Arith Elim ProbabilityTheory
open scoped Ac NNRat

variable {I : Type} {c : Clock I} {O : Arith}
  {F : Frame c O.B} {s : Screen O} (B : Bath F s)

private inductive Budget : ∀ {A}, s.W.Silk A → ℝ → Prop
  | base (t : ℚ≥0) : Budget (B.z t) (c.binary t).duration

private theorem mean (t : ℚ≥0) : (B.z t).mean = 0 :=
  gaussian_mean (r := 1) _ (by rw [B.law, ENNReal.ofReal_one, one_smul])

variable (h : F.Ground)

include h in
private theorem quiet (t : ℚ≥0) : s.W.Quiet (B.z t) := by
  have mass (r : ℚ≥0) : s.W.mass (F (c.binary r)) = 1 :=
    (s.mass _).trans ((h.rank _).trans (Clock.mass_binary ..))
  refine s.W.quiet_repeat (Budget B) ?_ _ _ (.base t) (by rw [mass]; exact zero_lt_one) ?_
  · rintro _ _ _ ⟨a⟩
    have := gaussian_pair (B.z a) zero_le_one (c.binary a).duration_nonneg
      (by rw [B.law, ENNReal.ofReal_one, one_smul])
    rw [this, one_mul]
  · rintro _ _ _ ⟨a⟩
    obtain ⟨i⟩ := h.exists_iso (c.same_binary_add a a)
    refine .inl ⟨_, (F.mul _ _).trans i.toIsoA, ?_⟩
    rw [s.W.slide_trans, WireSys.blend, s.W.slide_add, ← Frame.near, ← Frame.far,
      B.add rfl i, mass, one_mul]
    have d := (c.same_binary_add a a).duration
    rw [PureWire.duration_tensor] at d
    rw [d]
    exact .base _

private inductive Base : ∀ {A}, s.W.pred A → Prop
  | level (t : ℚ≥0) (u : ℝ) : Base ((B.z t).ge u)

include h in
private theorem valid : Valid (Base B) where
  smooth := by rintro _ _ ⟨t,_⟩; exact h.smooth _
  lit := by rintro _ _ ⟨t,u⟩; exact B.lit t u
  flat := by
    rintro _ _ ⟨t,u⟩ D p
    exact (B.quiet h t).semiflat_ge (B.independent t t) u p
  independent := by
    rintro _ _ _ _ ⟨a,u⟩ ⟨b,v⟩
    exact B.independent a b u v

variable {k : Hub O}
include h

private theorem pieces (T : Channel s (Base B) k) :
    ∃ p : Pieces (F.field k), ∀ t, k.White (p.x t) := by
  choose y hy using fun t => T.transmit (B.mean t) (Base.level t)
  refine ⟨{
    x := y
    law := fun t => (T.law (hy t)).trans (B.law t)
    add := ?_
    }, fun t => T.white (hy t)⟩
  intro a b t hab e
  obtain ⟨i,eq⟩ := F.field_lift k e
  rw [Frame.field_pack, ← eq]
  change k.wire.slide i.toIsoA _ = y t
  rw [k.wire.slide_add]
  have ez := B.add hab i
  rw [s.W.slide_add] at ez
  refine Eq.symm (T.addEq
    (T.slide _ (h.smooth _) (h.near_link T (hy a) (c.binary b)))
    (T.slide _ (h.smooth _) (h.far_link T (hy b) (c.binary a))) ?_)
  rw [ez]
  exact hy t

private theorem first (T : Channel s (Base B) k) :
    HasRecovery (F.stage k) 1 := by
  obtain ⟨p,pw⟩ := B.pieces h T
  have v : (F.field k).Valid := (h.stage k).valid
  obtain ⟨x,hx,f,-⟩ := p.extend v
  refine ⟨h.stage k, fun _ => x,
    recovered_of_motion v (fun _ => hx) (motion_one _ _), fun _ X => ?_⟩
  obtain ⟨d,y,fy,-,t⟩ := f X
  apply (Hub.White.closed (k := k) (h.smooth X)).mem_of_tendsto t
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨Y,e,eq⟩ := fy n
  change k.White (y n)
  rw [← eq]
  exact Frame.Ground.white_iso (h.white_pack (pw _) (Hub.White.zero (h.smooth Y))) e

include B in
public theorem proceeds {Z : Zone O} (channels : Channels Z) (hs : Z s.toHub) :
    Proceeds Z F 1 := by
  obtain ⟨k,shown,⟨T⟩⟩ := channels hs (B.valid h)
  exact ⟨k,shown,B.first h T⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Bath
