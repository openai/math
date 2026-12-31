module

public import OAI.NumberTheory.Langlands.BlochKato.World.Horn
public import OAI.NumberTheory.Langlands.BlochKato.Hinge.HingeCenter
import OAI.Geometry.Langlands.BTDilations

/-!
# External score signal lands in the far convex hull
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Section ArithmeticIntersections Packet Mark

open Square Viewer MarkerBridge

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

section
omit [LMS.CompletionTheory.{0}]
variable [Fam.BasicAPI]

private theorem hom_bar (u : W.Ext) :
    b.F.gen (b.viewer.bar (OrderDual.ofDual u)) = (b.cart h).hom u := by
  have := b.sound
  rw [Viewer.bar, b.F.gen_inf, (Fam.BasicAPI.basic _).gen_model, inf_eq_right.mpr le_top, Cart.hom_apply]
  rfl

private theorem map_const (x : Score2 W.Ext) (t) :
    (b.cart h).hom.mapScore2 (x.addConst t) =
      ((b.cart h).hom.mapScore2 x).addConst t := by
  ext
  simp

private theorem map_ind (u : W.Ext) (t) :
    (b.cart h).hom.mapScore2 ((Score2.ind u).scale t) =
      (Score2.ind ((b.cart h).hom u)).scale t := by
  ext
  simp

private theorem map_zero :
    (b.cart h).hom.mapScore2 0 = 0 := by
  ext
  simp

variable (b i p h)
/-- Signal of a fresh external score in the room, after centering. -/
def signal (x : Score2 W.Ext) :=
  Hinge.center ((b.F.farScope i p).sun ((b.cart h).hom.mapScore2 x))

end

namespace Cruise

open Geometry.Langlands

variable [Cart.WindowAPI] [Fam.BasicAPI] [Scope.SunAPI]
variable (c : Cruise b i p h R)
include c

theorem signal_ind (u : W.Ext) {t} (ht : 0 ≤ t) :
    b.signal i p h ((Score2.ind u).scale t) =
      b.note i p (b.viewer.bar (OrderDual.ofDual u)) t := by
  rw [signal, Hinge.center, map_ind, c.sf.sun_rk, note, spark, hom_bar (h := h)]
  generalize (b.cart h).hom u = a
  have rank : ((Score2.ind a).scale t).mean = t * rk a := by
    simp [Score.mean_scale _ ht]
  have e : ((Score2.ind a).addConst (-rk a)).scale t =
      ((Score2.ind a).scale t).addConst (t * -rk a) := by
    rw [← Score2.dilate_eq, ← Score2.dilate_eq]
    exact dilate_shift _ ht _
  rw [rank, e, c.sf.sun_add, mul_neg]

theorem signal_of_mean_zero (x : Score2 W.Ext) (hx : x.mean = 0) :
    b.signal i p h x = (b.F.farScope i p).sun ((b.cart h).hom.mapScore2 x) := by
  have rank : ((b.cart h).hom.mapScore2 x).mean = 0 := by simp [hx]
  rw [signal, Hinge.center, c.sf.sun_rk, rank, neg_zero, shift_zero]

theorem signal_zero : b.signal i p h 0 = 0 := by
  rw [c.signal_of_mean_zero _ (by simp), map_zero, c.sf.sun_zero]

omit [Scope.SunAPI] in
theorem mean_wick {x} (hx : x ∈ b.viewer.wick i) : x.mean = 0 := by
  obtain ⟨a,_,rfl⟩ := hx
  rw [spark, Score2.mean_addConst, c.window.valid.rk_top]
  simp

variable [BT.AptAPI.{0}] [Scope.RoomAPI]

theorem gleam_signal : Hinge.Gleam (b.signal i p h) := by
  let := BT.AptAPI.flat (b.Room i p)
  refine Hinge.gleam c.window.valid.fm.mass 1 _ (Or.inl ?_) ?_ ?_ ?_
  · exact c.sf.sun_mono.comp (b.cart h).hom.mapScore2_mono
  · intro x
    simpa using c.window.sun_ext.dist_eq x 0
  · intro x y
    simpa using (c.window.sun_ext.dist_eq x y).le
  · intro x t
    rw [map_const, c.sf.sun_add, one_mul]

theorem signal_mem (x) : b.signal i p h x ∈ b.horn i p := by
  refine c.gleam_signal.hull horn_closed horn_convex ?_ ?_ x
  · rw [c.signal_zero]
    exact c.horn_zero
  · intro u t ht
    rw [c.signal_ind u ht.le]
    exact note_mem (.ext _) ht.le

omit [BT.AptAPI.{0}] [Scope.RoomAPI] in
theorem signal_heat (q t) :
    b.signal i p h (h.line q t).val =
      (b.F.farScope i p).sun ((b.cart h).amb.line q t).val :=
  c.signal_of_mean_zero _ (h.line q t).mean_zero

theorem heat_mem_horn (q t) :
    (b.F.farScope i p).sun ((b.cart h).amb.line q t).val ∈ b.horn i p := by
  rw [← c.signal_heat]
  exact c.signal_mem _

theorem farOK (valid : (b.small i p).Valid) (eq : (b.small i p).set = b.horn i p) :
    (b.cart h).FarOK (b.small i p) where
  valid := valid
  sun _ _ := eq.symm ▸ c.heat_mem_horn _ _
  dense hx := by
    rw [eq] at hx
    obtain ⟨z,hz⟩ := c.paired hx
    obtain ⟨f,hf,hlim⟩ := mem_closure_iff_seq_limit.mp (c.t.approx hz)
    choose M hM h using hf
    exact ⟨M,hM, (show _ = f from funext h) ▸ hlim⟩

end Cruise

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
