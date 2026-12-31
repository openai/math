module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Bath
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Twin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Bath.BathPass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TilePrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.WireSys.IndependentSpectator

/-!
# Zone of literal center panels

This is a sufficient condition for the induction. From the
representing spectator we take two independent spectators;
each embeds, yielding a twin with the interchange property.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Elim Arith
open scoped Ac

variable {I : Type} {c : Clock I} {O : Arith}
  {F : Frame c O.B} (h : F.Ground)

@[expose] public def Kite.panel (p : Kite c) (k : Hub O) :
    Panel (k.F (F p.C)) (k.F (F p.X)) (k.F (F p.Y))
      (k.F (F (p.X.tensor p.Y))) (k.F (F p.wire)) where
  pair := (F.field k).mul _ _
  roof := (F.field k).mul _ _
  gate := k.F.iso (p.gate.iso h.toLaw)

@[expose] public def Literal : Zone O :=
  fun k => ∀ (p : Kite c) (H : k.R.Bundle), (p.panel h k).Splits k.R.wireSys H.gen

namespace Literal

section Clear

variable {R : Arith} {A A' : R.B} {x : Bundle.Cut A}

private theorem clear_iso (e : IsoA A A') (h : Bundle.Clear A x) :
    Bundle.Clear A' ((R.gen.map e.hom).push x) :=
  (d_gen_iso e x).trans h


private theorem clear_cyl (hc : Bundle.Clear A x) (H : R.Spectator) :
    (Bundle.tensor A H.obj).Clear ((tRight H.obj.gen).sub x) := by
  have hx : Bundle.Rational A x := by erw [← Bundle.d_ne_bot, hc]; simp
  rw [Bundle.Clear, Bundle.d_right_sub _ _ hx, hc, H.neutral.d_top_zero,
    zero_mul, zero_mul, zero_add]

variable {B : R.B} {p : Bundle.Cut (A ⊗ₒ B)}

private theorem clear_fore (hc : Bundle.Clear (A ⊗ₒ B) p) (H : R.Spectator) :
    Bundle.Clear (((show R.B from H.obj) ⊗ₒ A) ⊗ₒ B) (R.wireSys.fore H.obj.gen p) := by
  let K : R.B := H.obj
  have e := clear_iso (tAssoc K A B).symm (clear_iso (tBraid _ K) (clear_cyl hc H))
  rw [IsoA.symm_hom, gen_map_tAssoc_inv, gen_map_tBraid_hom] at e
  exact e

private theorem clear_aft (hc : Bundle.Clear (A ⊗ₒ B) p) (H : R.Spectator) :
    Bundle.Clear ((A ⊗ₒ (show R.B from H.obj)) ⊗ₒ B) (R.wireSys.aft H.obj.gen p) := by
  let K : R.B := H.obj
  have e := clear_iso (tAssoc A K B).symm
    (clear_iso ((IsoA.refl A).tensor (tBraid B K))
      (clear_iso (tAssoc A B K) (clear_cyl hc H)))
  rw [IsoA.symm_hom, gen_map_tAssoc_inv, gen_map_tAssoc_hom,
    IsoA.tensor_hom, IsoA.refl_hom, gen_map_wl, gen_map_tBraid_hom] at e
  exact e

end Clear

variable (s : Screen O)

private abbrev double : Screen O where
  toHub := s.toHub
  H := {
    obj := s.H.obj.tensor s.H.obj
    rank := calc
      _ = s.H.obj.rank * s.H.obj.rank := s.R.rank_tensor ..
      _ = 1 := by rw [s.H.rank, mul_one]
    neutral := Smooth.tensor s.H.neutral s.H.neutral }

private def l : s.W.Emb (double s).W :=
  (s.R.wireSys.foreEmb s.H.mass (double s).H.mass s.H.mass).pull _

private def r : s.W.Emb (double s).W :=
  (s.R.wireSys.aftEmb s.H.mass (double s).H.mass s.H.mass).pull _

variable (F)

-- Compare screen cylinders under frame packing with operations in the base panel.
private def elevate (X Y : PureWire c) :=
  (IsoA.refl s.H.obj.gen).tensor ((F.field s.toHub).mul X Y)

private theorem near (X Y : PureWire c) (x : s.W.Silk (F X)) (a : ℝ) :
    (F.near s.W X Y x).ge a =
      (elevate F s X Y).hom.push (s.R.wireSys.ten.cyl12 _ (x.ge a)) := by
  rw [elevate, IsoA.tensor_hom, Frame.field_mul, IsoA.refl_hom, wl_seq, Mor.seq_push]
  rfl

private theorem far (X Y : PureWire c) (y : s.W.Silk (F Y)) (a : ℝ) :
    (F.far s.W X Y y).ge a =
      (elevate F s X Y).hom.push (s.R.wireSys.ten.cyl13 _ (y.ge a)) := by
  rw [elevate, IsoA.tensor_hom, Frame.field_mul, IsoA.refl_hom, wl_seq, Mor.seq_push]
  rw [Frame.far, s.W.slide_ge, s.W.sndF_ge, WireSys.pull_lcyl]
  rfl

variable {F s} {k : Hub O}
  (D : Display k s.toHub s.H) (p : Kite c)

private abbrev i := (l s).comp D.e
private abbrev j := (r s).comp D.e

open Kite

local notation "P" => p.panel h s.toHub
local notation "G" => F.field k
local notation "v" => h.field k

private theorem beam (w : k.wire.Emb (double s).W)
    (z : (G).Flag (p.X.tensor p.Y)) (a) :
    let z' := (G).pack p.C _ 0 z
    w.pushF (ray z' (p.gate.act v z') a) = (P).beam s.R.wireSys (w.pushF z) a := by
  have up : w.pushF ((G).pack p.C _ 0 z) =
      ((P).up s.R.wireSys _).mapScore2 (w.pushF z) := by
    rw [Frame.zero_pack, Frame.field_right, Frame.pushF_far]
    exact Score2.ext (funext fun b => far F (double s) p.C _ _ b)
  dsimp only
  rw [ray, w.pushF_add, w.pushF_scale, w.pushF_scale, Relabel.onField h, w.pushF_slide,
    up]
  rfl

private theorem left (x : (G).Flag p.X) (a) :
    (i D).pushF (p.left v x a) = (P).left s.R.wireSys (D.e.pushF x) a := by
  have lhs : (i D).pushF ((G).pack _ p.Y x 0) =
      ((P).lhs s.R.wireSys _).mapScore2 (D.e.pushF x) := by
    rw [Frame.pack_zero, Frame.field_left, Frame.pushF_near]
    exact Score2.ext (funext fun b => near F (double s) _ p.Y _ b)
  exact (beam h p (i D) _ a).trans
    (congrArg (fun z => (P).beam s.R.wireSys z a) lhs)

private theorem right (y : (G).Flag p.Y) (b) :
    (j D).pushF (p.right v y b) = (P).right s.R.wireSys (D.e.pushF y) b := by
  have rhs : (j D).pushF ((G).pack p.X _ 0 y) =
      ((P).rhs s.R.wireSys _).mapScore2 (D.e.pushF y) := by
    rw [Frame.zero_pack, Frame.field_right, Frame.pushF_far]
    exact Score2.ext (funext fun b => far F (double s) p.X _ _ b)
  exact (beam h p (j D) _ b).trans
    (congrArg (fun z => (P).beam s.R.wireSys z b) rhs)

private def twin (hs : Literal h s.toHub) : Twin h k (double s) where
  i := i D
  j := j D
  litL {A x} e := clear_fore ((D.d _ x).trans e) _
  litR {A x} e := clear_aft ((D.d _ x).trans e) _
  indep {A B} x y := by
    rw [WireSys.pull_discrepancy, WireSys.discrepancy_eq_zero_iff,
      (i D).rk_app, (j D).rk_app]
    exact (s.R.wireSys.rk_double (D.e x) (D.e y)).trans
      (congrArg₂ (· * ·) (D.e.rk_app x) (D.e.rk_app y))
  interchange := by
    intro p x x' y y' a a' b b'
    dsimp only
    rw [left h, left h, right h, right h]
    exact hs p s.H.obj _ _ _ _ a a' b b'

variable (channels : Channels (Literal h)) (hs : Literal h s.toHub) (B : Bath F s)
include channels hs B

private theorem proceeds (n : ℕ) : Proceeds (Literal h) F (n+1) := by
  induction n with
  | zero => exact B.proceeds h channels hs
  | succ n ih =>
    obtain ⟨k,⟨t,ht,⟨D⟩⟩,rec'⟩ := ih
    exact (twin h D ht).proceeds channels ht rec'

public theorem recovery (n : ℕ) : ∃ k : Hub O, HasRecovery (F.stage k) n := by
  cases n with
  | succ n =>
    obtain ⟨k,_,r⟩ := proceeds h channels hs B n
    exact ⟨k,r⟩
  | zero =>
    exact ⟨s.toHub,h.stage _,Fin.elim0,
      ⟨fun i => i.elim0, fun {i} => i.elim0, fun i => i.elim0, by intro a; cases a⟩,
      fun i => i.elim0⟩

end Literal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
