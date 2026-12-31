module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Rotate
import Mathlib.Tactic.Linarith

/-!
# Corner: beams from homogeneous pieces

Suppose u y-low, v x-low, u−v rotated-low.
If an operator kills fine beams, and the total frequencies are high enough,
it kills all small y-readouts of v. First treat the homogeneous-bin case:
then those readouts form a beam, witnessed by u, by line contact.
To get additivity, compute the difference of two values: it agrees with
a small diagonal readout of u−v at the difference center.
Then sum bins by recursive subdivision using the total-frequency splits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

variable {A : Type} [CommRing A] {ℓ : Lens A}

def Window.Kill (W : Window ℓ) (n : ℕ) (f : W.End) : Prop :=
  ∀ L : Label, L.Fine n → ∀ s, W.Beam L s → ∀ b, f (s b) = 0

variable {W : Window ℓ}


namespace Chart
open Sweep
variable (C : Chart W)
local notation "X" => W.P.cut C.x
local notation "Y" => W.P.cut C.y
local notation "Rx" => W.P.read C.x
local notation "Ry" => W.P.read C.y

variable {a d e : ℝ} {u v : W.V}

private theorem beam (pos : 0 < a) (small : 10*a ≤ d)
    (fit : d+a ≤ aperture C.x)
    (room : d+a ≤ aperture C.y - aperture C.x)
    (uy : u ∈ (Y).low a)
    (vx : v ∈ (X).low a)
    (strip : u-v ∈ C.strip (2*a))
    (ut : u ∈ C.T d) (vt : v ∈ C.T d)
    (ub : u ∈ C.B (d+a)) (vb : v ∈ C.B (d+a)) :
    W.Beam ⟨C.x,d,a,pos,small,fit⟩ (fun b => Ry b a v) := by
  have r := C.sy.low_mono room (C.low_y ((C.B _).sub_mem ub vb))
  have h0 : C.H 0 (d-3*a) (u-v) = 0 := C.clash (C.mem_strip.mp strip 0 _)
    (C.line.above _ ((C.T d).sub_mem ut vt)) (by linarith only [pos])
  let s := fun b => Ry b a v
  have low (b t) : Ry b t v ∈ (X).low a :=
    ((C.compat 0 b).symm.atCut t).low vx
  have cross (b) {t w} (ht : a ≤ t) (hw : a ≤ w) (h : t+w ≤ d-3*a) :
      Rx b t u = Ry b w v := by
    have m := C.line.contact b b r (by rw [sub_self]; exact h0) h
    rw [map_sub,map_sub,sub_eq_zero,W.j.read_fix b (C.sy.low_mono hw uy),
      W.j.read_fix b (C.sx.low_mono ht (low b w))] at m
    exact m
  have ha : a ≤ d-4*a := by linarith only [small,pos]
  have ha' : a ≤ 3*a := by linarith only [pos]
  have witness (b) : Rx b (d-4*a) u = s b :=
    cross b ha le_rfl (by linarith only)
  have up : u ∈ (X).high (d-a) :=
    high_of_above (C.cc.above_symm ut) uy (by linarith only)
  refine ⟨?_,fun b => low b a, u, ⟨up,C.low_x ub⟩, witness⟩
  have zero : s 0 = 0 := (witness 0).symm.trans
    (mem_high.mp (C.sx.high_anti (by linarith only [pos]) up))
  have three (b) : Ry b (3*a) v = s b :=
    (cross b le_rfl ha' (by linarith only [small,pos])).symm.trans
      (cross b le_rfl le_rfl (by linarith only [small,pos]))
  have diff (b c) : C.H (b-c) a (u-v) = s b - s c := by
    have k : s b ∈ (Y).low a := W.j.read_low _ _ _ _
    have k' : s b ∈ (X).low a := low b a
    have e : Ry c (3*a) (C.H (b-c) a (u - s b)) = 0 := by
      apply C.line.reciprocal (s:=d-4*a)
      · exact C.sy.low_mono (by linarith only [room,pos,small]) (((Y).low a).sub_mem uy k)
      · rw [map_sub,witness,W.j.read_fix b (C.sx.low_mono ha k'),sub_self]
      · linarith only [small,pos]
    rw [map_sub,map_sub,C.H_fix _ k',W.j.read_fix c (C.sy.low_mono ha' k),sub_eq_zero] at e
    have l := C.sy.low_mono (show 2*a+a ≤ 3*a by linarith only)
      (C.low_y (C.mem_strip.mp strip (b-c) a))
    rw [← W.j.read_fix c l,map_sub,map_sub,e,C.H_fix _ vx,three]
  intro b c
  change s _ = s b + s c
  rw [← sub_eq_iff_eq_add, ← diff,add_sub_cancel_right, ← sub_zero (s b),
    ← zero, ← diff, sub_zero]

/-- Bin by total frequency; small bins yield fine beams, summing
recovers the y-readout. -/
theorem kills {f : W.End} {n : ℕ} (kill : W.Kill n f) (le : d ≤ e)
    (pos : 0 < a) (small : 10*a ≤ d)
    (fit : e+a ≤ aperture C.x)
    (room : e+a ≤ aperture C.y - aperture C.x)
    (nx : n ≤ C.x) (nd : n ≤ d) (na : n*a ≤ d)
    (b) :
    ∀ {u v},
      u ∈ (Y).low a →
      v ∈ (X).low a →
      u-v ∈ C.strip (2*a) →
      u ∈ C.T d → v ∈ C.T d →
      u ∈ C.B e → v ∈ C.B e →
      f (Ry b a v) = 0 := by
  let P := fun l r => ∀ {u v}, u ∈ (Y).low a → v ∈ (X).low a → u-v ∈ C.strip (2*a) →
    u ∈ C.T l → v ∈ C.T l → u ∈ C.B r → v ∈ C.B r → f (Ry b a v) = 0
  refine @splitSteps _ _ _ le pos P ?_ ?_
  · intro l r dl lr re gap u v uy vx k ut vt ub vb
    have lea := add_le_add_left (lr.trans re) a
    have g : r ≤ l+a := by linarith only [gap]
    have h := C.beam pos (small.trans dl) (lea.trans fit) (lea.trans room)
      uy vx k ut vt (C.mono g ub) (C.mono g vb)
    exact kill _ ⟨nx,nd.trans dl,na.trans dl⟩ _ h b
  · intro l m r _ lm mr _ h h' u v uy vx k ut vt ub vb
    obtain ⟨g,lo,hi,s,x,y,t⟩ := C.split m
    have lift {z} (zt : z ∈ C.T l) : g z ∈ C.T l := by
      rw [← sub_sub_cancel z (g z)]
      exact (C.T l).sub_mem zt (C.anti lm (hi z))
    have gk := C.strip_map s t k
    rw [map_sub] at gk
    have one := h (y.low uy) (x.low vx) gk (lift ut) (lift vt) (lo _) (lo _)
    have two := h' (((Y).low a).sub_mem uy (y.low uy)) (((X).low a).sub_mem vx (x.low vx))
      (by rw [sub_sub_sub_comm]; exact (C.strip _).sub_mem k gk)
      (hi u) (hi v) ((C.B r).sub_mem ub (C.mono mr (lo u)))
        ((C.B r).sub_mem vb (C.mono mr (lo v)))
    rwa [map_sub,map_sub,one,sub_zero] at two

end Chart

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
