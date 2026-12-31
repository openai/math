module

public import OAI.ArithmeticGeometry.Langlands.BareProduct
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.ScoreTensorSpace
import Mathlib.Tactic.Linarith

/-!
# Nominal product laws in score spaces
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace BareProduct

open Combinatorics.Langlands NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable [MulAction Sym L] [RankAction Sym L]
variable (h : BareProduct L)
include h
variable [CutOK L]

private theorem fork₂ {s t : Set Wire} (hs : Local s) (ht : Local t) (hd : Disjoint s t) :
    ∃ p : IndepPair L L L,
      (∀ x : Score L, Supports s x → p.leftHom.mapScore x = x) ∧
      ∀ x : Score L, Supports t x → p.rightHom.mapScore x = x := by
  obtain ⟨p,hp,hq⟩ := h.fork hs ht hd
  refine ⟨p, fun x hx => ?_, fun x hx => ?_⟩
  · ext u
    exact hp _ (hx.map (fun x => x.ge u) (fun _ => rfl))
  · ext u
    exact hq _ (hx.map (fun x => x.ge u) (fun _ => rfl))

theorem pair_eq {x y : Score L} (ha : Apart x y) :
    x.pair y = x.mean * y.mean := by
  obtain ⟨s,t,hs,ht,hx,hy,hd⟩ := ha
  obtain ⟨p,hp,hq⟩ := h.fork₂ hs ht hd
  simpa only [hp _ hx, hq _ hy] using p.pair_left_right x y

theorem interchange {x x' y y' : Score L} (ha : Apart (x,x') (y,y')) :
    x + y + (x' + y') = x + x' + (y + y') := by
  obtain ⟨s,t,hs,ht,hx,hy,hd⟩ := ha
  obtain ⟨p,hp,hq⟩ := h.fork₂ hs ht hd
  obtain ⟨hx,hx'⟩ := supports_prod.mp hx
  obtain ⟨hy,hy'⟩ := supports_prod.mp hy
  simpa only [IndepPair.tensor, RankHom.mapScore_add,
      hp _ hx, hp _ hx', hq _ hy, hq _ hy'] using (p.tensor_add x y x' y').symm

variable {x x' y y' : Score2 L}

theorem pair2_eq (ha : Apart x y) : x.pair y = x.mean * y.mean :=
  h.pair_eq ((ha.symm.map Score2.toScore (fun _ => rfl)).symm.map
    Score2.toScore (fun _ => rfl))

theorem interchange2 (ha : Apart (x,x') (y,y')) :
    x + y + (x' + y') = x + x' + (y + y') :=
  let f (p : Score2 L × Score2 L) := (p.1.toScore,p.2.toScore)
  Score2.toScore_injective (h.interchange
    ((ha.symm.map f (fun _ => rfl)).symm.map f (fun _ => rfl)))

theorem assoc {x y z : Score2 L} (ha : Apart x (y,z)) :
    x + y + z = x + (y + z) := by
  have e := (ha.symm.map (fun u => (u,(0 : Score2 L)))
    (fun _ => Prod.ext rfl (Score2.smul_zero _).symm)).symm
  simpa using h.interchange2 e

theorem orth (ha : Apart (x,x') (y,y')) :
    (x + y).pair ((x' + y').toScore) =
      x.pair x' + y.pair y' + x.mean * y'.mean + x'.mean * y.mean := by
  have e : Apart (x+x') (y+y') :=
    ((ha.map (fun u => u.1+u.2) (fun _ => (Score2.smul_add ..).symm)).symm.map
      (fun u => u.1+u.2) (fun _ => (Score2.smul_add ..).symm)).symm
  have s (a b : Score2 L) :
      (a+b).pair ((a+b).toScore) = a.pair a + b.pair b + 2 * a.pair b :=
    Score.add_pair_self a.l2 b.l2
  have m (a b : Score2 L) : (a+b).mean = a.mean + b.mean :=
    Score.mean_add a.l2.l1 b.l2.l1
  have g := s (x + y) (x' + y')
  rw [h.interchange2 ha, s, s x, s y, h.pair2_eq e, m, m, s x, s x',
    h.pair2_eq ha.symm.fst.symm.fst, h.pair2_eq ha.symm.snd.symm.snd] at g
  linarith only [g]

theorem dist_sq (ha : Apart (x,x') (y,y')) :
    dist (x + y) (x' + y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 +
        2 * (x.mean - x'.mean) * (y.mean - y'.mean) := by
  have s (a b : Score2 L) :
      dist a b ^ 2 = a.pair a + b.pair b - 2 * a.pair b :=
    Score.d2_sq a.l2 b.l2
  have k {a b : Score2 L} (e : Apart a b) : Apart (a,a) (b,b) :=
    (e.prod e).symm.prod (e.prod e).symm |>.symm
  rw [s, s, s, h.orth ha, h.orth (k ha.symm.fst.symm.fst), h.orth (k ha.symm.snd.symm.snd)]
  ring

variable {x x' y y' z : Centered L}

theorem centered_assoc (ha : Apart x (y,z)) : x + y + z = x + (y + z) :=
  Centered.val_injective (h.assoc
    (((ha.map (fun u => (u.1.val,u.2.val)) (fun _ => rfl)).symm.map
      Centered.val (fun _ => rfl)).symm))

theorem centered_dist_sq (ha : Apart (x,x') (y,y')) :
    dist (x+y) (x'+y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  let f (u : Centered L × Centered L) := (u.1.val,u.2.val)
  have e := (ha.symm.map f (fun _ => rfl)).symm.map f (fun _ => rfl)
  rw [Centered.dist_eq, Centered.val_add, Centered.val_add, h.dist_sq e]
  simp [Centered.dist_eq]

end BareProduct

end OAI.ArithmeticGeometry.Langlands
