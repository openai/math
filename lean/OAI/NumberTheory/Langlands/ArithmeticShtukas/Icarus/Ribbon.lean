module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Paper

/-!
# Through a context raster

Given a note's canvas icon, a positive primitive computation
of the icon on the entire packet after running with both contexts.
Static navigation has an even simpler description as a passive K map.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}
variable {X Y Z : K} {g h k : Grade}

variable {c : Canvas K}

section
variable (c)
variable {ι : Type} [Fintype ι] {U V : ι → K}


omit [Tensor K] in
private lemma span_bp {C : Ac} [Abel C] {X : ι → C} (b : BiproData X)
    {Y} (f : Mor b.obj Y) :
    f.range = Finset.univ.sup (fun i => (b.incl i ≫ₐ f).range) := by
  apply le_antisymm _ (Finset.sup_le fun _ _ => Mor.range_seq_le ..)
  let s := Finset.univ.sup (fun i => (b.incl i ≫ₐ f).range)
  change _ ≤ s
  rw [← s.ker_proj, Mor.range_le_ker_iff]
  apply b.ext_out; intro i
  rw [Mor.seq_zero, ← Mor.seq_assoc, ← Mor.range_le_ker_iff, s.ker_proj]
  exact Finset.le_sup (f := fun i => (b.incl i ≫ₐ f).range) (Finset.mem_univ i)

lemma icon_span
    (p : Mor (c.see (bipro U)) (c.see (bipro U)))
    (m : Mor (c.see (bipro U)) (c.see (bipro V))) :
    icon c p m =
      Finset.univ.sup (fun y => icon c (c.see.map (bipro.incl U y) ≫ₐ p)
        (c.see.map (bipro.incl U y) ≫ₐ m)) := by
  have eq (y) := Zoom.fork_eq c (c.see.map (bipro.incl U y) ≫ₐ p)
    (c.see.map (bipro.incl U y) ≫ₐ m)
    (c.see.map (bipro.incl U y) ≫ₐ fork c p m)
    (by rw [Mor.seq_assoc, fork_fst]) (by rw [Mor.seq_assoc, fork_snd])
  simp only [icon, eq]
  exact span_bp (c.see.mapBipro (biproData U)) _

lemma diagonal
    (m : Mor (c.see (bipro U)) (c.see (bipro V))) (y)
    (h : ∀ z, y ≠ z → c.see.map (bipro.incl U y) ≫ₐ m ≫ₐ c.see.map (bipro.proj V z) = 0) :
    c.see.map (bipro.incl U y) ≫ₐ m =
      (c.see.map (bipro.incl U y) ≫ₐ m ≫ₐ c.see.map (bipro.proj V y)) ≫ₐ
        c.see.map (bipro.incl V y) := by
  let b := c.see.mapBipro (biproData V)
  apply b.ext_in; intro z
  erw [Mor.seq_assoc, Mor.seq_assoc]
  by_cases e : y=z
  · subst z
    erw [b.diag, Mor.seq_aid]
    rfl
  · erw [b.off e, Mor.seq_zero]
    exact h z e
end

variable {v : x.View} {P Q : Pattern K}

namespace Camera
variable (a : Camera x r T) (i : Image v a.ink c)

abbrev snap (p : Ticket x P) (q : Ticket x Q) (f : p.belt q T) :=
  i.print (a.packed p q f)

lemma navigate (p : Ticket x P) (q : Ticket x Q) (f : Engraving E T P Q)
    (m : p.line q r) (h : Match a.jacket p q f m) :
    a.snap i p q (p.stamp q f) = c.see.map f.eval := by
  have hh := (a.plank_fit v p q _ m (h.masks a.still)).1
  apply (c.see.mapBipro (biproData (tiles E T P))).ext_out
  intro y
  apply (c.see.mapBipro (biproData (tiles E T Q))).ext_in
  intro z
  change (c.see.map (bipro.incl _ y) ≫ₐ _) ≫ₐ c.see.map (bipro.proj _ z) =
    (c.see.map (bipro.incl (tiles E T P) y) ≫ₐ _) ≫ₐ c.see.map (bipro.proj _ z)
  erw [Mor.seq_assoc, Camera.snap, a.print_cell p q i _ hh, Ticket.show_stamp,
    Mor.seq_assoc, ← c.see.map_seq, ← c.see.map_seq]
  exact congrArg c.see.map (f.eval_cell y z).symm

end Camera

namespace Lapel

abbrev pool (l : Lapel K) (E : Costumer K) (T : Tray) (u : Bead K) :=
  pocket E T (l.pkt u)

abbrev inlot (l : Lapel K) (E : Costumer K) (T : Tray) (u : Bead K) (y : l.ids) :=
  bipro.incl (tiles E T (l.pkt u)) y

abbrev ribbon (l : Lapel K) (E : Costumer K) (T : Tray) (u t : Bead K)
    (S : WireSys K) (b : S.pred (load E T u t)) :
    S.pred (bip (l.pool E T u) (l.pool E T t)) :=
  (Finset.univ (α := l.ids)).sup fun y =>
    S.map (bip.map (l.inlot E T u y) (l.inlot E T t y)) ((l.zoom E T u t y).eval S b)

variable {l : Lapel K} (w : l.Wear x) {u t : Bead K}

lemma lane (a : Camera x r T) (i : Image v a.ink c)
    (g : (w.onBead u).belt (w.onBead t) T)
    (hg : a.ink.ok (a.plank _ _ g)) (y : l.ids)
    (off : ∀ z, y ≠ z → w.light i g y z = 0) :
    c.see.map (l.inlot E T u y) ≫ₐ a.snap i (w.onBead u) (w.onBead t) g =
      w.light i g y y ≫ₐ c.see.map (l.inlot E T t y) := by
  have hf := a.print_cell (w.onBead u) (w.onBead t) i g hg y
  rw [Wear.light]
  erw [← hf y]
  exact diagonal (U := tiles E T (l.pkt u)) (V := tiles E T (l.pkt t)) c _ _
    (fun z e => (hf z).trans (off z e))

theorem launch (a : Camera x r T) (i : Image v a.ink c)
    (n : ParcelNote x r T u t) (h : n.Sound a.jacket a.ink) :
    icon c
      (a.snap i (w.onBead u) _ (w.wrap n.pegLift))
      (a.snap i (w.onBead u) (w.onBead t) (w.wrap n.numLift)) =
    l.ribbon E T u t c.sys (n.shadow i) := by
  have hl := h.lit a.still w i
  have hp := (a.plank_fit v _ _ _ _ (h.peg_masks (D := a.pen) w)).1
  have hg := (a.plank_fit v _ _ _ _ (h.num_masks (D := a.pen) a.still w)).1
  erw [icon_span (U := tiles E T (l.pkt u)) (V := tiles E T (l.pkt t))]
  unfold ribbon
  refine Finset.sup_congr rfl (fun y _ => ?_)
  refine (congrArg₂ (icon c)
    (lane w a i _ hp y (fun z e => (hl.off e).1))
    (lane w a i _ hg y (fun z e => (hl.off e).2))).trans ?_
  erw [Zoom.post,
    Zoom.push, Zoom.eval, hl.diag]

end Lapel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
