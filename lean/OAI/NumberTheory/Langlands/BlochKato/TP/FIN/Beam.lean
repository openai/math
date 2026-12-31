module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.CoOp.CapOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tuner
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Peg

/-!
# The slots and maps we use

Nodes can be instantiated at a width. Widths are in units of vanishing
order, so their sign is opposite to that of positive twist.
Beams are maps that also descend to all the cap diagrams. For example,
a cooperator gives a beam if the width difference funds its fee. Two beams
agree if they do so on slots (`Beam.ext`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP
open scoped DC LiftChain Tower

structure Node (K R : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R] where
  W : Warp R (Paint K)
  cuts : Set (Paint K)
  x : ℕ

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]

namespace Node

variable (N : Node K R) (d : Holes) (u : Tuner) (z : ℕ)

abbrev twist := -drip K N.x d
abbrev slot := N.W.slot N.cuts (N.twist d)
abbrev cap := N.W.cap [u.trig K z] N.cuts (N.twist d)
abbrev eval : N.slot d ⟶l N.cap d u z := N.W.slotCap ..

abbrev Γ := (N.slot d).cycles 0
abbrev Tail := (N.cap d u z).cycles 0
abbrev load : N.Γ d ⟶t N.Tail d u z := (N.eval d u z).cycles 0


abbrev panes (t : ℝ) := Local.panes [u.trig K z] N.cuts t
abbrev window (t : ℝ) (ht : 0 ≤ t) :
    N.cap d u z ⟶l N.W.slot (N.panes u z t) (N.twist d) :=
  N.W.capEval _ _ _ t ht

lemma anti : Antitone N.twist := fun _ _ h => neg_le_neg (drip_mono K N.x h)

lemma match_window (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : (N.cap d u z).X n) :
    ∃ y, ((N.window d u z t ht).f n).f (((N.eval d u z).f n).f y)
      = ((N.window d u z t ht).f n).f x := by
  obtain ⟨y,hy⟩ := (N.W.F n).res_surj (subset_panes ..) _ (((N.window d u z t ht).f n).f x)
  exact ⟨y, ((N.W.F n).capEval_slot ..).trans hy⟩

end Node

structure Beam (N : Node K R) (d : Holes) (M : Node K R) (e : Holes) where
  slot : N.slot d ⟶l M.slot e
  cap (u z) : N.cap d u z ⟶l M.cap e u z
  eval (u z) : (cap u z).comp (N.eval d u z) = (M.eval e u z).comp slot
  window (u z t) (ht : 0 ≤ t) (n) {x y} :
    ((N.window d u z t ht).f n).f x = ((N.window d u z t ht).f n).f y →
    ((M.window e u z t ht).f n).f (((cap u z).f n).f x) =
      ((M.window e u z t ht).f n).f (((cap u z).f n).f y)


variable {N M O P : Node K R} {d e f g : Holes} {u : Tuner} {z : ℕ}

namespace Beam

lemma on_slot (a : Beam N d M e) (u z n x) :
    ((a.cap u z).f n).f (((N.eval d u z).f n).f x) =
      ((M.eval e u z).f n).f ((a.slot.f n).f x) :=
  congrArg (fun h => (h.f n).f x) (a.eval u z)

@[ext (iff := false)]
lemma ext {a b : Beam N d M e} (h : a.slot = b.slot) : a=b := by
  have : a.cap=b.cap := by
    funext u z
    apply LiftChain.Hom.ext
    funext n
    apply DC.Hom.ext_apply
    intro x
    apply (M.W.F n).cap_ext
    intro t ht
    obtain ⟨y,hy⟩ := N.match_window d u z n t ht x
    exact (a.window u z t ht n hy).symm.trans <| Eq.trans
      (congrArg _ (by rw [a.on_slot,b.on_slot,h])) (b.window u z t ht n hy)
  cases a; cases b
  cases h; cases this; rfl

def id (N : Node K R) (d) : Beam N d N d where
  slot := LiftChain.id _
  cap _ _ := LiftChain.id _
  eval _ _ := by ext; rfl
  window _ _ _ _ _ _ _ h := h

def comp (b : Beam M e O f) (a : Beam N d M e) : Beam N d O f where
  slot := b.slot.comp a.slot
  cap u z := (b.cap u z).comp (a.cap u z)
  eval u z := by
    ext n x
    exact (congrArg _ (a.on_slot u z n x)).trans (b.on_slot ..)
  window _ _ _ _ _ _ _ h := b.window _ _ _ _ _ (a.window _ _ _ _ _ h)


variable (a : Beam N d M e)

lemma id_comp : (id M e).comp a = a := ext rfl
lemma comp_id : a.comp (id N d) = a := ext rfl

private lemma chain_assoc {S T U V : LiftChain R}
    (c : U ⟶l V) (b : T ⟶l U) (a : S ⟶l T) :
    (c.comp b).comp a = c.comp (b.comp a) := rfl

lemma comp_assoc (c : Beam O f P g) (b : Beam M e O f) (a : Beam N d M e) :
    (c.comp b).comp a = c.comp (b.comp a) := ext (chain_assoc c.slot b.slot a.slot)

abbrev Γ : N.Γ d ⟶t M.Γ e := a.slot.cycles 0
abbrev tail (u z) : N.Tail d u z ⟶t M.Tail e u z := (a.cap u z).cycles 0

lemma load (u z) : (M.load e u z).comp a.Γ = (a.tail u z).comp (N.load d u z) :=
  congrArg (LiftChain.Hom.cycles · 0) (a.eval u z).symm

end Beam

namespace Node

def up (N : Node K R) (h : e ≤ d) : Beam N d N e where
  slot := N.W.up _ (N.anti h)
  cap u z := N.W.capUp _ _ (N.anti h)
  eval u z := by
    ext n x
    exact ((N.W.F n).capUpTo [u.trig K z] _ (N.anti h)).map_slot ((N.W.F n).to_up _ (N.anti h)) x
  window u z t ht n x y hxy := by
    exact ((N.W.F n).capEval_up [u.trig K z] _ (N.anti h) t ht _).trans <|
      (congrArg _ hxy).trans ((N.W.F n).capEval_up [u.trig K z] _ (N.anti h) t ht _).symm

lemma up_refl (N : Node K R) (d) : N.up (le_refl d) = .id N d := by
  ext n x
  exact Fabric.up_self ..


lemma up_trans (N : Node K R) (h : e ≤ d) (k : f ≤ e) :
    (N.up k).comp (N.up h) = N.up (k.trans h) := by
  ext n x
  exact (N.W.F n).up_up _ (N.anti h) (N.anti k) x

def res (N : Node K R) {L} (i : N.cuts ⊆ L) (d) :
    Beam N d {N with cuts := L} d where
  slot := N.W.res i _
  cap _ _ := N.W.capRes _ i _
  eval u z := by
    ext n x
    exact ((N.W.F n).capResTo [u.trig K z] i _).map_slot ((N.W.F n).to_res i _) x
  window u z t ht n x y h := by
    exact ((N.W.F n).capEval_res [u.trig K z] i _ t ht x).trans <|
      (congrArg _ h).trans ((N.W.F n).capEval_res [u.trig K z] i _ t ht y).symm

end Node

namespace Beam

/-- Widening square. -/
def Fits (a : Beam N d M e) (b : Beam N f M g) : Prop :=
  ∀ (p : f ≤ d) (q : g ≤ e), (M.up q).comp a = b.comp (N.up p)

lemma Fits.comp {i j} {a : Beam N d M e} {b : Beam N f M g}
    {c : Beam M e O i} {k : Beam M g O j}
    (h : c.Fits k) (w : a.Fits b) (g' : g ≤ e) :
    (c.comp a).Fits (k.comp b) := by
  intro p q
  rw [←comp_assoc, h g', comp_assoc, w p, comp_assoc]


lemma fits_up (N : Node K R) (h : e ≤ d) (k : g ≤ f) :
    (N.up h).Fits (N.up k) := fun _ _ => by rw [Node.up_trans, Node.up_trans]

lemma fits_res (N : Node K R) {L} (i : N.cuts ⊆ L) (d e) :
    (N.res i d).Fits (N.res i e) := by
  intro h _
  ext n x
  exact ((N.W.F n).res_up i (N.anti h) x).symm

variable {F G : Warp R (Paint K)} {T : Set (Paint K)} {r : Paint K} {x y : ℕ}

def op (a : F.CoOp G T r) (h : -drip K x d + r ≤ -drip K y e) :
    Beam ⟨F,T,x⟩ d ⟨G,T,y⟩ e where
  slot := a.map h
  cap _ _ := a.cap _ h
  eval _ _ := a.cap_slot _ h
  window u z t ht n s w hw := by
    exact ((a.op n).capEval_map [u.trig K z] h t ht s).trans <|
      (congrArg _ hw).trans ((a.op n).capEval_map [u.trig K z] h t ht w).symm

lemma fits_op (a : F.CoOp G T r) (h : -drip K x d + r ≤ -drip K y e)
    (k : -drip K x f + r ≤ -drip K y g) :
    (op a h).Fits (op a k) := by
  intro p q
  exact ext ((a.post h (neg_le_neg (drip_mono K y q))).trans
    (a.pre (neg_le_neg (drip_mono K x p)) k).symm)

end Beam


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
