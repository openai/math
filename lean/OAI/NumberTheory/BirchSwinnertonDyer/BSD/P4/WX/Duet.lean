module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.SpoolRow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TaggedMap

/-!
# Flight between two legs

The two tags carried into a common window. On the left we allow a
background, on the right none. For a moving voice use the induced
gauges at the same background in the joint window and take the
invoice map. At bounded windows this satisfies the horizontal
identity.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Spool Ward

variable {C : Context} {W : WX C}

/-- Leg geometry on two limbs. -/
structure Duet {L M : W.Limb} (ps : List (Cut L.wx.T)) (x : L.I) (c : ℝ)
    (qs : List (Cut M.wx.T)) (y : M.I) (d : ℝ) : Prop where
  left : L.wx.Tagged ps x c
  right : M.wx.Tagged qs y d
  apart : L.Apart M
  disj : Disjoint (Set.range L.e) (Set.range M.e)

namespace Duet

variable {L M : W.Limb} {ps : List (Cut L.wx.T)} {x : L.I} {c : ℝ}
variable {qs : List (Cut M.wx.T)} {y : M.I} {d : ℝ}
variable (h : Duet (L := L) (M := M) ps x c qs y d)

-- methods return data, so allow explicit ignored Prop argument.
abbrev cuts (_ : Duet (L := L) (M := M) ps x c qs y d) :=
  ps.map L.step.tm.cut ++ qs.map M.step.tm.cut

lemma forest : W.Forest true h.cuts :=
  L.forest_join M h.disj h.left.forest h.right.forest

lemma tagL : W.Tagged h.cuts (L.e x) c :=
  h.left.step L.step (List.subset_append_left ..) h.left.light h.forest

lemma tagR : W.Tagged h.cuts (M.e y) d :=
  h.right.step M.step (List.subset_append_right ..) h.left.light h.forest

abbrev Ticket (V : Primary) := W.Invoice h.cuts V (L.e x) (M.e y) c d

lemma ticket (V : Primary) : Nonempty (h.Ticket V) :=
  Invoice.nonempty h.tagL h.tagR
    (fun e => Set.disjoint_left.mp h.disj ⟨_,rfl⟩ ⟨_,e.symm⟩) V

section Weights
variable (r : L.wx.Rear) (V : Primary)

local notation "s" => L.step.rear r

/-- Joint gauge geometry for arbitrary peeled word pair. -/
abbrev peel {a b} (p : L.wx.Valid a) (q : W.Valid b)
    (e : L.step.word a = b) :
    L.QWeft M (.rat _) (L.wx.shelf ps a) (M.wx.shelf qs 1) (W.shelf h.cuts b) :=
  Limb.PeelTray.qWeft ⟨⟨h.apart,rfl,e⟩,List.Perm.refl _⟩
    (h.left.blank p) (h.right.blank M.wx.one_ok) (h.tagL.blank q)

abbrev base := h.peel r.valid (s).valid (L.step.rear_word r)

abbrev src := h.peel (r.voice_ok V x c h.left.light)
  ((s).voice_ok V (L.e x) c h.left.light) (L.step.rear_voice r)

/-- Weave with right word in front. -/
@[instance_reducible] def backWeave (i : W.α) :
    WW.Weave (M.joinWord L (M.wx.voice V y d) r.word i) ((s).voice V (M.e y) d i) :=
  match r with
  | ⟨none,_⟩ => .rUnit _
  | ⟨some _,_⟩ => .refl _

abbrev dst :
    L.QWeft M (.rat _) (L.wx.shelf ps r.word) (M.wx.shelf qs (M.wx.voice V y d))
      (W.shelf h.cuts ((s).voice V (M.e y) d)) where
  apart := h.apart
  left := r.valid
  right := M.wx.voice_ok V y d h.right.light
  final := (s).voice_ok V (M.e y) d h.left.light
  w i := (WW.Weave.swap _ _).trans (backWeave (M := M) (y := y) (d := d) r V i)
  left_blank := h.left.blank r.valid
  right_blank := h.right.blank (M.wx.voice_ok V y d h.right.light)
  final_blank := h.tagR.blank ((s).voice_ok V (M.e y) d h.left.light)
  cuts _ := List.mem_append

lemma src_pair (i l m n) :
    (h.src r V).pair i (r.pair V x c i (l,m), n) =
      (s).pair V (L.e x) c i (l,(h.base r).pair i (m,n)) := by
  obtain ⟨_ | _, _⟩ := r <;> rfl

lemma dst_pair (i l m n) :
    (h.dst r V).pair i (n, (Rear.solo (W := M.wx)).pair V y d i (l,m)) =
      (s).pair V (M.e y) d i (l,(h.base r).pair i (n,m)) := by
  obtain ⟨_ | _, _⟩ := r <;> rfl

end Weights

abbrev tan := h.apart.tensorG (.rat _)

variable (r : L.wx.Rear) {V : Primary}
variable {d₁ : L.wx.T} {d₂ : M.wx.T}
variable {A A' : L.wx.vpG (.rat _)} {B B' : M.wx.vpG (.rat _)}
variable (a : Spool (.rat _) (L.wx.shelf ps r.word) d₁ A)
  (a' : Spool (.rat _) (L.wx.shelf ps (r.voice V x c)) d₁ A')
variable (b : Spool (.rat _) (M.wx.shelf qs 1) d₂ B)
  (b' : Spool (.rat _) (M.wx.shelf qs (M.wx.voice V y d)) d₂ B')
variable (j : h.Ticket V) (t : W.b.Bounded)

local notation "s" => L.step.rear r

def fly : h.tan.obj A' B ⟶ h.tan.obj A B' :=
  (a'.pair b (h.src r V)).ink (a.pair b' (h.dst r V)) (j.move s)

include t in lemma iso_fly : IsIso (h.fly r a a' b b' j) :=
  iso_invoice s (a'.pair b (h.src r V)) (a.pair b' (h.dst r V)) j t

lemma square (i : W.α) (p : Nat.Primes) (u) :
    mkron (paper (W := L.wx) A i p)
        ((h.right.ward t).lettering .solo V b b' i p u) *
      ((page i (h.fly r a a' b b' j)).map (C.R.af p)) =
    mkron ((h.left.ward t).lettering r V a a' i p u)
        (paper (W := M.wx) B i p) := by
  have z := (h.tagL.ward t).move_lettering (h.tagR.ward t) s
    (a.pair b (h.base r)) (a'.pair b (h.src r V)) (a.pair b' (h.dst r V)) j i p u
  rw [← (h.left.ward t).lettering_left (h.tagL.ward t) r s V a a' b
        (h.right.ward t).orderly _ _ (h.src_pair r V),
      ← (h.right.ward t).lettering_right (h.tagR.ward t) .solo s V b b' a
        (h.left.ward t).orderly _ _ (h.dst_pair r V)]
  exact z

end Duet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
