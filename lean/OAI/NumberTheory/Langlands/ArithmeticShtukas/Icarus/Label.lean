module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Print
public import OAI.NumberTheory.Langlands.TFun.Frame.CartSquare

/-!
# Asset labels and K-orientation

Shape X in K; label picks an actor object realizing X, with frame
to X admitted by all still inks. Tensor calculus of passive arrows in
these frames (via CartSquare).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Coat Supply

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {v : x.View} {d : ink x} {c : Canvas K}
variable {X Y Z : K}

structure Tab (x : Costume E S) (X : K) where
  aux : x.B.N
  frame : x.wire.Frame X aux
  clear {d : ink x} : Still x d → lit x d frame.iso

namespace Tab

variable (a : Tab x X) (b : Tab x Y) (c' : Tab x Z)

abbrev Arr := x.B.Arr a.aux b.aux

abbrev iso := a.frame.iso

abbrev Pull (f : Mor X Y) (g : Mor a.aux b.aux) := a.frame.Lifts b.frame f g

abbrev pure (x : Costume E S) (X : K) : Tab x X where
  aux := x.wire X
  frame := .refl _ _
  clear {d} _ := by
    have h : admits x d (aid (x.wire X)) := by
      rw [admits, x.B.F.map_aid]; exact d.id _
    exact ⟨h,h⟩

abbrev one (x : Costume E S) : Tab x (tUnit K) where
  aux := tUnit _
  frame := .unit _
  clear s := s.one

lemma admit_tensor {A B C D : x.B.N} {f : Mor A B} {g : Mor C D}
    (p : admits x d f) (q : admits x d g) : admits x d (f ⊗ₐ g) := by
  rw [admits, ← wr_seq_wl, x.B.F.map_seq, ← x.B.A.wr_passive, ← x.B.A.wl_passive]
  exact d.seq (d.wr p _) (d.wl q _)

lemma admit_seq {A B C : x.B.N} {f : Mor A B} {g : Mor B C}
    (p : admits x d f) (q : admits x d g) : admits x d (f ≫ₐ g) := by
  rw [admits, x.B.F.map_seq]
  exact d.seq p q

abbrev pair : Tab x (X ⊗ₒ Y) where
  aux := a.aux ⊗ₒ b.aux
  frame := a.frame.tensor b.frame
  clear s := ⟨admit_seq (admit_tensor (a.clear s).1 (b.clear s).1) (s.join ..).1,
    admit_seq (s.join ..).2 (admit_tensor (a.clear s).2 (b.clear s).2)⟩

lemma refl : a.Pull a (aid X) (aid a.aux) := a.frame.lifts_aid

lemma braid : (a.pair b).Pull (b.pair a) (tBraid ..).hom (tBraid ..).hom :=
  a.frame.lifts_tBraid _

lemma lunit : ((one x).pair a).Pull a (tLUnit ..).hom (tLUnit ..).hom :=
  a.frame.lifts_tLUnit

lemma runit : (a.pair (one x)).Pull a (tRUnit ..).hom (tRUnit ..).hom :=
  a.frame.lifts_tRUnit

lemma assoc : ((a.pair b).pair c').Pull (a.pair (b.pair c')) (tAssoc ..).hom (tAssoc ..).hom :=
  a.frame.lifts_tAssoc _ _

lemma wired (x : Costume E S) (f : Mor X Y) :
    (pure x X).Pull (pure x Y) f (x.wire.map f) :=
  TFun.Frame.lifts_refl _ _


lemma join (x : Costume E S) (X Y : K) :
    ((pure x X).pair (pure x Y)).Pull (pure x _)
      (aid _) (x.wire.mul X Y).hom := by
  change ((aid _ ⊗ₐ aid _) ≫ₐ _) ≫ₐ x.wire.map (aid _) = _ ≫ₐ aid _
  simp

lemma unit (x : Costume E S) :
    (one x).Pull (pure x _) (aid _) x.wire.unit.hom := by
  change _ ≫ₐ x.wire.map (aid _) = _ ≫ₐ aid _
  rw [x.wire.map_aid]
  rfl

namespace Pull
variable {a b c'} {f : Mor X Y} {g : Mor a.aux b.aux}

lemma seq {f' : Mor Y Z} {g' : Mor b.aux c'.aux} (h : a.Pull b f g) (k : b.Pull c' f' g') :
    a.Pull c' (f ≫ₐ f') (g ≫ₐ g') := TFun.Frame.Lifts.seq h k

lemma inv {e : IsoA X Y} {i : IsoA a.aux b.aux} (h : a.Pull b e.hom i.hom) :
    b.Pull a e.inv i.inv := TFun.Frame.Lifts.inv h

lemma wl (t : Tab x Z) (h : a.Pull b f g) :
    (t.pair a).Pull (t.pair b) (Z ◁ₐ f) (t.aux ◁ₐ g) :=
  t.refl.tensor h

lemma wr (t : Tab x Z) (h : a.Pull b f g) :
    (a.pair t).Pull (b.pair t) (f ▷ₐ Z) (g ▷ₐ t.aux) :=
  h.tensor t.refl

lemma admits (s : Still x d) (h : a.Pull b f g) : Icarus.admits x d g := by
  rw [h.unique (a.frame.lifts_image b.frame f)]
  exact admit_seq (a.clear s).1 (admit_seq (s.map _) (b.clear s).2)

end Pull

/-- Unwrap actor arrow. -/
abbrev peel (m : a.Arr b) : x.Msg X Y :=
  x.B.F.map a.iso.inv ≫ₐ m ≫ₐ x.B.F.map b.iso.hom

lemma peel_ok (s : Still x d) {m : a.Arr b} (hm : d.ok m) : d.ok (a.peel b m) :=
  d.seq (a.clear s).2 (d.seq hm (b.clear s).1)

lemma peel_seq (f : a.Arr b) (g : b.Arr c') :
    a.peel c' (f ≫ₐ g) = a.peel b f ≫ₐ b.peel c' g := by
  simp only [peel, Mor.seq_assoc]
  rw [← Mor.seq_assoc (x.B.F.map b.iso.hom), ← x.B.F.map_seq, b.iso.hom_inv, x.B.F.map_aid,
    Mor.aid_seq]

lemma peel_pure (m : x.Msg X Y) : (pure x X).peel (pure x Y) m = m := by
  change x.B.F.map (aid _) ≫ₐ _ ≫ₐ x.B.F.map (aid _) = _
  simp

lemma Pull.unpeel {a : Tab x X} {b : Tab x Y} {f g} (h : a.Pull b f g) :
    a.peel b (x.B.F.map g) = (letter x).map f := by
  rw [peel, ← x.B.F.map_seq, ← x.B.F.map_seq]
  erw [← h.eq, ← Mor.seq_assoc, a.iso.inv_hom, Mor.aid_seq]
  rfl

lemma peel_wr (f : a.Arr b) :
    (a.pair c').peel (b.pair c') (x.B.A.wr f c'.aux) = post x (a.peel b f) Z := by
  change x.B.F.map (_ ≫ₐ (a.iso.inv ⊗ₐ c'.iso.inv)) ≫ₐ _ ≫ₐ
    x.B.F.map ((b.iso.hom ⊗ₐ c'.iso.hom) ≫ₐ _) = _
  rw [← wr_seq_wl, ← wl_seq_wr b.iso.hom c'.iso.hom, post, peel]
  simp only [x.B.F.map_seq, x.B.A.wr_seq, x.B.A.wr_passive, Mor.seq_assoc]
  rw [raₐ% x.B.A.wr_natural]
  rw [← Mor.seq_assoc (x.B.F.map (a.aux ◁ₐ c'.iso.inv)), ← x.B.F.map_seq,
    ← wl_seq, c'.iso.inv_hom]
  simp

end Tab

abbrev gloss (i : Image v d c) (a : Tab x X) (b : Tab x Y) (m : a.Arr b) :=
  i.print (a.peel b m)

variable (i : Image v d c)

lemma Tab.Pull.gloss_eq {a : Tab x X} {b : Tab x Y} {f g} (h : a.Pull b f g) :
    gloss i a b (x.B.F.map g) = c.see.map f := by
  rw [gloss, h.unpeel, i.pass]

variable (s : Still x d) (a : Tab x X) (b : Tab x Y) (t : Tab x Z)
include s

lemma gloss_seq {f g} (hf : d.ok f) (hg : d.ok g) :
    gloss i a t (f ≫ₐ g) = gloss i a b f ≫ₐ gloss i b t g := by
  rw [gloss, Tab.peel_seq a b, i.seq (a.peel_ok b s hf) (b.peel_ok t s hg)]

lemma gloss_wr {m : a.Arr b} (hm : d.ok m) :
    gloss i (a.pair t) (b.pair t) (x.B.A.wr m t.aux) = c.port.active.wr (gloss i a b m) Z := by
  rw [gloss, Tab.peel_wr, i.print_post s (a.peel_ok b s hm)]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
