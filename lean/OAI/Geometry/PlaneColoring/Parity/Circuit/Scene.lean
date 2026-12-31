module

public import OAI.Geometry.PlaneColoring.Parity.Circuit.Schema
public import OAI.Geometry.PlaneColoring.Parity.Shots
public import OAI.Geometry.PlaneColoring.Fan.HexagonalReadings

/-!
# A scene is an instance of the geometric configuration to be excluded

The nine exclusion rows (described in Schema) will use the conditions
`Scene`, in addition to Fan's `Model`. Here we also show how to build
such scenes for the tests; i.e. how impossibility gives the test interface.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Parity.Circuit

open FiniteModel Fan Words

variable {H : Cover} {x : ℂ} {s : Stage} {p q : Shot}

def seen (x : ℂ) (p : Phase H) : Shot :=
  ⟨p.α, fun t => p.word t x⟩

def pic (m : Model H s) (i : s.Slot) (j : J) : Shot :=
  seen m.base ((m.frame i).phase j)

lemma exists_seen (hp : Valid H x p) : ∃ r : Phase H, seen x r = p := by
  obtain ⟨r,hr,hu,hv⟩ := Phase.exists_word (hp false) (hp true)
  have he : (fun t => r.word t x) = p.w := by
    funext t
    cases t
    · exact hu
    · exact hv
  exact ⟨r,by rw [seen,he,hr]⟩

lemma valid_pic (m : Model H s) (i : s.Slot) (j : J) :
    Valid H m.base (pic m i j) :=
  fun _ => Phase.word_mem _ _ _

def hex (k : J) : Hex := k.toNat

def DifficultShot (p : Shot) : Prop :=
  Difficult (fun t k c => color c ∈ p.w t (hex k))

def gap (p q : Shot) : Prop :=
  p.α < q.α ∧ q.α < p.α + 1

def Rich (m : Model H s) : Prop :=
  ∀ i p, Valid H m.base p → gap (pic m i 0) p →
    ∃ i', pic m i' 0 = pic m i 0 ∧ pic m i' 1 = p

/-- Conditions on the underlying model, according to the row. -/
structure Scene (m : Model H s) : Prop where
  four : s.In 0 0 → EmptyFour H m.base ∧ ∀ i, Change H m.base (pic m i 0)
  five : s.In 1 8 → Five H m.base
  noShape : s.In 1 1 → NoShape H m.base
  shape : s.In 2 4 → Shape H m.base 0 1 2 3 4
  unparsed : s.In 2 2 → ∀ i, Unparsed ((pic m i 0).w false)
  crossing : s.In 3 4 → ∀ i, Collision H m.base (pic m i 0) (pic m i (last s.lot))
  triple : s.In 4 4 → ∀ i, Switch H m.base (pic m i 0) (pic m i 1) (pic m i 2)

  stripes : s.In 5 8 → AllStriped H m.base
  anchor : s.In 5 8 → ∀ i, Anchor H m.base (pic m i 0) false
  ordered : s.In 5 8 → ∀ i, Ordered (pic m i 0)
  test : s.In 5 8 → ∀ i, extra s.lot ↔ DifficultShot (pic m i 0)
  isolated : s.In 5 6 → ∀ i, Firm H m.base (pic m i 0) true true

  perfect : s.In 7 8 → 1 < h s.lot
  recurring : s.In 7 8 → ∀ i, Recurring H m.base (pic m i 0).α
  hasMate : s.In 7 8 → ∃ i, Mate H m.base (pic m i 0) (pic m i 1) false

  extraPhase : s.In 5 8 → extra s.lot → 1 < h s.lot ∧ Rich m

def Impossible : Prop :=
  ∀ r, r < 9 → ∀ {H : Cover} [H.Good] {s : Stage} (m : Model H s),
    s.lot = lot r → s.ix = r.setWidth 24 → ¬ Scene m

/-! ### Scene builders -/

namespace Builders

structure Nice (l : Lot) : Prop where
  valid : validLot l
  cap_eq : cap l = 5
  no3_eq : no3 l = false

def model (hl : Nice s.lot) (x : ℂ) (hb : Bounded H)
    (f : s.Slot → Frame H s.lot)
    (agree : ∀ i i' j, j < h s.lot → fixedPhase s.lot j →
      (f i).phase j = (f i').phase j) : Model H s where
  valid := hl.valid
  base := x
  bound z := by rw [hl.cap_eq]; exact hb z
  small := by simp [hl.no3_eq]
  frame := f
  agree := agree

def plain (k : Ix) (l : Lot) : Stage := ⟨l,k,Unit,inferInstance,fun _ => inferInstance⟩

lemma nice_one : Nice one := ⟨by unfold validLot; decide, rfl,rfl⟩
lemma nice_three : Nice three := ⟨by unfold validLot; decide, rfl,rfl⟩

def still (k : Ix) (x : ℂ) (hb : Bounded H) (p : Phase H) :
    Model H (plain k one) :=
  model nice_one x hb
    (fun _ => {
      phase := fun _ => p
      lt := by
        intro i j hij hj
        rw [show (plain k one).lot = one from rfl, show h one = 1 from rfl] at hj
        exact False.elim ((by decide : ∀ i j : J, i < j → ¬ j < 1) i j hij hj)
      span := fun _ => lt_add_one _
    }) (by intros; rfl)

lemma inactive {lo hi : Ix} {P : Prop} (r : Ix) (hr : s.ix = r)
    (hn : ¬ (lo ≤ r ∧ r ≤ hi)) : s.In lo hi → P := by
  subst r
  exact fun h => (hn h).elim

variable [H.Good]

lemma four (im : Impossible) (he : EmptyFour H x) (hp : Valid H x p)
    (hc : Change H x p) : False := by
  obtain ⟨a,rfl⟩ := exists_seen hp
  apply im 0 (by decide) (still 0 x he.bound a) (by decide) (by decide)
  refine' { four := fun _ => ⟨he,fun _ => hc⟩, .. }
  all_goals exact inactive 0 rfl (by decide)

lemma shape (im : Impossible) (hf : Five H x) (hn : NoShape H x) : False := by
  obtain ⟨p,hp,_⟩ := exists_shot H x 0
  obtain ⟨a,_⟩ := exists_seen hp
  apply im 1 (by decide) (still 1 x hf.bound a) (by decide) (by decide)
  refine' { five := fun _ => hf, noShape := fun _ => hn, .. }
  all_goals exact inactive 1 rfl (by decide)

lemma parse (im : Impossible) (hf : Five H x) (hs : Shape H x 0 1 2 3 4)
    (hp : Valid H x p) (hu : Unparsed (p.w false)) : False := by
  obtain ⟨a,rfl⟩ := exists_seen hp
  apply im 2 (by decide) (still 2 x hf.bound a) (by decide) (by decide)
  refine' {
    five := fun _ => hf
    shape := fun _ => hs
    unparsed := fun _ _ => hu
    ..
  }
  all_goals exact inactive 2 rfl (by decide)

lemma single (im : Impossible) (hf : Five H x) (hs : Shape H x 0 1 2 3 4)
    (hp : Valid H x p) (hc : Collision H x p p) : False := by
  obtain ⟨a,rfl⟩ := exists_seen hp
  apply im 3 (by decide) (still 3 x hf.bound a) (by decide) (by decide)
  refine' {
    five := fun _ => hf
    shape := fun _ => hs
    crossing := fun _ _ => hc
    ..
  }
  all_goals exact inactive 3 rfl (by decide)

def chain (a b c : Phase H) (hab : a.α < b.α) (hbc : b.α < c.α)
    (hca : c.α < a.α + 1) : Frame H three where
  phase i := if i = 0 then a else if i = 1 then b else c
  lt := by
    have cases : ∀ i j : J, i < j → j < h three →
        (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by decide
    intro i j hij hj
    rcases cases i j hij hj with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hab
    · exact hab.trans hbc
    · exact hbc
  span := by
    intro j _
    simp only [ite_true]
    split
    · exact lt_add_one _
    split
    · exact hbc.trans hca
    · exact hca

lemma triple {m : Shot} (im : Impossible) (hf : Five H x) (hs : Shape H x 0 1 2 3 4)
    (hp : Valid H x p) (hm : Valid H x m) (hq : Valid H x q)
    (h₁ : p.α < m.α) (h₂ : m.α < q.α) (h₃ : q.α < p.α + 1)
    (hc : Collision H x p q) (hw : Switch H x p m q) : False := by
  obtain ⟨a,rfl⟩ := exists_seen hp
  obtain ⟨b,rfl⟩ := exists_seen hm
  obtain ⟨c,rfl⟩ := exists_seen hq
  let m : Model H (plain 4 three) :=
    model nice_three x hf.bound (fun _ => chain a b c h₁ h₂ h₃) (by intros; rfl)
  apply im 4 (by decide) m (by decide) (by decide)
  refine' {
    five := fun _ => hf
    shape := fun _ => hs
    crossing := fun _ _ => hc
    triple := fun _ _ => hw
    ..
  }
  all_goals exact inactive 4 rfl (by decide)

end Builders

namespace Builders

structure FlipLot (l : Lot) : Prop extends Nice l where
  short : h l ≤ 2
  move : extra l → 1 < h l ∧ ¬ fixedPhase l 1

lemma flip_one : FlipLot one := ⟨nice_one,by decide,by unfold fixedPhase; decide⟩
lemma flip_two : FlipLot two :=
  ⟨⟨by unfold validLot; decide,rfl,rfl⟩,by decide,by unfold fixedPhase; decide⟩
lemma flip_hard : FlipLot hard :=
  ⟨⟨by unfold validLot; decide,rfl,rfl⟩,by decide,by unfold fixedPhase; decide⟩

def ok (a b : Phase H) : Prop := a.α < b.α ∧ b.α < a.α + 1

/-- The slot may vary the second phase only when extra. -/
def stage (l : Lot) (k : Ix) (a b : Phase H) (h : ok a b) : Stage where
  lot := l
  ix := k
  Slot := {c : Phase H // ok a c ∧ (¬ extra l → c = b)}
  has := ⟨⟨b,h,fun _ => rfl⟩⟩
  simple := by
    intro h
    have hn : ¬ extra l := by simp [extra,h]
    exact ⟨fun i j => Subtype.ext ((i.property.2 hn).trans (j.property.2 hn).symm)⟩

def shortFrame {l : Lot} (hl : FlipLot l) (a b : Phase H) (hab : ok a b) :
    Frame H l where
  phase j := if j = 1 then b else a
  lt := by
    have cases : ∀ i j : J, i < j → j < 2 → i = 0 ∧ j = 1 := by decide
    intro i j hij hj
    obtain ⟨rfl,rfl⟩ := cases i j hij (Nat.lt_of_lt_of_le hj hl.short)
    exact hab.1
  span := by
    intro j _
    change _ < a.α + 1
    split
    · exact hab.2
    · exact lt_add_one _

def flipModel {l : Lot} (hl : FlipLot l) (k : Ix) (x : ℂ) (hb : Bounded H)
    (a b : Phase H) (hab : ok a b) : Model H (stage l k a b hab) :=
  model hl.toNice x hb
    (fun i => shortFrame hl a i.val i.property.1) (by
      intro i i' j _ hj
      change (if j = 1 then i.val else a) = if j = 1 then i'.val else a
      split
      · subst j
        have hn : ¬ extra l := fun h => (hl.move h).2 hj
        exact (i.property.2 hn).trans (i'.property.2 hn).symm
      · rfl)

lemma flipRich {l : Lot} (hl : FlipLot l) (k : Ix) (x : ℂ) (hb : Bounded H)
    (a b : Phase H) (hab : ok a b) (he : extra l) :
    Rich (flipModel hl k x hb a b hab) := by
  intro i p hp hg
  change Valid H x p at hp
  obtain ⟨c,rfl⟩ := exists_seen hp
  exact ⟨⟨c,hg,fun hn => (hn he).elim⟩,rfl,rfl⟩

lemma too_low {lo hi : Ix} {P : Prop} (hr : 5 ≤ s.ix)
    (hl : hi < 5) : s.In lo hi → P := fun hi =>
  (Nat.not_lt_of_ge (Nat.le_trans hr hi.2) hl).elim

variable [H.Good]

lemma flip (im : Impossible) (hf : Five H x) (hs : AllStriped H x)
    (hp : Valid H x p) (ha : Anchor H x p false) (ho : Ordered p)
    (hq : Valid H x q) (hg : gap p q)
    (r : Row) (hl : FlipLot (lot r))
    (hr : r < 9 ∧ 5 ≤ r.setWidth 24)
    (he : extra (lot r) ↔ DifficultShot p)
    (hi : r.setWidth 24 ≤ 6 → Firm H x p true true)
    (hm : 7 ≤ r.setWidth 24 → 1 < h (lot r) ∧ Mate H x p q false) : False := by
  obtain ⟨a,rfl⟩ := exists_seen hp
  obtain ⟨b,rfl⟩ := exists_seen hq
  apply im r hr.1 (flipModel hl _ x hf.bound a b hg) rfl rfl
  refine' {
    five := fun _ => hf
    stripes := fun _ => hs
    anchor := fun _ _ => ha
    ordered := fun _ _ => ho
    test := fun _ _ => he
    isolated := fun h _ => hi h.2
    perfect := fun h => (hm h.1).1
    recurring := fun h _ => (hm h.1).2.anchor_rec
    hasMate := fun h => ⟨⟨b,hg,fun _ => rfl⟩,(hm h.1).2⟩
    extraPhase := fun _ e => ⟨(hl.move e).1,flipRich _ _ _ _ _ _ _ e⟩
    ..
  }
  all_goals exact too_low hr.2 (by decide)

lemma isolated (im : Impossible) (hf : Five H x) (hs : AllStriped H x)
    (hp : Valid H x p) (ha : Anchor H x p false) (ho : Ordered p)
    (hi : Firm H x p true true) : False := by
  obtain ⟨θ,hθ⟩ := exists_between (lt_add_one p.α)
  obtain ⟨q,hq,rfl⟩ := exists_shot H x θ
  by_cases hd : DifficultShot p
  · exact flip im hf hs hp ha ho hq hθ 6 flip_hard (by decide)
      (iff_of_true (by decide) hd)
      (fun _ => hi) (by intro h; contradiction)
  · exact flip im hf hs hp ha ho hq hθ 5 flip_one (by decide)
      (iff_of_false (by decide) hd)
      (fun _ => hi) (by intro h; contradiction)

lemma perfect (im : Impossible) (hf : Five H x) (hs : AllStriped H x)
    (hp : Valid H x p) (ha : Anchor H x p false) (ho : Ordered p)
    (hq : Valid H x q) (hm : Mate H x p q false) : False := by
  by_cases hd : DifficultShot p
  · exact flip im hf hs hp ha ho hq hm.gap 8 flip_hard (by decide)
      (iff_of_true (by decide) hd)
      (by intro h; contradiction) (fun _ => ⟨by decide,hm⟩)
  · exact flip im hf hs hp ha ho hq hm.gap 7 flip_two (by decide)
      (iff_of_false (by decide) hd)
      (by intro h; contradiction) (fun _ => ⟨by decide,hm⟩)

end Builders

lemma Impossible.tests (im : Impossible) : Tests where
  four := Builders.four im
  shape := Builders.shape im
  parse := Builders.parse im
  single := Builders.single im
  triple := Builders.triple im
  isolated := Builders.isolated im
  perfect := Builders.perfect im

end OAI.Geometry.PlaneColoring.Parity.Circuit
