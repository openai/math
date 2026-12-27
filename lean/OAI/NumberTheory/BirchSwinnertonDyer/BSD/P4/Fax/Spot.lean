module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Roll

/-!
# Agreement on a spot; unsagged records
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}
variable {i j : W.I} {E : Cut Seam} {t : W.T}

abbrev Reel.det (R : Reel W b) (n : ℕ) : Sense C.R ℓ W.I := (R.v n).sense
abbrev Reel.tw (R : Reel W b) (n : ℕ) : TMap W.T (STw ℓ W.I) := (R.v n).tw W.dial

namespace Node
variable {w : Wrd W.I} {x y z s : Node R n} {X : x.Val w} {Y : y.Val w} {Z : z.Val w}

/-- Two values agree upon mapping both to the indicated spot. -/
def Meet (X : x.Val w) (Y : y.Val w) (s : Node R n) : Prop :=
  ∃ (a : x.Up s) (d : y.Up s), a.go X = d.go Y

def Van (X : x.Val w) (s : Node R n) : Prop :=
  ∃ a : x.Up s, a.go X = 0

namespace Meet

lemma symm (h : Meet X Y s) : Meet Y X s :=
  let ⟨_,_,e⟩ := h
  ⟨_,_,e.symm⟩

lemma up (h : Meet X Y s) (a : s.Up z) : Meet X Y z := by
  obtain ⟨f,g,e⟩ := h
  exact ⟨f.via a,g.via a,by rw [← f.chain a, ← g.chain a,e]⟩

lemma trans (h : Meet X Y s) (k : Meet Y Z s) : Meet X Z s :=
  let ⟨_,_,e⟩ := h
  let ⟨_,_,d⟩ := k
  ⟨_,_,e.trans d⟩

lemma eq (m : Meet X Y s) (a : x.Up s) (d : y.Up s) :
    a.go X = d.go Y :=
  let ⟨_,_,e⟩ := m; e

lemma van (m : Meet X Y s) (h : Van Y s) : Van X s :=
  let ⟨_,_,e⟩ := m; ⟨_,e.trans h.choose_spec⟩

lemma van_zero (m : Meet X Y s) (h : Y = 0) : Van X s := by
  obtain ⟨_,_,e⟩ := m
  exact ⟨_,e.trans (by rw [h,map_zero])⟩

lemma cancel (h : s.Up z) (mono : Function.Injective (h.go (w := w)))
    (a : x.Up s) (d : y.Up s) (m : Meet X Y z) :
    Meet X Y s :=
  ⟨a,d,mono (by rw [a.chain,d.chain]; exact m.eq ..)⟩

lemma of_go (a : x.Up y) (h : a.go X = Y) : Meet X Y y :=
  ⟨a,.refl _,by simpa⟩

lemma as_go (m : Meet X Y y) (a : x.Up y) : a.go X = Y := by
  simpa using m.eq a (.refl _)

end Meet

lemma Van.up (h : Van X s) (a : s.Up z) : Van X z :=
  let ⟨f,e⟩ := h
  ⟨f.via a,by rw [← f.chain a,e,map_zero]⟩

lemma Up.meet (a : x.Up y) (X : x.Val w) : Meet X (a.go X) y := .of_go a rfl

lemma Up.meet_recd (a : x.Up y) (e : x.Hears i) (e' : y.Hears i)
    {c} {X : x.Val (m.word i c)} {Y : y.Val (m.word i c)}
    (h : a.go X = Y) (r) :
    Meet (recd X r) (recd Y r) y :=
  .of_go a (by rw [← h,a.recd_go e e'])

lemma Up.zero (a : x.Up y) {p}
    (k : (R.det n).Killed y.pg.ps p) (le : x.t + p.val ≤ y.t) (X : x.Val w) :
    a.go X = 0 := by
  change X ≫ a.turn.hom w = 0
  rw [Page.Turn.hom,(a.turn.step w).hom_eq_zero (k w) le,Functor.map_zero,Limits.comp_zero]

end Node

variable [Subsingleton W.α] {d J : Cut ℝ}

abbrev Reel.win (R : Reel W b) (n) (i : W.I) (t : W.T) (a) :=
  (m.groove i t a).node R n

abbrev Reel.sag (R : Reel W b) (n) (i : W.I) (t : W.T) (d a) :=
  (m.sag i t d a).node R n

abbrev Node.RowVals (x : Node R n) := m.Ch ℓ → x.Val 1

structure Straight (B : b.Lane) (f : (R.sag n i t d J).Reads)
    (g : (R.win n i t J).RowVals) : Prop where
  dom : B.Dom f
  meet (r) : B.ok r → Meet (g r) (f r) (R.sag n i t d J)

variable {B : b.Lane} {f : (R.sag n i t d J).Reads}

abbrev Msg.early (m : Msg) (i : W.I) (t : W.T) (d) :=
  m.groove i (t + m.drift i d.val) d

lemma Msg.head_of_sag (m : Msg) (d J : Cut ℝ) :
    (m.sag i t d J).Up (m.early i t d) :=
  m.short (show d.val ≤ _ from le_add_of_nonneg_left J.2)

lemma Msg.stripe_sag (m : Msg) (d J : Cut ℝ) :
    (m.groove i t J).Stripe (m.sag i t d J) (m.early i t d) :=
  m.stripe rfl rfl

lemma Straight.zero {g} (a : Straight B f g)
    {r : m.Ch ℓ} (hr : r * B.P = 0) : g r = 0 :=
  (m.stripe_sag d J).inj (m.delay d le_rfl)
    ((a.meet _ (B.ann hr)).as_go _ |>.trans (by rw [a.dom _ hr,map_zero]))

lemma Straight.of_early (dom : B.Dom f)
    (h : ∀ r, B.ok r → (m.head_of_sag d J).see.go (f r) = 0) :
    ∃ g, Straight B f g := by
  choose! g hg using fun r ok => (m.stripe_sag d J).kernel
    (m.delay d le_rfl) (m.head_of_sag d J) _ (h r ok)
  exact ⟨g,dom,fun r ok => .of_go (m.delay d le_rfl).see (hg r ok)⟩

lemma Straight.delay (d : Cut ℝ) {c}
    (x : (R.win n i t J).Val (m.word i c)) (dom : B.Dom (recd x)) :
    Straight B (recd ((m.delay d le_rfl).see.go x)) (recd x) where
  dom r h := by rw [Node.Up.recd_go _ m.hears m.hears,dom r h,map_zero]
  meet r _ := Node.Up.meet_recd _ m.hears m.hears rfl _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
