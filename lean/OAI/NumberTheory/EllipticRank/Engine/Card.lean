module
public import OAI.NumberTheory.EllipticRank.Engine.Entail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

/-- Guard and output expression. On wires, to serve as zone presentation. -/
@[ext] structure Card (B : Budget G s) (a : Target s) where
  g : Guard s
  x : Expr a
  ok : B.Ok g
  good : B.Good x

namespace Card

abbrev space := (internalSpace Dyn.{1}).prod (internalSpace Dyn.{1})

instance : Law (Card B a) space := Law.pull (fun E => (E.g,E.x))
instance : AllLegal (Card B a) :=
  ⟨fun E I => ⟨legal_all E.g I,legal_all E.x I⟩⟩

@[legal] theorem legal_mk : Legal (@Card.mk _ _ B) := by
  legal_intro I a ha g hg x hx ok hok good hgood
  exact ⟨hg,hx⟩

@[legal] theorem legal_g : Legal (@Card.g _ _ B) := by
  legal_intro I a ha E h; exact h.1

@[legal] theorem legal_x : Legal (@Card.x _ _ B) := by
  legal_intro I a ha E h; exact h.2

variable (E : Card B a)

def into (f : Socket s) : Card B a :=
  ⟨plug f ▷ E.g,plug f ⋆ₑ E.x,E.ok.inPlug f,E.good.inPlug f⟩

@[legal] theorem legal_into : Legal (@into _ _ B) := by unfold into; legal

def On (U : Region s) := E.g.On U ∧ E.x.On U

theorem on_into (f) : (E.into f).On f.range :=
  ⟨E.g.onPlug f,E.x.onPlug f⟩

@[simp] theorem into_into (f i) : (E.into f).into i = E.into (i.comp f) := by
  apply Card.ext
  · simp [into,← Op.mul_load]
  · simp [into,← Op.mul_act]

theorem On.mono {E : Card B a} {U V} (h : E.On U) (l : U ⊆ V) : E.On V :=
  ⟨h.1.mono l,h.2.mono l⟩

theorem On.congr {E : Card B a} {U} (h : E.On U) {f i : Socket s}
    (e : ∀ j ∈ U, f j = i j) : E.into f = E.into i :=
  Card.ext (h.1.post_congr _ _ 0 e) (h.2.post_congr _ _ 0 e)

/-- Guard with lock to another expression. -/
def lock (r : Sensor a) (y : Expr a) : Guard s :=
  E.g ⊔ {see r 0 (E.x-y)}

/-- Guard with output test. -/
def full (r : Sensor a) : Guard s :=
  E.g ⊔ {see r 0 E.x}

@[legal] theorem legal_lock : Legal (@lock _ _ B) := by unfold lock; legal
@[legal] theorem legal_full : Legal (@full _ _ B) := by unfold full; legal

@[simp] theorem lock_zero (r) : E.lock r 0 = E.full r := by simp [lock,full]

theorem plug_lock (f r y) : plug f ▷ E.lock r y = (E.into f).lock r (plug f ⋆ₑ y) := by
  simp [lock,into]

theorem plug_full (f r) : plug f ▷ E.full r = (E.into f).full r := by simp [full,into]

variable {r : Sensor a}

theorem ok_lock (hr : B.sense r) {y} (hy : B.Good y) : B.Ok (E.lock r y) :=
  E.ok.sup (Budget.see_ok hr (by trop) (E.good.sub hy))

theorem ok_full (hr : B.sense r) : B.Ok (E.full r) :=
  E.ok.sup (Budget.see_ok hr (by trop) E.good)

variable {E} {U : Region s}

theorem On.lock (h : E.On U) (r) {y : Expr a} (hy : y.On U) :
    (E.lock r y).On U := by simp [Card.lock,h.1,h.2.sub hy]

theorem On.full (h : E.On U) (r) : (E.full r).On U := by simp [Card.full,h.1,h.2]

theorem On.cut_lock (h : E.On U) (r) {y : Expr a} (hy : y.On Uᶜ) :
    cut U ▷ E.lock r y = E.full r := by
  simp [Card.lock,Card.full,h.1.cut_eq,h.2.cut_eq,hy.cut_zero]
