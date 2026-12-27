module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FrameLaw

/-!
# Fixed-root diagrams at finite stages

`Spot p` is a region of stars with fixed root. Keeping these regions
arbitrary (not necessarily closed under shrinking) lets us check the
cube tests on finite regions. This is useful both for choosing common
stage ranges and for realization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

universe v u

variable {p : Cfg}

structure Spot (p : Cfg) where
  locus : Scene → Prop
  ok : locus ≤ p.Ok
  fix : ∀ {s t}, locus s → locus t → s.root = t.root

namespace Spot
variable (q : Spot p)

abbrev Stars := Subtype q.locus

@[instance_reducible]
def play (s : q.Stars) : p.Plays :=
  ⟨_, q.ok _ s.property⟩

theorem elem {s t : q.Stars} (f : s ⟶ t) :
    Elem (q.play s) (q.play t) :=
  ⟨f.le,q.fix s.property t.property⟩

def inside (A : Set ℝ) : Prop :=
  ∀ s : q.Stars, ↑s.val.face ⊆ A

def Paid (r : Rate p) (c : ℝ) (a : PVec p) : Prop :=
  ∀ s, r.High (q.play s) c a

variable {r : Rate p} {q} {c d : ℝ} {a b : PVec p}

theorem Paid.mono (h : q.Paid r c a) (ab : a ≤ b) : q.Paid r c b :=
  fun s ↦ (h s).mono ab

theorem Paid.lower (h : q.Paid r d a) (cd : c ≤ d) : q.Paid r c a :=
  fun s ↦ (h s).lower cd


theorem Paid.trip (h : q.Paid r c a) (k : q.Paid r d b)
    (cd : c ≤ d) (ab : a ≤ b) {s t : q.Stars} (f : s ⟶ t) :
    r.Trip (q.play s) (q.play t) c a d b :=
  .elem (q.elem f) (h s) (k t) cd ab

theorem Paid.go (h : q.Paid r c a) {s t : q.Stars} (f : s ⟶ t) :
    r.Trip (q.play s) (q.play t) c a c a :=
  h.trip h le_rfl le_rfl f

open Filter

theorem eventually_paid (q : Spot p) [Finite q.Stars] (r : Rate p) (c : ℝ) :
    ∀ᶠ a in atTop, q.Paid r c a :=
  eventually_all.mpr fun _ ↦ r.eventually_high _ _


end Spot

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FrameLaw

variable {r : Rate p} {X : Raw p C} (h : FrameLaw X r)
  {q : Spot p} {c d : ℝ} {a b : PVec p}

/-- Sections with a common pole. -/
def upper (ha : q.Paid r c a) : q.Stars ⥤ C where
  obj s := X.high (q.play s) c a
  map f := X.carry (q.elem f).le _ _ _ _
  map_id _ := h.carry_id ..
  map_comp f g := (h.carry_carry (ha.go f) (ha.go g) (ha.go (f ≫ g))).symm


def upperMap (ha : q.Paid r c a) (hb : q.Paid r d b) (cd : c ≤ d) (ab : a ≤ b) :
    h.upper ha ⟶ h.upper hb where
  app _ := X.carry le_rfl _ _ _ _
  naturality s t f :=
    (h.carry_carry (ha.go f) ((ha t).trip (hb t) cd ab) (ha.trip hb cd ab f)).trans
      (h.carry_carry ((ha s).trip (hb s) cd ab) (hb.go f) (ha.trip hb cd ab f)).symm

abbrev raise (ha : q.Paid r c a) (ab : a ≤ b) :=
  h.upperMap ha (ha.mono ab) le_rfl ab

abbrev pushCut (ha : q.Paid r d a) (cd : c ≤ d) :=
  h.upperMap (ha.lower cd) ha cd le_rfl

def strip (q : Spot p) (v : p.V) (k l : ℝ) : q.Stars ⥤ C where
  obj s := X.band (q.play s) v k l
  map f := X.scroll (q.elem f).le v k l k l
  map_id _ := h.scroll_id ..
  map_comp f g := (h.scroll_scroll (.elem (q.elem f) le_rfl le_rfl)
    (.elem (q.elem g) le_rfl le_rfl) (.elem (q.elem (f ≫ g)) le_rfl le_rfl)).symm

end FrameLaw

namespace SightLaw

variable {X : Sight p C} (h : SightLaw X)

def slice (q : Spot p) (I : Slab) : q.Stars ⥤ C where
  obj s := X.step (q.play s) I
  map f := X.turn ((q.elem f).pass le_rfl)
  map_id _ := h.turn_id ..
  map_comp _ _ := (h.turn_turn ..).symm

end SightLaw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
