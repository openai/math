module

public import OAI.NumberTheory.Langlands.LatticeModifications.Growing
public import OAI.NumberTheory.Langlands.Echo

/-!
# Changing the outfit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet

variable (q : Fleet) (w : Height)

/-- A new outfit on the same boat and stationary wires. -/
structure Outfit where
  ambient : Graded q.K.op PIT.Grade
  d : Suit (ambient.moveAlong q.spineD)
  a : q.I → Suit (ambient.moveAlong q.spineA)

variable {q} (x : q.Outfit)

@[instance_reducible]
def Outfit.fleet : Fleet where
  toUniform := {q.toUniform with ambient := x.ambient}
  dressD := x.d
  dressA := x.a

open Supply Filter

structure Tailor (x : q.Outfit) (T : Tokens) : Prop where
  ambient : q.ambient.Covers x.ambient T
  d : q.CD.Kin x.fleet.CD T
  a : ∀ᶠ i in q.U.f, (q.CA i).Kin (x.fleet.CA i) T

namespace Tailor

variable {x} {T : Tokens} (t : Tailor x T)
variable {X Y : q.N} {g : PIT.Grade}

include t

lemma covers : q.R.Covers x.fleet.R T :=
  t.ambient.moveAlong q.spine

lemma coeff (hg : Housed T g) : q.coeff g = x.fleet.coeff g :=
  t.covers.obj hg

lemma legal (hg : Housed T g) {f : q.DCar g X Y} {f' : x.fleet.DCar g X Y}
    (p : (q.ink w).Legal f) (e : f.Twin f') :
    (x.fleet.ink w).Legal f' :=
  (t.d.same hg).legal e rfl p

omit t in
private lemma lowA {Z Z' : q.N} (z : Z = Z')
    {p : q.Bags w Z} {p' : q.Bags w Z'} (s : ∀ᶠ i in q.U.f, HEq (p i) (p' i)) :
    HEq (q.ship w Z p) (q.ship w Z' p') := by
  subst Z'
  refine heq_of_eq (le_antisymm ((q.ferry w).mono _ ?_) ((q.ferry w).mono _ ?_))
  · exact s.mono fun _ e => (eq_of_heq e).le
  · exact s.mono fun _ e => (eq_of_heq e).ge

omit t in
private lemma together {Z Z' : q.N} (z : Z = Z')
    {a b : Sb (q.ev w Z)} {a' b' : Sb (q.ev w Z')}
    (d : HEq a a') (e : HEq b b') : HEq (a ⊔ b) (a' ⊔ b') := by
  subst Z'
  cases d
  cases e
  rfl

lemma loD (Y : q.N) (hg : Housed T g) : HEq (q.loD w Y g) (x.fleet.loD w Y g) :=
  let low := fun m : Mount (q.D.eye w) => q.wash w m.wire m.q.lo
  (t.d.same hg).plate (q.D.eye w) Y |>.rec
    (motive := fun m _ => HEq (q.loD w Y g) (low m)) (by rfl)

lemma loA (Y : q.N) (hg : Housed T g) : HEq (q.loA w Y g) (x.fleet.loA w Y g) := by
  apply lowA w (congrArg (Y ⊗ₒ ·) (t.coeff hg))
  filter_upwards [t.a] with i hi
  exact ((hi.same hg).plate (q.A.eye w) (q.each Y i)).rec
    (motive := fun m _ => HEq (q.plateA w Y g i).q.lo m.q.lo) (by rfl)

lemma J (Y : q.N) (hg : Housed T g) : HEq (q.J w Y g) (x.fleet.J w Y g) :=
  together w (congrArg (Y ⊗ₒ ·) (t.coeff hg)) (t.loD w Y hg) (t.loA w Y hg)

omit [Wires.ExtensionKit] t in
private lemma submem {C : Ac} [Abel C] {V W W' : C} {p : Sb W} {p' : Sb W'}
    {f g : Mor V W} {f' g' : Mor V W'}
    (df : ArrowEq f f') (dg : ArrowEq g g') (dp : HEq p p')
    (v) (h : f v - g v ∈ p) : f' v - g' v ∈ p' := by
  cases df; cases dg; cases dp; exact h

lemma near (hg : Housed T g) {c d : q.ECar w g X Y}
    {c' d' : x.fleet.ECar w g X Y} (p : q.Near w c d)
    (e : c.Twin c') (s : d.Twin d') :
    x.fleet.Near w c' d' :=
  fun v => submem e.arr s.arr (t.J w Y hg) v (p v)

omit t in
private lemma changeD {Y Y' : q.N} {f : q.D.B.Arr X Y} {f' : q.D.B.Arr X Y'}
    {a : q.HE w X Y} {a' : q.HE w X Y'} (y : Y = Y') (e : ArrowEq f f') (s : ArrowEq a a')
    (p : q.SeesD w f a) : q.SeesD w f' a' := by
  subst Y'
  rwa [← e.eq, ← s.eq]

lemma liftD (hg : Housed T g) {f : q.DCar g X Y} {f' : x.fleet.DCar g X Y}
    {c : q.ECar w g X Y} {c' : x.fleet.ECar w g X Y}
    (p : q.LiftD w f c) (e : f.Twin f') (s : c.Twin c') :
    x.fleet.LiftD w f' c' := by
  obtain ⟨u,r,p⟩ := p
  have d := u.twin_clone (t.d.ambient.obj hg)
  exact ⟨_,(t.d.same hg).rep e d r,
    changeD w (congrArg (Y ⊗ₒ ·) (t.coeff hg)) d.arr s.arr p⟩

omit t in
private lemma changeA {Y Y' : q.N} {f : q.Fam X Y} {f' : q.Fam X Y'}
    {a : q.HE w X Y} {a' : q.HE w X Y'} (y : Y = Y') (e : ∀ᶠ i in q.U.f, ArrowEq (f i) (f' i))
    (s : ArrowEq a a') (p : q.SeesA w f a) : q.SeesA w f' a' := by
  subst Y'
  refine ⟨Eq.trans ((q.ferry w).congr X Y ?_) (p.eq.trans s.eq)⟩
  exact e.mono fun _ h => congrArg _ h.eq.symm

lemma liftA (hg : Housed T g) {f : q.ACar g X Y} {f' : x.fleet.ACar g X Y}
    {c : q.ECar w g X Y} {c' : x.fleet.ECar w g X Y}
    (p : q.LiftA w f c) (e : ∀ᶠ i in q.U.f, (f i).Twin (f' i)) (s : c.Twin c') :
    x.fleet.LiftA w f' c' := by
  classical
  obtain ⟨u,r,p⟩ := p
  obtain ⟨_,v,rv,-⟩ := x.fleet.hasA w X Y f'
  let ok := fun i => (q.CA i).Kin (x.fleet.CA i) T ∧ (f i).Twin (f' i)
  let u' : x.fleet.AOver g X Y := fun i => if ok i then (u i).clone _ else v i
  have d (i) (h : ok i) : (u i).Twin (u' i) := by
    rw [show u' i = _ from ite_eq_left h]
    exact (u i).twin_clone (h.1.ambient.obj hg)
  refine ⟨u', fun i => ?_, changeA w (congrArg (Y ⊗ₒ ·) (t.coeff hg)) ?_ s.arr p⟩
  · by_cases h : ok i
    · exact (h.1.same hg).rep h.2 (d i h) (r i)
    · simpa only [u',ite_eq_right h] using rv i
  · exact (t.a.and e).mono fun i h => (d i h).arr

lemma echo (hg : Housed T g) {f : q.DCar g X Y} {i : q.ACar g X Y}
    {f' : x.fleet.DCar g X Y} {i' : x.fleet.ACar g X Y}
    (p : q.Echo w f i) (e : f.Twin f') (s : ∀ᶠ j in q.U.f, (i j).Twin (i' j)) :
    x.fleet.Echo w f' i' := by
  obtain ⟨c,d,l,a,p⟩ := p
  have cc := c.twin_clone (t.covers.obj hg)
  have dd := d.twin_clone (t.covers.obj hg)
  exact ⟨_,_,t.liftD w hg l e cc,t.liftA w hg a s dd,t.near w hg p cc dd⟩

end Tailor

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
