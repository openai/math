module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Clearance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Lift

/-!
# Echo of carriers
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
open LatticeModifications

namespace LatticeModifications.Graded.Veil

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable [Abel C] {R : Graded N G} {F : AF N C} {a : Active F} {I : R.Veil a}
variable {g : G} {X Y : N}
variable {f f' k k' : Car R a g X Y}

lemma Near.add (h : I.Near f f') (j : I.Near k k') : I.Near (f + k) (f' + k') := by
  intro x
  rw [Car.arr_add, Car.arr_add, Mor.add_apply, Mor.add_apply, add_sub_add_comm]
  exact (I.cut _ _).add_mem (h x) (j x)

lemma near_iff : I.Near f f' ↔ (f.arr + -f'.arr).range ≤ I.cut Y g := by
  constructor
  · rintro h _ ⟨x,rfl⟩
    rw [Mor.add_apply, Mor.neg_apply, ← sub_eq_add_neg]
    exact h x
  · intro h x
    apply h
    exact ⟨x,by rw [Mor.add_apply, Mor.neg_apply, ← sub_eq_add_neg]⟩

end LatticeModifications.Graded.Veil

namespace ArithmeticShtukas.Yard.Fleet

open Filter Graded.Veil

private lemma low {B : Bench} {r : Graded B.N PIT.Grade} {s : Coat r}
    (e : Socket B) {X Y : B.N} {g} {u : Car s.B B.A g X Y}
    (p : s.Rep 0 u) :
    (e.eye.map u.arr).range ≤ (s.plate e.eye Y g).q.lo := by
  rintro _ ⟨x,rfl⟩
  apply (Sq.mem_lo _).mpr
  have h := p.has e.eye x
  rw [Car.arr_zero, Bench.Eye.map_zero, Mor.zero_apply] at h
  exact h

variable [Wires.ExtensionKit.{0,0}]
variable (q : Fleet) (w : Height)
variable {g h k : PIT.Grade} {X Y Z : q.N}

abbrev Near (c d : q.ECar w g X Y) := (q.veil w).Near c d

def Echo (f : q.DCar g X Y) (i : q.ACar g X Y) : Prop :=
  ∃ c d, q.LiftD w f c ∧ q.LiftA w i d ∧ q.Near w c d

lemma echo_zero (g) (X Y) : q.Echo w (0 : q.DCar g X Y) (fun _ => 0) :=
  ⟨_,_,q.liftD_zero .., q.liftA_zero .., (q.veil w).refl _⟩

lemma echo_pure {f : q.D.B.Arr X Y} {i : q.Fam X Y} {u : q.HE w X Y}
    (p : q.SeesD w f u) (a : q.SeesA w i u) :
    q.Echo w (.pure _ _ f) (fun j => .pure _ _ (i j)) :=
  ⟨_,_,q.liftD_pure w p, q.liftA_pure w a, (q.veil w).refl _⟩

variable {q w}
variable {f : q.DCar g X Y} {i i' : q.ACar g X Y} {c d : q.ECar w g X Y}

lemma LiftD.nearD (p : q.LiftD w f c) (a : q.LiftD w f d) :
    (q.veilD w).Near c d := by
  obtain ⟨u,r,s⟩ := p.add a.neg
  rw [add_neg_cancel] at r
  exact near_iff.mpr (s.sees.range (low (q.D.socket w) r))

lemma LiftD.near (p : q.LiftD w f c) (a : q.LiftD w f d) : q.Near w c d :=
  fun x => (le_sup_left : q.loD w Y g ≤ q.J w Y g) (p.nearD a x)

lemma LiftA.nearA (p : q.LiftA w i c) (a : q.LiftA w i' d) (e : ∀ᶠ j in q.U.f, i j = i' j) :
    (q.veilA w).Near c d := by
  obtain ⟨u,r,s⟩ := p.add a.neg
  refine near_iff.mpr (s.sees.range (p := fun j => (q.plateA w Y g j).q.lo) ?_)
  filter_upwards [e] with j ej
  apply low (q.A.socket w)
  have h := r j
  dsimp only at h
  erw [ej, add_neg_cancel] at h
  exact h

lemma LiftA.near_ae (p : q.LiftA w i c) (a : q.LiftA w i' d)
    (e : ∀ᶠ j in q.U.f, i j = i' j) : q.Near w c d :=
  fun x => (le_sup_right : q.loA w Y g ≤ q.J w Y g) (p.nearA a e x)

lemma LiftA.near (p : q.LiftA w i c) (a : q.LiftA w i d) : q.Near w c d :=
  p.near_ae a (.of_forall fun _ => rfl)

namespace Echo

lemma legal (p : q.Echo w f i) : (q.ink w).Legal f := by
  obtain ⟨_,_,a,-⟩ := p
  exact a.legal

lemma near (p : q.Echo w f i) (a : q.LiftD w f c) (b : q.LiftA w i d) :
    q.Near w c d := by
  obtain ⟨_,_,r,s,p⟩ := p
  exact (a.near r).trans (p.trans (s.near b))

lemma ae (p : q.Echo w f i) (e : ∀ᶠ j in q.U.f, i j = i' j) : q.Echo w f i' := by
  obtain ⟨_,_,r,s,p⟩ := p
  obtain ⟨_,t⟩ := q.hasA w X Y i'
  exact ⟨_,_,r,t,p.trans (s.near_ae t e)⟩

lemma add {f' : q.DCar g X Y} (p : q.Echo w f i) (a : q.Echo w f' i') :
    q.Echo w (f + f') (fun j => i j + i' j) := by
  obtain ⟨_,_,r,s,p⟩ := p
  obtain ⟨_,_,r',s',a⟩ := a
  exact ⟨_,_,r.add r', s.add s', p.add a⟩

lemma thenTo {f' : q.DCar h Y Z} {i' : q.ACar h Y Z}
    (p : q.Echo w f i) (a : q.Echo w f' i') (e : g + h = k) :
    q.Echo w (f.thenTo f' e) (fun j => (i j).thenTo (i' j) e) := by
  obtain ⟨_,_,r,s,p⟩ := p
  obtain ⟨_,_,r',s',a⟩ := a
  exact ⟨_,_,r.thenTo r' e,s.thenTo s' e,p.thenTo a e⟩

lemma regrade (p : q.Echo w f i) (e : g = h) :
    q.Echo w (f.regrade e) (fun j => (i j).regrade e) := by
  cases e
  exact p

lemma whiskL (p : q.Echo w f i) (Z : q.N) :
    q.Echo w (f.whiskL Z) (fun j => (i j).whiskL (q.each Z j)) := by
  obtain ⟨_,_,r,s,p⟩ := p
  exact ⟨_,_,r.whiskL Z,s.whiskL Z,p.left (q.endpt Z)⟩

lemma whiskR (p : q.Echo w f i) (Z : q.N) :
    q.Echo w (f.whiskR Z) (fun j => (i j).whiskR (q.each Z j)) := by
  obtain ⟨_,_,r,s,p⟩ := p
  exact ⟨_,_,r.whiskR Z,s.whiskR Z,p.right (q.endpt Z)⟩

end Echo
end ArithmeticShtukas.Yard.Fleet
end OAI.NumberTheory.Langlands
