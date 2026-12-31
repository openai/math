module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ResProd
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resite

/-! # Product laws on cohomology -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {X Y : Spc} {i j k : ℕ}

namespace Coeff

variable (S : Site) {A B C D E F : Coeff X}

/-! ## Associativity -/

namespace Assoc

variable {p : A.Pair B D} {q : D.Pair C F} {r : B.Pair C E} {s : A.Pair E F}
    (h : Assoc p q r s)
include h

lemma cech (P : Family X) :
    Cx.Assoc (p.cech P).total (q.cech P).total (r.cech P).total (s.cech P).total :=
  CoCx.total_assoc _ _ _ _ (fun _ _ _ _ _ _ _ a b c d x y z => funext fun w =>
    h (P.base w) a b c d (x w) (y w) (z w))

lemma R : Cx.Assoc (p.R S) (q.R S) (r.R S) (s.R S) :=
  h.resolution S (𝟙 _)

lemma derived : Assoc (p.derived S) (q.derived S) (r.derived S) (s.derived S) :=
  fun _ u => (h.pull u).R S

lemma cup ⦃a b c d e f : ℕ⦄ (i : a+b=d) (j : d+c=f) (k : b+c=e) (l : a+e=f) (x y z) :
    q.cup S j (p.cup S i x y) z = s.cup S l x (r.cup S k y z) :=
  (h.R S).H i j k l x y z

end Assoc

namespace Pair

/-! ## Graded commutativity -/

lemma Comm.opp {p : A.Pair B C} {p' : D.Pair E F} {a : A.Hom D} {b : B.Hom E} {c : C.Hom F}
    (h : p.Comm p' a b c) : p.opp.Comm p'.opp b a c := by
  intro _ u _ _ _ e y x
  simp [map_zsmul, h u _]

/-- Any pairing on the resolved complexes extending the coefficient pairing
computes cup. Proof by mapping into the second resolution. -/
lemma computes_cup (p : A.Pair B C) (q : (A.derived S).Pair (B.derived S) (C.derived S))
    (h : p.Comm q (A.unit S) (B.unit S) (C.unit S))
    (e : i+j=k) (x y) :
    p.cup S e x y = q.atX.H e x y := by
  apply ((C.descent_derived S).enter k).1
  rw [q.enter, ← C.unit_HH, h.cup, A.unit_HH, B.unit_HH]

lemma opp_cup (p : A.Pair B C) (e : j+i=k) (x : A.HH S i) (y : B.HH S j) :
    p.opp.cup S e y x = sgn (i*j) • p.cup S (by omega) x y := by
  rw [computes_cup S _ _ (p.derived_unit S).opp, Nat.mul_comm i j]
  exact (p.R S).opp_H e y x

/-! ## Action in degree zero -/

namespace Acts

variable {p : A.Pair B C} {x : A.Ob.X 0} {f : B.Hom C} (h : p.Acts x f)
include h

lemma cech (P : Family X) (i y) :
    (p.cech P).total.cup (Nat.zero_add i) ((A.aug P).f 0 x) y =
      (f.cech P).total.f i y :=
  CoCx.total_act (p.cech P) ((A.pre P 0).f 0 x) (f.cech P)
    (fun _ j z => by rw [map_pre]; exact funext fun w => h (P.base w) j (z w)) i y

lemma R (i y) :
    (p.R S).cup (Nat.zero_add i) ((A.unit S).atX.f 0 x) y = (f.R S).f i y :=
  h.resolution S i y

lemma derived : (p.derived S).Acts ((A.unit S).atX.f 0 x) (f.derived S) := by
  intro _ u i y
  rw [show _ = _ from (A.unit S).natural (𝟙 _) u 0 x]
  exact (h.pull u).R S i y

lemma cup (hx : A.Ob.d 0 x = 0) (i y) :
    p.cup S (Nat.zero_add i) (A.enter S 0 (A.Ob.cls x hx)) y = f.HH S i y := by
  induction y using Cx.induction
  erw [Pair.cup, Coeff.enter, Cx.Hom.H_cls, Cx.Pair.H_cls, Hom.HH, Cx.Hom.H_cls]
  exact Cx.cls_congr _ (h.R S i _)

end Acts

namespace ActsRight

variable {p : B.Pair A C} {x : A.Ob.X 0} {f : B.Hom C} (h : p.ActsRight x f)
include h

lemma cech (P : Family X) (i y) :
    (p.cech P).total.cup (Nat.add_zero i) y ((A.aug P).f 0 x) =
      (f.cech P).total.f i y :=
  CoCx.total_act_right (p.cech P) ((A.pre P 0).f 0 x) (f.cech P)
    (fun _ j z => by rw [map_pre]; exact funext fun w => h (P.base w) j (z w)) i y

lemma R (i y) :
    (p.R S).cup (Nat.add_zero i) y ((A.unit S).atX.f 0 x) = (f.R S).f i y :=
  h.resolution S i y

lemma derived : (p.derived S).ActsRight ((A.unit S).atX.f 0 x) (f.derived S) := by
  intro _ u i y
  rw [show _ = _ from (A.unit S).natural (𝟙 _) u 0 x]
  exact (h.pull u).R S i y

lemma cup (hx : A.Ob.d 0 x = 0) (i y) :
    p.cup S (Nat.add_zero i) y (A.enter S 0 (A.Ob.cls x hx)) = f.HH S i y := by
  induction y using Cx.induction
  erw [Pair.cup, Coeff.enter, Cx.Hom.H_cls, Cx.Pair.H_cls, Hom.HH, Cx.Hom.H_cls]
  exact Cx.cls_congr _ (h.R S i _)

end ActsRight

end Pair
end Coeff

namespace Psh

variable (S : Site) {A B C D E F : Psh X}

def Assoc (p : A.Pair B D) (q : D.Pair C F) (r : B.Pair C E) (s : A.Pair E F) : Prop :=
  ∀ ⦃U⦄ (u : U ⟶ X) x y z,
    q.app u (p.app u x y) z = s.app u x (r.app u y z)

namespace Assoc

variable {p : A.Pair B D} {q : D.Pair C F} {r : B.Pair C E} {s : A.Pair E F}
    (h : Assoc p q r s)
include h

lemma one : Coeff.Assoc p.one q.one r.one s.one := by
  intro _ u a b c d e f i j k l x y z
  cases f with
  | zero =>
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain rfl : c = 0 := by omega
    subst d e
    exact h u x y z
  | succ _ => rfl

lemma R : Cx.Assoc (p.R S) (q.R S) (r.R S) (s.R S) :=
  h.one.R S

lemma cup ⦃a b c d e f : ℕ⦄ (i : a+b=d) (j : d+c=f) (k : b+c=e) (l : a+e=f) (x y z) :
    q.cup S j (p.cup S i x y) z = s.cup S l x (r.cup S k y z) :=
  h.one.cup S i j k l x y z

end Assoc

namespace Pair

variable (p : A.Pair B C)

lemma flip_one : p.flip.one = p.one.opp := by
  apply Coeff.Pair.ext; funext U u
  apply Cx.Pair.ext; funext i j k e
  apply AddMonoidHom.ext; intro y
  apply AddMonoidHom.ext; intro x
  cases k with
  | zero =>
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    change p.app u x y = sgn (0*0) • (p.app u x y)
    simp
  | succ _ => rfl

lemma flip_cup (e : j+i=k) (x : A.H S i) (y : B.H S j) :
    p.flip.cup S e y x = sgn (i*j) • p.cup S (by omega) x y := by
  change p.flip.one.cup S _ y x = _
  rw [flip_one, Coeff.Pair.opp_cup]

lemma acts (x : A.Ob) : p.one.Acts x (p.act x).one := by
  intro _ _ i _
  cases i <;> rfl

lemma actsRight (y : B.Ob) : p.one.ActsRight y (p.flip.act y).one := by
  intro _ _ i _
  cases i <;> rfl

lemma include_left (x : A.Ob) (i y) :
    (p.R S).cup (Nat.zero_add i) (A.includeCycles S x) y = ((p.act x).R S).f i y :=
  (p.acts x).R S i y

lemma include_right (y : B.Ob) (i x) :
    (p.R S).cup (Nat.add_zero i) x (B.includeCycles S y) = ((p.flip.act y).R S).f i x :=
  (p.actsRight y).R S i x

lemma enter_left (x : A.Ob) (i y) :
    p.cup S (Nat.zero_add i) (A.enter S x) y = (p.act x).H S i y :=
  (p.acts x).cup S rfl i y

lemma enter_right (y : B.Ob) (i x) :
    p.cup S (Nat.add_zero i) x (B.enter S y) = (p.flip.act y).H S i x :=
  (p.actsRight y).cup S rfl i x

end Pair
end Psh

namespace Sh

variable {S : Site} {A B C D E F : Sh S X}

def Assoc (p : A.Pair B D) (q : D.Pair C F) (r : B.Pair C E) (s : A.Pair E F) : Prop :=
  ∀ a x y z, q.pt a (p.pt a x y) z = s.pt a x (r.pt a y z)

namespace Assoc

variable {p : A.Pair B D} {q : D.Pair C F} {r : B.Pair C E} {s : A.Pair E F}
    (h : Assoc p q r s)
include h

lemma psh : Psh.Assoc p.psh q.psh r.psh s.psh :=
  fun _ u x y z => Subtype.ext (funext fun a => h (a.map u) (x.val a) (y.val a) (z.val a))

lemma R : Cx.Assoc p.R q.R r.R s.R :=
  h.psh.R S

lemma cup ⦃a b c d e f : ℕ⦄ (i : a+b=d) (j : d+c=f) (k : b+c=e) (l : a+e=f) (x y z) :
    q.cup j (p.cup i x y) z = s.cup l x (r.cup k y z) :=
  h.psh.cup S i j k l x y z

end Assoc

namespace Pair

variable (p : A.Pair B C)

@[simps]
def flip : B.Pair A C where
  pt a := (p.pt a).flip
  mem ht hs := p.mem hs ht

lemma flip_cup (e : j+i=k) (x : A.H i) (y : B.H j) :
    p.flip.cup e y x = sgn (i*j) • p.cup (by omega) x y :=
  p.psh.flip_cup S e x y

@[simps]
def act (x : A.gammaObj) : B.Hom C where
  pt q := p.pt q (x.1 q)
  mem ht := p.mem (A.mem_pull x.2 _) ht

lemma include_left (x : A.gammaObj) (i y) :
    p.R.cup (Nat.zero_add i) (A.includeCycles x) y = (p.act x).R.f i y :=
  p.psh.include_left S x i y

lemma include_right (y : B.gammaObj) (i x) :
    p.R.cup (Nat.add_zero i) x (B.includeCycles y) = (p.flip.act y).R.f i x :=
  p.psh.include_right S y i x

lemma enter_left (x : A.gammaObj) (i y) :
    p.cup (Nat.zero_add i) (A.enter x) y = (p.act x).H i y :=
  p.psh.enter_left S x i y

lemma enter_right (y : B.gammaObj) (i x) :
    p.cup (Nat.add_zero i) x (B.enter y) = (p.flip.act y).H i x :=
  p.psh.enter_right S y i x

end Pair
end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
