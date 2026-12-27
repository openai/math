module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open CategoryTheory Limits

structure Transport (n : Node) where
  A : FAb
  /-- Change from i to j, both in F. -/
  turn : Finset ℝ → ℝ → ℝ → Paint → (A ⟶ A)
  label {F i j} : i ∈ F → j ∈ F → n.Label F (turn F i j)
  comp {F F' i j k} : F ⊆ F' → i ∈ F → j ∈ F → k ∈ F' → ∀ x,
    turn F i j x ≫ turn F' j k x = turn F' i k x
  /-- Flag for definitional equality. -/
  full : Bool
  full_turn : full = true → ∀ {F i}, i ∈ F → ∀ x, turn F i i x = 𝟙 _

namespace Transport

variable {n m k : Node}

attribute [reassoc] comp

@[reassoc] lemma idem (X : Transport n) {F : Finset ℝ} {i} (hi : i ∈ F) (x) :
    X.turn F i i x ≫ X.turn F i i x = X.turn F i i x :=
  X.comp (by rfl) hi hi hi x

/-- Arrows over a node increase. Fields are only regulated at valid inputs
(i.e. vertices on the face). -/
structure Hom (X : Transport n) (Y : Transport m) where
  le : n ≤ m
  coeff : Finset ℝ → ℝ → Paint → (X.A ⟶ Y.A)
  label {F i} : i ∈ F → m.Label F (coeff F i)
  right {F i} : i ∈ F → ∀ x, coeff F i x ≫ Y.turn F i i x = coeff F i x
  natural {F F' i j} : F ⊆ F' → i ∈ F → j ∈ F' → ∀ x,
    coeff F i x ≫ Y.turn F' i j x = X.turn F' i j x ≫ coeff F' j x

namespace Hom

attribute [reassoc] right natural

variable {X : Transport n} {Y : Transport m} {Z : Transport k}

@[reassoc]
lemma left (f : Hom X Y) {F : Finset ℝ} {i} (hi : i ∈ F) (x) :
    X.turn F i i x ≫ f.coeff F i x = f.coeff F i x := by
  rw [← f.natural le_rfl hi hi, f.right hi]

def id (X : Transport n) : Hom X X where
  le := le_rfl
  coeff F i := X.turn F i i
  label hi := X.label hi hi
  right hi := X.idem hi
  natural h hi hj x :=
    (X.comp h hi hi hj x).trans (X.comp le_rfl (h hi) hj hj x).symm

def trans (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  le := f.le.trans g.le
  coeff F i x := f.coeff F i x ≫ g.coeff F i x
  label hi := ((f.label hi).mono g.le le_rfl).zip (g.label hi) (· ≫ ·)
  right hi x := by rw [Category.assoc, g.right hi]
  natural h hi hj x := by
    rw [Category.assoc, g.natural h hi hj, f.natural_assoc h hi hj]

@[simp] lemma id_coeff (X : Transport n) (F i) : (id X).coeff F i = X.turn F i i := rfl

@[simp] lemma trans_coeff (f : Hom X Y) (g : Hom Y Z) (F i x) :
    (f.trans g).coeff F i x = f.coeff F i x ≫ g.coeff F i x := rfl

end Hom
end Transport

variable {n m k : Node}

/-- Root-change and sector rule of a station. -/
abbrev Station.transport (X : Station n) : Transport n where
  A := X.A
  turn := (Route.refl X).turn
  label := (Route.refl X).label_turn
  comp h hi hj hk x := ((Route.refl X).turn_trans (.refl X) h hi hj hk x).symm
  full := X.seat.full
  full_turn h _ _ hi _ := by
    rw [Route.refl_turn hi, Seat.marker_hit _ (Seat.hit_full h)]

lemma Station.transport_turn (X : Station n) {F : Finset ℝ} {i} (hi : i ∈ F) (x) :
    X.transport.turn F i i x = X.seat.marker F X.A x :=
  Route.refl_turn hi x

namespace Route
variable {X : Station n} {Y : Station m} {Z : Station k}

abbrev transport (r : Route X Y) : X.transport.Hom Y.transport where
  le := r.change.le
  coeff F i := r.turn F i i
  label hi := r.label_turn hi hi
  right hi x := (r.turn_trans (.refl _) le_rfl hi hi hi x).symm
  natural h hi hj x :=
    (r.turn_trans (.refl _) h hi hi hj x).symm.trans
      ((Route.refl _).turn_trans r le_rfl (h hi) hj hj x)

lemma refl_transport (X : Station n) : (refl X).transport = .id _ := rfl

lemma trans_transport_coeff (r : Route X Y) (s : Route Y Z) {F : Finset ℝ} {i}
    (hi : i ∈ F) (x) :
    (r.trans s).transport.coeff F i x = (r.transport.trans s.transport).coeff F i x :=
  r.turn_trans s le_rfl hi hi hi x

end Route

section

/-- Stars satisfying a node's palette and horizon. -/
abbrev Node.Site (n : Node) (live : Set ℝ) := Subtype (n.Ok live)

/-- Regard a site as one for a larger node. -/
abbrev upSite {live : Set ℝ} (h : n ≤ m) (a : n.Site live) : m.Site live :=
  ⟨a.val,a.property.mono h⟩

/-- Section systems, indexed by plain finite abelian coefficients,
on admissible stars of one node, and action by labels. -/
structure Venue (live : Set ℝ) (C : Type*) [Category* C] [Preadditive C] (n : Node) where
  V (a : n.Site live) : FAb ⥤ C
  add (a) : (V a).Additive
  res {a b} (h : a ≤ b) (M) : (V a).obj M ⟶ (V b).obj M
  res_id (a M) : res (le_refl a) M = 𝟙 _
  res_comp {a b c} (h : a ≤ b) (k : b ≤ c) (M) : res h M ≫ res k M = res (h.trans k) M
  /-- Junk unless f a label. -/
  act (a) {M N} (f : Paint → (M ⟶ N)) : (V a).obj M ⟶ (V a).obj N
  act_const (a) {M N} (f : M ⟶ N) : act a (fun _ => f) = (V a).map f
  act_add (a : n.Site live) {M N} {f g : Paint → (M ⟶ N)} :
    n.Label a.val.face f → n.Label a.val.face g →
      act a (fun x => f x + g x) = act a f + act a g
  act_comp (a : n.Site live) {L M N} {f : Paint → (L ⟶ M)} {g : Paint → (M ⟶ N)} :
    n.Label a.val.face f → n.Label a.val.face g →
      act a f ≫ act a g = act a (fun x => f x ≫ g x)
  act_res {a b : n.Site live} (h : a ≤ b) {M N} {f : Paint → (M ⟶ N)} :
    n.Label a.val.face f → act a f ≫ res h N = res h M ≫ act b f
  act_ext (a : n.Site live) {M N} {f g : Paint → (M ⟶ N)} :
    n.Label a.val.face f → n.Label a.val.face g →
      (∀ x, Good a.val x → f x = g x) → act a f = act a g

variable {live : Set ℝ} {C : Type*} [Category* C] [Preadditive C]

namespace Venue

attribute [instance] add
attribute [simp] act_const
attribute [reassoc] act_comp act_res res_comp
attribute [simp] res_id

variable (P : Venue live C n)
section
variable {L M N : FAb} {a b : n.Site live}

@[simp]
lemma act_zero (a) : P.act a (fun _ => (0 : M ⟶ N)) = 0 := by simp

@[reassoc]
lemma map_res (h : a ≤ b) (f : M ⟶ N) :
    (P.V a).map f ≫ P.res h N = P.res h M ≫ (P.V b).map f := by
  simpa using P.act_res h (.const f)

@[reassoc]
lemma map_act (f : L ⟶ M) {g : Paint → (M ⟶ N)} (hg : n.Label a.val.face g) :
    (P.V a).map f ≫ P.act a g = P.act a (fun x => f ≫ g x) := by
  rw [← P.act_const a f, P.act_comp a (.const f) hg]

@[reassoc]
lemma act_map {f : Paint → (L ⟶ M)} (hf : n.Label a.val.face f) (g : M ⟶ N) :
    P.act a f ≫ (P.V a).map g = P.act a (fun x => f x ≫ g) := by
  rw [← P.act_const a g, P.act_comp a hf (.const g)]

/-- Untwisted system (constant coefficient). -/
abbrev plain (M : FAb) : n.Site live ⥤ C where
  obj a := (P.V a).obj M
  map f := P.res (leOfHom f) M
  map_id a := P.res_id a M
  map_comp f g := (P.res_comp (leOfHom f) (leOfHom g) M).symm

lemma act_eq (a) {f g : Paint → (M ⟶ N)} (h : ∀ x, f x = g x) :
    P.act a f = P.act a g := congrArg _ (funext h)

end

/-- Change of system respecting labels. Stars are in the source palette
and horizon. -/
structure Flow (Q : Venue live C m) where
  le : n ≤ m
  push (a) (M) : (P.V a).obj M ⟶ (Q.V (upSite le a)).obj M
  res_push {a b} (h : a ≤ b) (M) :
    P.res h M ≫ push b M = push a M ≫ Q.res (show upSite le a ≤ upSite le b from h) M
  act_push (a : n.Site live) {M N} {f : Paint → (M ⟶ N)} :
    n.Label a.val.face f → P.act a f ≫ push a N = push a M ≫ Q.act _ f

namespace Flow

attribute [reassoc] res_push act_push

abbrev refl : P.Flow P where
  le := le_rfl
  push _ _ := 𝟙 _
  res_push _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  act_push _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

variable {P} {Q : Venue live C m} {R : Venue live C k}

abbrev trans (p : P.Flow Q) (q : Q.Flow R) : P.Flow R where
  le := p.le.trans q.le
  push a M := p.push a M ≫ q.push _ M
  res_push h M := by
    rw [p.res_push_assoc, q.res_push, ← Category.assoc]
  act_push a _ _ f hf := by
    rw [p.act_push_assoc _ hf, q.act_push _ (hf.mono p.le le_rfl), ← Category.assoc]

@[reassoc]
lemma map_push (p : P.Flow Q) (a : n.Site live) {M N} (f : M ⟶ N) :
    (P.V a).map f ≫ p.push a N = p.push a M ≫ (Q.V (upSite p.le a)).map f := by
  simpa using p.act_push a (.const f)

@[simp] lemma refl_push (P : Venue live C n) (a M) : (refl P).push a M = 𝟙 _ := rfl

@[simp] lemma trans_push (p : P.Flow Q) (q : Q.Flow R) (a M) :
    (p.trans q).push a M = p.push a M ≫ q.push (upSite p.le a) M := rfl

end Flow

end Venue

section Sum

variable {ι : Type*} {F : Finset ℝ} {T : Type*} [AddCommMonoid T]

lemma Node.Label.sum {s : Finset ι} {f : ι → Paint → T}
    (hf : ∀ i ∈ s, n.Label F (f i)) :
    n.Label F (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : T) (n := n) (F := F)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert hi]
    exact hf.1.zip (ih hf.2) (· + ·)

lemma Venue.act_sum (P : Venue live C n) (a : n.Site live) {s : Finset ι} {M N : FAb}
    {f : ι → Paint → (M ⟶ N)}
    (hf : ∀ i ∈ s, n.Label a.val.face (f i)) :
    P.act a (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.act a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert hi]
    rw [P.act_add _ hf.1 (.sum hf.2), ih hf.2]

end Sum

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
