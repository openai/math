module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Grading
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Fork
public import OAI.NumberTheory.BSD.RADCOM.C03.StageRef.Typed

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

/-- Constant setup parameters, packaged for inference through shapes. -/
structure Loom where
  P : Type
  ν : P → ℝ
  S : Stage ν
  g : Grading S.F
  [pol : Polished S.X]
  [loc : ∀ v, Polished (S.Y v)]
  robust : Robust S
  trimmed : S.Trimmed

attribute [instance] Loom.pol Loom.loc

@[ext]
structure Shape (c : Loom) where
  keys : Set (List ℕ × c.g.G)
  fin : keys.Finite
  parse : ∀ x ∈ keys, ∀ y ∈ keys, ∀ l m, x.1 ++ l = y.1 ++ m → x = y

variable {c : Loom} {a b d : c.g.G}

namespace Shape

variable (X Y Z : Shape c)

@[ext]
structure Slot (X : Shape c) (a : c.g.G) : Type where
  val : List ℕ
  mem : (val, a) ∈ X.keys

instance (a) : DecidableEq (X.Slot a) :=
  fun _ _ => decidable_of_iff _ (Slot.ext_iff.symm)

instance (a) : Fintype (X.Slot a) :=
  have : Finite X.keys := X.fin
  have : Finite (X.Slot a) :=
    Finite.of_injective (fun i => (⟨(i.val,a),i.mem⟩ : X.keys)) (fun _ _ e =>
      Slot.ext (congrArg (fun k : X.keys => k.val.1) e))
  Fintype.ofFinite _

def live : Finset c.g.G := (X.fin.image Prod.snd).toFinset

lemma mem_live (a) : a ∈ X.live ↔ Nonempty (X.Slot a) := by
  rw [live,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨l,g⟩,h,rfl⟩
    exact ⟨l,h⟩
  · rintro ⟨i⟩
    exact ⟨_,i.mem,rfl⟩

lemma live_slot (a : X.live) : Nonempty (X.Slot a) :=
  (X.mem_live a).mp a.2

def castSlot {X Y : Shape c} (h : X = Y) (a) : X.Slot a ≃ Y.Slot a :=
  Equiv.cast (congrArg (Slot · a) h)

@[simp] lemma cast_rfl (a) : castSlot (rfl : X = X) a = .refl _ := rfl

@[simp] lemma cast_val {X Y : Shape c} (h : X = Y) (a) (i : X.Slot a) :
    (castSlot h a i).val = i.val := by subst Y; rfl

instance : Zero (Shape c) :=
  ⟨⟨∅,Set.finite_empty,fun _ h => h.elim⟩⟩

instance (a : c.g.G) : IsEmpty ((0 : Shape c).Slot a) :=
  ⟨fun i => i.mem⟩

def tag (n : ℕ) (x : List ℕ × c.g.G) := (n :: x.1,x.2)

def plus : Shape c where
  keys := tag 0 '' X.keys ∪ tag 1 '' Y.keys
  fin := (X.fin.image _).union (Y.fin.image _)
  parse := by
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩) l m h
    all_goals simp [tag] at h
    · rw [X.parse x hx y hy l m h]
    · rw [Y.parse x hx y hy l m h]

def inl (a) (i : X.Slot a) : (X.plus Y).Slot a :=
  ⟨0 :: i.val,.inl ⟨_,i.mem,rfl⟩⟩

def inr (a) (i : Y.Slot a) : (X.plus Y).Slot a :=
  ⟨1 :: i.val,.inr ⟨_,i.mem,rfl⟩⟩

lemma fork (a) : Fork (X.inl Y a) (X.inr Y a) where
  left _ _ e := Slot.ext (List.cons.inj (congrArg Slot.val e)).2
  right _ _ e := Slot.ext (List.cons.inj (congrArg Slot.val e)).2
  ne i j e := Nat.zero_ne_one (List.cons.inj (congrArg Slot.val e)).1
  cover := by
    rintro ⟨w,⟨⟨v,g⟩,h,e⟩|⟨⟨v,g⟩,h,e⟩⟩
    · cases e; exact .inl ⟨⟨v,h⟩,rfl⟩
    · cases e; exact .inr ⟨⟨v,h⟩,rfl⟩

/-- Singleton at a single grade. -/
def dot (a : c.g.G) : Shape c :=
  ⟨{([],a)},Set.finite_singleton _,fun _ hx _ hy _ _ _ =>
    (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm⟩

def spot (a : c.g.G) : (dot a).Slot a := ⟨[],rfl⟩

lemma slot_dot (i : (dot a).Slot b) : b = a :=
  congrArg Prod.snd (Set.mem_singleton_iff.mp i.mem)

lemma spot_eq (i : (dot a).Slot a) : spot a = i :=
  Slot.ext (congrArg Prod.fst (Set.mem_singleton_iff.mp i.mem)).symm

def catKey (x y : List ℕ × c.g.G) := (x.1 ++ y.1,x.2 * y.2)

def tensor : Shape c where
  keys := Set.image2 catKey X.keys Y.keys
  fin := X.fin.image2 catKey Y.fin
  parse := by
    rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨s,hs,t,ht,rfl⟩ l m e
    simp only [catKey,List.append_assoc] at e
    obtain rfl := X.parse _ hx _ hs _ _ e
    rw [Y.parse _ hy _ ht _ _ (List.append_cancel_left e)]

instance : Mul (Shape c) := ⟨tensor⟩
instance : One (Shape c) := ⟨dot 1⟩

lemma keys_one : (1 : Shape c).keys = {([],1)} := rfl
lemma keys_mul : (X * Y).keys = Set.image2 catKey X.keys Y.keys := rfl

instance : Monoid (Shape c) where
  one_mul X := by
    apply Shape.ext
    have e : catKey ([], (1 : c.g.G)) = id := funext fun x => by simp [catKey]
    rw [keys_mul,keys_one,Set.image2_singleton_left,e,Set.image_id]
  mul_one X := by
    apply Shape.ext
    have e : (fun x => catKey x ([], (1 : c.g.G))) = id :=
      funext fun x => by simp [catKey]
    rw [keys_mul,keys_one,Set.image2_singleton_right,e,Set.image_id]
  mul_assoc X Y Z := by
    apply Shape.ext
    simp only [keys_mul]
    exact Set.image2_assoc (by simp [catKey,mul_assoc])

lemma dot_one : dot (1 : c.g.G) = 1 := rfl

lemma dot_mul (h : a * b = d) : dot a * dot b = dot d := by
  subst d
  exact Shape.ext (Set.image2_singleton (f := catKey) (a := ([],a)) (b := ([],b)))

end Shape

/-- Index set of grade pairs over a fixed product. -/
abbrev Fib (d : c.g.G) := {p : c.g.G × c.g.G // p.1 * p.2 = d}

namespace Fib

def flip (d : c.g.G) : Fib d ≃ Fib d := by
  let f (p : Fib d) : Fib d := ⟨p.1.swap,(mul_comm ..).trans p.2⟩
  exact ⟨f,f,fun _ => rfl,fun _ => rfl⟩

end Fib

namespace Shape
variable (X Y Z : Shape c)

def cat (h : a * b = d) (p : X.Slot a × Y.Slot b) : (X * Y).Slot d :=
  ⟨p.1.val ++ p.2.val, _, p.1.mem, _, p.2.mem, Prod.ext rfl h⟩

@[simp] lemma cat_val (h : a * b = d) (p) : (X.cat Y h p).val = p.1.val ++ p.2.val := rfl

lemma cat_inj (h : a * b = d) : Function.Injective (X.cat Y h) := by
  rintro ⟨i,j⟩ ⟨k,s⟩ w
  have e : i.val ++ j.val = k.val ++ s.val := congrArg Slot.val w
  obtain rfl : i = k := Slot.ext (congrArg Prod.fst (X.parse _ i.mem _ k.mem _ _ e))
  exact Prod.ext rfl (Slot.ext (List.append_cancel_left e))

lemma cat_cover (k : (X * Y).Slot d) :
    ∃ (a b : c.g.G) (h : a * b = d) (i : X.Slot a) (j : Y.Slot b), X.cat Y h (i,j) = k := by
  obtain ⟨_,⟨x,a⟩,hx,⟨y,b⟩,hy,e⟩ := k
  cases e
  exact ⟨a,b,rfl,⟨x,hx⟩,⟨y,hy⟩,rfl⟩

lemma divides (d) : Divides (fun p : Fib d => X.cat Y p.2) where
  inj p := X.cat_inj Y p.2
  cover k := by
    obtain ⟨a,b,h,i,j,rfl⟩ := X.cat_cover Y k
    exact ⟨⟨⟨a,b⟩,h⟩,(i,j),rfl⟩
  eq := by
    rintro p q ⟨i,j⟩ ⟨s,t⟩ w
    have e : i.val ++ j.val = s.val ++ t.val := congrArg Slot.val w
    have u := X.parse _ i.mem _ s.mem _ _ e
    have ui : i.val = s.val := congrArg Prod.fst u
    rw [ui] at e
    have v := Y.parse _ j.mem _ t.mem [] [] (by simpa using List.append_cancel_left e)
    have z := congrArg Prod.snd v
    exact Subtype.ext (Prod.ext (congrArg Prod.snd u) z)

lemma cast_cat_assoc {s t e : c.g.G} (p : a*b=s) (q : s*d=e) (r : b*d=t) (v : a*t=e)
    (i : X.Slot a) (j k) :
    castSlot (mul_assoc X Y Z) e ((X*Y).cat Z q (X.cat Y p (i,j), k)) =
      X.cat (Y*Z) v (i,Y.cat Z r (j,k)) := by ext; simp

def origin : (1 : Shape c).Slot 1 := spot 1

@[simp] lemma origin_val : (origin (c := c)).val = [] := rfl

lemma cast_cat_one (i : X.Slot a) :
    castSlot (mul_one X) a (X.cat 1 (mul_one a) (i,origin)) = i := by ext; simp

lemma cast_one_cat (i : X.Slot a) :
    castSlot (one_mul X) a ((1 : Shape c).cat X (one_mul a) (origin,i)) = i := by ext; simp

end Shape
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
