module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Attach
public import Mathlib.Data.Int.Interval

/-!
# Finite list of tests

Schedules on a finite interval and list given by enumerating differentials.
Single-cell tests represent pointwise cohomology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]
  {P X : Chain J R} {i j : ℤ} {a : J}

namespace Cells

variable (B : Cells P) [Finite B.Slots]

lemma key_fin : Finite (B.L i a) :=
  Finite.of_injective (fun k => (⟨i,a,k⟩ : B.Slots)) (by rintro _ _ h; cases h; rfl)

variable [Finite J] [∀ a b : J, Finite (a ⟶ b)] [Finite R]
include B

lemma term_fin : Finite (T P i a) := by
  have : Finite (Occ B.L i a) := occ_finite fun _ => B.key_fin
  have : Finite (Occ B.L i a →₀ R) := free_finite
  exact Finite.of_injective _ (B.basis i a).repr.injective

lemma fincoh : FinCoh P := by
  intro a i
  have : Finite (T P i a) := B.term_fin
  exact Finite.of_surjective
    (fun x : {x : T P i a // δ P i (i+1) x = 0} => (P.obj a).cls i _ x.property)
    (fun y => by obtain ⟨x,h,rfl⟩ := (P.obj a).exists_cls i y; exact ⟨⟨x,h⟩,rfl⟩)

lemma differential_fin : Finite (Differential P) := by
  have : ∀ s : B.Slots, Finite (T P (s.i+1) s.a) := fun _ => B.term_fin
  exact Finite.of_injective (fun d s => B.ev s d.val)
    (fun _ _ h => Subtype.ext (B.ext fun s => congrFun h s))

end Cells

namespace Atom

abbrev keys (i : ℤ) (a : J) (j : ℤ) (b : J) : Type u :=
  ULift.{u} (PLift (j=i ∧ b=a))

abbrev slot (i : ℤ) (a : J) : Slot (keys i a) :=
  ⟨i,a,⟨⟨⟨rfl,rfl⟩⟩⟩⟩

omit [Category J] in
lemma slot_eq (s : Slot (keys i a)) : s = slot i a := by
  rcases s with ⟨_,_,⟨⟨⟨rfl,rfl⟩⟩⟩⟩; rfl

instance (b : J) : Small.{0} (Occ (keys i a) j b) := by
  let f (p : Occ (keys i a) j b) : a ⟶ b := p.key.down.down.2 ▸ p.e
  apply small_of_injective.{0} (f := f)
  rintro ⟨_,⟨⟨⟨rfl,rfl⟩⟩⟩,e⟩ ⟨_,⟨⟨⟨_,rfl⟩⟩⟩,d⟩ h
  change e=d at h
  subst d; rfl

variable (R)

def test (i : ℤ) (a : J) : Test J R where
  obj := Graded.model R (keys i a)
  cells := Graded.cells R (keys i a)
  finite := Finite.of_surjective (fun _ : Unit => slot i a) (fun s => ⟨(),(slot_eq s).symm⟩)

def point (i : ℤ) (a : J) : T (test R i a).obj i a :=
  (test R i a).cells.gen (slot i a)

variable {R}

lemma δ_point : δ _ _ j (point R i a) = 0 := rfl

lemma closed (f : (test R i a).obj ⟶ X) (j : ℤ) :
    δ X i j (ap f i (point R i a)) = 0 := by rw [δ_ap,δ_point,map_zero]

def classOf (f : (test R i a).obj ⟶ X) : Schedule.Hc X i a :=
  (X.obj a).cls i _ (closed f _)

lemma assign (n : ℤ) (h : i+n=j) (x : T X j a) :
    ∃ y : C (test R i a).obj X n, y.v i j h (point R i a) = x := by
  subst j
  let z (s : (test R i a).cells.Slots) : T X (s.i+n) s.a := by rw [slot_eq s]; exact x
  exact ⟨(test R i a).cells.assign z, (test R i a).cells.ev_assign z (slot i a)⟩

lemma represents (w : Schedule.Hc X i a) :
    ∃ f : (test R i a).obj ⟶ X, classOf f = w := by
  obtain ⟨x,hx,rfl⟩ := (X.obj a).exists_cls i w
  obtain ⟨y,hy⟩ := assign (X:=X) 0 (add_zero i) x
  obtain ⟨f,hf⟩ := (test R i a).cells.exists_map y (by
    intro s; rw [slot_eq s]
    change δ X i (i+1) (y.v _ _ _ (point R i a)) = val y (i+1) (δ _ _ _ (point R i a))
    rw [hy,δ_point,map_zero]; exact hx)
  exact ⟨f,(X.obj a).cls_congr i ((hf ..).trans hy)⟩

lemma one_ext {x y : C (test R i a).obj X 0}
    (h : x.v i i (add_zero _) (point R i a) = y.v i i (add_zero _) (point R i a)) :
    x = y := by
  refine (test R i a).cells.ext fun s => ?_
  rw [slot_eq s]
  have g (j) (hj : i+0=j) : x.v i j hj (point R i a) = y.v i j hj (point R i a) := by
    have : i=j := by omega
    subst this; exact h
  exact g _ rfl

lemma cl_iff (f g : (test R i a).obj ⟶ X) :
    cl f = cl g ↔ classOf f = classOf g := by
  rw [cl_eq,classOf,classOf,(X.obj a).cls_eq_iff]
  have eq (t : C (test R i a).obj X (-1)) :
      (C.d 0 t).v i i (add_zero _) (point R i a) =
        δ X _ i (t.v i (i-1) ((sub_eq_add_neg i 1).symm) (point R i a)) := by
    rw [C.d_v' (by decide) (k:=i-1) ((sub_eq_add_neg i 1).symm) rfl,δ_point,map_zero,smul_zero,sub_zero]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨_,(eq t).symm.trans (by rw [ht,C.sub_v,coc_v,coc_v])⟩
  · rintro ⟨z,hz⟩
    obtain ⟨t,ht⟩ := assign (X:=X) (i:=i) (-1) ((sub_eq_add_neg i 1).symm) z
    exact ⟨t,one_ext (by rw [eq,ht,C.sub_v,coc_v,coc_v]; exact hz)⟩

lemma zero_iff (f : (test R i a).obj ⟶ X) : cl f = 0 ↔ classOf f = 0 := by
  have p : cl (0 : (test R i a).obj ⟶ X) = 0 := by
    refine ((maps _ _).cls_congr 0 ?_).trans ((maps _ _).cls_zero 0)
    exact one_ext rfl
  rw [←p, cl_iff]
  have z : classOf (0 : (test R i a).obj ⟶ X) = 0 := (X.obj a).cls_zero i
  rw [z]

lemma class_comp (f : (test R i a).obj ⟶ P) (g : P ⟶ X) :
    classOf (f ≫ g) = homologyMap (g.app a) i (classOf f) :=
  (CochainComplex.homologyMap_cls _ i _ (closed f _)).symm

lemma card : Nat.card (H (test R i a).obj X) = Nat.card (Schedule.Hc X i a) := by
  choose f hf using fun w : H (test R i a).obj X => exists_cl w
  refine Nat.card_congr (Equiv.ofBijective (fun w => classOf (f w)) ⟨?_,?_⟩)
  · intro w t h
    rw [← hf w, ← hf t, cl_iff]
    exact h
  · intro z
    obtain ⟨g,rfl⟩ := represents z
    exact ⟨cl g,(cl_iff _ _).mp (hf _)⟩

end Atom

/-- A finite interval. -/
structure Window where
  lo : ℤ
  hi : ℤ

namespace Window

variable (W : Window)

abbrev indices := Set.Icc W.lo W.hi
abbrev Sites (J : Type*) := W.indices × J
abbrev Orders (J : Type*) := W.Sites J → ℕ

def size (P : Chain J R) (t : W.Sites J) : ℕ :=
  Nat.card (Schedule.Hc P t.1 t.2)

def Reads (P X : Chain J R) : Prop :=
  ∃ f : P ⟶ X, ∀ t : W.Sites J, Bijective (homologyMap (f.app t.2) t.1.val)

variable [Finite J] (R) (n : W.Orders J)

open Classical in
def schedule : Schedule J R where
  active k i := W.lo-1 ≤ i ∧ i + k = W.hi
  hits i a := Nat.log 2 (if h : i ∈ W.indices then n (⟨i,h⟩, a) else 1)
  past _ := inferInstance

lemma slot_degree (s : (W.schedule R n).Slots) :
    W.lo-1 ≤ s.i ∧ s.i + (W.schedule R n).rank s = W.hi :=
  (W.schedule R n).active_slot s

lemma frequent (i) (h : i ∈ W.indices) :
    (W.schedule R n).Frequent (i-1) := by
  have hl := h.1; have hg := h.2
  intro I _ hI
  refine ⟨(W.hi-i+1).toNat, ⟨by omega, by omega⟩, fun s hs => ?_⟩
  have := W.slot_degree R n s
  have := hI s hs
  show (W.schedule R n).rank s < _
  omega

variable [∀ a b : J, Finite (a ⟶ b)] [Finite R]

instance finite_slots : Finite (W.schedule R n).Slots := by
  let S := W.schedule R n
  let f : (Σ i : Set.Icc (W.lo-1) W.hi,
      Σ a : J, Σ k : Fin ((W.hi-W.lo+1).toNat+1), S.Key k i a) → S.Slots :=
    fun ⟨i,a,k,t⟩ => ⟨i,a,⟨k,t⟩⟩
  refine Finite.of_surjective f (fun s => ?_)
  have h := W.slot_degree R n s
  exact ⟨⟨⟨s.i, h.1, by omega⟩, s.a, ⟨(W.schedule R n).rank s,by omega⟩, s.key.2⟩, rfl⟩

/-- Enumerate all differentials on the pre-allocated slots. -/
abbrev ListType := Differential (W.schedule R n).P

instance : Finite (W.ListType R n) :=
  have : Finite (W.schedule R n).B.Slots := W.finite_slots R n
  (W.schedule R n).B.differential_fin

def candidate (d : W.ListType R n) : Test J R where
  obj := d.obj
  cells := d.cells (W.schedule R n).B
  finite := W.finite_slots R n

theorem exists_candidate (fin : FinCoh X) (hn : n = W.size X) :
    ∃ d : W.ListType R n, W.Reads (W.candidate R n d).obj X := by
  obtain ⟨d,_,f,hf⟩ := (W.schedule R n).attach X
  refine ⟨d,f,?_⟩
  rintro ⟨⟨i,hi⟩,a⟩
  refine hf i a ?_ ?_ (W.frequent R n i hi)
  · have h := hi.1; have := hi.2
    exact ⟨(W.hi-i).toNat, by omega, by omega⟩
  · have : Finite (Schedule.Hc X i a) := fin a i
    simp only [Schedule.Enough, schedule, _root_.dite_eq_left hi, hn]
    exact log_bound _

end Window

end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
