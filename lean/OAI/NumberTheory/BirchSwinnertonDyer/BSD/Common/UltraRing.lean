module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadHom

/-!
# Reduced products of rings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
open Filter

namespace Ultra

variable {I : Type} (l : Filter I) (A B C : I → Type)
variable [∀ i, CommRing (A i)] [∀ i, CommRing (B i)] [∀ i, CommRing (C i)]

def ideal : Ideal ((i : I) → A i) where
  carrier := {x | ∀ᶠ i in l, x i = 0}
  zero_mem' := Eventually.of_forall (fun _ => rfl)
  add_mem' hx hy := (Eventually.and hx hy).mono (fun _ h => (congrArg₂ (· + ·) h.1 h.2).trans (add_zero _))
  smul_mem' c _ hx := Eventually.mono hx (fun i h => mul_eq_zero_of_right (c i) h)

/-- Reduced product. -/
def UProd := ((i : I) → A i) ⧸ ideal l A

instance : CommRing (UProd l A) := inferInstanceAs (CommRing (_ ⧸ _))

def mk : ((i : I) → A i) →+* UProd l A :=
  Ideal.Quotient.mk _

variable {A B C}

lemma mk_eq {x y : ∀ i, A i} :
    mk l A x = mk l A y ↔ ∀ᶠ i in l, x i = y i := by
  apply Ideal.Quotient.eq.trans
  exact eventually_congr (Eventually.of_forall fun _ => sub_eq_zero)

variable {l}

lemma mk_surj : Function.Surjective (mk l A) :=
  Ideal.Quotient.mk_surjective


lemma mk_eq_zero {x : ∀ i, A i} :
    mk l A x = 0 ↔ ∀ᶠ i in l, x i = 0 := by
  rw [← map_zero (mk l A)]
  exact mk_eq l

variable (l)

instance [l.NeBot] [∀ i, Nontrivial (A i)] : Nontrivial (UProd l A) := by
  refine ⟨0,1, ?_⟩
  rw [← map_zero (mk l A), ← map_one (mk l A)]
  intro h
  obtain ⟨_,h⟩ := ((mk_eq l).mp h).exists
  exact zero_ne_one h

def map (f : ∀ i, A i →+* B i) : UProd l A →+* UProd l B :=
  Ideal.Quotient.lift _ ((mk l B).comp (.pi fun i => (f i).comp (Pi.evalRingHom _ i)))
    (fun _ h => mk_eq_zero.mpr (Eventually.mono h fun i e =>
      (congrArg (f i) e).trans (map_zero _)))

lemma map_mk (f : ∀ i, A i →+* B i) (x : ∀ i, A i) :
    map l f (mk l A x) = mk l B (fun i => f i (x i)) :=
  Ideal.Quotient.lift_mk _ _ _


lemma map_injective (f : ∀ i, A i →+* B i) (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (map l f) := by
  intro x y
  obtain ⟨x,rfl⟩ := mk_surj x
  obtain ⟨y,rfl⟩ := mk_surj y
  rw [map_mk, map_mk, mk_eq, mk_eq]
  exact fun h => h.mono (fun i e => hf i e)

lemma map_surjective (f : ∀ i, A i →+* B i) (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (map l f) := by
  intro y
  obtain ⟨y,rfl⟩ := mk_surj y
  choose x hx using fun i => hf i (y i)
  exact ⟨mk l A x, by rw [map_mk, funext hx]⟩

lemma map_ker_sq (f : ∀ i, A i →+* B i) (hf : ∀ i, RingHom.ker (f i) ^ 2 = ⊥) :
    RingHom.ker (map l f) ^ 2 = ⊥ := by
  simp only [sq, eq_bot_iff, Ideal.mul_le, RingHom.mem_ker, Ideal.mem_bot] at hf ⊢
  intro x hx y hy
  obtain ⟨x,rfl⟩ := mk_surj x
  obtain ⟨y,rfl⟩ := mk_surj y
  rw [map_mk, mk_eq_zero] at hx hy
  rw [← map_mul, mk_eq_zero]
  exact (hx.and hy).mono (fun i h => hf i _ h.1 _ h.2)


lemma dchoice {M : I → Type} [∀ i, Nonempty (M i)] {p : ∀ i, M i → Prop}
    (h : ∀ᶠ i in l, ∃ y, p i y) :
    ∃ f : ∀ i, M i, ∀ᶠ i in l, p i (f i) := by
  classical
  refine ⟨fun i => if hi : ∃ y, p i y then hi.choose else Classical.arbitrary _, h.mono ?_⟩
  intro i hi
  simp only [_root_.dite_eq_left hi]; exact hi.choose_spec

lemma mk_unit {x : ∀ i, A i} :
    IsUnit (mk l A x) ↔ ∀ᶠ i in l, IsUnit (x i) := by
  simp only [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨y,rfl⟩ := mk_surj y
    rw [← map_mul, ← map_one (mk l A), mk_eq] at h
    exact h.mono (fun i hi => ⟨y i,hi⟩)
  intro h
  obtain ⟨y,hy⟩ := dchoice l h
  exact ⟨mk l A y, by rw [← map_mul, ← map_one (mk l A)]; exact (mk_eq l).mpr hy⟩

instance localRing (u : Ultrafilter I) [∀ i, IsLocalRing (A i)] :
    IsLocalRing (UProd (u : Filter I) A) where
  isUnit_or_isUnit_of_add_one {x y} h := by
    obtain ⟨x,rfl⟩ := mk_surj x
    obtain ⟨y,rfl⟩ := mk_surj y
    rw [← map_add, ← map_one (mk u A), mk_eq] at h
    rw [mk_unit, mk_unit, ← Ultrafilter.eventually_or]
    exact h.mono (fun _ => IsLocalRing.isUnit_or_isUnit_of_add_one)


lemma field (u : Ultrafilter I) (hf : ∀ i, IsField (A i)) :
    IsField (UProd (u : Filter I) A) :=
  have : ∀ i, Nontrivial (A i) := fun i => (hf i).nontrivial
  ⟨Nontrivial.exists_pair_ne, mul_comm, by
    intro x hx
    obtain ⟨x,rfl⟩ := mk_surj x
    rw [Ne, mk_eq_zero, ← Ultrafilter.eventually_not] at hx
    rw [← isUnit_iff_exists_inv, mk_unit]
    exact hx.mono (fun i hi => isUnit_iff_exists_inv.mpr ((hf i).mul_inv_cancel hi))⟩

/-- Assembly of maps. -/
def base (a : ∀ i, R →+* A i) : R →+* UProd l A :=
  (mk l A).comp (.pi a)

lemma map_base {a : ∀ i, R →+* A i} {b : ∀ i, R →+* B i} (f : ∀ i, A i →+* B i)
    (h : ∀ i, (f i).comp (a i) = b i) :
    (map l f).comp (base l a) = base l b := by
  ext x
  exact (map_mk l f _).trans (congrArg (mk l B) (funext fun i => RingHom.congr_fun (h i) x))

/-! ## Partial products -/

structure Large where
  s : Set I
  big : s ∈ l

instance : Preorder (Large l) :=
  Preorder.lift (fun s => OrderDual.toDual s.s)

def full : Large l := ⟨Set.univ, univ_mem⟩

instance : Nonempty (Large l) := ⟨full l⟩

variable {l}


lemma Large.eventually (s : Large l) : ∀ᶠ i in l, i ∈ s.s := s.big

instance : IsDirectedOrder (Large l) where
  directed s t := ⟨⟨s.s ∩ t.s, inter_mem s.big t.big⟩, Set.inter_subset_left, Set.inter_subset_right⟩

variable (A) {s t : Large l}

abbrev Part (s : Large l) := (i : s.s) → A i.val

def restr (h : s ≤ t) : Part A s →+* Part A t :=
  .pi (fun i => Pi.evalRingHom _ (⟨i, h i.property⟩ : s.s))

variable {A}

def mapPart (f : ∀ i, A i →+* B i) (s : Large l) : Part A s →+* Part B s :=
  .pi (fun i => (f i).comp (Pi.evalRingHom _ i))

def part (a : ∀ i, R →+* A i) (s : Large l) : R →+* Part A s :=
  .pi (fun i => a i)


open scoped Classical in
def fill (x : Part A s) : ∀ i, A i :=
  fun i => if h : i ∈ s.s then x ⟨i,h⟩ else 0

lemma fill_apply (x : Part A s) {i} (hi : i ∈ s.s) :
    fill x i = x ⟨i,hi⟩ := _root_.dite_eq_left hi

lemma mk_fill (x : Part A s) (y : ∀ i, A i)
    (h : ∀ i (hi : i ∈ s.s), x ⟨i,hi⟩ = y i) :
    mk l A (fill x) = mk l A y :=
  (mk_eq l).mpr (s.eventually.mono fun i hi => (fill_apply x hi).trans (h i hi))


variable (A)

def incl (s : Large l) : Part A s →+* UProd l A where
  toFun x := mk l A (fill x)
  map_zero' := (mk_fill _ 0 (fun _ _ => rfl)).trans (map_zero _)
  map_one' := (mk_fill _ 1 (fun _ _ => rfl)).trans (map_one _)
  map_add' x y := by
    rw [← map_add]
    exact mk_fill _ _ (fun _ hi => by simp only [Pi.add_apply, fill_apply x hi, fill_apply y hi])
  map_mul' x y := by
    rw [← map_mul]
    exact mk_fill _ _ (fun _ hi => by simp only [Pi.mul_apply, fill_apply x hi, fill_apply y hi])

lemma incl_restr (h : s ≤ t) :
    (incl A t).comp (restr A h) = incl A s := by
  ext x
  exact mk_fill _ _ (fun _ hi => (fill_apply x (h hi)).symm)

variable {A}

lemma incl_part (a : ∀ i, R →+* A i) (s : Large l) :
    (incl A s).comp (part a s) = base l a := by
  ext
  exact mk_fill _ _ (fun _ _ => rfl)

lemma incl_mapPart (f : ∀ i, A i →+* B i) (s : Large l) :
    (incl B s).comp (mapPart f s) = (map l f).comp (incl A s) := by
  ext x
  refine Eq.trans ?_ (map_mk l f _).symm
  exact mk_fill _ _ (fun i hi => congrArg (f i) (fill_apply x hi).symm)


variable (l A)

@[instance_reducible]
def net : RingNet (Large l) (UProd l A) where
  obj := Part A
  map h := restr A h
  ι := incl A
  map_refl _ := rfl
  map_trans _ _ := rfl
  ι_map h := incl_restr A h
  surj x := by
    obtain ⟨x,rfl⟩ := mk_surj x
    exact ⟨full l, fun i => x i, mk_fill _ _ (fun _ _ => rfl)⟩
  inj {s x y} e := by
    have ee := (mk_eq l).mp e
    let t : Large l := ⟨_, s.eventually.and ee⟩
    have h : s ≤ t := fun _ hi => hi.1
    refine ⟨t, h, funext fun i =>
      (fill_apply x (h i.property)).symm.trans (i.property.2.trans (fill_apply y _))⟩

variable {A}

@[instance_reducible]
def netBase (a : ∀ i, R →+* A i) : (net l A).Base (base l a) where
  of := part a
  map_of _ := rfl
  ι_of := incl_part a

end Ultra

namespace RingNet

open Ultra
variable {I : Type} [Preorder I] (D : RingNet I S)


set_option backward.isDefEq.respectTransparency false in
lemma exists_desc [IsDirectedOrder I] [Nonempty I] (g : ∀ i, D.obj i →+* T)
    (hg : ∀ {i j} (h : i ≤ j), (g j).comp (D.map h) = g i) :
    ∃ f : S →+* T, ∀ i, f.comp (D.ι i) = g i := by
  let c : Cocone D.ringDiagram :=
    { pt := .of T
      ι := {
        app i := CommRingCat.ofHom (g i)
        naturality _ _ h := by exact congrArg CommRingCat.ofHom (hg h.le) } }
  exact ⟨(D.ringIsColimit.desc c).hom,
    fun i => congrArg CommRingCat.Hom.hom (D.ringIsColimit.fac c i)⟩

variable {A : I → Type} [∀ i, CommRing (A i)] {l : Filter I}

/-- Maps to test rings, varying with the level, limit to a map out of the colimit. -/
lemma Base.exists_ultra [IsDirectedOrder I] [Nonempty I] {D : RingNet I S}
    {a : R →+* S} (b : D.Base a) (hl : l ≤ atTop) (f : ∀ i, D.obj i →+* A i) :
    ∃ F : S →+* UProd l A, F.comp a = base l (fun i => (f i).comp (b.of i)) := by
  let s (i : I) : Large l := ⟨{j | i ≤ j}, hl (eventually_ge_atTop i)⟩
  let G (i : I) : D.obj i →+* Part A (s i) :=
    .pi (fun j => (f j).comp (D.map j.property))
  let g i := (incl A _).comp (G i)

  have hg {i j} (h : i ≤ j) : (g j).comp (D.map h) = g i := by
    have h' : s i ≤ s j := fun _ hj => h.trans hj
    have e : (G j).comp (D.map h) = (restr A h').comp (G i) := by
      ext x k
      exact congrArg (f k) (D.map_map h k.property x)
    unfold g
    rw [RingHom.comp_assoc, e, ← RingHom.comp_assoc, incl_restr]
  obtain ⟨F,hF⟩ := D.exists_desc g hg
  let i : I := Classical.arbitrary _
  refine ⟨F, ?_⟩
  have e : (G i).comp (b.of i) = part (fun j => (f j).comp (b.of j)) (s i) := by
    ext x k
    exact congrArg (f k) (RingHom.congr_fun (b.map_of k.property) x)
  calc
    F.comp a = (F.comp (D.ι i)).comp (b.of i) := by rw [RingHom.comp_assoc, b.ι_of]
    _ = _ := by rw [hF]; unfold g; rw [RingHom.comp_assoc, e, incl_part]

end RingNet

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
