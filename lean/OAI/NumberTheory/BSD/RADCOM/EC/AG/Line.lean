module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Fn

/-!
# Lines

A line uses raw scalars for fibers, with an invertible scalar cocycle for
transport along each test. Thus line arithmetic is strictly abelian and all
sections live unbundled in `X.Fn`, simplifying multiplier identities.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

structure Line (X : Space A) where
  act : ∀ {S} (_ : X.Test S), Sˣ
  proj {ι : Type} (R : ι → LR A) (i : ι) (x) :
    (act ⟨.proj R i,x⟩ : R i) = 1
  comp {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x) :
    (act ⟨.thenMap f g,x⟩ : T) =
      (act ⟨g,fun j => X.map (f j) x⟩ : T) * g (fun j => act ⟨f j,x⟩)

namespace Line

@[ext] lemma ext {L M : Line X} (h : ∀ {S} (t : X.Test S), L.act t = M.act t) : L = M := by
  cases L; cases M; congr; funext; exact h _

variable (L M : Line X)

instance : Zero (Line X) := ⟨{
  act _ := 1
  proj _ _ _ := rfl
  comp _ g _ := by simp; exact (map_one g).symm
}⟩

instance : Add (Line X) where
  add P Q := {
    act t := P.act t * Q.act t
    proj R i x := by rw [Units.val_mul, P.proj, Q.proj, mul_one]
    comp f g x := by
      rw [Units.val_mul, P.comp, Q.comp, mul_mul_mul_comm, ← map_mul]
      rfl
  }

instance : Neg (Line X) where
  neg P := {
    act t := (P.act t)⁻¹
    proj R i x := by rw [show P.act ⟨.proj R i,x⟩ = 1 from Units.ext (P.proj ..)]; simp
    comp f g x := by
      apply (P.act ⟨.thenMap f g,x⟩).isUnit.mul_left_cancel
      rw [Units.mul_inv, P.comp, mul_mul_mul_comm, ← map_mul]
      rw [Units.mul_inv, one_mul]
      rw [← map_one g]
      congr 1
      exact funext fun _ => (Units.mul_inv _).symm
  }

@[simp] lemma zero_act {S} (t : X.Test S) : (0 : Line X).act t = 1 := rfl
@[simp] lemma add_act {S} (t : X.Test S) : (L+M).act t = L.act t * M.act t := rfl
@[simp] lemma neg_act {S} (t : X.Test S) : (-L).act t = (L.act t)⁻¹ := rfl

instance : AddCommGroup (Line X) where
  zero_add _ := ext fun _ => one_mul _
  add_zero _ := ext fun _ => mul_one _
  add_assoc _ _ _ := ext fun _ => mul_assoc _ _ _
  neg_add_cancel _ := ext fun _ => inv_mul_cancel _
  add_comm _ _ := ext fun _ => mul_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma sub_act {S} (t : X.Test S) : (L-M).act t = L.act t / M.act t := by
  simp [sub_eq_add_neg, div_eq_mul_inv]

@[simp] lemma nsmul_act (n : ℕ) {S} (t : X.Test S) : (n • L).act t = L.act t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, add_act, ih, pow_succ]

@[simp] lemma zsmul_act (n : ℤ) {S} (t : X.Test S) : (n • L).act t = L.act t ^ n := by
  cases n with
  | ofNat _ => simp
  | negSucc n => rw [show Int.negSucc n = -(↑(n+1 : ℕ) : ℤ) from rfl, neg_smul, neg_act, zpow_neg, zpow_natCast, natCast_zsmul, nsmul_act]

/-- Sections as raw functions passing every twisted test. -/
def sects : Submodule X.Reg X.Fn where
  carrier := {s | ∀ ⦃S⦄ (t : X.Test S), t.tgt s = L.act t * t.src s}
  zero_mem' _ t := by simp
  add_mem' h k _ t := by rw [map_add, map_add, h, k, mul_add]
  smul_mem' r s h _ t := by
    change t.tgt (↑r * s) = _ * t.src (↑r * s)
    rw [map_mul, map_mul, r.property t, h, mul_left_comm]

variable {L M} {s p : X.Fn}

lemma mem_sects : s ∈ L.sects ↔ ∀ ⦃S⦄ (t : X.Test S), t.tgt s = L.act t * t.src s := Iff.rfl

lemma mem_sects_grid : s ∈ L.sects ↔
    ∀ {ι : Type} {R : ι → LR A} {S} (g : Grid R S) (x),
      s (X.map g x) = (L.act ⟨g,x⟩ : S) * g (fun i => s (x i)) :=
  ⟨fun h _ _ _ g x => h ⟨g,x⟩,fun h _ t => h t.grid t.x⟩

@[simp] lemma mem_zero : s ∈ (0 : Line X).sects ↔ s ∈ X.Reg := by
  simp [mem_sects, mem_Reg_test]

lemma mul_mem (hs : s ∈ L.sects) (hp : p ∈ M.sects) :
    s*p ∈ (L+M).sects := by
  intro _ t
  rw [map_mul, map_mul, hs t, hp t, mul_mul_mul_comm]
  rfl

lemma one_mem : 1 ∈ (0 : Line X).sects := mem_zero.mpr X.Reg.one_mem

lemma pow_mem (hs : s ∈ L.sects) (n : ℕ) : s ^ n ∈ (n • L).sects := by
  intro _ t
  rw [map_pow,map_pow,hs t,mul_pow,nsmul_act,Units.val_pow_eq_pow_val]

lemma prod_mem {ι : Type*} (S : Finset ι) (L : ι → Line X) {s : ι → X.Fn}
    (h : ∀ i ∈ S, s i ∈ (L i).sects) : ∏ i ∈ S, s i ∈ (∑ i ∈ S, L i).sects := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one_mem
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hx => h _ (Finset.mem_insert_of_mem hx)))

lemma inv_mem_of_mul (hs : s ∈ L.sects) (e : s * p = 1) :
    p ∈ (-L).sects := by
  intro _ t
  have u : IsUnit s := ⟨⟨s,p,e,(mul_comm _ _).trans e⟩,rfl⟩
  apply (u.map t.tgt).mul_left_cancel
  rw [← map_mul, e, map_one, hs t, mul_mul_mul_comm, neg_act, Units.mul_inv,
      one_mul, ← map_mul, e, map_one]

lemma inv_mem {u : X.Fnˣ} (h : (u:X.Fn) ∈ L.sects) : (↑(u⁻¹) : X.Fn) ∈ (-L).sects :=
  inv_mem_of_mul h (Units.mul_inv u)

variable (L)

/-- Pull back along a morphism. -/
def pull (f : Y ⟶ X) : Line Y where
  act t := L.act (t.post f)
  proj _ _ _ := L.proj ..
  comp {ι κ R S T} g h x := by
    change (L.act ⟨.thenMap g h, fun i => f (x i)⟩).val =
      (L.act ⟨h,fun j => f (Y.map (g j) x)⟩).val * _
    have e := congrArg (fun z : ∀ j, X (S j) => (L.act ⟨h,z⟩ : T))
      (funext fun j => f.natural (g j) x)
    exact (L.comp g h _).trans (congrArg (· * _) e.symm)

def pullAdd (f : Y ⟶ X) : Line X →+ Line Y where
  toFun P := P.pull f
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma pull_zero (f : Y ⟶ X) : (0 : Line X).pull f = 0 := rfl

@[simp] lemma pull_add (M : Line X) (f : Y ⟶ X) :
    (L+M).pull f = L.pull f + M.pull f := rfl

@[simp] lemma pull_neg (f : Y ⟶ X) : (-L).pull f = -L.pull f := rfl

@[simp] lemma pull_sub (M : Line X) (f : Y ⟶ X) :
    (L-M).pull f = L.pull f - M.pull f := rfl

@[simp] lemma pull_nsmul (n : ℕ) (f : Y ⟶ X) :
    (n • L).pull f = n • L.pull f := map_nsmul (pullAdd f) _ _

@[simp] lemma pull_zsmul (n : ℤ) (f : Y ⟶ X) :
    (n • L).pull f = n • L.pull f := map_zsmul (pullAdd f) _ _

lemma comap_mem (f : Y ⟶ X) (hs : s ∈ L.sects) :
    f.comap s ∈ (L.pull f).sects := by
  intro _ t
  rw [← t.tgt_post]
  exact hs _

section

variable (act : ∀ {S} (_ : X.Test S), Sˣ)

def ProjLaw : Prop := ∀ {ι : Type} (R : ι → LR A) (i : ι) (x),
    (act ⟨.proj R i,x⟩ : R i) = 1

def CompLaw : Prop := ∀ {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x),
    (act ⟨.thenMap f g,x⟩ : T) =
      (act ⟨g,fun j => X.map (f j) x⟩ : T) * g (fun j => act ⟨f j,x⟩)

/-- Constructor with proof fields factored as in `Space.mkFast`. -/
abbrev mkFast (h : ProjLaw act) (k : CompLaw act) : Line X :=
  @Line.mk _ _ _ @act (@id (ProjLaw act) @h) (@id (CompLaw act) @k)

end

def base (φ : A →+* B) : Line (X.base φ) :=
  mkFast (fun t => L.act t.restrict)
    (fun {_} _ _ _ => L.proj ..)
    (fun {_ _ _ _ _} f g x => L.comp (fun j => (f j).restrict φ) (g.restrict φ) x)

def baseAdd (φ : A →+* B) : Line X →+ Line (X.base φ) where
  toFun P := P.base φ
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma base_zero (φ : A →+* B) : (0 : Line X).base φ = 0 := rfl

@[simp] lemma base_add (M : Line X) (φ : A →+* B) :
    (L+M).base φ = L.base φ + M.base φ := rfl

@[simp] lemma base_neg (φ : A →+* B) : (-L).base φ = -L.base φ := rfl

@[simp] lemma base_sub (M : Line X) (φ : A →+* B) :
    (L-M).base φ = L.base φ - M.base φ := rfl

@[simp] lemma base_nsmul (n : ℕ) (φ : A →+* B) :
    (n • L).base φ = n • L.base φ := map_nsmul (baseAdd φ) _ _

@[simp] lemma base_zsmul (n : ℤ) (φ : A →+* B) :
    (n • L).base φ = n • L.base φ := map_zsmul (baseAdd φ) _ _

lemma extend_mem (φ : A →+* B) (hs : s ∈ L.sects) :
    X.extend φ s ∈ (L.base φ).sects :=
  fun _ t => hs t.restrict

/-- Nonvanishing locus of a line section. -/
def D (hs : s ∈ L.sects) : X.Sub where
  mem x := IsUnit (s x)
  map_mem g x h := by
    rw [mem_sects_grid.mp hs g x]
    refine (Units.isUnit _).mul (IsUnit.map g ?_)
    exact ⟨⟨_, fun i => ↑((h i).unit⁻¹),
      funext (fun i => Units.mul_inv (h i).unit), funext (fun i => Units.inv_mul (h i).unit)⟩, rfl⟩

/-- Zero locus. -/
def V (hs : s ∈ L.sects) : X.Sub where
  mem x := s x = 0
  map_mem g x h := by
    rw [mem_sects_grid.mp hs g x, show (fun i => s (x i)) = 0 from funext h, map_zero, mul_zero]

@[simp] lemma D_apply (hs : s ∈ L.sects) {R} (x : X R) : L.D hs x ↔ IsUnit (s x) := Iff.rfl

@[simp] lemma V_apply (hs : s ∈ L.sects) {R} (x : X R) : L.V hs x ↔ s x = 0 := Iff.rfl

end Line

end OAI.NumberTheory.BSD.RADCOM.AG
