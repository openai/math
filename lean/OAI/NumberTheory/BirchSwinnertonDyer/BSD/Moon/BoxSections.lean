module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGProducts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Locus

/-!
# Sections

Uses the pattern and adapts code from `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Global`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

variable {X Y Z : Land}

private theorem compactness (P : Finset ℤ → X.Pt → Prop)
    (mono : ∀ ⦃i j⦄, i ⊆ j → ∀ x, P i x → P j x)
    (cover : ∀ R : X.Pt → Prop, (∀ ⦃Y⦄ (f : Y ⟶ X), Et f →
      ∀ i, (∀ y, P i (f y)) → ∀ y, R (f y)) → ∀ x, R x) :
    ∃ i, ∀ x, P i x := by
  exact et_bound P mono cover

namespace Box

variable {A : Box X}

section Gl
variable {f : Y ⟶ X} {s : ∀ y, A.stalk (f y)}

def glGroup (A : Box X) (f : Y ⟶ X) : AddSubgroup (∀ y, A.stalk (f y)) where
  carrier := {s | A.Gl f s}
  zero_mem' := A.gl_zero f
  add_mem' hs ht := A.gl_add f hs ht
  neg_mem' hs := A.gl_neg f hs

theorem Gl.nsmul (hs : A.Gl f s) (n : ℕ) : A.Gl f (fun y ↦ n • s y) :=
  (A.glGroup f).nsmul_mem (show s ∈ A.glGroup f from hs) n
theorem Gl.zsmul (hs : A.Gl f s) (n : ℤ) : A.Gl f (fun y ↦ n • s y) :=
  (A.glGroup f).zsmul_mem (show s ∈ A.glGroup f from hs) n

theorem Gl.tw (hs : A.Gl f s) (i : ℤ) : A.Gl f (fun y ↦ tw i (s y)) := by
  by_cases h : Even i
  · simp only [Plate.tw, _root_.ite_eq_left h]
    exact hs
  · simp only [Plate.tw, _root_.ite_eq_right h]
    exact hs.neg

theorem gl_sum {I : Type*} (t : Finset I) {u : I → ∀ y, A.stalk (f y)}
    (h : ∀ i ∈ t, A.Gl f (u i)) :
    A.Gl f (fun y ↦ ∑ i ∈ t, u i y) :=
  Gl.congr (Finset.sum_induction u (A.Gl f) (fun _ _ ↦ Gl.add) (A.gl_zero f) h)
    fun y ↦ Finset.sum_apply y t u

theorem Gl.joint (hs : A.Gl f s) : DG.Joint (fun y ↦ A.stalk (f y)) s := by
  have bd : ∃ t : Finset ℤ, ∀ y, ∀ k ∉ t, (A.stalk (f y)).part k (s y) = 0 := by
    refine compactness _ (fun _ _ ij _ p k n ↦ p k fun m ↦ n (ij m)) ?_
    intro R h y
    obtain ⟨i, hi⟩ := (A.stalk (f y)).sum_part (s y)
    refine (gl_sum i (fun k _ ↦ hs.part k)).sep_eq hs R ?_ y hi
    intro Z g eg e
    exact h g eg i fun z ↦ (DG.sum_part_iff i).mp (e z)
  obtain ⟨t, ht⟩ := bd
  exact DG.joint_iff.mpr ⟨t, fun k n y ↦ ht y k n⟩

end Gl

/-- Carrier of `A.sec`. -/
structure Sections (A : Box X) where
  fn : ∀ x, A.stalk x
  gl' : A.Gl (𝟙 X) fn

namespace Sections

theorem inj : Function.Injective (fn (A := A)) := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance : Zero A.Sections := ⟨⟨_, A.gl_zero _⟩⟩
instance : Add A.Sections := ⟨fun s t ↦ ⟨_, s.gl'.add t.gl'⟩⟩
instance : Neg A.Sections := ⟨fun s ↦ ⟨_, s.gl'.neg⟩⟩
instance : _root_.Sub A.Sections := ⟨fun s t ↦ ⟨_, s.gl'.sub t.gl'⟩⟩
instance : SMul ℕ A.Sections := ⟨fun n s ↦ ⟨_, s.gl'.nsmul n⟩⟩
instance : SMul ℤ A.Sections := ⟨fun n s ↦ ⟨_, s.gl'.zsmul n⟩⟩

instance : AddCommGroup A.Sections :=
  inj.addCommGroup fn rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def inc : A.Sections →+ ∀ x, A.stalk x :=
  ⟨⟨fn, rfl⟩, fun _ _ ↦ rfl⟩

@[instance_reducible]
def d : A.Sections →+ A.Sections where
  toFun s := ⟨_, s.gl'.d⟩
  map_zero' := inj <| funext fun _ ↦ map_zero _
  map_add' _ _ := inj <| funext fun _ ↦ map_add ..

@[instance_reducible]
def part (i : ℤ) : A.Sections →+ A.Sections where
  toFun s := ⟨_, s.gl'.part i⟩
  map_zero' := inj <| funext fun _ ↦ map_zero _
  map_add' _ _ := inj <| funext fun _ ↦ map_add ..

end Sections

/-- Global section complex. -/
@[instance_reducible]
def sec (A : Box X) : DG where
  carrier := A.Sections
  d := Sections.d
  part := Sections.part
  d_d _ := Sections.inj <| funext fun x ↦ (A.stalk x).d_d _
  part_d _ _ := Sections.inj <| funext fun x ↦ (A.stalk x).part_d ..
  part_part i j s := by
    apply Sections.inj
    rw [apply_ite Sections.fn]
    exact (DG.weakPi A.stalk).part_part i j s.fn
  sum_part s := by
    obtain ⟨t, ht⟩ := (DG.weakPi A.stalk).small_iff.mp s.gl'.joint
    refine ⟨t, Sections.inj ?_⟩
    change Sections.inc _ = _
    rw [map_sum]
    exact ht

instance : DFunLike A.sec X.Pt (fun x ↦ (A.stalk x).carrier) where
  coe := Sections.fn
  coe_injective := Sections.inj

theorem Sections.gl (s : A.sec) : A.Gl (𝟙 X) s := s.gl'

namespace sec

@[ext] theorem ext {s t : A.sec} (e : ∀ x, s x = t x) : s = t := DFunLike.ext _ _ e

/-- Constructor. -/
@[instance_reducible]
def mk (s) (g : A.Gl (𝟙 X) s) : A.sec := ⟨s, g⟩

@[simp] theorem mk_apply (s) (g : A.Gl (𝟙 X) s) (x) : mk s g x = s x := rfl

variable (s t : A.sec) {i : ℤ}

@[simp] theorem zero_apply (x) : (0 : A.sec) x = 0 := rfl
@[simp] theorem add_apply (x) : (s+t) x = s x + t x := rfl
@[simp] theorem neg_apply (x) : (-s) x = -s x := rfl
@[simp] theorem sub_apply (x) : (s-t) x = s x - t x := rfl
@[simp] theorem nsmul_apply (n : ℕ) (x) : (n • s) x = n • s x := rfl
@[simp] theorem zsmul_apply (n : ℤ) (x) : (n • s) x = n • s x := rfl
@[simp] theorem d_apply (x) : A.sec.d s x = (A.stalk x).d (s x) := rfl
@[simp] theorem part_apply (j x) : A.sec.part j s x = (A.stalk x).part j (s x) := rfl

variable {s}

theorem deg_iff : A.sec.Deg i s ↔ ∀ x, (A.stalk x).Deg i (s x) := DFunLike.ext_iff
theorem cycle_iff : A.sec.Cycle s ↔ ∀ x, (A.stalk x).Cycle (s x) := DFunLike.ext_iff

end sec

/-- Evaluation at a point. -/
@[instance_reducible]
def eval (A : Box X) (x : X.Pt) : A.sec.Hom (A.stalk x) where
  toFun s := s x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_deg := DG.ofDeg_zero.mpr fun _ _ h ↦ sec.deg_iff.mp h x
  d_map _ := rfl

@[simp] theorem eval_apply (x) (s : A.sec) : A.eval x s = s x := rfl

namespace sec

@[simp] theorem tw_apply (s : A.sec) (j x) : tw j s x = tw j (s x) :=
  map_tw (A.eval x) _ _

@[simp] theorem par_apply (s : A.sec) (j x) :
    A.sec.par j s x = (A.stalk x).par j (s x) :=
  ((A.eval x).graded.par j s).symm

@[simp] theorem odd_apply (s : A.sec) (x) : A.sec.odd s x = (A.stalk x).odd (s x) :=
  par_apply s 1 x

theorem sum_apply {I : Type*} (t : Finset I) (s : I → A.sec) (x) :
    (∑ i ∈ t, s i) x = ∑ i ∈ t, s i x :=
  map_sum (A.eval x) _ _

end sec

/-- Restrict a section to a test. -/
@[instance_reducible]
def res (A : Box X) (f : Y ⟶ X) : A.sec.Hom (pull f A).sec where
  toFun s := ⟨_, s.gl.res f⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_deg := DG.ofDeg_zero.mpr fun _ _ h ↦ sec.deg_iff.mpr fun y ↦ sec.deg_iff.mp h (f y)
  d_map _ := rfl

@[simp] theorem res_apply (f : Y ⟶ X) (s : A.sec) (y) : A.res f s y = s (f y) := rfl

theorem Sections.glPull {f : Y ⟶ X} (s : (pull f A).sec) : A.Gl f s := s.gl

theorem Gl.par {f : Y ⟶ X} {s} (hs : A.Gl f s) (j : ℤ) :
    A.Gl f (fun y ↦ (A.stalk (f y)).par j (s y)) :=
  ((pull f A).sec.par j ⟨s, hs⟩).glPull.congr fun y ↦ sec.par_apply _ _ y

theorem Gl.odd {f : Y ⟶ X} {s} (hs : A.Gl f s) :
    A.Gl f (fun y ↦ (A.stalk (f y)).odd (s y)) :=
  hs.par 1

variable {i : ℤ}

theorem sec_vanishes (h : ∀ x, (A.stalk x).Vanishes i) : A.sec.Vanishes i :=
  fun _ d ↦ sec.ext fun x ↦ h x (sec.deg_iff.mp d x)

theorem RawGE.sec (h : A.RawGE i) : A.sec.GE i := fun _ hj ↦ sec_vanishes (fun x ↦ h x hj)

theorem RawLE.sec (h : A.RawLE i) : A.sec.LE i := fun _ hj ↦ sec_vanishes (fun x ↦ h x hj)

theorem RawSingle.sec (h : A.RawSingle i) : A.sec.Single i :=
  fun _ ↦ sec.deg_iff.mpr fun x ↦ h x _

theorem sec_bdd (A : Box X) : A.sec.BddBelow :=
  A.exists_rawGE.imp fun _ ↦ RawGE.sec

theorem realizeSec (A : Box X) (P : ∀ x, A.stalk x → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → ∀ s : (pull f A).sec, ∀ y, P (f y) (s y)) :
    ∀ x a, P x a :=
  A.germ_ind P fun _ f ef s hs ↦ k f ef ⟨s, hs⟩

theorem Gl.induction {f : Y ⟶ X} {s} (hs : A.Gl f s)
    (P : (∀ y, A.stalk (f y)) → Prop)
    (deg : ∀ i s, A.Gl f s → (∀ y, (A.stalk (f y)).Deg i (s y)) → P s)
    (add : ∀ s t, P s → P t → P (fun y ↦ s y + t y)) : P s :=
  DG.induction (motive := fun s : (pull f A).sec ↦ P s) ⟨s, hs⟩
    (fun i s d ↦ deg i s s.glPull (sec.deg_iff.mp d))
    (fun s t ↦ add s t)

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
