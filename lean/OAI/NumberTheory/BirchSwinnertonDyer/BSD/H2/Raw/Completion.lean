module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.UL

/-!
# Completion

Closure of the constant embedding in an ultrapower.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory _root_.Filter Filter Topology
namespace BSD.H2.Raw
open CAT

variable {G : Rig} {A B : G} (X : Raw G)

/-! ## Constant embedding -/

section
variable {I : Type} (l : Ultrafilter I)

def diag (x : X.pt A) : (ul l (fun _ => X)).pt A :=
  mkUL l _ (fun _ => x)

theorem seat_diag (x : X.pt A) : Seat (X.diag l x) (fun _ => x) :=
  seat_mk ⟨dist x 0, .of_forall fun _ => le_rfl⟩

def diagEmb : X.Embedding (ul l (fun _ => X)) (𝟭 G) 1 where
  pos := one_pos
  map := X.diag l
  dist_map x y := by
    rw [one_mul]
    exact tendsto_nhds_unique ((X.seat_diag l x).dist_lim (X.seat_diag l y)) tendsto_const_nhds
  map_zero _ := (X.seat_diag l 0).unique seat_zero
  map_sup x y := (X.seat_diag l (x ⊔ y)).unique ((X.seat_diag l x).sup (X.seat_diag l y))
  map_inf x y := (X.seat_diag l (x ⊓ y)).unique ((X.seat_diag l x).inf (X.seat_diag l y))
  map_shift t x := by
    rw [one_mul]
    exact (X.seat_diag l _).unique ((X.seat_diag l x).shift t)
  map_act e x := (X.seat_diag l _).unique ((X.seat_diag l x).act e)
  map_ten x y := ((X.seat_diag l _).unique ((X.seat_diag l x).ten (X.seat_diag l y))).trans
    (Device.act_refl ..).symm
  map_blk s x y := (X.seat_diag l _).unique ((X.seat_diag l x).blk (X.seat_diag l y) s)
end

/-! ## Range restriction -/

namespace Embedding

variable {X} {Y : Raw G} (f : X.Embedding Y (𝟭 G) 1)

def range : Y.Region where
  set A := Set.range (f.map (A:=A))
  zero_mem A := ⟨0, f.map_zero A⟩
  sup_mem := by rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, f.map_sup ..⟩
  inf_mem := by rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, f.map_inf ..⟩
  shift_mem t := by
    rintro _ ⟨x, rfl⟩
    exact ⟨shift t x, (f.map_shift t x).trans (by rw [one_mul])⟩
  act_mem e := by rintro _ ⟨_, rfl⟩; exact ⟨_, f.map_act e _⟩
  ten_mem := by
    rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, (f.map_ten x y).trans (Y.act_refl _)⟩
  blk_mem s := by rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, f.map_blk s _ _⟩
  proj_mem s := by rintro _ ⟨_, rfl⟩; exact ⟨_, f.map_proj s _⟩
  restr_mem s := by rintro _ ⟨_, rfl⟩; exact ⟨_, f.map_restr s _⟩

def closure : X.Embedding f.range.closure.raw (𝟭 G) 1 where
  pos := one_pos
  map x := ⟨f.map x, subset_closure (Set.mem_range_self _)⟩
  dist_map x y := f.dist_map x y
  map_zero A := Subtype.ext (f.map_zero A)
  map_sup x y := Subtype.ext (f.map_sup x y)
  map_inf x y := Subtype.ext (f.map_inf x y)
  map_shift t x := Subtype.ext (f.map_shift t x)
  map_act e x := Subtype.ext (f.map_act e x)
  map_ten x y := Subtype.ext (f.map_ten x y)
  map_blk s x y := Subtype.ext (f.map_blk s x y)

theorem closure_denseRange (A : G) : DenseRange (f.closure.map (A:=A)) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx : x.1 ∈ _root_.closure (Set.range f.map) := x.2
  obtain ⟨_, ⟨y, rfl⟩, h⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨_, ⟨y, rfl⟩, h⟩

end Embedding

namespace Completion

def l : Ultrafilter ℕ := Ultrafilter.of atTop

theorem complete (A : G) : CompleteSpace ((ul l (fun _ => X)).pt A) :=
  UL.complete ⟨id, tendsto_id'.mpr (Ultrafilter.of_le _)⟩

abbrev region := (X.diagEmb l).range.closure

end Completion

open Completion

def completion : Raw G := (region X).raw

def cmpEmb : X.Embedding X.completion (𝟭 G) 1 :=
  (X.diagEmb l).closure

def cmp (x : X.pt A) : X.completion.pt A := X.cmpEmb.map x

theorem denseRange_cmp (A : G) : DenseRange (X.cmp (A:=A)) :=
  (X.diagEmb l).closure_denseRange A

instance (A : G) : CompleteSpace (X.completion.pt A) := by
  have := complete X A
  exact (show IsClosed ((region X).set A) from isClosed_closure).completeSpace_coe

instance [X.AllTight] : X.completion.AllTight where
  tight A := Tight.of_point 0 (closure_minimal
    (show Set.range (X.cmp (A:=A)) ⊆ {x | Near 0 x} by
      rintro _ ⟨x, rfl⟩
      have h := (X.cmpEmb.near_map 0 x).mpr (near _ _)
      rw [X.cmpEmb.map_zero] at h
      exact h)
    (isClosed_near_right _) <| X.denseRange_cmp A ·)

instance [X.AllTight] : X.completion.Geo := geo_of_allTight _ inferInstance

instance [X.Factor] : X.completion.Factor :=
  inferInstanceAs (region X).raw.Factor

theorem obeys_completion {L : Law} (h : X.Obeys L) : X.completion.Obeys L :=
  (region X).emb.obeys (obeys_ul (.of_forall fun _ => h))

@[simp] theorem dist_cmp (x y : X.pt A) : dist (X.cmp x) (X.cmp y) = dist x y :=
  (X.cmpEmb.dist_map x y).trans (one_mul _)

theorem isometry_cmp (A : G) : Isometry (X.cmp (A:=A)) := Isometry.of_dist_eq X.dist_cmp

@[simp] theorem cmp_zero (A : G) : X.cmp (0 : X.pt A) = 0 := X.cmpEmb.map_zero A

@[simp] theorem cmp_sup (x y : X.pt A) : X.cmp (x ⊔ y) = X.cmp x ⊔ X.cmp y := X.cmpEmb.map_sup x y

@[simp] theorem cmp_inf (x y : X.pt A) : X.cmp (x ⊓ y) = X.cmp x ⊓ X.cmp y := X.cmpEmb.map_inf x y

@[simp] theorem cmp_shift (t) (x : X.pt A) : X.cmp (shift t x) = shift t (X.cmp x) :=
  (X.cmpEmb.map_shift t x).trans (by rw [one_mul];rfl)

@[simp] theorem vol_cmp (x : X.pt A) : vol (X.cmp x) = vol x :=
  (X.cmpEmb.vol_map x).trans (one_mul _)

@[simp] theorem cmp_act (e : A ≅ B) (x : X.pt A) : X.cmp (e ◃ x) = e ◃ X.cmp x :=
  X.cmpEmb.map_act e x

@[simp] theorem cmp_ten (x : X.pt A) (y : X.pt B) :
    X.cmp (x ⊗ₛ y) = X.cmp x ⊗ₛ X.cmp y :=
  (X.cmpEmb.map_ten x y).trans (X.completion.act_refl _)

variable {C : G} (s : SumFrame A B C)

@[simp] theorem cmp_blk (x : X.pt A) (y : X.pt B) :
    X.cmp s⟬x, y⟭ = s⟬X.cmp x, X.cmp y⟭ :=
  X.cmpEmb.map_blk s x y

@[simp] theorem cmp_proj (z : X.pt C) : X.cmp (prj s z) = prj s (X.cmp z) :=
  X.cmpEmb.map_proj s z

@[simp] theorem cmp_restr (z : X.pt C) : X.cmp (rst s z) = rst s (X.cmp z) :=
  X.cmpEmb.map_restr s z

end BSD.H2.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
