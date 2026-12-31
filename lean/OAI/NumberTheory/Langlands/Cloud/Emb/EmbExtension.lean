module

public import OAI.NumberTheory.Langlands.Cloud.Emb
public import OAI.NumberTheory.Langlands.Wires.Running.RunPP
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Extension of cloud embeddings

Exact extension on module categories via the extension kit. Its action
on window cuts and arrows, compatibility with cylinders and moves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud.Emb

open scoped Ac
open Wires

variable {A B D : Cloud} (e : Emb A B)
variable {X Y Z : A.N} {b c d : ℝ}

def mm : A.W.MatMap B.W e.F.toAF where
  app := e.mat
  app_wire := e.mat_wire
  app_seq := e.mat_seq
  app_add := e.mat_add

@[simp] theorem mm_app (a : A.W.Mat X Y) : e.mm.app a = e.mat a := rfl

theorem scales : e.mm.Scales 1 := by
  intro d X Y a; rw [mm_app, mat_rk, mul_one]

variable [ExtensionKit.{0,0}]

/-- Extension to modules. -/
def extended : e.mm.Extension := e.mm.extend e.scales

@[simp]
theorem len_extended (T : A.C) :
    len B.C (e.extended.fn T) = len A.C T :=
  (e.extended.len_fn e.scales T).trans (mul_one _)

/-- Action on cuts at any width. -/
def sub (p : Sb (A.W.eval d X)) : Sb (B.W.eval d (e.F X)) :=
  e.extended.sub p

/-- Action on arrows between any two widths. -/
def arr (a : Mor (A.W.eval d X) (A.W.eval c Y)) :
    Mor (B.W.eval d (e.F X)) (B.W.eval c (e.F Y)) :=
  e.extended.arr a

@[simp]
theorem arr_aid (d) (X : A.N) :
    e.arr (aid (A.W.eval d X)) = aid (B.W.eval d (e.F X)) :=
  e.extended.arr_aid d X

@[simp]
theorem arr_eval (d) (a : Mor X Y) :
    e.arr ((A.W.eval d).map a) = (B.W.eval d).map (e.F.map a) :=
  e.extended.arr_eval d a

@[simp]
theorem arr_seq (a : Mor (A.W.eval d X) (A.W.eval c Y)) (b' : Mor (A.W.eval c Y) (A.W.eval b Z)) :
    e.arr (a ≫ₐ b') = e.arr a ≫ₐ e.arr b' :=
  e.extended.arr_seq a b'

@[simp]
theorem arr_zero (d c) (X Y : A.N) :
    e.arr (0 : Mor (A.W.eval d X) (A.W.eval c Y)) = 0 :=
  e.extended.arr_zero d c X Y

@[simp]
theorem arr_add (a a' : Mor (A.W.eval d X) (A.W.eval c Y)) :
    e.arr (a + a') = e.arr a + e.arr a' :=
  e.extended.arr_add a a'

@[simp]
theorem sub_top (d) (X : A.N) :
    e.sub (⊤ : Sb (A.W.eval d X)) = ⊤ :=
  e.extended.sub_top d X

@[simp]
theorem sub_bot (d) (X : A.N) :
    e.sub (⊥ : Sb (A.W.eval d X)) = ⊥ :=
  e.extended.sub_bot d X

@[simp]
theorem sub_sup (p q : Sb (A.W.eval d X)) :
    e.sub (p ⊔ q) = e.sub p ⊔ e.sub q :=
  e.extended.sub_sup p q

@[simp]
theorem sub_inf (p q : Sb (A.W.eval d X)) :
    e.sub (p ⊓ q) = e.sub p ⊓ e.sub q :=
  e.extended.sub_inf p q

theorem sub_mono : Monotone (e.sub (X := X) (d := d)) :=
  e.extended.sub_mono

@[simp]
theorem sub_push (a : Mor (A.W.eval d X) (A.W.eval c Y)) (p : Sb (A.W.eval d X)) :
    e.sub (a.push p) = (e.arr a).push (e.sub p) :=
  e.extended.sub_push a p

@[simp]
theorem sub_pull (a : Mor (A.W.eval d X) (A.W.eval c Y)) (p : Sb (A.W.eval c Y)) :
    e.sub (a.pull p) = (e.arr a).pull (e.sub p) :=
  e.extended.sub_pull a p

@[simp]
theorem sub_range (a : Mor (A.W.eval d X) (A.W.eval c Y)) :
    e.sub a.range = (e.arr a).range :=
  e.extended.sub_range a

@[simp]
theorem sub_ker (a : Mor (A.W.eval d X) (A.W.eval c Y)) :
    e.sub a.ker = (e.arr a).ker :=
  e.extended.sub_ker a

@[simp] theorem sb_sub (p : Sb (A.W.eval d X)) :
    (len B.C).sb (e.sub p) = (len A.C).sb p :=
  (e.extended.sb_sub e.scales p).trans (mul_one _)

@[simp] theorem sub_le_sub {p q : Sb (A.W.eval d X)} :
    e.sub p ≤ e.sub q ↔ p ≤ q :=
  e.extended.sub_le_sub e.scales one_ne_zero

theorem sub_injective : Function.Injective (e.sub (d := d) (X := X)) :=
  e.extended.sub_injective e.scales one_ne_zero

@[simp] theorem rk_arr (a : Mor (A.W.eval d X) (A.W.eval c Y)) :
    (len B.C).rk (e.arr a) = (len A.C).rk a :=
  (e.extended.rk_arr e.scales a).trans (mul_one _)

theorem arr_injective : Function.Injective (e.arr (d := d) (c := c) (X := X) (Y := Y)) :=
  e.extended.arr_injective e.scales one_ne_zero

def pp (d) : (A.W.eval d).pp.Over e.F.toAF (B.W.eval d).pp.toRawPP :=
  e.extended.pp d

theorem pp_app (p : (A.W.eval d).pp.pred X) : e.pp d p = e.sub p := rfl

@[simp] theorem arr_coeff (d) (f : A.W.Mat X Y) :
    e.arr (A.W.coeff f d) = B.W.coeff (e.mat f) d :=
  e.extended.arr_coeff d f

@[simp] theorem arr_down (h : c ≤ d) (X : A.N) :
    e.arr (A.W.down h X) = B.W.down h (e.F X) :=
  e.extended.arr_down h X

theorem arr_of_down {a : Mor (A.W.eval d X) (A.W.eval c Y)}
    {h : d ≤ b} {h' : c ≤ b} {g : A.W.Mat X Y}
    (hg : A.W.down h X ≫ₐ a = A.W.down h' X ≫ₐ A.W.coeff g c) :
    B.W.down h (e.F X) ≫ₐ e.arr a =
      B.W.down h' (e.F X) ≫ₐ B.W.coeff (e.mat g) c :=
  e.extended.arr_of_down hg

@[simp] theorem id_arr (a : Mor (A.W.eval d X) (A.W.eval c Y)) :
    (id A).arr a = a := by
  obtain ⟨f, hf⟩ := A.W.X_arrow a (le_max_left d c) (le_max_right d c)
  exact (A.W.down_epic (le_max_left d c) X).cancel.mp (((id A).arr_of_down hf).trans hf.symm)

@[simp] theorem seq_arr (g : Emb B D) (a : Mor (A.W.eval d X) (A.W.eval c Y)) :
    (e.seq g).arr a = g.arr (e.arr a) := by
  obtain ⟨f, hf⟩ := A.W.X_arrow a (le_max_left d c) (le_max_right d c)
  exact (D.W.down_epic (le_max_left d c) _).cancel.mp
    (((e.seq g).arr_of_down hf).trans (g.arr_of_down (e.arr_of_down hf)).symm)

@[simp] theorem id_sub (p : Sb (A.W.eval d X)) :
    (id A).sub p = p := by
  obtain ⟨Y, f, rfl⟩ := A.W.X_range_surj p
  rw [sub_range, id_arr]

@[simp] theorem seq_sub (g : Emb B D) (p : Sb (A.W.eval d X)) :
    (e.seq g).sub p = g.sub (e.sub p) := by
  obtain ⟨Y, f, rfl⟩ := A.W.X_range_surj p
  rw [sub_range, seq_arr, sub_range, sub_range]

theorem arr_wr (a : Mor (A.W.eval d X) (A.W.eval d Y)) (Z : A.N) :
    (B.R.activeAt d).wr (e.arr a) (e.F Z) ≫ₐ (B.W.eval d).map (e.F.mul Y Z).hom =
      (B.W.eval d).map (e.F.mul X Z).hom ≫ₐ e.arr ((A.R.activeAt d).wr a Z) := by
  obtain ⟨f, rfl⟩ := A.W.X_coeff_surj a
  rw [arr_coeff, ← Running.coeff_wr, ← Running.coeff_wr, arr_coeff, ← coeff_wire,
    ← coeff_seq, wr_square, coeff_seq, coeff_wire]

theorem sub_cyl (Z : A.N) (p : Sb (A.W.eval d X)) :
    e.sub (A.R.cyl Z p) =
      ((B.W.eval d).map (e.F.mul X Z).hom).push (B.R.cyl (e.F Z) (e.sub p)) := by
  obtain ⟨Y, f, rfl⟩ := A.W.X_range_surj p
  rw [Running.cyl_range, sub_range, sub_range, Running.cyl_range,
    ← Mor.range_seq, arr_wr]
  exact (((B.W.eval d).iso (e.F.mul Y Z)).hom_epic.range_seq _).symm

variable {e}

theorem Central.arr_tau [A.Central] [B.Central] (h : e.Central) (d s) (X : A.N) :
    e.arr (tau s (A.W.eval d X)) = tau s (B.W.eval d (e.F X)) := by
  rw [← coeff_scalar, arr_coeff, h, coeff_scalar]

theorem Move.arr {m n} (h : e.Move m n)
    (a : Mor (A.W.eval d X) (A.W.eval d Y)) :
    e.arr ((A.R.storedAt d).move m a) = (B.R.storedAt d).move n (e.arr a) := by
  obtain ⟨f, rfl⟩ := A.W.X_coeff_surj a
  rw [← Running.coeff_move, arr_coeff, arr_coeff, h, Running.coeff_move]

theorem Move.sub {m n} (h : e.Move m n) (p : Sb (A.W.eval d X)) :
    e.sub (A.R.moveSb m p) = B.R.moveSb n (e.sub p) := by
  obtain ⟨Y, f, rfl⟩ := A.W.X_range_surj p
  rw [Running.moveSb_range, sub_range, sub_range, Running.moveSb_range, h.arr]

theorem Carries.supportsSb_sub {r s} (h : e.Carries r s) {p : Sb (A.W.eval d X)}
    (hp : A.R.SupportsSb r p) : B.R.SupportsSb s (e.sub p) := by
  obtain ⟨m, n, u, v, ha, ht, hu, hv⟩ := h
  rw [Running.supportsSb_iff, ht.supports_iff, Running.storageSb_move, Running.storageSb_move,
    ← hu.sub, ← hv.sub, hp ha]

theorem Carries.supports_arr {r s} (h : e.Carries r s) {a : Mor (A.W.eval d X) (A.W.eval d Y)}
    (ha : (A.R.storedAt d).Supports r a) :
    (B.R.storedAt d).Supports s (e.arr a) := by
  obtain ⟨m, n, u, v, hm, ht, hu, hv⟩ := h
  change ((B.R.storedAt d).storage _ _).Supports _ _
  rw [ht.supports_iff]
  change (B.R.storedAt d).move _ _ = (B.R.storedAt d).move _ _
  rw [← hu.arr, ← hv.arr, ha hm]

end OAI.NumberTheory.Langlands.Cloud.Emb
