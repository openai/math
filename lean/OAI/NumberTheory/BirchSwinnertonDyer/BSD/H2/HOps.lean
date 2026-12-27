module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HEmbedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CoreZoom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade

/-!
# Maximal height transfer and basic operations

Rescaling, restriction to a locus that contains all finite-height points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory _root_.Filter Filter Topology
open scoped NNReal
namespace BSD.H2
open CAT

variable {P : Places} {G : Rig} {A B : G} {c : ℝ}

namespace Raw.Embedding

variable {X Y : Raw G} (f : X.Embedding Y (𝟭 G) c)

/-- Abbreviation avoiding casts when the functor is the identity. -/
abbrev send (x : X.pt A) : Y.pt A := f.map x

theorem send_ten (x : X.pt A) (y : X.pt B) :
    f.send (x ⊗ₛ y) = f.send x ⊗ₛ f.send y :=
  (f.map_ten x y).trans (Y.act_refl _)

theorem send_test (m : Test A) :
    f.send (m.eval X) = (m.rescale c).eval Y :=
  m.naturality_id _ _ f.map_zero f.map_shift f.map_act f.map_blk f.send_ten

theorem send_tenPow (x : X.pt A) (n : ℕ) :
    f.send (tenPow x n) = tenPow (f.send x) n :=
  map_tenPow f.send (f.map_zero _) f.send_ten ..

end Raw.Embedding

namespace HSystem

/-- Transfer the witness formula backwards along an embedding. -/
theorem maximal_of_full (T : HSystem P G) (S : System P G)
    (h : ∀ {A}, S.gen.pt A → WithTop ℝ)
    (f : S.gen.Embedding T.gen (𝟭 G) c)
    (hQ : ∀ u {A} (x y : S.gen.pt A),
      T.Q u (f.send x) (f.send y) = c ^ 2 * S.Q u x y)
    (hh : ∀ {A} (x : S.gen.pt A), T.h (f.send x) = (c ^ 2).toNNReal • h x)
    (full : ∀ {A} (x : T.gen.pt A), T.h x ≠ ⊤ → x ∈ Set.range f.send) :
    S.Maximal h := by
  have p := pow_pos f.pos 2
  have q := Real.toNNReal_pos.mpr p
  have inj : StrictMono (HSMul.hSMul (c ^ 2).toNNReal : WithTop ℝ → WithTop ℝ) :=
    fun _ _ hz => smul_lt_smul_of_pos_left hz q
  constructor
  · intro A m
    apply inj.injective
    rw [← hh, f.send_test, T.h_test, smul_zero]
  · intro A B e x
    apply inj.injective
    have he : f.send (e ◃ x) = e ◃ f.send x := f.map_act e x
    rw [← hh, he, T.h_act, hh]
  · intro A B x y
    apply inj.injective
    rw [← hh, f.send_ten, T.h_ten, hh, hh, smul_add]
  · intro u A x m
    apply inj.le_iff_le.mp
    rw [Cost.nn_smul_coe p.le, ← hh, ← hQ, f.send_test]
    exact T.maximal.bound ..
  · intro A x a ha
    have h' := inj ha
    rw [Cost.nn_smul_coe p.le, ← hh] at h'
    obtain ⟨k, hk, B, y, b, hy, u, m, hm⟩ := T.maximal.witness h'
    obtain ⟨y, rfl⟩ := full y (ne_top_of_le_ne_top WithTop.coe_ne_top hy)
    refine ⟨k, hk, B, y, b/(c ^ 2), ?_, u, m.rescale c⁻¹, ?_⟩
    · apply inj.le_iff_le.mp
      rwa [Cost.nn_smul_coe p.le, mul_div_cancel₀ _ p.ne', ← hh]
    · apply (mul_lt_mul_iff_right₀ p).mp
      rwa [mul_add, mul_div_cancel₀ _ p.ne', mul_left_comm _ (k : ℝ), ←hQ, f.send_ten,
        f.send_tenPow, f.send_test, Test.rescale_rescale, mul_inv_cancel₀ f.pos.ne', Test.rescale_one]

/-! ## Rescaling -/
section
open Zoom

theorem cancel_smul {r : ℝ} (p : 0 < r) (z : WithTop ℝ) :
    (r⁻¹ ^ 2).toNNReal • (r ^ 2).toNNReal • z = z := by
  rw [← mul_smul, ← Real.toNNReal_mul (sq_nonneg _), ←mul_pow, inv_mul_cancel₀ p.ne']
  simp

variable (S : HSystem P G) {r : ℝ}

abbrev zoom (r : ℝ) : HSystem P G where
  toSystem := S.toSystem.zoom r
  h x := (factor r ^ 2).toNNReal • S.h x.1
  maximal := S.maximal_of_full _ _ (S.gen.valEmb rfl)
    (fun u => (S.toSystem.valEmb rfl).Q_map u)
    (fun x => (cancel_smul (factor_pos _) (S.h x.1)).symm)
    (fun x _ => ⟨⟨x⟩, rfl⟩)

theorem zoom_h (x : (S.zoom r).gen.pt A) :
    (S.zoom r).h x = (factor r ^ 2).toNNReal • S.h x.1 := rfl

abbrev zoomEmb (h : factor r = c) : S.Embedding (S.zoom r) c where
  toEmbedding := S.toSystem.zoomEmb h
  h_le x := (congrArg (fun t => (t ^ 2).toNNReal • S.h x) h).le

abbrev valEmb (h : factor r = c) : (S.zoom r).Embedding S c⁻¹ where
  toEmbedding := S.toSystem.valEmb h
  h_le x := by
    subst c
    exact (cancel_smul (factor_pos _) (S.h x.1)).symm.le
end

/-! ## Restriction -/

section

variable (S : HSystem P G) (p : S.gen.Region) [p.raw.Geo] [p.raw.Conical]

abbrev cut (hp : ∀ {A} (x : S.gen.pt A), S.h x ≠ ⊤ → x ∈ p.set A) : HSystem P G where
  toSystem := S.toSystem.cut p
  h x := S.h x.1
  maximal := S.maximal_of_full _ _ p.emb
    (fun u => (S.toSystem.cutEmb p).Q_map u)
    (fun x => by simp; rfl)
    (fun x hx => ⟨⟨x, hp x hx⟩, rfl⟩)

abbrev cutEmb (hp) : (S.cut p hp).Embedding S 1 where
  toEmbedding := S.toSystem.cutEmb p
  h_le x := by simp; exact le_rfl
end

variable (S : HSystem P G)

def finiteRegion : S.gen.Region where
  set A := {x : S.gen.pt A | S.h x ≠ ⊤}
  zero_mem _ := by simp
  sup_mem hx hy := by exact (S.finite_lattice hx hy).2
  inf_mem hx hy := by exact (S.finite_lattice hx hy).1
  shift_mem t _ := by simp
  act_mem e _ := by simp
  ten_mem := by simp; exact fun hx hy => ⟨hx, hy⟩
  blk_mem s _ _ hx hy := by exact (S.finite_blk s).mpr ⟨hx, hy⟩
  proj_mem s _ hx := by exact (S.finite_grade s hx).1
  restr_mem s _ hx := by exact (S.finite_grade s hx).2

def denseRegion : S.gen.Region := S.finiteRegion.closure

theorem mem_denseRegion (x : S.gen.pt A) (hx : S.h x ≠ ⊤) : x ∈ S.denseRegion.set A :=
  subset_closure (show x ∈ S.finiteRegion.set A from hx)

theorem isClosed_denseRegion (A : G) : IsClosed (S.denseRegion.set A) := isClosed_closure

instance : S.denseRegion.raw.Geo :=
  Raw.geo_of_allTight _ fun A => (S.isClosed_denseRegion A).completeSpace_coe

instance : S.denseRegion.raw.Conical :=
  S.denseRegion.conical fun t =>
    Set.MapsTo.closure (s := S.finiteRegion.set _) (fun _ h => S.finite_scale h t) (by fun_prop)

/-- Dense restriction, unchanged locally. -/
abbrev dense : HSystem P G :=
  S.cut S.denseRegion (S.mem_denseRegion)

abbrev denseEmb : S.dense.Embedding S 1 :=
  S.cutEmb S.denseRegion S.mem_denseRegion

theorem dense_h (x : S.dense.gen.pt A) : S.dense.h x = S.h x.1 := rfl

theorem dense_finite (A : G) : Dense {x : S.dense.gen.pt A | S.dense.h x ≠ ⊤} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx : x.1 ∈ closure (S.finiteRegion.set A) := x.2
  obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨⟨y, S.mem_denseRegion y hy⟩, hy, h⟩

end HSystem
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
