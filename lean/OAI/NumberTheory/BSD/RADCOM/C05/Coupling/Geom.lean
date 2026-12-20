module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.LinearAlgebra.TensorProduct.Induction
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Tri
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Filter Sheet
open scoped Classical TensorProduct

structure Geom (T : Tower) (C : Sheet) [C.Tensor] [C.Length] where
  pool : Set ℕ
  c : Color
  hc : ∀ i ∈ pool, color i = c
  σ : ℕ → Wall ℤ → T.A
  inp : T.CouplingSpecs c σ
  F : Filter ℕ
  le : F ≤ divFilter
  Y : TensorWalls C
  std : Y.IsStd pool false

namespace Geom

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length]
variable (G : Geom T C) {s t : Finset ℕ} {A B : HMat ℕ}
variable {p q : Wall ℤ}

abbrev D := WallDom.rat

def V (_G : Geom T C) (n : ℕ) (s : Finset ℕ) (A : HMat ℕ) : Submodule KB T.A :=
  if A.PosDefOn s ∧ FiniteDimensional KB (T.level n A) then T.level n A else ⊥

instance (n s A) : FiniteDimensional KB (G.V n s A) := by
  unfold V
  by_cases h : A.PosDefOn s ∧ FiniteDimensional KB (T.level n A)
  · rw [ite_eq_left h]; exact h.2
  · rw [ite_eq_right h]; infer_instance


theorem col (hs : ↑s ⊆ G.pool) : ∀ i ∈ s, color i = G.c :=
  fun _ hi ↦ G.hc _ (hs hi)

theorem npos : ∀ᶠ n in G.F, 0 < n := G.le divFilter.eventually_pos

theorem vPos (hs : ↑s ⊆ G.pool) (a : (D s).Valid A) (pa : A.PosDefOn s) :
    ∀ᶠ n in G.F, G.V n s A = T.level n A := by
  filter_upwards [(G.inp.dim (G.col hs) a pa).filter_mono G.le, G.npos] with n hd hn
  unfold V
  apply ite_eq_left
  refine ⟨pa, ?_⟩
  apply FiniteDimensional.of_finrank_pos
  rw [← Nat.cast_pos (α := ℝ), hd]
  exact mul_pos (by positivity) pa.restr.det_pos

theorem vZero (pa : ¬ A.PosDefOn s) (n) : G.V n s A = ⊥ :=
  ite_eq_right fun h ↦ pa h.1

theorem vLevel (n s A) : G.V n s A ≤ T.level n A := by
  unfold V
  split
  · exact le_rfl
  · exact bot_le

theorem vH (hs : ↑s ⊆ G.pool) (a : (D s).Valid A) :
    ∀ᶠ n in G.F, G.V n s A ≤ T.H A :=
  ((G.inp.level_le (G.col hs) a).filter_mono G.le).mono fun _ ↦ (G.vLevel ..).trans


theorem vDim (hs : ↑s ⊆ G.pool) (a : (D s).Valid A) :
    ∀ᶠ n in G.F,
      ↑(Module.finrank KB (G.V n s A)) = ((n : ℕ) : ℝ) ^ (2 * s.card) * (A.restr s).detP := by
  by_cases pa : A.PosDefOn s
  · filter_upwards [G.vPos hs a pa, (G.inp.dim (G.col hs) a pa).filter_mono G.le] with n ve hd
    rw [ve, hd, pa.restr.detP_eq]
  · exact Eventually.of_forall fun n ↦ by
      rw [G.vZero pa, HMat.detP_of_not_posDef (mt HMat.posDef_restr_iff.mp pa)]
      simp

theorem empty : ((∅ : Finset ℕ) : Set ℕ) ⊆ G.pool := by simp

theorem un (hs : ↑s ⊆ G.pool) (ht : ↑t ⊆ G.pool) : ↑(s ∪ t : Finset ℕ) ⊆ G.pool := by
  simpa using Set.union_subset hs ht

theorem plus (a : (D s).Valid A) (b : (D t).Valid B) : (D (s ∪ t)).Valid (A+B) :=
  (a.mono Finset.subset_union_left).add (b.mono Finset.subset_union_right)



theorem exhaust {x} (hs : ↑s ⊆ G.pool) (a : (D s).Valid A) (hx : x ∈ T.H A) :
    ∀ᶠ n in G.F, x ∈ T.level n A :=
  (G.inp.exhaust (G.col hs) a hx).filter_mono G.le

theorem one [T.Laws] :
    ∀ᶠ n in G.F, ∃ b : Module.Basis Unit KB (G.V n ∅ 0), (b () : T.A) = 1 := by
  have a : (D ∅).Valid 0 := WallDom.valid_zero ..
  have pa : (0 : HMat ℕ).PosDefOn ∅ := by simpa using HMat.posDefOn_diagId (∅ : Finset ℕ)
  filter_upwards [G.vPos G.empty a pa, G.vH G.empty a, G.exhaust G.empty a T.one_mem]
    with n ve h e
  let f := Algebra.linearMap KB T.A
  have eqn : G.V n ∅ 0 = f.range := by
    unfold f; rw [← Submodule.one_eq_range]
    apply le_antisymm
    · rwa [← T.H_zero]
    · rwa [Submodule.one_le, ve]
  rw [eqn]
  refine ⟨(Module.Basis.singleton Unit KB).map (LinearEquiv.ofInjective f
    (algebraMap KB T.A).injective), ?_⟩
  simp [f]


theorem stable [T.Laws] (hs : ↑s ⊆ G.pool) (a : (D s).Valid A) (b : (D s).Valid B) :
    ∀ᶠ n in G.F, ∀ v ∈ T.level n B, ∀ x ∈ G.V n s A, v * x ∈ G.V n s (A+B) := by
  by_cases pa : A.PosDefOn s
  · by_cases nn : 0 ≤ B
    · filter_upwards [(G.inp.mul (G.col hs) a b).filter_mono G.le,
        G.vPos hs (a.add b) (pa.of_le <| le_add_of_nonneg_right nn)] with n m ve v hv x hx
      rw [ve, mul_comm]
      exact m x (G.vLevel _ _ _ hx) v hv
    · filter_upwards [(G.inp.level_le (G.col hs) b).filter_mono G.le] with n l v hv x hx
      have : v = 0 := Classical.byContradiction fun h ↦ nn (T.nonneg (l hv) h)
      rw [this, zero_mul]; exact Submodule.zero_mem _
  · filter_upwards with n v hv x hx
    rw [G.vZero pa, Submodule.mem_bot] at hx
    rw [hx, mul_zero]; exact Submodule.zero_mem _


theorem split (hs : ↑s ⊆ G.pool) (ht : ↑t ⊆ G.pool) (st : Disjoint s t)
    (a : (D s).Valid A) (b : (D t).Valid B) :
    ∀ᶠ n in G.F, ∀ x ∈ G.V n s A, ∀ y ∈ G.V n t B, x * y ∈ G.V n (s ∪ t) (A + B) := by
  by_cases pa : A.PosDefOn s
  case neg => filter_upwards with n; simp [G.vZero pa]
  by_cases pb : B.PosDefOn t
  case neg => filter_upwards with n; simp [G.vZero pb]
  have pos := (a.on.posDefOn_add_union b.on st).mpr ⟨pa,pb⟩
  filter_upwards [G.vPos (G.un hs ht) (plus a b) pos,
    (G.inp.mul (G.col (G.un hs ht))
      (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)).filter_mono G.le]
    with n ve m x hx y hy
  rw [ve]; exact m _ (G.vLevel _ _ _ hx) _ (G.vLevel _ _ _ hy)


theorem kunneth [T.Laws] (hs : ↑s ⊆ G.pool) (ht : ↑t ⊆ G.pool) (st : Disjoint s t)
    (a : (D s).Valid A) (b : (D t).Valid B) :
    ∀ᶠ n in G.F, ∃ e : ((G.V n s A) ⊗[KB] (G.V n t B)) ≃ₗ[KB] G.V n (s ∪ t) (A + B),
      ∀ x y, (e (x ⊗ₜ y) : T.A) = (x : T.A) * (y : T.A) := by
  filter_upwards [G.vH hs a, G.vH ht b, G.vDim hs a, G.vDim ht b,
    G.vDim (G.un hs ht) (plus a b), G.split hs ht st a b]
    with n hA hB dA dB d m
  let f := (T.tensorMul A B).comp (TensorProduct.map
    (Submodule.inclusion hA) (Submodule.inclusion hB))
  have inj : Function.Injective f := (T.tensorMul_injective
    ⟨a.allowed (G.col hs), a.on⟩ ⟨b.allowed (G.col ht), b.on⟩ st).comp
      (TensorProduct.map_injective_of_flat_flat _ _
        (Submodule.inclusion_injective hA) (Submodule.inclusion_injective hB))
  have fm x y : f (x ⊗ₜ y) = (x : T.A) * (y : T.A) := by simp [f]
  let g := f.codRestrict (G.V n (s ∪ t) (A+B)) fun z ↦ by
    induction z using TensorProduct.inductionWithZero with
    | zero => simp
    | tmul x y => rw [fm]; exact m _ x.property _ y.property
    | add _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k

  have gi : Function.Injective g := fun _ _ e ↦ inj (congrArg Subtype.val e)
  refine ⟨.ofBijective g ⟨gi, ?_⟩, fm⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K:=KB)
    (V := (G.V n s A) ⊗[KB] (G.V n t B)) (V₂ := G.V n (s ∪ t) (A+B)) ?_ (f:=g)).mp gi
  apply Nat.cast_injective (R := ℝ)
  rw [Module.finrank_tensorProduct, Nat.cast_mul, dA, dB, d, Finset.card_union_of_disjoint st,
    mul_add, pow_add, a.on.detP_restr_add_union b.on st]
  ring


variable (n : ℕ)

def tiny (n : ℕ) (s : Finset ℕ) := ((n : ℝ)^2)⁻¹ • HMat.diagId s

theorem valid (s : Finset ℕ) : (D s).Valid (tiny n s) :=
  (WallDom.valid_diagId ..).smul ((RatReal.natCast n).pow _).inv

theorem tiny_union (st : Disjoint s t) : tiny n (s ∪ t) = tiny n s + tiny n t := by
  unfold tiny; rw [HMat.diagId_union st, smul_add]

def R (n : ℕ) (s : Finset ℕ) := G.Y.X s (tiny n s)
def mu (n : ℕ) (s t : Finset ℕ) := G.Y.mul s t (tiny n s) (tiny n t)

theorem dimR (hs : ↑s ⊆ G.pool) :
    (G.R n s).rk = ((n : ℝ) ^ (2 * s.card))⁻¹ := by
  have eqn := (G.std.std hs).rk (valid n s)
  refine eqn.trans ?_
  rw [tiny, HMat.smul_restr, HMat.detP_smul (by positivity)]
  simp [Nat.card_eq_fintype_card, pow_mul]

theorem R_empty : G.R n ∅ = 1 := by simpa [R, tiny] using G.std.coherent.unit

theorem mu_unit (hs : ↑s ⊆ G.pool) : G.mu n s ∅ = (G.R n s).id := by
  simpa [mu, R, tiny] using G.std.coherent.mul_unit hs (valid n s)

theorem mu_on (hs : ↑s ⊆ G.pool) (ht : ↑t ⊆ G.pool) (st : Disjoint s t) :
    G.mu n s t :ₒ G.R n s * G.R n t ⟶ G.R n (s ∪ t) := by
  unfold R; rw [tiny_union n st]; exact G.std.coherent.on hs ht st (valid ..) (valid ..)


theorem mu_iso (hs : ↑s ⊆ G.pool) (ht : ↑t ⊆ G.pool) (st : Disjoint s t) :
    (G.mu n s t).Iso :=
  G.std.coherent.iso hs ht st (valid ..) (valid ..)

theorem mu_comm (hs : ↑s ⊆ G.pool) (ht : ↑t ⊆ G.pool) (st : Disjoint s t) :
    G.mu n t s ⊚ (G.R n s).swap (G.R n t) = G.mu n s t :=
  G.std.coherent.comm hs ht st (valid ..) (valid ..)

theorem mu_assoc {u : Finset ℕ} (hs : ↑s ⊆ G.pool) (ht : ↑t ⊆ G.pool) (hu : ↑u ⊆ G.pool)
    (st : Disjoint s t) (su : Disjoint s u) (tu : Disjoint t u) :
    G.mu n (s ∪ t) u ⊚ G.mu n s t * (G.R n u).id =
      G.mu n s (t ∪ u) ⊚ (G.R n s).id * G.mu n t u := by
  unfold mu; rw [tiny_union n st, tiny_union n tu]
  exact G.std.coherent.assoc hs ht hu st su tu (valid ..) (valid ..) (valid ..)

end Geom
end OAI.NumberTheory.BSD.RADCOM.C05
