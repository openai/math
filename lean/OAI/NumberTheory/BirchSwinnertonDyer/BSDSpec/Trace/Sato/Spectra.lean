module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusMixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Semisimple.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.Semisimple

/-!
# Spectral properties of tensor powers
-/

@[expose] public section
noncomputable section

/-! ## Switching coordinate systems -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato
open Matrix Filter Module
open scoped Kronecker Topology

variable {G : Type} [Group G]
  {n : Type} [Fintype n] [DecidableEq n]
  {m : Type} [Fintype m] [DecidableEq m] (V : G →* GL n ℂ)

theorem coordinate {X : Rho G} (b : Basis n ℂ X)
    (h : ∀ g, LinearMap.toMatrix b b (X.ρ g) = (V g).val) :
    X.Iso (Rho.ofGL V) := by
  refine ⟨{ b.equivFun with isIntertwining' := fun g => LinearMap.ext fun x => ?_ }⟩
  exact ((h g) ▸ LinearMap.toMatrix_mulVec_repr b b (X.ρ g) x).symm

theorem kron_iso (W : G →* GL m ℂ) :
    ((Rho.ofGL V).tprod (Rho.ofGL W)).Iso (Rho.ofGL (kron V W)) := by
  apply coordinate _ ((Pi.basisFun ℂ n).tensorProduct (Pi.basisFun ℂ m))
  intro g
  change LinearMap.toMatrix _ _ (TensorProduct.map ((V g).val.toLin') ((W g).val.toLin')) = _
  rw [TensorProduct.toMatrix_map, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin', val_kron]

theorem relabel_iso (e : n ≃ m) : (Rho.ofGL V).Iso (Rho.ofGL (relabel e V)) := by
  apply coordinate _ ((Pi.basisFun ℂ n).reindex e)
  intro g
  change LinearMap.toMatrix _ _ (V g).val.toLin' = _
  ext i j
  simp [LinearMap.toMatrix_apply, val_relabel]

/-- The matrix commutant. -/
def mates : Submodule ℂ (Matrix n n ℂ) where
  carrier := {t | ∀ g, (V g).val * t = t * (V g).val}
  add_mem' hx hy g := by rw [mul_add, add_mul, hx, hy]
  zero_mem' g := by simp
  smul_mem' _ _ h g := by rw [Matrix.mul_smul, Matrix.smul_mul, h]

theorem mates_finrank :
    finrank ℂ (mates V) = (Rho.ofGL V).homDim (Rho.ofGL V) := by
  let Y := (Rho.ofGL V).ρ.IntertwiningMap (Rho.ofGL V).ρ
  let f : mates V →ₗ[ℂ] Y :=
    { toFun := fun t => ⟨t.val.toLin', fun g => by
        change _ ∘ₗ (V g).val.toLin' = (V g).val.toLin' ∘ₗ _
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, t.prop g]⟩
      map_add' := fun x y => by ext1; exact map_add toLin' x.val y.val
      map_smul' := fun a x => by ext1; exact map_smul toLin' a x.val }
  refine (LinearEquiv.ofBijective f ⟨?_, ?_⟩).finrank_eq
  · exact fun _ _ h => Subtype.ext (toLin'.injective (congrArg (fun y : Y => y.toLinearMap) h))
  · intro g
    obtain ⟨t, ht⟩ := toLin'.surjective g.toLinearMap
    refine ⟨⟨t, fun x => toLin'.injective ?_⟩, ?_⟩
    · rw [Matrix.toLin'_mul, Matrix.toLin'_mul, ht]
      exact (g.isIntertwining' x).symm
    · ext1; exact ht

end BSDSpec.Trace.Sato

/-! ## Temperance under tensor powers -/

namespace BSDSpec.Trace.Sato
open BSD Matrix Filter Common Abelian
open scoped Kronecker Topology

variable {n : Type} [Fintype n] [DecidableEq n]
  {m : Type} [Fintype m] [DecidableEq m]

theorem regular_tpow (M : Subgroup (GL n ℂ)) (d : ℕ) :
    (Rho.ofGL (tpow d M.subtype)).Regular :=
  (Rho.regular_ofGL_iff _).mpr fun a b =>
    RegFn.prod (u := Finset.univ) (fun i _ => reg_entry M (a i) (b i))

variable {K : Type} [Field K] [NumberField K] [Places K]
  {V : Stack (Galois K) n} {W : Stack (Galois K) m} {ok : (standard K).V → Prop} {w w' : ℕ}

namespace Glows

local notation "F" => standard K

theorem purity (h : Glows F V ok w) (c : View) :
    IsPure F c.ℓ ⊥ w (Rho.ofGL (V c)) := by
  have ev : ∀ᶠ v in Filter.cofinite, (F).p v ≠ c.ℓ :=
    FPlace.tendsto_p.eventually (eventually_cofinite_ne c.ℓ)
  refine ⟨inferInstance, h.weak _, ?_, ?_⟩ <;>
    filter_upwards [h.cofinite, ev] with v hv hp
  · rw [Rho.ker_ofGL]
    exact h.unram v hv c (Ne.symm hp)
  · exact h.pureAt v hv c (Ne.symm hp)

theorem narrow (h : Glows F V ok w) {s : (F).V → Prop}
    (hs : ∀ᶠ v in Filter.cofinite, s v) (hso : ∀ v, s v → ok v) : Glows F V s w :=
  ⟨hs, h.ss, h.weak, fun v hv => h.unram v (hso v hv), fun v hv => h.pureAt v (hso v hv), h.agree⟩

theorem iso (h : Glows F V ok w) (e : ∀ c, (Rho.ofGL (V c)).Iso (Rho.ofGL (W c))) :
    Glows F W ok w where
  cofinite := h.cofinite
  ss c := (h.ss c).congr (e c).some
  weak c := by rw [← (e c).char_eq]; exact h.weak c
  unram v hv c ne := by
    rw [← Rho.ker_ofGL, ← (e c).ker_eq, Rho.ker_ofGL]
    exact h.unram v hv c ne
  pureAt v hv c ne := by rw [← (e c).roots_eq]; exact h.pureAt v hv c ne
  agree c c' := ((AgreeRoots.of_char (e c).symm.char_eq).trans (h.agree c c')).trans
    (.of_char (e c').char_eq)

theorem product (h : Glows F V ok w) (k : Glows F W ok w') :
    Glows F (fun c => kron (V c) (W c)) ok (w+w') where
  cofinite := h.cofinite
  ss c := (Rho.Semisimple.tprod (h.ss c) (k.ss c)).congr (kron_iso ..).some
  weak c := ((h.weak c).mul (k.weak c)).congr fun g => by rw [← Rho.char_tprod, (kron_iso ..).char_eq]
  unram v hv c ne g hg := by
    rw [MonoidHom.mem_ker]
    refine Units.ext ?_
    rw [val_kron, MonoidHom.mem_ker.mp (h.unram v hv c ne hg), MonoidHom.mem_ker.mp (k.unram v hv c ne hg)]
    exact one_kronecker_one
  pureAt v hv c ne := by
    rw [← (kron_iso ..).roots_eq, Rho.roots_tprod]
    exact (h.pureAt v hv c ne).tprod (k.pureAt v hv c ne) (FPlace.q_pos v)
  agree c c' := (AgreeRoots.of_char (kron_iso ..).symm.char_eq).trans
    (((h.agree c c').tprod (k.agree c c')).trans (.of_char (kron_iso ..).char_eq))

theorem finite (U : Galois K →* GL n ℂ)
    (h : IsOpen (U.ker : Set (Galois K)))
    (rat : ∀ g, (U g).val.trace ∈ (⊥ : IntermediateField ℚ ℂ))
    (co : ∀ᶠ v in Filter.cofinite, ok v) (un : ∀ v, ok v → (F).inertia v ≤ U.ker) :
    Glows F (fun _ => U) ok 0 := by
  have art : (Rho.ofGL U).Artin := by rwa [Rho.Artin, Rho.ker_ofGL]
  have he : ∀ g, (Rho.ofGL U).char g ∈ (⊥ : IntermediateField ℚ ℂ) := by
    simpa only [Rho.char_ofGL] using rat
  let := art.finite_quotient
  exact ⟨co, fun _ => Representation.IsSemisimpleRepresentation.of_ker ⟨(Nat.card_pos (α := _ ⧸ _)).ne'⟩,
    fun _ => (art.isPure he).weak, fun v hv _ _ => un v hv,
    fun _ _ _ _ => (Rho.ofGL U).pureAt he _ _, fun _ _ => .refl _⟩

theorem powers (h : Glows F V ok w) (d : ℕ) :
    Glows F (fun c => tpow d (V c)) ok (w*d) := by
  induction d with
  | zero =>
    simp only [tpow_zero, mul_zero]
    exact finite _ (by simp) (by simp) h.cofinite (by simp)
  | succ d ih =>
    simp only [tpow_succ]
    rw [Nat.mul_succ, add_comm _ w]
    exact (h.product ih).iso (fun _ => relabel_iso ..)

end Glows

end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer
