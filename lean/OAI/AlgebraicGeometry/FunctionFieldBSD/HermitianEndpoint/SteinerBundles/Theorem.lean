module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Path
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pi
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Cover
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Lift
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Retreat
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SerreVanishing
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Panel

/-!
# Uniform bundles absorbing a lattice of line bundles

This result implements the stabilization/deformation maneuver needed at
the Hermitian endpoint in A-B. It uses a direct Steiner construction
and Čech algebra; see the modules in this folder. The two-step filtration
makes uniform boundedness transparent.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} (R : P.Path)
variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

lemma realize {X Y : Scheme.{0}} {l : ℕ} [Fact l.Prime] {hl : (l : Γ(X, ⊤)) = 0} {e : ℕ}
    {q : X ⟶ Y} (lift : Liftable q) {f : Y ⟶ X} [IsAffineHom f]
    (eqF : q ≫ f = X.iterateFrobenius l hl e)
    {U : Fin 3 → X.Opens} (hc : ∀ x, ∃ i, x ∈ U i) (aff : ∀ i, IsAffineOpen (edge U i))
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {g : Fin 3 → Matrix n n X.Raw} (cg : Cocycle U g) (tv : TrVanish U g)
    (root : Root U (l ^ e) g) :
    ∃ B : Y.Mod, B.VBOfRank (Fintype.card n) ∧
      Nonempty ((B.pb (q)).Equiv (cg.bundle hc)) := by
  have b : back (q) (back f U) = U := by
    change back (q ≫ f) U = _
    rw [eqF]
    rfl
  obtain ⟨a, t, d⟩ := root
  obtain ⟨G, c, h, _⟩ := lift n (back f U)
    (fun i ↦ by rw [←back_edge]; exact (aff i).preimage _)
    _ (t.pull f) g (by rwa [b]) (by rwa [b]) (fun i ↦ by
      rw [←RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, eqF,
        Scheme.iterateFrobenius_rawMap, d])
  have cover (x) : ∃ i, x ∈ (back f U) i := hc (f x)
  exact ⟨_, c.vb cover, pb_bundle c cg cover hc (q)
    (fun i ↦ (congrFun b i).symm.le) h⟩

/-- Stabilizers. The fixed rank-two bundle A and the structure sheaf
bound all deformation carriers S. Independently of jet length (up to r),
all S(L) lift. -/
public theorem stabilizers {ι : Type} [Finite ι] (lattice : ι → P.X.Line) :
    ∃ A : P.X.Mod, A.VBOfRank 2 ∧ ∀ e : ℕ, let r := p ^ e
      ∃ S : P.X.Mod, S.VBOfRank (3*r) ∧
        (∃ (u : (ModSh.pi fun _ : Fin r ↦ P.X.𝒪.self).Hom S)
           (v : S.Hom (ModSh.pi fun _ : Fin r ↦ A)), ModSh.ShortExact u v) ∧
        ∀ {j : ℕ} (hj : 0 < j), j ≤ r →
        ∀ L ∈ Subgroup.closure (Set.range lattice),
          ∃ B : (R.Jet j).Mod, B.VBOfRank (3*r) ∧
            Nonempty ((B.pb (R.closed hj)).Equiv (S.twist L)) := by
  have : P.X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from P.π]; infer_instance⟩
  obtain ⟨U, hc, aff, triv, a, ca, w⟩ := exists_family
    (fun _ h ↦ h.eventually_acyclic_nat P.π P.surface.ample)
    P.surface.ample (by rw [Scheme.topologicalKrullDim_eq, P.surface.dim]) lattice
  refine ⟨ca.bundle hc, by simpa using ca.vb hc, ?_⟩
  intro e r
  have : NeZero r := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  obtain ⟨g, cg, tv, up⟩ := w r
  have card : Fintype.card (Out r) = 3*r := by simp [Out]; omega
  have root : Root U r g := ⟨_, ca.tri, fun i ↦ (up i).det⟩
  rw [←card]
  refine ⟨cg.bundle hc, cg.vb hc, filtration cg ca hc up, ?_⟩
  intro j hj he L hL
  have tt (i) : ∃ u : P.X.Rawˣ, L.RegOn (U i) u.val :=
    (Subgroup.closure_le (K:=trivialOn (U i))).mpr (by rintro _ ⟨k, rfl⟩; exact triv i k) hL
  choose u ru using tt
  have h := tri_trans ru
  obtain ⟨B, v, ⟨iso⟩⟩ := realize (liftable_closed R hj)
    (R.closed_retreat hj e he) hc (fun i ↦ (aff i).inf (aff _))
    (cg.factor h) (tv.factor h) (root.factor h (by rw [card]; exact dvd_mul_left _ _))
  exact ⟨B, v, ⟨iso.trans (cg.factor_twist hc ru).some.symm⟩⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
