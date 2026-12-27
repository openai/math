module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.STPolynomial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi

/-!
# Semistable seeds for transport

A seed is an invertible period matrix for potential semistability,
constant for the diagonal Galois action near identity (and chosen
crystalline if possible). Its translates are again seeds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open Common Hodge Module Filter
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : LocalRep p ι}

namespace Disk

abbrev galST (g : Gp p) : BST p →+* BST p := MulSemiringAction.toRingHom _ _ g

end Disk

open Disk
namespace MatRep

/-- Diagonal Galois action on period matrices over B_st. -/
def moveST (X : LocalRep p ι) (g : Gp p) (P : MIso ι ι (BST p)) : MIso ι ι (BST p) :=
  (X.actIso g).map (algebraMap _ (BST p)) * P.map (galST g)

@[ext] structure Seed (X : LocalRep p ι) where
  P : MIso ι ι (BST p)
  dr : X.IsDR
  fixed : ∀ᶠ g in 𝓝 1, X.moveST g P = P
  cris : X.IsCris → (∀ g, X.moveST g P = P) ∧ P.Descends (algebraMap (BCris p) _)

/-! ## Existence -/

lemma open_range (K : Base p) :
    ∀ᶠ g in 𝓝 (1 : Gp p), ∃ k, K.iota k = g := by
  let f := IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p)
  have : FiniteDimensional ℚ_[p] K.range :=
    f.equivFieldRange.toLinearEquiv.finiteDimensional
  change (K.iota.toMonoidHom.range : Set (Gp p)) ∈ 𝓝 1
  rw [K.iota_range]
  exact K.range.fixingSubgroup_isOpen.mem_nhds (Subgroup.one_mem _)

private lemma potential_matrix (k : Kind) (K : Base p)
    (h : IsAdm k K (X.res K.iota).V) :
    ∃ M : MIso ι ι (BDR p),
      (∀ g, (X.actIso (K.iota g)).map (algebraMap _ (BDR p)) * M.map (galt (K.iota g)) = M) ∧
      (∀ i j, M.val i j ∈ k.ring p) ∧ ∀ i j, M.inv i j ∈ k.ring p := by
  let Y := X.res K.iota
  have hr : finrank (k.coeff K) (D k K Y.V) = Fintype.card ι :=
    h.finrank_eq.trans X.finrank_V
  let b := (finBasisOfFinrankEq _ _ hr).reindex (Fintype.equivFin ι).symm
  refine ⟨Y.colIso k K b h, fun g => ?_, Y.val_colIso_mem k K b h, Y.inv_colIso_mem k K b h⟩
  rw [show X.actIso (K.iota g) = Y.actIso g by exact MIso.ext rfl]
  exact Y.galt_colIso k K b h g

private lemma fixed_of_period {M : MIso ι ι (BDR p)} {P : MIso ι ι (BST p)}
    {g : Gp p}
    (h : (X.actIso g).map (algebraMap _ (BDR p)) * M.map (galt g) = M)
    (e : P.map (algebraMap _ (BDR p)) = M) :
    X.moveST g P = P := by
  have comm : (algebraMap _ (BDR p)).comp (galST g) =
      (galt g).comp (algebraMap _ _) := RingHom.ext (fun x => algebraMap.smul' g x (BDR p))
  apply MIso.map_injective (BST.inj p)
  dsimp only
  rw [moveST, MIso.map_mul, MIso.map_map, ← IsScalarTower.algebraMap_eq, MIso.map_map,
    comm, ← MIso.map_map, e, h]

lemma IsDR.exists_seed_fixed (h : X.IsDR) {K : Base p} (hK : IsAdm .st K (X.V.res K.iota)) :
    ∃ s : X.Seed, ∀ g, X.moveST (K.iota g) s.P = s.P := by
  by_cases hc : X.IsCris
  · obtain ⟨M, hm, val, inv⟩ := potential_matrix (X := X) .cris (base p) hc.adm
    obtain ⟨Q, hQ⟩ : M.Descends (algebraMap (BCris p) _) := .of_injective (BCris.inj p)
      (.of_entry fun i j => (BDR.mem_cris_iff p _).mp (val i j))
      (.of_entry fun i j => (BDR.mem_cris_iff p _).mp (inv i j))
    let P := Q.map (algebraMap _ (BST p))
    have fixed (g : Gp p) : X.moveST g P = P :=
      fixed_of_period (hm g) (by unfold P; rw [MIso.map_map, ← IsScalarTower.algebraMap_eq, hQ])
    exact ⟨⟨P, h, Eventually.of_forall fixed, fun _ => ⟨fixed, Q, rfl⟩⟩, fun _ => fixed _⟩
  obtain ⟨M, hm, val, inv⟩ := potential_matrix (X := X) .st K hK
  obtain ⟨P, hP⟩ : M.Descends (algebraMap (BST p) _) := .of_injective (BST.inj p)
    (.of_entry fun i j => (BDR.mem_st_iff p _).mp (val i j))
    (.of_entry fun i j => (BDR.mem_st_iff p _).mp (inv i j))
  refine ⟨⟨P, h, (open_range K).mono ?_, fun c => (hc c).elim⟩,
    fun g => fixed_of_period (hm g) hP⟩
  rintro _ ⟨g, rfl⟩
  exact fixed_of_period (hm g) hP

lemma IsDR.exists_seed (h : X.IsDR) : Nonempty X.Seed := by
  obtain ⟨K, _, hK⟩ := h.potential
  rw [Base.res_base] at hK
  exact ⟨(h.exists_seed_fixed hK).choose⟩

/-! ## Galois translates -/

lemma moveST_one (X : LocalRep p ι) (P : MIso ι ι (BST p)) :
    X.moveST 1 P = P := by
  have e : galST (p := p) 1 = RingHom.id _ := RingHom.ext (one_smul _)
  rw [moveST, actIso_one, MIso.map_one, MIso.one_mul, e, MIso.map_id]

lemma moveST_mul (X : LocalRep p ι) (g k : Gp p) (P : MIso ι ι (BST p)) :
    X.moveST (g*k) P = X.moveST g (X.moveST k P) := by
  have e : galST (g*k) = (galST g).comp (galST k) := RingHom.ext (mul_smul g k)
  have e' : (galST g).comp (algebraMap ℤ_[p] _) = algebraMap _ _ :=
    RingHom.ext (smul_algebraMap g)
  rw [moveST, moveST, moveST, actIso_mul, e, MIso.map_mul, MIso.map_mul,
    MIso.map_map, e', MIso.map_map, MIso.mul_assoc]

namespace Seed
variable (s : X.Seed)

lemma eventually_moveST (g : Gp p) :
    ∀ᶠ k in 𝓝 g, X.moveST k s.P = X.moveST g s.P := by
  have t : Tendsto (fun k => g⁻¹ * k) (𝓝 g) (𝓝 1) := by
    rw [← inv_mul_cancel g]
    exact (continuous_const.mul continuous_id).tendsto _
  exact (t.eventually s.fixed).mono fun k e => by
    simpa only [← moveST_mul, mul_inv_cancel_left] using congrArg (X.moveST g) e

def move (g : Gp p) : X.Seed where
  P := X.moveST g s.P
  dr := s.dr
  fixed := by
    have t : Tendsto (· * g) (𝓝 (1 : Gp p)) (𝓝 g) := by
      simpa only [Pi.mul_apply, id_eq, one_mul] using!
        (continuous_id.mul (continuous_const (y := g))).tendsto 1
    exact (t.eventually (s.eventually_moveST g)).mono fun k e => by rw [← moveST_mul, e]
  cris := fun h => by rw [(s.cris h).1]; exact s.cris h

lemma move_P (g) : (s.move g).P = X.moveST g s.P := rfl

lemma move_one : s.move 1 = s := Seed.ext (X.moveST_one _)

lemma move_cris (h : X.IsCris) (g) : s.move g = s := Seed.ext ((s.cris h).1 _)

lemma loc_move : IsLocallyConstant s.move :=
  fun _ => isOpen_iff_mem_nhds.mpr fun g hg =>
    (s.eventually_moveST g).mono fun k e => (show s.move k = s.move g from Seed.ext e) ▸ hg

lemma eventually_move : ∀ᶠ g in 𝓝 1, s.move g = s := s.fixed.mono fun _ e => Seed.ext e

end Seed
end MatRep

namespace Disk

def errorST (g : Gp p) : BCris p := kappa p g • BCris.t p

lemma galST_cris (g : Gp p) (x : BCris p) :
    galST g (algebraMap _ _ x) = algebraMap _ _ (g • x) :=
  (algebraMap.smul' ..).symm

lemma galST_lambda (g : Gp p) :
    galST g (BST.lambda p) = BST.lambda p + algebraMap _ _ (errorST g) := by
  rw [errorST, algebraMap.smul]
  exact BST.smul_lambda g

end Disk
end BSD.P4

namespace BSD
open Polynomial (C mapRingHom eval₂RingHom)
open Common Hodge Module

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-! ## Polynomial substitution -/

namespace MIso

def eval (M : MIso ι κ (Polynomial R)) (f : R →+* S) (t : S) : MIso ι κ S :=
  M.map (eval₂RingHom f t)

variable (M : MIso ι κ (Polynomial R)) (f : R →+* S)

lemma map_eval (t : S) (g : S →+* T) :
    (M.eval f t).map g = M.eval (g.comp f) (g t) :=
  MIso.ext (Matrix.ext fun _ _ => Polynomial.hom_eval₂ _ f g t)

lemma eval_map (g : S →+* T) (t : T) :
    (M.map (mapRingHom f)).eval g t = M.eval (g.comp f) t :=
  MIso.ext (Matrix.ext fun _ _ => Polynomial.eval₂_map f g t)

lemma eval_C (A : MIso ι κ R) (t : S) :
    (A.map C).eval f t = A.map f := by rw [eval, map_map, Polynomial.eval₂RingHom_comp_C]

lemma eval_mul {α : Type} [Fintype α] [DecidableEq α]
    (N : MIso κ α (Polynomial R)) (t : S) :
    (M * N).eval f t = M.eval f t * N.eval f t :=
  map_mul ..

lemma map_poly_C (A : MIso ι κ R) :
    (A.map C).map (mapRingHom f) = (A.map f).map C := by
  rw [map_map, map_map, Polynomial.mapRingHom_comp_C]

end MIso

namespace P4
open Disk

lemma Disk.post_lift (f : BCris p →+* R) (t : R) (g : R →+* S) :
    g.comp (BST.lift f t) = BST.lift (g.comp f) (g t) :=
  BST.hom_ext_cris _ _ (fun x => by rw [RingHom.comp_apply, BST.lift_cris, BST.lift_cris]; rfl)
    (by rw [RingHom.comp_apply, BST.lift_lambda, BST.lift_lambda])

end P4
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
