module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPush
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CMPure
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Normalize
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
import OAI.NumberTheory.Transcendence.Geo.QC.Projective
import OAI.NumberTheory.Transcendence.Geo.QC.PSpaceProof

/-!
# Uniform Serre negative vanishing

For bundles on a proper pure-dimensional CM scheme and an ample line.
Push forward to projective space and co-resolve by powers of O(1).
-/

public section
open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M : X.Mod} {L : X.Line} {d : ℕ}

lemma Equiv.vanish {N : X.Mod} (e : M.Equiv N) {i : ℤ} (h : Subsingleton (N.H i)) :
    Subsingleton (M.H i) :=
  (e.toHom.bijective_H (fun _ => (e _).bijective) i).1.subsingleton

lemma HasResolution.dual_vanish {S : Set ℤ} (res : HasResolution L S d M) (h : M.VB)
    (van : ∀ a ∈ S, ∀ i : ℤ, i < d → Subsingleton ((L^a).toMod.H i))
    (i : ℤ) (hi : i < d) : Subsingleton (M.dual.H i) := by
  induction res generalizing i with
  | zero => exact AbSh.H_neg _ (by omega)
  | @step _ _ a d n _ _ mem ses _ ih =>
    have vb := vb_powerTerm L a n
    have v := ses.vb_left vb h
    obtain ⟨_,_,s⟩ := ses.dual v.fp vb.fp h
    refine Cx.zero_of_exact_zero (s.les.left (sub_add_cancel i 1))
      (ih v (fun a ma j hj => van a ma j (by omega)) _ (by omega)) ?_
    have : Subsingleton ((L ^ (-a)).toMod.dual.H i) := (lineDual _).vanish (by
      rw [zpow_neg, inv_inv]; exact van a mem i hi)
    exact (piDual fun _ => (L ^ (-a)).fp).vanish (piH _ i).injective.subsingleton

end OAI.NumberTheory.Transcendence.ModSh

open OAI.NumberTheory.Transcendence
namespace AlgebraicGeometry.Scheme.CMPure

variable {X : Scheme.{0}} {L : X.Line} {d : ℕ} {k : Type} [Field k]

private lemma neg_plane (k : Type) [Field k] (d : ℕ) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : (Sp k ⨯ PSpace (Fin (d+1))).Mod},
      M.VB → M.dual.Regular (QC.twistLine k _) (-C) →
      ∀ i : ℤ, i < d → Subsingleton (M.H i) := by
  have pol := (QC.Plane.ample k (Fin (d+1))).polarized prod.fst
  obtain ⟨C,hC,res⟩ := pol.regular_resolution d
  refine ⟨C+1, by omega, ?_⟩
  intro M h reg i hi
  refine h.bidual.vanish ((res h.dual.fp reg).dual_vanish h.dual ?_ i hi)
  rintro a ⟨-,ha⟩ j hj
  exact (QC.Plane.twist_cohom k (Fin (d+1))).vanish _ _
    (by omega) (by simp; omega)

lemma negative (h : X.CMPure d) (f : X ⟶ Sp k) [IsProper f] (ha : L.IsAmple) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod}, M.VB → M.dual.Regular L (-C) →
      ∀ i : ℤ, i < d → Subsingleton (M.H i) := by
  have pol := ha.polarized f
  have := pol.noetherian
  obtain ⟨m,hm,g,-,fg,eg⟩ := ha.normalize f h.dim_le
  let p : Sp k ⨯ PSpace (Fin (d+1)) ⟶ Sp k := prod.fst
  have pol' := (QC.Plane.ample k (Fin (d+1))).polarized p
  have := pol'.noetherian
  have : Flat g := h.flat (fun y => (p.smoothAt y).isRegularLocalRing)
    (by simp [← topologicalKrullDim_eq, PSpace.dim]) g
  obtain ⟨C,hC,push⟩ := pol.regular_push_dual g pol' (q := (m : ℤ)) (by
    rw [zpow_natCast]; exact eg)
  obtain ⟨B,hB,van⟩ := neg_plane k d
  refine ⟨m*(B+C), by positivity, ?_⟩
  intro M v r i hi
  have r' := push (d := -(B+C)) v r (by rw [mul_neg])
  have := van (v.fwd g) (r'.mono (by omega)) i hi
  exact ((M.isPush_counit g).bijective_H_affine v.fp.qc i).2.subsingleton

lemma negative_bound (h : X.CMPure d) (f : X ⟶ Sp k) [IsProper f] (ha : L.IsAmple) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b n : ℤ}, M.HasBound L b → n ≤ -(b + C) →
      ∀ i : ℤ, i < d → Subsingleton ((M.twist (L^n)).H i) := by
  obtain ⟨C,hC,van⟩ := h.negative f ha
  refine ⟨C,hC, fun {M b n} v hn => van (v.vb.twist _) ?_⟩
  refine ModSh.Regular.of_equiv ?_ (v.vb.fp.twistDual _).symm
  rw [← zpow_neg]
  exact (v.regular_dual.twist _).mono (by omega)

end AlgebraicGeometry.Scheme.CMPure
