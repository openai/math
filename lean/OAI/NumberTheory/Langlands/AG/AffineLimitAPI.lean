module

public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs
public import OAI.NumberTheory.Langlands.AG.InvSystem.Approx
public import OAI.NumberTheory.Langlands.AG.InvSystem.BaseChange
public import OAI.NumberTheory.Langlands.AG.QC.Restrict
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.QC.Surjective

/-! # Affine limit theorem (interface) -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
namespace InvSystem

open Space

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable {L : Space k} {s : InvSystem k ι} {π : (i : ι) → L ⟶ s.obj i}

open QC

/-- Properties of affine limits. -/
structure IsAffineLimit.Properties (h : s.IsAffineLimit π) : Prop where
  affine (i : ι) : Affine (π i)
  qcqs : QcqsScheme L
  qcSep (i : ι) (hi : QcSepScheme (s.obj i)) : QcSepScheme L
  detectOpen : s.DetectOpen π
  openBasis : s.OpenBasis π
  approx {X Y : Space k} [Zariski X] [Zariski Y] {f : X ⟶ Y}
    (hf : AffineApprox f) : s.Approx π f
  approx_lfp {X Y : Space k} {f : X ⟶ Y} (hf : LocallyFinitePresentation f) : s.Approx π f
  tail (i : ι) : (s.tail i).IsAffineLimit (fun j => π j.val)
  baseChange {X : Space k} {i : ι} (f : X ⟶ s.obj i) (hx : QcqsScheme X) :
    (s.baseChange f).IsAffineLimit (h.baseChangeProj f)
  lift_sec {i : ι} {M : QC (s.obj i)} (u : ((pull (π i)).obj M).Sec) :
    ∃ (j : ι) (a : i ≤ j) (v : ((pull (s.map a)).obj M).Sec), v.res (π j) (h.comm a) = u
  eq_sec {i : ι} {M : QC (s.obj i)} {u v : M.Sec} (e : u.pull (π i) = v.pull (π i)) :
    ∃ (j : ι) (a : i ≤ j), u.pull (s.map a) = v.pull (s.map a)
  lift_hom {i : ι} {M N : QC (s.obj i)} (hM : M.IsBundle)
      (f : (pull (π i)).obj M ⟶ (pull (π i)).obj N) :
    ∃ (j : ι) (a : i ≤ j) (g : (pull (s.map a)).obj M ⟶ (pull (s.map a)).obj N),
      res (π j) (h.comm a) g = f
  eq_hom {i : ι} {M N : QC (s.obj i)} (hM : M.IsBundle) {f g : M ⟶ N}
      (e : (pull (π i)).map f = (pull (π i)).map g) :
    ∃ (j : ι) (a : i ≤ j), (pull (s.map a)).map f = (pull (s.map a)).map g
  lift_surjective {i : ι} {M N : QC (s.obj i)} (hN : N.IsFinite) {f : M ⟶ N}
      (hf : Surjective ((pull (π i)).map f)) :
    ∃ (j : ι) (a : i ≤ j), Surjective ((pull (s.map a)).map f)
  lift_hasRank {i : ι} {M : QC (s.obj i)} (hM : M.IsBundle) {n : ℕ}
      (hr : ((pull (π i)).obj M).HasRank n) :
    ∃ (j : ι) (a : i ≤ j), ((pull (s.map a)).obj M).HasRank n
  lift_isIso {i : ι} {M N : QC (s.obj i)} (hM : M.IsBundle) (hN : N.IsBundle)
      {f : M ⟶ N} (hf : IsIso ((pull (π i)).map f)) :
    ∃ (j : ι) (a : i ≤ j), IsIso ((pull (s.map a)).map f)
  lift_iso {i : ι} {M N : QC (s.obj i)} (hM : M.IsBundle) (hN : N.IsBundle)
      (e : (pull (π i)).obj M ≅ (pull (π i)).obj N) :
    ∃ (j : ι) (a : i ≤ j) (d : (pull (s.map a)).obj M ≅ (pull (s.map a)).obj N),
      resIso (π j) (h.comm a) d = e
  lift_bundle {M : QC L} (hM : M.IsBundle) :
    ∃ (i : ι) (N : QC (s.obj i)), N.IsBundle ∧ Nonempty ((pull (π i)).obj N ≅ M)
  lift_bundle_rank {M : QC L} {n : ℕ} (hM : M.HasRank n) :
    ∃ (i : ι) (N : QC (s.obj i)), N.HasRank n ∧ Nonempty ((pull (π i)).obj N ≅ M)

end InvSystem

/-- Interface for the affine limit theorem. -/
class AffineLimitLaw : Prop where
  properties {k : Type} [CommRing k] {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {s : InvSystem k ι} {L : Space k} {π : (i : ι) → L ⟶ s.obj i}
    (h : s.IsAffineLimit π) : h.Properties

theorem InvSystem.IsAffineLimit.law [AffineLimitLaw]
    {k : Type} [CommRing k] {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {s : InvSystem k ι} {L : Space k} {π : (i : ι) → L ⟶ s.obj i}
    (h : s.IsAffineLimit π) : h.Properties :=
  AffineLimitLaw.properties h

end OAI.NumberTheory.Langlands.AG
