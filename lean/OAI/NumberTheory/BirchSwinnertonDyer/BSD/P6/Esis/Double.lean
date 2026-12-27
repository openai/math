module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Ribbon.RibbonPatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected

/-!
# Double cover geometry

For each step in the tower, the map to the previous times a
projective line is a double cover, explicitly presented over the
two standard patches and with analytic degree two.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic

namespace Y.Ribbon

private abbrev P := QP.ps ℚ Bool
variable {X Z : QP ℚ} {q : X ⟶ Z} (r : Ribbon q)
  {a : ℚ →+* ℂ} {x : X.space.pt a}

private lemma tangent {t e : ℂ} (h : r.At x false t e) (ne : e ≠ 0)
    (v : X.space.Tangent x) (p : q.hom.tangent x v = q.hom.tangent x 0)
    (g : r.line.hom.tangent x v = r.line.hom.tangent x 0) : v = 0 := by
  let i := SplitSq.incl ℂ ℂ
  let f := SplitSq.proj ℂ ℂ
  let u := (0 : X.space.Tangent x)
  have k : r.At u.val false (i t) (i e) := h.map _ _
  have p' : q.hom.app _ v.val = q.hom.app _ u.val := congrArg Subtype.val p
  have g' : r.line.hom.app _ v.val = r.line.hom.app _ u.val := congrArg Subtype.val g
  have : IsLocalRing (TrivSqZeroExt ℂ ℂ) := .of_isUnit_or_isUnit_one_sub_self fun z => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel z.fst 1)
  have c := k.coords
  rw [← g'] at c
  obtain ⟨y,kv⟩ := r.exists_of_coords c
  have kf := kv.map f (show f.comp (i.comp a) = a from rfl)
  rw [v.property] at kf
  have y0 := (kf.unique h).2
  have s : y^2 = (i e)^2 := by rw [kv.square,k.square,p']
  have d : IsUnit (y+i e) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (f y + e)
    rw [y0, ← two_mul,isUnit_iff_ne_zero]
    exact mul_ne_zero two_ne_zero ne
  have yi : y = i e := d.mul_left_cancel (by linear_combination s)
  subst y
  exact Subtype.ext (kv.point k p')

private abbrev mapPair (a : ℚ →+* ℂ) (x : X.space.pt a) :=
  (q.hom.app a x,r.line.hom.app a x)

private lemma regular {n} (xd : X.Dim (n+1)) (zd : Z.Dim n)
    {t e : ℂ} (h : r.At x false t e) (ne : e ≠ 0) :
    Function.Bijective ((X.scene a).D ((Z.scene a).prod (P.scene a)) (r.mapPair a) x) := by
  rw [Function.Bijective, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank,
    and_self]
  · rw [injective_iff_map_eq_zero]
    have d := (q.hom.hol_app _ x).smooth.D_prodMk (r.line.hom.hol_app _ x).smooth
    rw [q.hom.D_app, r.line.hom.D_app] at d
    erw [d]
    intro v hv
    apply tangent r h ne
    · rw [map_zero]
      exact congrArg Prod.fst hv
    · rw [map_zero]
      exact congrArg Prod.snd hv
  · change (X.scene a).dim x = ((Z.scene a).prod (P.scene a)).dim _
    rw [← Scene.two_cdim, ← Scene.two_cdim,Scene.cdim_prod,xd.cdim,zd.cdim,(QP.ps_dim ..).cdim]
    simp

/-- Analytic degree two: each component has a regular fiber of size two. -/
private lemma degree {n} (xd : X.Dim (n+1)) (zd : Z.Dim n)
    (x : Z.space.pt a × P.space.pt a) :
    ∃ x' ∈ connectedComponent x,
      (r.mapPair a ⁻¹' {x'}).Finite ∧ (r.mapPair a ⁻¹' {x'}).ncard = 2 ∧
        ∀ y, r.mapPair a y = x' →
          Function.Bijective ((X.scene a).D ((Z.scene a).prod (P.scene a)) (r.mapPair a) y) := by
  obtain ⟨z,p⟩ := x
  obtain ⟨t,nt⟩ : ∃ t, Pew.rhs (r.W z) false t ≠ 0 := by
    by_contra! h
    simp [Pew.rhs] at h
    exact (show (6:ℂ) ≠ 0 by norm_num) (by linear_combination h 2-2*h 1+h 0)
  obtain ⟨e,k⟩ := IsAlgClosed.exists_pow_nat_eq (Pew.rhs (r.W z) false t)
    (by decide : 0 < 2)
  have ne : e ≠ 0 := by rintro rfl; exact nt (by simp [← k])
  obtain ⟨y,qy,hy⟩ := r.make z k
  obtain ⟨y',qy',hy'⟩ := r.make z ((neg_sq e).trans k)
  let p' := r.line.hom.app _ y
  refine ⟨(z,p'), ?_, ?_⟩
  · have := PS.integral Bool ℂ
    have : ConnectedSpace (P.space.pt a) := (PS ℂ Bool).connected_complex
    exact (continuous_const (y := z) |>.prodMk continuous_id).mapsTo_connectedComponent p
      ((isPreconnected_univ.subset_connectedComponent (Set.mem_univ p)) (Set.mem_univ p'))
  have fiber : r.mapPair a ⁻¹' {(z,p')} = {y,y'} := by
    ext x
    change (q.hom.app _ x, r.line.hom.app _ x) = _ ↔ x=y ∨ x=y'
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨qx,lx⟩
      obtain ⟨g,hg⟩ := r.exists_of_coords (x := x) (i := false) (t := t) (by rw [lx]; exact hy.coords)
      have sq : g^2=e^2 := by rw [hg.square,k,qx]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with rfl|rfl
      · exact .inl (hg.point hy (qx.trans qy.symm))
      · exact .inr (hg.point hy' (qx.trans qy'.symm))
    · rintro (rfl|rfl)
      · exact ⟨qy,rfl⟩
      · exact ⟨qy',hy'.coords.unique hy.coords⟩
  have sep : y ≠ y' := by
    rintro rfl
    apply ne; linear_combination (hy.unique hy').2 / 2
  rw [fiber]
  refine ⟨(Set.finite_singleton _).insert _, Set.ncard_pair sep,fun x hx => ?_⟩
  have : x ∈ r.mapPair a ⁻¹' {(z,p')} := hx
  rw [fiber] at this
  rcases this with e|e
  · rw [e]; exact r.regular xd zd hy ne
  · obtain rfl := Set.mem_singleton_iff.mp e
    exact r.regular xd zd hy' (neg_ne_zero.mpr ne)

end Y.Ribbon

namespace Garden

open PathMark Fabric

variable (D t : ℕ) [Tall D]

public lemma has_patch : Nonempty (DoublePatch (pr D t) (line D t) (mirror D t)) :=
  (ribbon D t).has_patch (mirror_squared ..) (mirror_pr ..) (mirror_line ..) ribbon_mirror

@[expose] -- definition by choice
public def patch : DoublePatch (pr D t) (line D t) (mirror D t) :=
  (has_patch D t).some

public lemma tower : Tower (foot D t) := by
  induction t with
  | zero =>
    have e : foot D 0 = 𝟙 _ :=
      ext_ch here fun _ _ hz _ => by
        rw [foot_ch _ _ hz]
        exact (ch_root ..).symm
    rw [e]
    exact Tower.root _
  | succ t ht =>
    rw [← pr_foot]
    exact Tower.graft (patch D t) ht

/-- Degree witness: in each component, preimage of size two with invertible derivative. -/
public lemma degree_line (a : ℚ →+* ℂ) :
    let P := QP.ps ℚ Bool
    let f := fun x => ((pr D t).hom.app a x, (line D t).hom.app a x)
    ∀ x, ∃ x' ∈ connectedComponent x,
      (f ⁻¹' {x'}).Finite ∧ (f ⁻¹' {x'}).ncard = 2 ∧
        ∀ y, f y = x' → Function.Bijective
          (((vine D (t+1)).scene a).D (((vine D t).scene a).prod (P.scene a)) f y) :=
  (ribbon D t).degree (dim_vine ..) (dim_vine ..)

end Garden
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
