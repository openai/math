module

public import OAI.NumberTheory.Langlands.AG.Witness
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.NumberTheory.Langlands.AG.IntegralEtale
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # A tap through a normal space yields an integral dominant piece -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y U V : Space k} {A B : CommAlgCat.{0} k}
  {f : Y ⟶ X}

def TapPiece (f : Y ⟶ X) (x : X.Pt) : Prop :=
  ∃ (R S : CommAlgCat.{0} k) (a : Spec R ⟶ X) (b : Spec S ⟶ Y) (φ : R ⟶ S),
    IsDomain R ∧ IsIntegrallyClosed R ∧ IsDomain S ∧ Etale a ∧ x ∈ Set.range (ptMap a) ∧
      b ≫ f = Spec.map φ ≫ a ∧ Function.Injective φ.hom ∧ φ.hom.toRingHom.IsIntegral

lemma TapPiece.desc {g : V ⟶ U} {a : U ⟶ X} {b : V ⟶ Y}
    (ha : Etale a) (w : b ≫ f = g ≫ a)
    {v : V.Pt} (h : TapPiece g (ptMap g v)) :
    TapPiece f (ptMap f (ptMap b v)) := by
  obtain ⟨R, S, c, d, φ, dR, hc, dS, he, ⟨r, hr⟩, eq, hi, hn⟩ := h
  refine ⟨R, S, c ≫ a, d ≫ b, φ, dR, hc, dS, he.comp ha, ⟨r, ?_⟩, ?_, hi, hn⟩
  · rw [ptMap_comp, hr, ← ptMap_comp, ← w, ptMap_comp]
  · rw [Category.assoc, w, ← Category.assoc, eq, Category.assoc]

variable [ChartDimAPI k]

private lemma integral {g : Spec B ⟶ Spec A} {v : (Spec B).Pt}
    [IsDomain A] [IsIntegrallyClosed A]
    (h : TapWitness g v) (ha : PerfectQP (Spec A)) (hg : IntegralMap g) :
    TapPiece g (ptMap g v) := by
  obtain ⟨z, -, m⟩ := h.big
  let e := (ptSpecOrder A).symm
  have eq : ptMap g z = e ⊥ := by
    have := h.codomain.t0
    have l (x) : e ⊥ ≤ x := by obtain ⟨p, rfl⟩ := e.surjective x; exact e.monotone bot_le
    by_contra ne
    have lt := Order.coheight_strictAnti (lt_of_le_of_ne (l _) (Ne.symm ne))
      (h.codomain.hasDimAtlas.dimCl_lt_top _)
    have j := m _ (l _)
    rw [← IntegralMap.dimCl_eq hg ha.locallyFiniteExpansion z] at j
    exact lt.not_ge j
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  let p := ptSpec B z
  have eq' : primeMap φ p = ⊥ := (ptSpec_ptMap ..).symm.trans
    ((congrArg (ptSpecOrder A) eq).trans ((ptSpecOrder A).apply_symm_apply _))
  let S := CommAlgCat.of k (B ⧸ p.asIdeal)
  let q : B ⟶ S := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)
  refine ⟨A, S, 𝟙 _, Spec.map q, φ ≫ q, inferInstance, inferInstance,
    inferInstanceAs (IsDomain (B ⧸ _)), ChartedAPI.etale_isIso _, ⟨_, ptMap_id _⟩,
    (Category.comp_id _).symm, (injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    have : x ∈ (primeMap φ p).asIdeal := show φ.hom x ∈ p.asIdeal from Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [eq'] at this
    exact this
  · exact RingHom.IsIntegral.trans _ q.hom.toRingHom ((integralMap_spec φ).mp hg)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)

variable [ChartedExtra k]

private lemma affine {f : Spec B ⟶ Spec A} {y : (Spec B).Pt} (h : TapWitness f y)
    (ha : PerfectQP (Spec A)) (hb : PerfectQP (Spec B)) (hn : NormalP (Spec A)) :
    TapPiece f (ptMap f y) := by
  have hf : LocallyFiniteExpansion f := LocallyFiniteExpansion.of_comp
    (by rw [show f ≫ toPt _ = toPt _ from Subsingleton.elim ..]; exact hb.locallyFiniteExpansion) ha.locallyFiniteExpansion.representable
  obtain ⟨R, a, V, b, g, ea, eb, hg, eq, v, rfl⟩ := integral_piece hf h.finite
  obtain ⟨C, x, hx, _, _, hx'⟩ := (hn.etale ea).exists_chart (ptMap g v)
  rw [← range_ptMap_ofPoint] at hx'
  let sq := pb.isPullback g (ofPoint x)
  obtain ⟨_, e⟩ := hx'
  obtain ⟨p, hp, -⟩ := sq.exists_pt _ _ e.symm
  obtain ⟨D, i⟩ := (hg.base sq).affine.isAffine (.spec C)
  obtain ⟨i⟩ := i
  let z := ptMap i.inv p
  let m := i.hom ≫ pb.snd g (ofPoint x)
  let n := ofPoint x ≫ a
  let o := i.hom ≫ pb.fst g (ofPoint x) ≫ b
  have em : IntegralMap m := (IntegralMap.of_isIso _).comp (hg.base sq)
  have en : Etale n := hx.etale.comp ea
  have eo : Etale o := (ChartedAPI.etale_isIso _).comp ((hx.etale.base sq.flip).comp eb)
  have c := ha.etale_affine en (.spec _)
  have d := hb.etale_affine eo (.spec _)
  have w : o ≫ f = m ≫ n := by
    simp only [o, m, n, Category.assoc, eq, sq.w_assoc]
  have we : ptMap o z = ptMap b v := by
    unfold z; rw [← ptMap_comp]
    unfold o
    rw [Iso.inv_hom_id_assoc, ptMap_comp, hp]
  rw [← we]
  exact TapPiece.desc en w (integral (h.refine c.charted d.charted en eo w we) c em)

lemma TapWitness.piece {y : Y.Pt} (h : TapWitness f y)
    (hn : NormalP X) : TapPiece f (ptMap f y) := by
  obtain ⟨A, a, ha, hx⟩ := h.codomain.piece (ptMap f y)
  let sq := pb.isPullback f a
  obtain ⟨_, e⟩ := hx
  obtain ⟨z, rfl, -⟩ := sq.exists_pt _ _ e.symm
  obtain ⟨B, c, hc, v, rfl⟩ := (h.domain.pb ha.charted h.codomain f a).piece z
  have w : (c ≫ pb.fst f a) ≫ f = (c ≫ pb.snd f a) ≫ a := by
    rw [Category.assoc, sq.w, Category.assoc]
  rw [← ptMap_comp c]
  exact TapPiece.desc ha.etale w (affine
    (h.refine ha.charted hc.charted ha.etale (hc.etale.comp (ha.etale.base sq.flip))
      w (ptMap_comp ..)) ha.domain hc.domain (hn.etale ha.etale))

end OAI.NumberTheory.Langlands.AG
