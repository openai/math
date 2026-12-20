module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Identity
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Mapping

/-! Evaluation of sections on affine points: additional API. -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {S : Scheme.{0}} {R : Type} [CommRing R] {p : Sp R ⟶ S}
  {A D : AGp (Sp R)} {G H : AGp S}

/-- Evaluation on a base point and `Sec.base` agree. -/
lemma ofRat_secEval (a : AGp.Cart p A G) (s : Sec G (𝟙 _)) :
    Sec.ofRat (secEval a s) = Sec.base a s := by
  apply (Sec.cart a (Category.id_comp _)).injective
  rw [Sec.cart_base]
  apply Sec.ext
  rw [Sec.cart_hom, Sec.ofRat_hom, Sec.res_hom]
  have h : (a.pt (pt_idpt p)) (secEval a s) =
      Sec.atPt ⟨p⟩ (Scheme.pt.pt_id _) s :=
    AddEquiv.apply_symm_apply ..
  exact congrArg (fun x => x.val.hom) h

lemma secEval_eq (a : AGp.Cart p A G) (s : Sec G (𝟙 _)) (x : A.ratPt) :
    secEval a s = x ↔ p ≫ s.hom = x.val.hom ≫ a.alg.hom := by
  rw [← Sec.ofRat.injective.eq_iff, ofRat_secEval,
    ← (Sec.cart a (Category.id_comp _)).injective.eq_iff,
    Sec.cart_base, Sec.ext_iff, Sec.res_hom, Sec.cart_hom, Sec.ofRat_hom]

lemma secEval_map {a : AGp.Cart p A G} {d : AGp.Cart p D H}
    {f : A ⟶ D} {g : G ⟶ H} (h : a.Comm d f g) (s : Sec G (𝟙 _)) :
    secEval d (Sec.map g s) = f.pt _ (secEval a s) := by
  apply Sec.ofRat.injective
  rw [ofRat_secEval, ← Sec.map_ofRat, ofRat_secEval, Sec.base_map h]

lemma secEval_tup (a : AGp.Cart p A G) (d : AGp.Cart p D H)
    (s : Sec G (𝟙 _)) (t : Sec H (𝟙 _)) :
    secEval (a.prod d) (Sec.tup s t) = AGp.pairPt (secEval a s) (secEval d t) := by
  apply AGp.prod_pt_ext
  · rw [← secEval_map (a.comm_fst d), Sec.map_fst_tup, AGp.fst_pairPt]
  · rw [← secEval_map (a.comm_snd d), Sec.map_snd_tup, AGp.snd_pairPt]


lemma NeronMapping.bijective_secEval (h : NeronMapping p G.alg.π) (a : AGp.Cart p A G) :
    Function.Bijective (secEval a) := by
  rw [← Sec.ofRat.bijective.of_comp_iff',
    show Sec.ofRat ∘ secEval a = Sec.base a from funext (ofRat_secEval _)]
  exact h.bijective_base a

end OAI.AlgebraicGeometry.FunctionFieldBSD
