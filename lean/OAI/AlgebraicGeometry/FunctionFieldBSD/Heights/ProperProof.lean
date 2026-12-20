module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.ProperSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Identity
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Pairing
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.ModelBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.ProperModel

/-! Proper-model bound: compare with Néron model via graph closure. -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {B : Base} {A D : AGp (Sp B.K)} {P : A.Bi D}
  {N : NeronModel B.η.hom A} {M : NeronModel B.η.hom D}
  {h : A.ratPt →+ D.ratPt →+ ℚ}
  (G : IdentityModel B N) (J : IdentityModel B M)

include G J in
private lemma bound_aux [IsIntegral (A.prod D).alg.X] (bi : A.IsBi D P)
    (H : IsHeight B A D P h)
    {X : Scheme} (p : X ⟶ B.X) [IsProper p] {i : (A.prod D).alg.X ⟶ X}
    (sq : IsPullback i (A.prod D).alg.π p B.η.hom)
    (L : X.Pic) (e : i.picMap L = P) :
    ∃ c : ℚ, ∀ x y (s : B.X ⟶ X),
      s ≫ p = 𝟙 _ → B.η.hom ≫ s = (AGp.pairPt x y).val.hom ≫ i →
      |B.degQ (s.picMap L) - h x y| ≤ c := by
  obtain ⟨m,hm,f⟩ := G.multiples
  obtain ⟨n,hn,g⟩ := J.multiples
  obtain ⟨Q,b,q⟩ := G.exists_extension J bi
  let z := AGp.prodMap (m • 𝟙 A) (n • 𝟙 D)
  let j := G.cart.prod J.cart
  obtain ⟨c,bd⟩ := B.model_bound p (G.G.prod J.G).alg.π sq
    (z.alg.hom ≫ j.alg.hom) (by
      rw [Category.assoc,j.alg.pb.w, ← Category.assoc,z.alg.over])
    (m • n • L) Q (by
      rw [map_nsmul,map_nsmul,e, ← Scheme.Hom.picMap_picMap,
        show j.alg.hom.picMap Q = _ from b]
      change _ = P.pull (m • 𝟙 A) (n • 𝟙 D)
      apply AGp.Bi.ext
      intros
      simp only [AGp.Bi.eval_nsmul,AGp.Bi.eval_pull,Sec.map_nsmulHom,Sec.map_id,
        bi.nsmul_left,bi.nsmul_right])
  refine ⟨c,fun x y s hs he => ?_⟩
  obtain ⟨u,hu⟩ := f x
  obtain ⟨v,hv⟩ := g y
  have k : secEval (G.cart.prod J.cart) (u.tup v) = z.pt _ (AGp.pairPt x y) := by
    unfold z
    rw [secEval_tup, hu,hv, AGp.prodMap_pt, AGp.fst_pairPt, AGp.snd_pairPt,
      AGp.nsmul_pt,AGp.nsmul_pt,AGp.id_pt,AGp.id_pt]
    rfl
  specialize bd s _ _ hs (u.tup v).over he (by
    rw [(secEval_eq ..).mp k, ← AGp.alg_val, ← Category.assoc]; rfl)
  have heta := H.sections G.good J.good _ _ Q b q.origin u v
  rw [hu,hv,map_nsmul h,AddMonoidHom.nsmul_apply,map_nsmul,AGp.Bi.eval] at heta
  rw [map_nsmul,map_nsmul,map_nsmul,map_nsmul, ← heta,
    ← smul_sub, ← smul_sub] at bd
  exact le_trans ((le_abs_smul hn).trans (le_abs_smul hm)) bd
where
  le_abs_smul {n : ℕ} {x : ℚ} (hn : 0 < n) : |x| ≤ |n • x| := by
    rw [nsmul_eq_mul,abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hn)

public instance [Neron] [NeronIdentity] [AGp.DualTheory] : ProperHeights where
  extend B _ p _ := B.proper_extend p
  model B A D P d := by
    have := (d.left.prod d.right).projective
    exact B.proper_model _ P
  bound B A D P d h H _ p hp _ hi L hL := by
    have a := (d.left.prod d.right)
    obtain ⟨_,_⟩ := a.toGood
    have := GeometricallyIntegral.of_smooth_connected (A.prod D).alg.π
    have := GeometricallyIntegral.isIntegral_of_subsingleton (A.prod D).alg.π
    obtain ⟨_,⟨G⟩⟩ := identityModel d.left
    obtain ⟨_,⟨J⟩⟩ := identityModel d.right
    exact bound_aux G J d.bi H p hi L hL

end OAI.AlgebraicGeometry.FunctionFieldBSD
