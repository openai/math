module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Pairing

/-! Further degree formulas. -/

public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {B : Base} {A D : AGp (Sp B.K)} {P : A.Bi D}
  {N : NeronModel B.η.hom A} {M : NeronModel B.η.hom D}
  {h : A.ratPt →+ D.ratPt →+ ℚ}
  (G : IdentityModel B N) (J : IdentityModel B M)

attribute [local instance] Base.noetherian

namespace IdentityModel

lemma secEval_ι (s : Sec G.G (𝟙 _)) :
    secEval N.cart (Sec.map G.ι s) = secEval G.cart s := by
  rw [secEval_map G.comm, AGp.id_pt]; rfl

lemma multiples_ι : ∃ n : ℕ, 0 < n ∧ ∀ x : Sec N.G (𝟙 _), ∃ s, Sec.map G.ι s = n • x := by
  obtain ⟨n,hn,e⟩ := G.multiples
  refine ⟨n,hn,fun x => ?_⟩
  obtain ⟨s,hs⟩ := e (secEval N.cart x)
  exact ⟨s,(N.mapping.bijective_secEval N.cart).injective
    (by rw [secEval_ι, hs, map_nsmul])⟩

end IdentityModel

include G J

namespace IsHeight

/-- Degree formula on sufficiently divisible sections of the Néron models. -/
lemma neron_sections (H : IsHeight B A D P h) (L : N.G.Bi M.G)
    (b : L.base N.cart M.cart = P) (z : (N.G.prod M.G).origin L = 0) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∀ (s : Sec N.G (𝟙 _)) (t : Sec M.G (𝟙 _)),
      h (secEval N.cart (m • s)) (secEval M.cart (n • t)) =
        B.degQ (L.eval (m • s) (n • t)) := by
  obtain ⟨m,hm,eg⟩ := G.multiples_ι
  obtain ⟨n,hn,ej⟩ := J.multiples_ι
  refine ⟨m,n,hm,hn,fun s t => ?_⟩
  obtain ⟨x,hx⟩ := eg s
  obtain ⟨y,hy⟩ := ej t
  rw [← hx, ← hy, G.secEval_ι,J.secEval_ι, ← L.eval_pull]
  exact H.sections G.good J.good _ _ _
    (by rw [L.pull_base G.comm J.comm,b,AGp.Bi.pull_id])
    (by rw [L.origin_pull,z]) _ _

/-- Degree formula with a fixed right argument. -/
lemma row (H : IsHeight B A D P h) (bi : A.IsBi D P) (y : D.ratPt)
    (L : G.G.alg.X.Pic) (b : G.cart.alg.hom.picMap L = P.row (Sec.ofRat y))
    (z : G.G.origin L = 0) (s : Sec G.G (𝟙 _)) :
    h (secEval G.cart s) y = B.degQ (s.hom.picMap L) := by
  obtain ⟨Q,q,hq⟩ := G.exists_extension J bi
  obtain ⟨n,hn,e⟩ := J.multiples
  obtain ⟨t,ht⟩ := e y
  have et : Sec.base J.cart t = n • Sec.ofRat y := by rw [← ofRat_secEval,ht,map_nsmul]
  have eq : n • L = Q.row t := by
    apply G.cart.detects_vertical B.π.isRegularLocalRing G.good
    · rw [map_nsmul,b, ← Q.row_base G.cart J.cart,q,et,bi.row_nsmul]
    · rw [map_nsmul,z,smul_zero,AGp.origin_eq,Q.picMap_row,hq.zero_left]
  apply nsmul_right_injective hn.ne'
  dsimp only
  rw [← map_nsmul, ← ht, H.sections G.good J.good _ _ Q q hq.origin,
    ← map_nsmul, ← map_nsmul, eq,Q.picMap_row,Sec.res_id]

/-- Degree on the graph of a homomorphism. -/
lemma graph (H : IsHeight B A D P h) (bi : A.IsBi D P) (f : A ⟶ D)
    (L : G.G.alg.X.Pic)
    (b : G.cart.alg.hom.picMap L = (AGp.pair (𝟙 _) f).alg.hom.picMap P)
    (s : Sec G.G (𝟙 _)) :
    h (secEval G.cart s) (f.pt _ (secEval G.cart s)) =
      B.degQ (s.hom.picMap L) - B.degQ (G.G.origin L) := by
  obtain ⟨Q,q,hq⟩ := G.exists_extension J bi
  obtain ⟨g,hg⟩ := (J.extendHom G.cart G.good f).exists
  have eq : L - G.G.alg.π.picMap (G.G.origin L) =
      (AGp.pair (𝟙 _) g).alg.hom.picMap Q := by
    apply G.cart.detects_vertical B.π.isRegularLocalRing G.good
    · have := Scheme.pic_subsingleton (Sp B.K)
      rw [map_sub, b, Scheme.Hom.picMap_picMap, G.cart.alg.pb.w,
        ← Scheme.Hom.picMap_picMap, Subsingleton.elim (B.η.hom.picMap _) 0, map_zero,
        sub_zero, Scheme.Hom.picMap_picMap, ← G.cart.comm_id.pair hg,
        ← Scheme.Hom.picMap_picMap, ← q]
      rfl
    · rw [map_sub,AGp.origin_picMap_π, sub_self, AGp.origin_pull,hq.origin]
  have es := congrArg s.hom.picMap eq
  rw [map_sub, Scheme.Hom.picMap_picMap, s.over, Scheme.Hom.id_picMap,
    AddMonoidHom.id_apply, Scheme.Hom.picMap_picMap, ← Sec.map_hom,
    Sec.map_pair, Sec.map_id] at es
  rw [← secEval_map hg,H.sections G.good J.good _ _ Q q hq.origin, ← map_sub,es]
  rfl

end IsHeight
end OAI.AlgebraicGeometry.FunctionFieldBSD
