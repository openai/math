module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.WeilCriterion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.AdjDegree
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# Perfect pairing between adjoint kernels
-/

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S : Scheme.{0}} {A D B E H K : AGp S}
  {f : A ⟶ B} {g : E ⟶ D} {P : Bi A D} {Q : Bi B E} {i : K ⟶ A} {j : H ⟶ E}

section

variable [IsLocallyNoetherian S]

lemma kernel_degree_base (hi : IsKernel i f) (hf : Isogeny f)
    {k : Type} [Field k] (u : S.pt k) :
    (f.baseChange u.hom).degree = K.alg.π.finrank u.support := by
  have := LocallyOfFiniteType.isLocallyNoetherian K.alg.π
  have : IsFinite K.alg.π := MorphismProperty.of_isPullback hi.pb hf.finite
  have : Flat K.alg.π := MorphismProperty.of_isPullback hi.pb hf.flat
  have c := comm_baseChange f u.hom
  let point : Sp k := IsLocalRing.closedPoint k
  exact ((hf.of_cart c).degree_kernel (hi.of_cart (comm_baseChange i _) c) point).trans
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ (K.cart u.hom).alg.pb point)

variable [RigidTheory] [DualExistence]

public lemma PairAdj.kernel_finrank (p : DualPair A D P) (q : DualPair B E Q)
    (adj : PairAdj P Q f g)
    (hf : Isogeny f) (hg : Isogeny g) (hi : IsKernel i f) (hj : IsKernel j g) :
    H.alg.π.finrank = K.alg.π.finrank := by
  funext x
  rw [← show (S.ptRes x).support = x by simp, ← kernel_degree_base hi hf, ← kernel_degree_base hj hg]
  exact (PairAdj.isogeny_degree (p.fiber _ _) (q.fiber _ _)
    (adj.base (comm_baseChange f _) (comm_baseChange g _))
    (hf.of_cart (comm_baseChange f _))).2

public lemma PairAdj.perfect [IsAffine S] (p : DualPair A D P) (q : DualPair B E Q)
    (adj : PairAdj P Q f g)
    (hf : Isogeny f) (hg : Isogeny g) (hi : IsKernel i f) (hj : IsKernel j g) :
    Perfect i f (Q.pull (𝟙 _) j) := by
  have : IsFinite H.alg.π := MorphismProperty.of_isPullback hj.pb hg.finite
  have : Flat H.alg.π := MorphismProperty.of_isPullback hj.pb hg.flat
  have := hj.closed
  exact (Bi.weil_criterion hi hf p.left (adj.killed p.bi hj)
    (fun u => Bi.FaithfulAt.pull_right (Bi.Faithful.faithfulAt_base
      (q.fiber (B.cart _) (E.cart _)).faithful) _)).2
    (PairAdj.kernel_finrank p q adj hf hg hi hj)

end

lemma Perfect.all_rows (hj : IsKernel j g) (h : Perfect i f (Q.pull (𝟙 _) j))
    (c : Γ(K.alg.X, ⊤)ˣ) (hc : IsChar K c) :
    ∃! y, Sec.map g y = 0 ∧ DescChar i f (Q.row y) c := by
  obtain ⟨x,hx,u⟩ := h c hc
  have row (z) : (Q.pull (𝟙 _) j).row z = Q.row (Sec.map j z) := by
    rw [Bi.row_pull,id_alg,SFT.id_hom,Scheme.Hom.id_picMap]; rfl
  refine ⟨Sec.map j x, ⟨(hj.exact_sec _).mpr ⟨x,rfl⟩, by rwa [← row]⟩, ?_⟩
  rintro y ⟨gy,hy⟩
  obtain ⟨z,rfl⟩ := (hj.exact_sec y).mp gy
  exact congrArg _ (u z (by dsimp; rwa [row]))

open CategoryTheory.Limits

public lemma DualPair.weil [IsLocallyNoetherian S] [IsAffine S] [RigidTheory] [DualExistence]
    (p : DualPair A D P) {n : ℕ} (hn : n ≠ 0) (hi : IsKernel i (n • 𝟙 A))
    (c : Γ(K.alg.X, ⊤)ˣ) (hc : IsChar K c) :
    ∃! y, n • y = 0 ∧ DescChar i (n • 𝟙 A) (P.row y) c := by
  have hj := isKernel_ι (n • 𝟙 D)
  have h := PairAdj.perfect p p (PairAdj.adj_n p.bi n)
    (p.left.mul_scheme n hn) (p.right.mul_scheme n hn) hi hj
  simpa only [Sec.map_nsmulHom,Sec.map_id] using Perfect.all_rows hj h c hc

end OAI.NumberTheory.Transcendence.AGp
