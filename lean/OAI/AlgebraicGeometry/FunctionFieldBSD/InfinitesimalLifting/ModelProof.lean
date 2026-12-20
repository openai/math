module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.ModelSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVFamily
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Criterion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Direction
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Chain
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Jac
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.DagFree
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.OfEquiv
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SerreVanishing
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FiberBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomCart
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Noetherian
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Lift

/-! # Lifting an abelian scheme times its dual; existence of crystal models. -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open Limits AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift


section Product

open PSpace Euler

variable [RigidTheory] [AVLower] [Hilbert]
  {R S : Type} [CommRing R] [CommRing S]
  {π : R →+* S} [IsNoetherianRing R] [IsDomain S] [IsPrincipalIdealRing S]
  {p : ℕ} {G : AGp (Sp S)}

def FiberSep (p : ℕ) (G : AGp (Sp S)) (P : G.alg.X.Pic) : Prop :=
  ∀ {k : Type} [Field k] (a : S →+* k) {Z : AGp (Sp k)} (f : Cart (Sp.map a) Z G),
    Separates p Z (f.alg.hom.picMap P)

lemma of_embedding (hπ : Hensel π) (hp : (p : S) = 0) (av : G.AbVar)
    {ι : Type} [Finite ι] (i : G.alg.X ⟶ PSpace ι)
    [cl : IsClosedImmersion (prod.lift (G.alg.π ≫ Sp.map π) i)]
    (ac : (L i).toMod.Acyclic)
    (test : FiberSep p G (G.alg.X.pic (L i))) :
    Lifts π G := by
  let j : G.alg.X ⟶ (rel ι (Sp R)).X := prod.lift (G.alg.π ≫ Sp.map π) i
  have : IsClosedImmersion j := cl
  apply criterion av hπ (i := j) (prod.lift_fst ..)
  intro k _ a Z _ _ avZ f e
  let m := f.alg.hom ≫ i
  have hp' : (p : k) = 0 := by rw [← map_natCast a,hp,map_zero]
  have pull : L m = f.alg.hom.lineMap (L i) := by
    simp only [L,m, Scheme.Hom.comp_lineMap]
    rfl
  have t : Separates p Z (Z.alg.X.pic (L m)) := by rw [pull]; exact test a f
  have van : (L m).toMod.Acyclic := by
    have := G.alg.π.noetherian_dom
    have := av.smooth
    rw [pull]
    exact (f.alg.hom.map𝒪.isBC_mapLine (L i)).acyclic f.alg.pb
      (L i).qc ((L i).vb.flatOver _) ac
  have sur : Function.Surjective ((df m Z.alg.π).H 1) := Direction.full _ hp' avZ t van
  have pbl : IsPullback (relSnd ι (Sp R)) (rel _ _).π (base ι) (terminal.from _) :=
    (rel_pb ..).flip
  have w : (f.alg.hom ≫ j) ≫ relSnd ι (Sp R) = m :=
    (Category.assoc ..).trans (congrArg (f.alg.hom ≫ ·) (prod.lift_snd ..))
  intro x
  obtain ⟨y,hy⟩ := sur ((post _ _ pbl.w w).H 1 x)
  refine ⟨y,(Bundle.Hom.IsIso.bij_H (postIso pbl w) 1).1 ?_⟩
  rw [← Bundle.Hom.comp_H,
    chain (w := terminal.from _) _ _ _ (terminal.hom_ext ..)]
  exact hy

variable [DualTheory]

lemma of_separates (hπ : Hensel π) (hp : (p : S) = 0) (hp0 : 0 < p) (av : G.AbVar)
    {P : G.alg.X.Pic} (t : FiberSep p G P) :
    Lifts π G := by
  have := av.projective
  have := IsProjective.isProper G.alg.π
  have := hπ.toJac.closed
  obtain ⟨M,rfl⟩ := G.alg.X.pic_surjective P
  obtain ⟨H,h⟩ := IsProjective.exists_isAmple G.alg.π
  obtain ⟨n,va,ac⟩ := (((h.pow hp0).eventually_isVeryAmple_mul M
    (G.alg.π ≫ Sp.map π)).and
      (M.fp.eventually_acyclic_nat G.alg.π (h.pow hp0))).exists
  obtain ⟨ι,_,i,cl,e⟩ := va.exists_closed
  change ((H ^ p) ^ n * M).toMod.Acyclic at ac
  refine of_embedding hπ hp av i
    (ac.of_equiv (LineBundle.isomorphic_iff_equiv.mp e.symm).some) ?_
  rw [show G.alg.X.pic (L i) = G.alg.X.pic _ from G.alg.X.pic_eq.mpr e,
    mul_comm _ M, ← pow_mul,mul_comm p n,pow_mul,Scheme.pic_mul,Scheme.pic_pow]
  intro k _ a Z f
  rw [map_add,map_nsmul]
  exact (t a f).twist (av.of_cart f) _

/-- Lift the product of an abelian scheme with its dual. -/
public theorem lifts_product (hπ : Hensel π) (hp : (p : S) = 0) (hp0 : 0 < p)
    {A D : AGp (Sp S)} {P : Bi A D} (h : DualPair A D P) :
    Lifts π (A.prod D) := by
  apply of_separates hπ hp hp0 (h.left.prod h.right) (P := P)
  intro k _ a Z f
  let b := A.cart (Sp.map a)
  let d := D.cart (Sp.map a)
  exact Separates.of_cart (b.prod d) f (Separates.dual (h.fiber b d))

end Product

open OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer Crystal

section Model

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k]
  {π : R →+* k} (hp : p.Prime) (wc : WC p R) (reg : IsRegular (p : R))
  (df : DagFinite p R) (red : Reduction p π)

include wc red in
lemma hensel : Hensel π := by
  have ker : RingHom.ker π ≤ powerIdeal p R :=
    fun _ e => Ideal.mem_span_singleton.mpr (red.eq_zero.mp e)
  refine ⟨red.surjective, ker.trans ?_, ?_⟩
  · exact wc.powerIdeal_le_jacobson
  · intro _ _ f sm g e
    exact wc.smooth_lift π red.surjective (ker.trans Ideal.le_radical) f sm _ g
      ((RingHom.comp_id _).trans e.symm)

variable [RigidTheory] [AVLower] [DualTheory] [Hilbert] [UVBC]

include hp wc reg df red in
lemma model_pair [IsDomain k] [IsPrincipalIdealRing k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : DualPair A D P) (U : A.UVE) :
    Nonempty (Model p π U) := by
  have := df.noetherian
  have := dagDomain wc reg red
  obtain ⟨B,av,⟨c⟩⟩ := lifts_product (hensel wc red) red.kill hp.pos h
  obtain ⟨UB⟩ := av.nonempty_uve (dagFree wc reg red)
  refine ⟨⟨hp,wc,reg,df,red,inferInstance,inferInstance,B,UB,
    c.toOver.comp ((inl A D).atOver _), ((fst A D).atOver _).comp c.fromOver, ?_⟩⟩
  rw [HomOver.comp_assoc, ← HomOver.comp_assoc c.fromOver,
    Cart.fromOver_toOver, HomOver.id_comp, ← Hom.atOver_comp,
    inl_fst, Hom.atOver_id]

public instance : ModelExists where
  pair hp wc reg df red _ _ _ h U := model_pair hp wc reg df red h U
  field hp wc reg df red _ U := by
    obtain ⟨_,_,h⟩ := DualTheory.exists_dual U.abVar
    exact model_pair hp wc reg df red h.pair U

end Model
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
