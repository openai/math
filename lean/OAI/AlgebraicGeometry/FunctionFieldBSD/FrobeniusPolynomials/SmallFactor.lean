module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenySpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Height
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomFrob
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomSmooth
import OAI.NumberTheory.Transcendence.MixedTate.AV.LieMap

/-!
# Elementary factors of isogenies

Using the isogeny kernel, separate into height-one (infinitesimal),
étale p-torsion, prime-to-p.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp

noncomputable section

variable {k : Type} [Field k] {A B C : AGp (Sp k)}

variable [IsogenyTheory]

private lemma factor (a : A.AbVar) (b : B.AbVar) {f : A ⟶ B}
    (hf : Isogeny f) (g : A ⟶ C) :
    ∃ (D : AGp (Sp k)) (q : A ⟶ D) (r : D ⟶ B),
      q ≫ r = f ∧ D.AbVar ∧ Isogeny q ∧ Isogeny r ∧
      ∀ {T : Type} [CommRing T] (s : (Sp k).pt T) (x : A.pt s),
        q.pt s x = 0 ↔ f.pt s x = 0 ∧ g.pt s x = 0 := by
  obtain ⟨D,q,i,e,d,sur,flat,_⟩ := IsogenyTheory.image a (pair f g)
  let r := i ≫ fst B C
  have eq : q ≫ r = f := by rw [← Category.assoc,e,pair_fst]
  have eq' : q.alg.hom ≫ r.alg.hom = f.alg.hom := by simp only [← eq,comp_alg,SFT.comp_hom]
  have : IsFinite (q.alg.hom ≫ r.alg.hom) := eq'.symm ▸ hf.finite
  have : Surjective (q.alg.hom ≫ r.alg.hom) := eq'.symm ▸ hf.surj
  have iq : Isogeny q := ⟨IsFinite.of_comp _ r.alg.hom,flat,sur⟩
  refine ⟨D,q,r,eq,d,iq,
    IsogenyTheory.of_surjective d b r (Surjective.of_comp q.alg.hom _) (by
      rw [← IsogenyTheory.dim a d iq, IsogenyTheory.dim a b hf]),?_⟩
  intro T _ t x
  have inj : Function.Injective (i.pt t) := fun _ _ h =>
    pt.ext (i.alg.hom.pt_injective (by simp [h]))

  rw [← inj.eq_iff, map_zero, show i.pt _ (q.pt _ x) = (pair f g).pt t x from congr_pt e x, pair_pt]
  constructor
  · intro h
    exact ⟨by rw [← fst_pairPt (f.pt t x) (g.pt t x),h,map_zero],
           by rw [← snd_pairPt (f.pt t x) (g.pt t x),h,map_zero]⟩
  · rintro ⟨h,j⟩; rw [h,j,pairPt_zero]


local notation "s₀" => Sp.pt (RingHom.id k)

omit [IsogenyTheory] in
private lemma finiteTan (a : A.AbVar) : Module.Finite k (A.Tan s₀) := by
  have := a.smooth
  exact Module.Finite.equiv (A.lieTan s₀)

private lemma etale_iff (a : A.AbVar) (b : B.AbVar) {f : A ⟶ B} (hf : Isogeny f) :
    Etale f.alg.hom ↔ Function.Injective (f.tanPt s₀) := by
  have := a.smooth
  have := b.smooth
  have d := IsogenyTheory.dim a b hf
  have := finiteTan a
  have := finiteTan b
  have w : f.tanPt s₀ ∘ A.lieTan s₀ = B.lieTan s₀ ∘ f.d s₀ :=
    funext f.tan_lieTan
  rw [f.etale_iff s₀, ← (B.lieTan s₀).bijective.of_comp_iff', ← w,
    (A.lieTan s₀).bijective.of_comp_iff,Function.Bijective,
    ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank, and_self]
  rw [← (A.lieTan s₀).finrank_eq, ← (B.lieTan s₀).finrank_eq]
  exact d


variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : (Sp k).pt Ω)

omit [IsogenyTheory] in
private lemma card {f : A ⟶ B} (hf : Isogeny f) (et : Etale f.alg.hom) :
    Nat.card (f.pt s).ker = f.degree := by
  have := hf.finite
  have := hf.flat
  rw [← hf.finrank ((B.rawEquiv s 0).val.support),
    f.alg.finrank_eq_card_pointsFiber _ (fun _ _ => Scheme.Hom.etaleAt ..)]
  exact Nat.card_congr (Equiv.subtypeEquiv (A.rawEquiv s) (by
    intro x
    rw [alg_pt,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]; rfl))


variable {p : ℕ} [Fact p.Prime]

omit [IsogenyTheory] in
private lemma kerFr {h : (p : Γ(Sp k, ⊤)) = 0}
    (c : Cart ((Sp k).iterateFrobenius p h 1) C A)
    {T : Type} [CommRing T] (t : (Sp k).pt T)
    (x : A.pt t) (σ : T →+* T) (hs : ∀ a, σ a = a ^ p) :
    c.fr.pt t x = 0 ↔ A.map σ rfl x = 0 := by
  have : σ = Scheme.powMapChar T p (t.natCast_zero p h) 1 :=
    RingHom.ext fun _ => by rw [hs,Scheme.powMapChar_apply,pow_one]
  subst σ
  rw [← (c.pt ((Sp k).iterateFrobenius_pt' p h 1 (t.natCast_zero p h) t)).injective.eq_iff,
    map_zero, c.fr_pt]

/-- If p divides degree, we can always take a nontrivial right
factor whose integration is elementary. -/
public theorem smallFactor [Finite k] [CharP k p] (a : A.AbVar) (b : B.AbVar)
    {f : A ⟶ B} (hf : Isogeny f) (hp : p ∣ f.degree) :
    ∃ (D : AGp (Sp k)) (q : A ⟶ D) (r : D ⟶ B),
      q ≫ r = f ∧ D.AbVar ∧ Isogeny q ∧ Isogeny r ∧ 1 < q.degree ∧
      (q.degree ≤ p ^ Module.finrank k (LinearMap.ker (q.tanPt s₀)) ∨
        Nat.card (q.pt s).ker = q.degree ∧ (∀ x : (q.pt s).ker, p • x = 0)) := by
  by_cases et : Etale f.alg.hom
  · obtain ⟨D,q,r,e,d,iq,ir,ker⟩ := factor a b hf (p • 𝟙 A)
    have etq : Etale q.alg.hom := by
      rw [etale_iff a b hf, ← e, comp_tan, LinearMap.coe_comp] at et
      exact (etale_iff a d iq).mpr (Function.Injective.of_comp et)
    refine ⟨D,q,r,e,d,iq,ir,?_,Or.inr ⟨card s iq etq,fun x =>
      Subtype.ext ((ker s x.val).mp x.property).2⟩⟩
    refine lt_of_le_of_ne iq.degree_pos (fun deg => ?_)
    have := iq.isIso_iff.mpr deg.symm
    have : Finite (f.pt s).ker :=
      Nat.finite_of_card_ne_zero (by rw [card s hf et]; exact hf.degree_pos.ne')
    rw [← card s hf et] at hp
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p hp
    have hit : p • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
    have : x = 0 := Subtype.ext (pt_injective q s
      (((ker s _).mpr ⟨x.property,congrArg Subtype.val hit⟩).trans (map_zero _).symm))
    exact (Fact.out : p.Prime).ne_one (hx.symm.trans (by simp [this]))

  · have zero := CharP.cast_eq_zero k p
    have z : (p : Γ(Sp k, ⊤)) = 0 := by simpa only [map_natCast,map_zero] using congrArg Sp.global zero
    let c := A.cart ((Sp k).iterateFrobenius p z 1)
    obtain ⟨D,q,r,e,d,iq,ir,ker⟩ := factor a b hf c.fr
    have := finiteTan a
    refine ⟨D,q,r,e,d,iq,ir,?_,Or.inl <| degree_height iq (fun t x hx =>
      (kerFr c t x _ (fun _ => rfl)).mp ((ker t x).mp hx).2)⟩
    refine lt_of_le_of_ne iq.degree_pos (fun deg => et <| (etale_iff a b hf).mpr <|
      (injective_iff_map_eq_zero _).mpr ?_)
    have := iq.isIso_iff.mpr deg.symm
    intro v hv
    have hv' : f.pt _ v.pt = 0 := congrArg Tan.pt hv
    apply Tan.ext
    apply pt_injective q
    rw [Tan.pt_zero,map_zero,ker]
    let i := thickOver (fro p zero)
    let σ := i.comp (DualNumber.red k)
    have pow : ∀ x, σ x = x^p := fun x =>
      (DFunLike.congr_fun (HomOver.fro_dual zero).symm x).trans (fro_apply ..)
    refine ⟨hv',(kerFr c _ _ σ pow).mpr ?_⟩
    have hi : (s₀).map i = (thick s₀).map σ := by
      symm; unfold σ; rw [← Scheme.pt.map_map, thick_red]
    exact (A.map_map _ (thick_red s₀) i hi v.pt).symm.trans
      ((congrArg (A.map i hi) v.red_pt).trans (map_zero _))

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
