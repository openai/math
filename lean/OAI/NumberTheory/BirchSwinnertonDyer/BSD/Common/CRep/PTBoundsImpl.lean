module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.TopDuality
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.CategoryTheory CategoryTheory Function

namespace CocycleExt

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M Y Y' : CRep ℤ G} [Finite M] [DiscreteTopology M] [DiscreteTopology Y]
    (z : (M.cartier Y).Z1)

def act (g : G) : (Y × M) →+ (Y × M) where
  toFun x := (Y.ρ g x.1 + z g (M.ρ g x.2), M.ρ g x.2)
  map_zero' := by simp
  map_add' x y := by simp; abel

lemma act_apply (g : G) (x) :
    act z g x = (Y.ρ g x.1 + z g (M.ρ g x.2), M.ρ g x.2) := rfl

/-- Action on Y × M with off-diagonal term `z g (M.ρ g x)`. -/
def ext : CRep ℤ G :=
  discreteAdd (act z)
    (by simp [act_apply])
    (by intros; simp [act_apply, z.mul]; abel)
    (by
      intro x
      filter_upwards [Y.eventually_fixed x.1, M.eventually_fixed x.2,
        z.continuous.continuousAt (isOpen_discrete {z 1} |>.mem_nhds rfl)]
        with g hy hm (hz : z g = _)
      simp [act_apply, hy,hm,hz])

instance : DiscreteTopology (ext z) := ⟨rfl⟩
instance [Finite Y] : Finite (ext z) := inferInstanceAs (Finite (Y × M))

lemma killedBy {n : ℕ} (k : KilledBy n M) (l : KilledBy n Y) :
    KilledBy n (ext z) :=
  fun _ => Prod.ext (l _) (k _)

lemma ext_ρ (g : G) (x : Y × M) :
    (ext z).ρ g x = (Y.ρ g x.1 + z g (M.ρ g x.2), M.ρ g x.2) := rfl

def ι : Y ⟶ ext z :=
  Hom.ofAdd (AddMonoidHom.inl ..)
    (by intro g x; change (_,_) = (ext z).ρ g (x,0); simp [ext_ρ]) continuous_of_discreteTopology

def π : ext z ⟶ M :=
  Hom.ofAdd (AddMonoidHom.snd ..) (fun _ _ => rfl) continuous_of_discreteTopology

lemma strict : StrictSES (ι z) (π z) := by
  refine .of_discrete (fun x y e => congrArg Prod.fst e) ?_ (fun x => ⟨(0,x),rfl⟩)
  rintro ⟨y,x⟩
  exact ⟨fun h => ⟨y,Prod.ext rfl h.symm⟩, by rintro ⟨w,e⟩; rw [← e]; rfl⟩

lemma trivial_of_retract (r : ext z ⟶ Y) (hr : ι z ≫ r = 𝟙 Y) : H1.mk z = 0 := by
  let b : M.cartier Y := (M.cartierEquiv Y).symm
    (r.hom.toAddMonoidHom.comp (AddMonoidHom.inr ..))
  have hh (y x) : r (y,x) = y + b x :=
    let t : ext z := (0,x)
    calc
      r (y,x) = r (ι z y + t) := congrArg r (Prod.ext (add_zero _).symm (zero_add _).symm)
      _ = y + b x := by
        rw [map_add, show r (ι z y) = y from congrArg (·.hom y) hr]
        rfl
  refine (H1.mk_eq_zero_iff z).mpr ⟨b,?_⟩
  ext g x
  have h := r.comm g (0,M.ρ g⁻¹ x)
  rw [ext_ρ,hh,hh] at h
  simp at h
  rw [coboundary_apply,cartier_sub_apply,cartier_ρ, ← h, add_sub_cancel_right]

lemma split_rest {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* G)
    (hz : (M.cartier Y).restH1 φ (H1.mk z) = 0) :
    ∃ s, s ≫ (π z).res φ = 𝟙 _ := by
  rw [restH1_mk,H1.mk_eq_zero_iff] at hz
  obtain ⟨b,e⟩ := hz
  change M.cartier Y at b
  refine ⟨Hom.ofAdd ((M.cartierEquiv Y (-b)).prod (AddMonoidHom.id _)) ?_
    continuous_of_discreteTopology, rfl⟩
  intro h x
  change (-b (M.ρ (φ h) x),_) = (ext z).ρ (φ h) (-b x,x)
  have hh : z (φ h) = (M.cartier Y).ρ (φ h) b - b :=
    DFunLike.congr_fun e.symm h
  simp [ext_ρ,hh]
  abel

lemma split (hz : H1.mk z = 0) : ∃ s, s ≫ π z = 𝟙 _ :=
  split_rest z (ContinuousMonoidHom.id G) (by rw [hz,map_zero])

variable [DiscreteTopology Y']

lemma push (z' : (M.cartier Y').Z1) (f : Y ⟶ Y')
    (h : ∀ g x, f (z g x) = z' g x) :
    ∃ u, f ≫ ι z' = ι z ≫ u ∧ u ≫ π z' = π z := by
  refine ⟨Hom.ofAdd (f.hom.toAddMonoidHom.prodMap (AddMonoidHom.id _)) ?_
    continuous_of_discreteTopology, rfl,rfl⟩
  rintro g ⟨y,x⟩
  exact Prod.ext ((map_add f.hom _ _).trans (congrArg₂ _ (f.comm g y) (h g _))) rfl

lemma exists_pair (z' : (M.cartier Y').Z1) :
    ∃ w : (M.cartier (Y.prod Y')).Z1, ∀ g x, w g x = (z g x,z' g x) := by
  exact ⟨(M.cartierPush (Z := Y.prod Y') (Hom.prod (𝟙 Y) 0)).Z1 z +
    (M.cartierPush (Z := Y.prod Y') (Hom.prod 0 (𝟙 Y'))).Z1 z',
    fun _ _ => Prod.ext (add_zero _) (zero_add _)⟩

end CocycleExt

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {n : ℕ} (M : CRep ℤ (GalS K S)) [Finite M] [DiscreteTopology M]
    (r : Ref K) (hn : SupportedOn S n)

namespace CocycleExt

variable {M} {Y Y' : CRep ℤ (GalS K S)} [DiscreteTopology Y] [DiscreteTopology Y']
    (z : (M.cartier Y).Z1)

abbrev δ : M.Hc r 2 ⟶ Y.Hc r 3 := (strict z).δc r 2

lemma δ_push (z' : (M.cartier Y').Z1) (f : Y ⟶ Y')
    (h : ∀ g x, f (z g x) = z' g x) :
    δ r z' = δ r z ≫ f.Hc r 3 := by
  obtain ⟨u,e,e'⟩ := push z z' f h
  have w := (strict z).δc_naturality r (strict z') f u (𝟙 M) e (by rw [e',Category.comp_id]) 2
  rw [Hom.Hc_id,Category.id_comp] at w
  exact w

set_option backward.isDefEq.respectTransparency true in
lemma δ_add (z' : (M.cartier Y).Z1) :
    δ r (z + z') = δ r z + δ r z' := by
  obtain ⟨w,hw⟩ := exists_pair z z'
  rw [δ_push r w (z + z') (fst Y Y + snd Y Y), δ_push r w z (fst Y Y),
    δ_push r w z' (snd Y Y), Hom.Hc_add, Preadditive.comp_add]
  all_goals intro g x; rw [hw]; rfl

lemma δ_zero (hz : H1.mk z = 0) : δ r z = 0 := by
  obtain ⟨s,hs⟩ := split z hz
  have w : s.Hc r 2 ≫ (π z).Hc r 2 = 𝟙 _ := by rw [← Hom.Hc_comp,hs,Hom.Hc_id]
  rw [← Category.id_comp (δ r z), ← w,Category.assoc]
  exact (congrArg (_ ≫ ·) ((strict z).exactc₃ r 2).zero).trans Limits.comp_zero

lemma δ_local (v : SPlace K S)
    (h : (M.cartier Y).restH1 (GalS.loc S r v) (H1.mk z) = 0) :
    M.toCompactAt r v 1 ≫ δ r z = 0 := by
  obtain ⟨s,hs⟩ := split_rest z _ h
  have w : s.H 1 ≫ ((π z).loc r v).H 1 = 𝟙 _ := by
    rw [← Hom.H_comp]; exact (congrArg (Hom.H · 1) hs).trans (Hom.H_id _)
  rw [← Category.id_comp (M.toCompactAt r v 1), ← w, Category.assoc (s.H 1),
    toCompactAt_naturality,Category.assoc,Category.assoc]
  have e : (π z).Hc r (1+1) ≫ δ r z = 0 := ((strict z).exactc₃ r 2).zero
  rw [e,Limits.comp_zero,Limits.comp_zero]

end CocycleExt

namespace SecondDuality
open CocycleExt TopDuality

lemma cls1_surj : Surjective (M.cartier (muS K n hn)).cls1 :=
  (M.cartier _).h1Equiv.symm.surjective.comp H1.mk_surjective

set_option backward.isDefEq.respectTransparency true in
def testZ : (M.cartier (muS K n hn)).Z1 →+ QModZ.Dual (M.Hc r 2) where
  toFun z := (trace r hn).comp (δ r z).hom.toAddMonoidHom
  map_zero' := by
    rw [δ_zero _ _ (map_zero _)]
    ext
    exact (trace r hn).map_zero
  map_add' z w := by
    rw [δ_add]
    ext
    exact (trace r hn).map_add _ _

lemma testZ_zero (z : (M.cartier (muS K n hn)).Z1)
    (hz : (M.cartier _).cls1 z = 0) : testZ M r hn z = 0 := by
  rw [cls1_eq_zero_iff, ← H1.mk_eq_zero_iff] at hz
  ext x
  change trace r hn (δ r z x) = 0
  rw [δ_zero _ _ hz]
  exact (trace r hn).map_zero

/-- Degree two pairing via connecting maps. -/
def test : ((M.cartier (muS K n hn)).H 1) →+ QModZ.Dual (M.Hc r 2) :=
  (M.cartier _).cls1.toAddMonoidHom.liftOfSurjective (cls1_surj M hn)
    ⟨testZ M r hn, fun z => testZ_zero M r hn z⟩

lemma test_cls1 (z : (M.cartier (muS K n hn)).Z1) (x) :
    test M r hn ((M.cartier _).cls1 z) x = trace r hn (δ r z x) := by
  exact DFunLike.congr_fun ((M.cartier _).cls1.toAddMonoidHom.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv (cls1_surj M hn))
    ⟨testZ M r hn, fun z => testZ_zero M r hn z⟩ z) x

lemma injective_test (k : KilledBy n M) : Injective (test M r hn) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨z,rfl⟩ := cls1_surj M hn c
  have hi : Injective ((ι z).Hc r 3) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (((strict z).exactc₁ r 2).ex x).mp hx
    exact (good_trace r hn).inj (((test_cls1 M r hn z y).symm.trans
      (DFunLike.congr_fun hc y)).trans (trace r hn).map_zero.symm)
  have : NeZero n := ⟨hn.ne_zero⟩
  have l : KilledBy n (muS K n hn) := muRep.killedBy K n
  obtain ⟨s,hs⟩ := retract_global r hn _ (killedBy z k l) _ hi
  rw [cls1_eq_zero_iff, ← H1.mk_eq_zero_iff]
  exact trivial_of_retract z s hs

lemma test_trivial_loc (c : (M.cartier (muS K n hn)).H 1)
    (hc : (M.cartier _).locH r 1 c = 0) (v : SPlace K S) (x) :
    test M r hn c (M.toCompactAt r v 1 x) = 0 := by
  obtain ⟨z,rfl⟩ := cls1_surj M hn c
  have hl := (M.cartier _).localHEquiv_locH r 1 ((M.cartier _).cls1 z) v
  rw [hc,map_zero] at hl
  have hz := h1Equiv_rest (GalS.loc S r v) ((M.cartier _).cls1 z)
  rw [h1Equiv_cls1, hl.symm] at hz
  have h := δ_local r z v (hz.symm.trans (map_zero _))
  rw [test_cls1]
  exact (congrArg (trace r hn) (ConcreteCategory.congr_hom h x)).trans (trace r hn).map_zero

end SecondDuality

namespace PTBoundsImpl
open SecondDuality

private lemma card_hom {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A B : CRep ℤ G) [Finite A] [DiscreteTopology A] [DiscreteTopology B] :
    Nat.card (A ⟶ B) = Nat.card ((A.cartier B).H 0) :=
  (Nat.card_congr ((A.cartier _).h0Equiv.toEquiv.trans (A.cartierInvariants _).toEquiv)).symm

lemma local_two {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (A : CRep ℤ (GalAbs F)) [DiscreteTopology A] [Finite A]
    {n : ℕ} [NeZero n] (k : KilledBy n A) :
    Nat.card (A.H 2) = Nat.card ((A.cartier (muRep F n)).H 0) :=
  (TopDuality.card_local A k).trans (card_hom ..)

lemma global_three (k : KilledBy n M) :
    Nat.card (M.Hc r 3) = Nat.card ((M.cartier (muS K n hn)).H 0) :=
  (TopDuality.card_global r hn M k).trans (card_hom ..)

lemma global_two (k : KilledBy n M) :
    Nat.card ((M.cartier (muS K n hn)).H 1) ≤ Nat.card (M.Hc r 2) := by
  have := M.finite_Hc r (k.admissible hn) 2
  rw [← QModZ.card_dual (M.Hc r 2)]
  exact Nat.card_le_card_of_injective _ (injective_test M r hn k)

lemma ker_two (k : KilledBy n M) :
    Nat.card ((M.cartier (muS K n hn)).locH r 1).hom.ker ≤
      Nat.card (M.locH r 2).hom.ker := by
  let A := ((M.cartier (muS K n hn)).locH r 1).hom.ker
  let B := (M.locH r 2).hom.ker
  let p : M.Hc r 2 →+ B :=
    ((M.fromCompact r 2).hom.codRestrict B (fun x =>
      ((M.loc_exact₂ r 2).ex _).mpr ⟨x,rfl⟩)).toAddMonoidHom
  have h (c : A) : p.ker ≤ (test M r hn c).ker := by
    intro x hx
    have hx' : M.fromCompact r 2 x = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx)
    obtain ⟨y,e⟩ := ((M.loc_exact₁ r 1).ex x).mp hx'
    let := Fintype.ofFinite (SPlace K S)
    have h : x = ∑ v, M.toCompactAt r v 1 (M.localProj r v 1 y) :=
      e.symm.trans (M.sum_toCompactAt r 1 y).symm
    erw [AddMonoidHom.mem_ker,h,map_sum]
    exact Finset.sum_eq_zero fun v _ => test_trivial_loc M r hn c.val c.prop v _
  choose f hf using fun c => QModZ.factor p _ (h c)
  have := M.finite_H_global (k.admissible hn) 2
  rw [← QModZ.card_dual B]
  exact Nat.card_le_card_of_injective f fun c d e =>
    Subtype.ext (injective_test M r hn k (by rw [← hf, ← hf,e]))

end PTBoundsImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
