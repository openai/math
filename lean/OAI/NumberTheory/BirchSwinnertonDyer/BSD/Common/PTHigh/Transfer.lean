module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.Comparison

/-!
# Transferring effacement from roots of unity

We need three properties:
* Efface in degree 2 absolute classes unramified out-S.
* In degree 1 make an outer tuple realizable by an embedding.
* In degree 2 every outer tuple is realizable.

Only finite-support tuples are considered. Realizable means by an
absolute class modulo unramified.

This file reduces these to roots of unity (over varying base field):
* Preserved by coinduction along allowed extensions, by Shapiro.
* Preserved by finite products.
* First two pass to submodules; last passes to quotients.

Thus we can use both the embedding and covering results from `Present`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh
open _root_.CategoryTheory CategoryTheory Function _root_.HomologicalComplex HomologicalComplex CRep

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes}
    (r : Ref K) (M : CRep ℤ (GalS K S))

structure Eff : Prop where
  kill (x : M.absGal.H 2) :
    Good r M 2 x → CanEmbed S M (fun _ f => f.absGal.H 2 x = 0)
  tuple (y : Outer r M 1) :
    FS y → CanEmbed S M (fun N f => Realized r N 1 (mapOuter r f 1 y))

def Onto : Prop :=
  ∀ y : Outer r M 2, FS y → Realized r M 2 y

structure Both : Prop extends Eff r M where
  onto : Onto r M

lemma abs_id (j : ℤ) (x) : (Hom.absGal (𝟙 M)).H j x = x :=
  ConcreteCategory.congr_hom (Hom.H_id (X := M.absGal) j) x

lemma mapOuter_id (j : ℤ) (y) : mapOuter r (𝟙 M) j y = y :=
  funext fun v => ConcreteCategory.congr_hom (Hom.H_id (X := M.loc r v.place) j) _

variable {M} {j : ℤ}

section
variable {N P : CRep ℤ (GalS K S)} (f : M ⟶ N) (g : N ⟶ P)

lemma abs_comp (j : ℤ) (x) :
    (f ≫ g).absGal.H j x = g.absGal.H j (f.absGal.H j x) :=
  ConcreteCategory.congr_hom (Hom.H_comp f.absGal g.absGal j) x

lemma mapOuter_comp (j : ℤ) (y) :
    mapOuter r (f ≫ g) j y = mapOuter r g j (mapOuter r f j y) :=
  funext fun v => ConcreteCategory.congr_hom (Hom.H_comp (f.loc r v.place) (g.loc r v.place) j) _

lemma locAbs_map (v : Place K) (j : ℤ) (x) :
    locAbs r N v j (f.absGal.H j x) = (f.loc r v).H j (locAbs r M v j x) :=
  ConcreteCategory.congr_hom (homologyMap_square (absLoc_nat r f v) j) x

variable {r}

lemma Good.map {x} (hx : Good r M j x) : Good r N j (f.absGal.H j x) := by
  intro v
  rw [locAbs_map]
  exact (hx v).map f

lemma Realized.map {y} (hy : Realized r M j y) :
    Realized r N j (mapOuter r f j y) := by
  obtain ⟨x,hx⟩ := hy
  refine ⟨f.absGal.H j x, fun v => ?_⟩
  rw [locAbs_map, mapOuter, ← map_sub]
  exact (hx v).map f

lemma FS.mapOuter {y : Outer r M j} (hy : FS y) : FS (mapOuter r f j y) :=
  hy.mono (fun v h => by rw [PTHigh.mapOuter, h, map_zero])

lemma Eff.of_inj (hf : Function.Injective f) (h : Eff r N) : Eff r M where
  kill x hx := by
    obtain ⟨P,_,g,hp,hg,e⟩ := h.kill _ (hx.map f)
    exact ⟨_,inferInstance,f ≫ g,hp,hg.comp hf,(abs_comp ..).trans e⟩
  tuple y hy := by
    obtain ⟨P,_,g,hp,hg,e⟩ := h.tuple _ (hy.mapOuter f)
    refine ⟨_,inferInstance,f ≫ g,hp,hg.comp hf,?_⟩
    beta_reduce
    rwa [mapOuter_comp]

lemma Onto.of_surj [DiscreteTopology M] [Finite M] [DiscreteTopology N]
    (hf : Surjective f) (h : Onto r M) : Onto r N := by
  intro y hy
  have (v : Out K S) : Surjective ((f.loc r v.place).H 2) :=
    surj_local (F := v.val.Completion) (f.loc r v.place) hf
  obtain ⟨x,hx,e⟩ := hy.lift _ (fun _ => map_zero _) (fun v => this v _)
  have : y = mapOuter r f 2 x := (funext e).symm
  rw [this]
  exact (h x hx).map f

end

variable {r} in
lemma Both.iso [DiscreteTopology M] {N : CRep ℤ (GalS K S)}
    [DiscreteTopology N] [Finite N]
    (e : M ≅ N) (h : Both r N) : Both r M :=
  ⟨h.toEff.of_inj e.hom (Hom.bijective e.hom).1, h.onto.of_surj e.inv (Hom.bijective e.inv).2⟩

section Pi
variable {I : Type} (X : I → CRep ℤ (GalS K S))

lemma abs_pi (j : ℤ) : Bijective (fun x i => (pi.π X i).absGal.H j x) :=
  pi.H_bijective (fun i => (X i).absGal) j

lemma realized_pi (y) :
    Realized r (pi X) j y ↔ ∀ i, Realized r (X i) j (mapOuter r (pi.π X i) j y) := by
  refine ⟨fun h i => h.map _, fun h => ?_⟩
  choose x hx using h
  obtain ⟨z,hz⟩ := (abs_pi X j).2 x
  have hz' (i) : (pi.π X i).absGal.H j z = x i := congrFun hz i
  refine ⟨z, fun v => (isUnram_pi ..).mpr fun i => ?_⟩
  rw [map_sub, ← locAbs_map, hz']
  exact hx i v

variable [Finite I] {r}

lemma adm_pi (ha : ∀ i, Admissible S (X i)) : Admissible S (pi X) := by
  let := Fintype.ofFinite I
  change SupportedOn S (Nat.card (∀ i, X i))
  rw [Nat.card_pi]
  intro p hp
  obtain ⟨i,-,h⟩ := (p.prop.prime.dvd_finsetProd_iff _).mp hp
  exact ha i p h

lemma both_pi (h : ∀ i, Both r (X i)) : Both r (pi X) where
  kill x hx := by
    choose Y d f ha hf e using fun i => (h i).kill _ (hx.map (pi.π X i))
    refine ⟨_, inferInstance, pi.map f, adm_pi Y ha, Function.Injective.piMap hf,
      (abs_pi Y 2).1 (funext fun i => ?_)⟩
    beta_reduce
    rw [map_zero, ← abs_comp, pi.map_π, abs_comp]
    exact e i
  tuple y hy := by
    choose Y d f ha hf e using fun i => (h i).tuple _ (hy.mapOuter (pi.π X i))
    refine ⟨_, inferInstance, pi.map f, adm_pi Y ha, Function.Injective.piMap hf,
      (realized_pi ..).mpr (fun i => ?_)⟩
    rw [← mapOuter_comp, pi.map_π, mapOuter_comp]
    exact e i
  onto y hy := (realized_pi ..).mpr fun i => (h i).onto _ (hy.mapOuter _)

end Pi

section Coind
open Filter

variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

variable (K) in
abbrev Out.below (w : Out L S) : Out K S :=
  ⟨w.val.below K, by rw [FPlace.p_below]; exact w.prop⟩

lemma Out.tendsto : Tendsto (below K : Out L S → _) cofinite cofinite := by
  refine Tendsto.cofinite_of_finite_preimage_singleton (fun v => ?_)
  have : {w : FPlace L | w.below K = v.val}.Finite :=
    Set.finite_coe_iff.mp (inferInstance : Finite {w : FPlace L // w.below K = v.val})
  exact (this.preimage Subtype.val_injective.injOn).subset fun _ e => congrArg Subtype.val e

variable (s : Ref L) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (h : FieldUnram K L S) (X : CRep ℤ (GalS L S))

abbrev pushOuter (y : Outer r (X.coindRam i h) j) : Outer s X j :=
  fun w => X.shapiroPlace i h r s (w := w.place) (v := (w.below K).place) rfl j (y (w.below K))

lemma pushOuter_eq {v : Out K S} {w : Out L S} (hw : w.val.below K = v.val) (y) :
    pushOuter r s i h X y w = X.shapiroPlace i h r s (fbelow hw) j (y v) := by
  have : w.below K = v := Subtype.ext hw
  subst v
  rfl

lemma fs_push {y : Outer r (X.coindRam i h) j} (hy : FS y) :
    FS (pushOuter r s i h X y) := by
  change ∀ᶠ v in cofinite, y v = 0 at hy
  change ∀ᶠ w in cofinite, pushOuter r s i h X y w = 0
  filter_upwards [Out.tendsto (L := L) |>.eventually hy] with w hw
  rw [pushOuter, hw, map_zero]

lemma shapiroPlace_locAbs {v : Place K} {w : Place L} (hw : w.below K = v) (j : ℤ) (x) :
    X.shapiroPlace i h r s hw j (locAbs r (X.coindRam i h) v j x) =
      locAbs s X w j (X.shapiroAbs i h j x) :=
  ConcreteCategory.congr_hom (X.loc_shapiroAbs i h r s hw j) x

lemma good_push (x) (hx : Good r (X.coindRam i h) j x) :
    Good s X j (X.shapiroAbs i h j x) := by
  intro w
  have hu := (X.isUnram_coind i h r s (w.below K).prop _).mp (hx (w.below K)) w.val rfl
  rwa [shapiroPlace_locAbs] at hu

lemma realized_push (y) (hy : Realized s X j (pushOuter r s i h X y)) :
    Realized r (X.coindRam i h) j y := by
  obtain ⟨x,hx⟩ := hy
  obtain ⟨z,rfl⟩ := (X.shapiroAbs_bijective i h j).2 x
  refine ⟨z, fun v => (X.isUnram_coind i h r s v.prop _).mpr (fun w hw => ?_)⟩
  let w' : Out L S := ⟨w, notMem_of_below v.prop hw⟩
  rw [map_sub, shapiroPlace_locAbs, ← pushOuter_eq r s i h X (w := w') hw]
  exact hx w'

lemma disc_coind [DiscreteTopology X] : DiscreteTopology (X.coindRam i h) :=
  discrete_coind _ _ X

variable {X}

lemma adm_coind (hx : Admissible S X) : Admissible S (X.coindRam i h) :=
  hx.coind _ _

lemma pushOuter_nat {Y : CRep ℤ (GalS L S)} (f : X ⟶ Y) (j : ℤ) (y) :
    pushOuter r s i h Y (mapOuter r (f.coindRam i h) j y) =
      mapOuter s f j (pushOuter r s i h X y) := by
  funext w
  rw [pushOuter, mapOuter, mapOuter, pushOuter]
  exact ConcreteCategory.congr_hom (shapiroPlace_naturality i h r s f
    (v := (w.below K).place) (w := w.place) rfl j) (y (w.below K))

lemma both_coind (hx : Both s X) : Both r (X.coindRam i h) where
  kill x hg := by
    obtain ⟨Y,_,f,hy,hf,e⟩ := hx.kill _ (good_push r s i h X x hg)
    refine ⟨_, disc_coind i h Y, f.coindRam i h, adm_coind i h hy,
      coind_injective _ _ hf, (Y.shapiroAbs_bijective i h _).1 ?_⟩
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (shapiroAbs_naturality i h f 2) x).trans e
  tuple y hy := by
    obtain ⟨Y,_,f,ha,hf,e⟩ := hx.tuple _ (fs_push r s i h X hy)
    refine ⟨_, disc_coind i h Y, f.coindRam i h, adm_coind i h ha,
      coind_injective _ _ hf, realized_push r s i h Y _ ?_⟩
    rwa [pushOuter_nat]
  onto y hy := realized_push r s i h X y (hx.onto _ (fs_push r s i h X hy))

end Coind

variable (M)

/-- Reduce to roots of unity over varying base fields. Use the
intersection of two open subgroups so as to find the cover and the
embedding from the same extension. -/
lemma both_of_mu
    (hmu : ∀ (L : Type) [Field L] [NumberField L] [Places L] (s : Ref L)
      (n : ℕ) (hn : SupportedOn S n), Both s (muS L n hn))
    [DiscreteTopology M] (hm : Admissible S M) :
    Both r M := by
  have := hm.finite
  have hn := hm.supported
  have hc := muS.isCyclicOf hn K
  obtain ⟨U,ou,hu⟩ := M.exists_embedding_coind (KilledBy.card M) hc
  obtain ⟨V,ov,hv⟩ := M.exists_cover_coind (KilledBy.card M) hc
  obtain ⟨L,_,_,_,_,i,h,e,-⟩ := GalRam.exists_extension (U ⊓ V) (ou.inter ov)
  have o := GalRam.restrict_isOpenEmbedding i h
  obtain ⟨I,_,f,hf⟩ := hu _ o (e.le.trans inf_le_left)
  obtain ⟨J,_,g,hg⟩ := hv _ o (e.le.trans inf_le_right)
  let s : Ref L := Place.prolong
  have := (muS.admissible L _ hn).finite
  let Y := (muS K _ hn).res (GalS.restrict S i)
  let X := Y.coindRam i h
  have hy : Both s Y := Both.iso (muS.restrictIso i hn) (hmu ..)
  have hx : Both r X := both_coind r s i h hy
  have : Finite X :=
    (adm_coind i h (X := Y) (muS.admissible K _ hn)).finite
  have : DiscreteTopology X := disc_coind i h Y
  have hI := both_pi (fun _ : I => X) (fun _ => hx)
  have hJ := both_pi (fun _ : J => X) (fun _ => hx)
  exact ⟨hI.toEff.of_inj f hf, hJ.onto.of_surj g hg⟩

/-!
## Effacement after a field extension

A monic after restriction yields a monic into a coinduced module.
Here are the formulas for the composite with Shapiro.
-/

variable {M}
    {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    (s : Ref L) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (h : FieldUnram K L S) {X : CRep ℤ (GalS L S)}
    (f : M.res (GalS.restrict S i) ⟶ X)

abbrev via : M ⟶ X.coindRam i h :=
  coindLift _ (GalRam.restrict_isOpenEmbedding i h) f

lemma via_one (x) : (via i h f x).1 1 = f x := by
  rw [via, coindLift_apply, map_one, Module.End.one_apply]

lemma via_inj (hf : Function.Injective f) : Function.Injective (via i h f) :=
  fun _ _ e => hf (by rw [← via_one i h, ← via_one i h, e])

lemma via_abs (g : M.absGal.res (GalAbs.restrict i) ⟶ X.absGal)
    (hg : ∀ x, f x = g x) (j : ℤ) :
    (via i h f).absGal.H j ≫ X.shapiroAbs i h j = mapH _ g j := by
  rw [shapiroAbs, shapiroAtH, ← mapH_pre]
  congr 1
  exact CRep.hom_ext fun x => (via_one i h f x).trans (hg x)

lemma via_place {v : Place K} {w : Place L} (hw : w.below K = v)
    {A : CRep ℤ (GalAbs v.Completion)} {B : CRep ℤ (GalAbs w.Completion)}
    (a : M.loc r v ⟶ A) (b : X.loc s w ⟶ B) (g : A.res (localRestrict hw) ⟶ B)
    (hg : ∀ x, b (f (M.absGal.ρ (Ref.translator i r s hw) x)) = g (a x))
    (j : ℤ) :
    ((via i h f).loc r v).H j ≫ X.shapiroPlace i h r s hw j ≫ b.H j =
      a.H j ≫ mapH _ g j := by
  rw [shapiroPlace, shapiroAtH, ← mapH_post, ← mapH_pre, ← mapH_pre]
  congr 1
  exact CRep.hom_ext hg

lemma kill_via [DiscreteTopology X] (hx : Admissible S X) (hf : Function.Injective f)
    (j : ℤ) (x)
    (he : X.shapiroAbs i h j ((via i h f).absGal.H j x) = 0) :
    CanEmbed S M (fun _ g => g.absGal.H j x = 0) :=
  ⟨_, disc_coind i h X, via i h f, adm_coind i h hx, via_inj i h f hf,
    (X.shapiroAbs_bijective i h j).1 (he.trans (map_zero _).symm)⟩

lemma tuple_via [DiscreteTopology X] (hx : Admissible S X) (hf : Function.Injective f)
    (j : ℤ) (y)
    (he : Realized s X j (pushOuter r s i h X (mapOuter r (via i h f) j y))) :
    CanEmbed S M (fun N g => Realized r N j (mapOuter r g j y)) :=
  ⟨_, disc_coind i h X, via i h f, adm_coind i h hx, via_inj i h f hf,
    realized_push r s i h X _ he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh
