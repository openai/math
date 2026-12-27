module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Above
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles

open BSD.Common CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] {P : Profile R} {X Y Z : Sch R}

theorem exists_spark (p : X.scheme.left) : ∃ (s : Spark R) (x : X.pt s.ι), X.support x = p := by
  obtain ⟨K, _, f, x, hx⟩ := Sch.exists_support_field p
  exact ⟨Spark.closure f, X.map (algebraMap K (AlgebraicClosure K)) rfl x,
    (Sch.support_map _ _ _).trans hx⟩

variable {s t : Spark R}

open IsLocalRing in
theorem transfer (D : ∀ s : Spark R, X.pt s.ι → Prop)
    (hd : ∀ (s t) (i : s.K →+* t.K) (h : i.comp s.ι = t.ι) (x : X.pt s.ι),
      D t (X.map i h x) ↔ D s x)
    {x : X.pt s.ι} {y : X.pt t.ι} (e : X.support x = X.support y) : D s x ↔ D t y := by
  let p := X.support y
  let K := ResidueField (X.stalk p)
  let j := (algebraMap K (AlgebraicClosure K)).comp (residue (X.stalk p))
  let a : Spark R := ⟨AlgebraicClosure K, j.comp (algebraMap R _)⟩
  have h (b : Spark R) (z : X.pt b.ι) (hz : X.support z = p) :
      D b z ↔ D a (X.map j rfl (X.localPt p)) := by
    obtain ⟨i, hi, hi', hi''⟩ := Sch.exists_map_localPt_of_eq hz
    let : Algebra K b.K := (ResidueField.lift i).toAlgebra
    have : Module.IsTorsionFree K b.K := DivisionSemiring.to_moduleIsTorsionFree
    let k : AlgebraicClosure K →ₐ[K] b.K := IsAlgClosed.lift
    have hk : k.toRingHom.comp j = i := by
      ext r
      exact (k.commutes _).trans (ResidueField.lift_residue_apply i r)
    have hk' : k.toRingHom.comp a.ι = b.ι := by
      change k.toRingHom.comp (j.comp _) = _
      rwa [← RingHom.comp_assoc, hk]
    rw [← hd a b _ hk', X.map_map_eq (hij := hi) hk, hi']
  exact (h s x e).trans (h t y rfl).symm

theorem transfer_range (m : Mark P X) (c : Chart P)
    {x : X.pt s.ι} {y : X.pt t.ι} (e : X.support x = X.support y) :
    m.app s x ∈ Set.range (c.mark.app s) ↔ m.app t y ∈ Set.range (c.mark.app t) := by
  refine transfer (fun s x => m.app s x ∈ Set.range (c.mark.app s)) ?_ e
  intro s t i h z
  rw [m.natural]
  refine ⟨c.reflect i h _, ?_⟩
  rintro ⟨w, hw⟩
  rw [← hw, ← c.mark.natural]
  exact Set.mem_range_self _

theorem transfer_eq (m n : Mark P X)
    {x : X.pt s.ι} {y : X.pt t.ι} (e : X.support x = X.support y) :
    m.app s x = n.app s x ↔ m.app t y = n.app t y := by
  refine transfer (fun s x => m.app s x = n.app s x) ?_ e
  intro s t i h z
  rw [m.natural, n.natural, (P.injective i h).eq_iff]

section

variable {A : Type} [CommRing A] [IsLocalRing A] {a : R →+* A}
    (m : Mark P X) (x : X.pt a) (i : A →+* s.K) (h : i.comp a = s.ι)

/-- If marks agree generically, they agree at the support. -/
theorem eq_here (n : Mark P X)
    (hx : m.app s (X.map i h x) = n.app s (X.map i h x))
    (y : X.pt t.ι) (hy : X.support y = X.support x) :
    m.app t y = n.app t y := by
  obtain ⟨v⟩ : Nonempty (Above i) := inferInstance
  apply (transfer_eq (s := (v.place h).special) m n ((v.support h x).trans hy.symm)).mp
  rw [← m.specialize, ← n.specialize, v.generic]
  exact congrArg (P.sp (v.place h)) hx

/-- If the mark is in a chart at the support, we get a chart point
for the generic mark, integral at every test place. -/
theorem exists_integral (c : Chart P)
    (y : X.pt t.ι) (hy : X.support y = X.support x)
    (hr : m.app t y ∈ Set.range (c.mark.app t)) :
    ∃ z : c.X.pt s.ι, c.mark.app s z = m.app s (X.map i h x) ∧
      ∀ (v : Above i) (f : c.X.Func), c.X.eval z f ∈ v.O := by
  have hal (v : Above i) :
      ∃ w : c.X.pt (v.place h).ι,
        c.mark.app s (c.X.map _ (v.place h).generic w) = m.app s (X.map i h x) := by
    apply c.lift (v.place h)
    rw [← v.generic h x]
    have hh := m.specialize (v.place h) (X.map v.j rfl x)
    have out := (transfer_range (s := (v.place h).special) m c
      ((v.support h x).trans hy.symm)).mpr hr
    rw [← hh] at out; exact out
  obtain ⟨v⟩ : Nonempty (Above i) := inferInstance
  obtain ⟨w, hw⟩ := hal v
  refine ⟨_, hw, ?_⟩
  intro v' f
  obtain ⟨w', hw'⟩ := hal v'
  rw [c.injective s (hw.trans hw'.symm), Sch.eval_map_apply]
  exact (c.X.eval w' f).property

end

section

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

theorem fixed_of_match {a : R →+* A} (m : Mark P X) (x : X.pt a)
    (i : A →+* s.K) (h : i.comp a = s.ι) (c : Chart P)
    (z : c.X.pt s.ι) (hz : c.mark.app s z = m.app s (X.map i h x))
    (f : c.X.Func) (σ : s.K →+* s.K) (hσ : σ.comp i = i) :
    σ (c.X.eval z f) = c.X.eval z f := by
  have hs : σ.comp s.ι = s.ι := by rw [← h, ← RingHom.comp_assoc, hσ]
  have : c.X.map σ hs z = z := by
    apply c.injective s
    rw [c.mark.natural, hz, ← m.natural, X.map_map_eq (hij := h) hσ]
  rw [← Sch.eval_map_apply σ hs, this]

/-- Given a point over a normal local domain of generic characteristic zero,
if at its support the mark is in a chart,
we get a chart point over the same ring, matching at the geometric generic point. -/
theorem exists_normal [IsLocalRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsFractionRing A K] [Algebra K s.K] [IsGalois K s.K]
    {a : R →+* A} (m : Mark P X) (x : X.pt a) (i : A →+* s.K)
    (h : i.comp a = s.ι) (hi : i = (algebraMap K s.K).comp (algebraMap A K))
    (c : Chart P) (y : X.pt t.ι) (hy : X.support y = X.support x)
    (hr : m.app t y ∈ Set.range (c.mark.app t)) :
    ∃ z : c.X.pt a, c.mark.app s (c.X.map i h z) = m.app s (X.map i h x) := by
  subst i
  obtain ⟨z, hz, hint⟩ := exists_integral m x _ h c y hy hr
  obtain ⟨z, rfl⟩ := lift_affine (i := (algebraMap K s.K).comp (algebraMap A K))
    ((algebraMap K s.K).injective.comp (IsFractionRing.injective A K))
    h z (fun f => by
      obtain ⟨w, hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (c.X.eval z f)).mpr
        fun σ => fixed_of_match m x _ h c z hz f (σ : s.K →+* s.K)
          (RingHom.ext fun _ => σ.commutes _)
      obtain ⟨r, rfl⟩ := Above.normal (algebraMap K s.K) w fun v => hw.symm ▸ hint v f
      exact ⟨r, hw⟩)
  exact ⟨z, hz⟩

end

section

variable [AlgebraicGeometry.IsIntegral X.scheme.left] [Algebra X.ff s.K]
variable (h : (algebraMap X.ff s.K).comp (algebraMap R X.ff) = s.ι)

include h

theorem stalk_tri (p : X.scheme.left) :
    ((algebraMap X.ff s.K).comp (algebraMap (X.stalk p) X.ff)).comp
      (algebraMap R _) = s.ι := by
  rwa [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]

theorem stalk_map (p : X.scheme.left) :
    X.map _ (stalk_tri h p) (X.localPt p) = X.map _ h X.eta := by
  rw [← X.map_stalkFF p]
  exact (X.map_map _ _ _ _ _).symm

/-- Two marks on an open of X agreeing on one geometric generic point
agree everywhere. Here that point is given via a stalk. -/
theorem eq_open (U : X.OpenSub) (m n : Mark P U.obj)
    (p : X.scheme.left) (hp : U.contains (X.localPt p))
    (he : m.app s (U.obj.map _ (stalk_tri h p) ⟨_, hp⟩) =
      n.app s (U.obj.map _ (stalk_tri h p) ⟨_, hp⟩))
    (y : U.obj.pt t.ι) : m.app t y = n.app t y := by
  let q := X.support y.val
  have hq : U.contains (X.localPt q) := U.contains_localPt.mpr ((U.contains_local _).mp y.property)
  have hh : U.obj.map _ (stalk_tri h q) ⟨_, hq⟩ =
      U.obj.map _ (stalk_tri h p) ⟨_, hp⟩ :=
    Subtype.ext ((stalk_map h q).trans (stalk_map h p).symm)
  apply eq_here m ⟨_, hq⟩ _ (stalk_tri h q) n (by rwa [hh])
  apply U.ι.scheme.left.isOpenEmbedding.injective
  rw [← Sch.support_app, ← Sch.support_app]
  exact (X.support_localPt q).symm

theorem spread [IsGalois X.ff s.K]
    (normal : ∀ p : X.scheme.left, IsIntegrallyClosed (X.stalk p))
    (m : Mark P X) (c : Chart P) (y : X.pt t.ι)
    (hr : m.app t y ∈ Set.range (c.mark.app t)) :
    ∃ (U : X.OpenSub) (_ : U.contains y) (u : U.obj ⟶ c.X),
      Realizes (m.pull U.ι) c.mark u := by
  let p := X.support y
  obtain ⟨z, hz⟩ := exists_normal (K := X.ff) m (X.localPt p) _ (stalk_tri h p) rfl
    c y (X.support_localPt p).symm hr
  obtain ⟨U, hp, u, hu, -⟩ :=
    Sch.extend_localPt (Sch.Rat.base X) (Sch.Rat.base c.X) z rfl
  refine ⟨U, (U.contains_local y).mpr (U.contains_localPt.mp hp), u, fun t' =>
    eq_open h U (c.mark.pull u) (m.pull U.ι) p hp ?_⟩
  rw [Mark.pull_app, u.naturality,
    show u.app _ ⟨_, hp⟩ = z from hu]
  exact hz

end

theorem smooth_open [Smooth Y.scheme.hom] (i : X ⟶ Y)
    [IsOpenImmersion i.scheme.left] : Smooth X.scheme.hom := by
  rw [← Over.w i.scheme]
  infer_instance

variable [Smooth X.scheme.hom] [IsDomain R]

theorem ffCharZero [CharZero R] [AlgebraicGeometry.IsIntegral X.scheme.left] :
    CharZero X.ff := by
  obtain ⟨c, _⟩ := X.exists_affChart_nontrivial
  let := c.a.toAlgebra
  have : Module.Flat R c.S := c.smooth.flat
  exact (RingHom.charZero_iff c.toFF_injective).mp
    ((RingHom.charZero_iff (FaithfulSMul.algebraMap_injective R c.S)).mp inferInstance)

variable [IsNoetherianRing R] [UniqueFactorizationMonoid R]

theorem exists_open_integral (x : X.pt s.ι) :
    ∃ (W : Sch R) (i : W ⟶ X),
      IsOpenImmersion i.scheme.left ∧ AlgebraicGeometry.IsIntegral W.scheme.left ∧
      x ∈ Set.range (i.app s.ι) := by
  obtain ⟨A, _, p, ho, ⟨q, hq⟩, _, _⟩ := SmoothIntegral.normalChart X.scheme.hom (X.support x)
  obtain ⟨f, y, rfl⟩ := Sch.exists_probe p
  have := (Sch.prop_probe_iff (@IsOpenImmersion) y).mp ho
  refine ⟨_, X.ofPt y, this, ?_, ((X.ofPt y).range_app_local x).mpr ?_⟩
  · let g := (Sch.spec f).probe (Sch.specId f)
    have : Nonempty (Sch.spec f).scheme.left := ⟨g q⟩
    exact isIntegral_of_isOpenImmersion (inv g)
  · rw [← hq]
    rw [← Sch.probe_ofPt]
    exact ⟨_, rfl⟩

variable [CharZero R]

/-- Local realization near any geometric point landing in the chart. -/
theorem local_realization (m : Mark P X) (c : Chart P) (x : X.pt s.ι)
    (hx : m.app s x ∈ Set.range (c.mark.app s)) :
    ∃ (W : Sch R) (i : W ⟶ X), IsOpenImmersion i.scheme.left ∧
      x ∈ Set.range (i.app s.ι) ∧ ∃ u, Realizes (m.pull i) c.mark u := by
  obtain ⟨W, i, _, _, x, rfl⟩ := exists_open_integral x
  have := smooth_open i
  have : CharZero W.ff := ffCharZero
  let g := Spark.closure (algebraMap R W.ff)
  let : Algebra W.ff g.K := show (Algebra W.ff (AlgebraicClosure W.ff)) from inferInstance
  have : IsGalois W.ff g.K := show (IsGalois W.ff (AlgebraicClosure W.ff)) from inferInstance
  obtain ⟨U, h, u, hu⟩ := spread (s := g) rfl
    (fun _ => (SmoothIntegral.normal_stalk W.scheme.hom _).2)
    (m.pull i) c x hx
  refine ⟨U.obj, U.ι ≫ i, ?_, ⟨⟨x, h⟩, rfl⟩, u, hu⟩
  rw [Sch.scheme_comp, Over.comp_left]
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles
