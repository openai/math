module

public import OAI.NumberTheory.BirchSwinnertonDyer.Represent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Web.WebCriterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalMaps

/-!
# Detecting covers from arithmetic webs

After rationalizing, if a Web is representable and has constant
finite fiber cardinal, we can construct a single cover that detects
its loop transport, on complex points in all fibers simultaneously.
Use representability for a power to list the whole fiber.

See `exists_frame`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate

namespace BSD.Weight.Spread

variable {A : Type} [CommRing A]

open scoped Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {B D E : QP A}

theorem point_cont {B : Sch A} (p : B.PointMap R) (a : A →+* ℂ) :
    Continuous (p.app a) := (p.param a).continuous_val

variable (W : Web R) (p : B.space.PointMap R)
  {d : D ⟶ B} {a : A →+* ℂ}

/-- This point of the cover detects loop action on the web. -/
def Sees (hd : d.hom.IsEtCover) (x : B.space.pt a)
    (y : d.hom.app a ⁻¹' {x}) : Prop :=
  ∀ γ : Path x x,
    (hd.top a).isCoveringMap.monodromy ⟦γ⟧ y = y ↔
      ∀ z, W.tr (γ.map (point_cont p a)) z = z

/-- A cover that detects at every point. -/
def Watches (hd : d.hom.IsEtCover) : Prop :=
  ∀ (a : A →+* ℂ) (x : B.space.pt a), ∃ y, Sees W p hd x y

variable {W p}

theorem Watches.bc {hd : d.hom.IsEtCover} (h : Watches W p hd) (i : A →+* S) :
    Watches W (QP.paramBC p i) (d := d.bc i) (hd.bc i) :=
  fun a => h (a.comp i)

private theorem fixed_iff {X Y U V : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] [TopologicalSpace V]
    {p : X → Y} {q : U → V} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {f : X → U} {g : Y → V} (hf : Continuous f) (hg : Continuous g)
    (w : ∀ x, q (f x) = g (p x)) {y} (hi : Set.InjOn f (p ⁻¹' {y}))
    (γ : Path y y) (x : p ⁻¹' {y}) (z : q ⁻¹' {g y}) (hz : f x = z) :
    hp.monodromy ⟦γ⟧ x = x ↔ hq.monodromy ⟦γ.map hg⟧ z = z := by
  let φ : p ⁻¹' {y} → q ⁻¹' {g y} :=
    fun v => ⟨f v, (w v).trans (congrArg g v.2)⟩
  have hin : Function.Injective φ :=
    fun v v' h => Subtype.ext (hi v.2 v'.2 (congrArg Subtype.val h))
  have e : φ (hp.monodromy ⟦γ⟧ x) = hq.monodromy ⟦γ.map hg⟧ (φ x) :=
    hp.pathSys_maps hq hg hf w ⟦γ⟧ x
  rw [← hin.eq_iff, e, show φ x = z from Subtype.ext hz]

theorem Sees.of_mono {c : E ⟶ B} (i : E ⟶ D) (w : i ≫ d = c)
    [Mono i.hom.scheme.left]
    {hd : d.hom.IsEtCover} (hc : c.hom.IsEtCover)
    {x : B.space.pt a} {y : d.hom.app a ⁻¹' {x}} (h : Sees W p hd x y)
    (hy : y.1 ∈ Set.range (i.hom.app a)) :
    ∃ z, Sees W p hc x z := by
  subst c
  obtain ⟨z,hz⟩ := hy
  refine ⟨⟨z, (congrArg _ hz).trans y.2⟩, fun γ => ?_⟩
  rw [← h γ]
  exact fixed_iff (hc.top _).isCoveringMap (hd.top _).isCoveringMap (i.hom.continuous_app a) continuous_id (fun _ => rfl)
    (i.hom.app_injective_of_mono _).injOn γ _ y hz

theorem Watches.iso {c : E ⟶ B} (i : E ≅ D) (w : i.hom ≫ d = c)
    {hd : d.hom.IsEtCover} (h : Watches W p hd)
    (hc : c.hom.IsEtCover) : Watches W p hc := by
  intro a x
  obtain ⟨y,hy⟩ := h a x
  exact hy.of_mono i.hom w hc (Sch.isoPt ((QP.toSch _).mapIso i) a |>.surjective y.1)

theorem Watches.of_bc (i : A →+* S) (hs : ∀ a : A →+* ℂ, ∃ b : S →+* ℂ, b.comp i = a)
    {hd : d.hom.IsEtCover}
    (h : Watches W (QP.paramBC p i) (d := d.bc i) (hd.bc i)) : Watches W p hd := by
  intro a
  obtain ⟨b,rfl⟩ := hs a
  exact h b

private theorem arithmetic [IsDomain R] (hr : Ardy R) (h : W.Representable) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (hf : f.IsEtCover),
      ∀ b, ∃ y : hf.web.F b, ∀ γ : Path b b,
        hf.web.tr γ y = y ↔ ∀ z, W.tr γ z = z := by
  obtain ⟨b₀⟩ := hr.nonempty
  have := h.finite b₀
  let I := W.F b₀
  have inv : Ardy.Invariant (fun b => Nonempty (I ≃ W.F b)) :=
    ⟨fun γ => Nonempty.map (fun e => e.trans (W.tr γ)),
      fun r σ τ => Nonempty.map (fun e => e.trans (W.gal r σ τ))⟩
  let V := Web.pi (fun _ : I => W)
  obtain ⟨S,_,f,hf,⟨k⟩⟩ : V.Representable :=
    Web.representable_pi hr (fun _ => h)
  refine ⟨S,_,f,hf, fun b => ?_⟩
  obtain ⟨e⟩ := hr.everywhere inv (x := b₀) ⟨Equiv.refl _⟩ b
  let x : V.F b := e
  refine ⟨k.hom.app b x, fun γ => ?_⟩
  have inj : Function.Injective (k.hom.app b) := (Web.isoApp k b).injective
  rw [← k.hom.tr, inj.eq_iff]
  constructor
  · intro h z
    obtain ⟨j,rfl⟩ := e.surjective z
    exact congrFun h j
  · intro h
    exact funext fun _ => h _

theorem frame_of_representable (p : B.space.PointMap R)
    [IsDomain R] (hr : Ardy R) (h : W.Representable) :
    ∃ (D : QP A) (d : D ⟶ B) (hd : d.hom.IsEtCover), Watches W p hd := by
  obtain ⟨S,_,f,hf,k⟩ := arithmetic hr h
  let X := QP.spec f hf.etale.smooth_ET
  let d := X.projAlong p
  have hd : d.hom.IsEtCover := by
    obtain ⟨h₁,h₂⟩ := (RingHom.isEtCover_iff_spMap f).mp hf
    exact ⟨X.prop_projAlong p _ ((Sch.prop_spec_hom @IsFinite _).mpr h₁),
      X.prop_projAlong p _ ((Sch.prop_spec_hom @Etale _).mpr h₂)⟩
  refine ⟨_,d,hd,fun a x => ?_⟩
  let q : (X.along p).space.PointMap S :=
    { app := fun _ y => y.2.1, naturality := fun _ _ _ => rfl }
  have w (y) : webMap f (q.app a y) = p.app a (d.hom.app a y) := y.2.2
  have inj : Set.InjOn (q.app a) (d.hom.app a ⁻¹' {x}) := by
    rintro ⟨y,u⟩ (rfl : y = x) ⟨z,v⟩ (rfl : z = _) e
    exact congrArg (Sigma.mk _) (Subtype.ext e)
  obtain ⟨z,hz⟩ := k (p.app a x)
  refine ⟨⟨⟨x,z⟩,rfl⟩, fun γ => ?_⟩
  rw [← hz, hf.web_tr]
  exact fixed_iff _ _ (point_cont q a) (point_cont p a) w inj γ _ z rfl

open IsLocalization

private theorem lift_param (r : ℚ →+* A) [Algebra R S] [IsLocalization (denoms R) S]
    (p : B.space.PointMap R) :
    ∃ q : B.space.PointMap S, q.pre (algebraMap R S) = p := by
  have hu {T : Type} [CommRing T] (a : A →+* T) (x) (z : denoms R) :
      IsUnit (p.app a x z) := by
    obtain ⟨_,z,hz,rfl⟩ := z
    have : IsUnit (z : ℚ) := isUnit_iff_ne_zero.mpr
      (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hz))
    change IsUnit (p.app _ x z)
    rw [map_intCast, ← map_intCast (a.comp r)]
    exact this.map _
  refine ⟨⟨fun a x => IsLocalization.lift (hu a x), ?_⟩, ?_⟩
  · intro _ _ _ _ _ _ i w x
    apply ringHom_ext (denoms R)
    rw [RingHom.comp_assoc, lift_comp, lift_comp, p.naturality i w]
  · cases p
    unfold Sch.PointMap.pre
    congr 1
    funext _ _ _ _
    exact lift_comp _

/-- Hypothesis on a web: representable after base change to a
smooth rational algebra. -/
def Arithmetic (W : Web R) : Prop :=
  ∀ {S : Type} [CommRing S] (r : ℚ →+* S), r.Smooth →
    ∀ i, (W.bc i : Web S).Representable

theorem exists_frame [Ground R] (p : B.space.PointMap R)
    (h : Arithmetic W) (r : ℚ →+* A) :
    ∃ (D : QP A) (d : D ⟶ B) (hd : d.hom.IsEtCover), Watches W p hd := by
  obtain ⟨S,_,_,_,s,hs⟩ := Ground.rat (A := R)
  have : IsDomain S :=
    isDomain_of_le_nonZeroDivisors S (M := denoms R) (by
      rintro _ ⟨z,hz,rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero
        (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hz)))
  obtain ⟨q,rfl⟩ := lift_param (S := S) r p
  exact frame_of_representable q (Ardy.mk s hs) (h s hs (algebraMap R S))

end BSD.Weight.Spread

end OAI.NumberTheory.BirchSwinnertonDyer
