module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CodimLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.DNC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full

/-!
# Compatibility of purity with transport

Induction on codimension. The induction step first calibrates
the purity class of affine origin using the codimension one-less
purity of the punctured axis, applied to the winding class on Gm.
Local and deformation arguments then extend to the entire purity
map of any closed pair.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

open Sing Filter

variable {R : Type} [CommRing R] {I : Type*}

/-- A system of (additive) transports on spaces and pairs, with
structure (naturality, long exact sequences, cup module, unit) respected.
In fact a family of transports respecting structure eventually for
each finite diagram. -/
structure Wire (s t : R →+* ℂ) (A : Type) [CommRing A] (l : Filter I) where
  app (X : QP R) (a : I) : (X.B s A).Hom (X.B t A)
  rel {U X : QP R} (j : U ⟶ X) (a : I) : (j.relB s A).Hom (j.relB t A)
  one (X : QP R) : ∀ᶠ a in l, app X a (bOne _ A) = bOne _ A
  natural {X Y : QP R} (f : X ⟶ Y) :
    ∀ᶠ a in l, ∀ y, app X a (f.B s A y) = f.B t A (app Y a y)
  rel_natural {U U' X X' : QP R} {j : U ⟶ X} {j' : U' ⟶ X'}
    {f : X' ⟶ X} {u : U' ⟶ U} (w : j' ≫ f = u ≫ j) :
    ∀ᶠ a in l, ∀ x, rel j' a (relBMap w s A x) = relBMap w t A (rel j a x)
  rel_out {U X : QP R} (j : U ⟶ X) :
    ∀ᶠ a in l, ∀ x, app X a (bRelOut (j.cont s) A x) =
      bRelOut (j.cont t) A (rel j a x)
  rel_in {U X : QP R} (j : U ⟶ X) :
    ∀ᶠ a in l, ∀ x, rel j a (bRelIn (j.cont s) A x) =
      bRelIn (j.cont t) A (app U a x)
  rel_cup {U X : QP R} (j : U ⟶ X) :
    ∀ᶠ a in l, ∀ x y, rel j a (bRelCup (j.cont s) A x y) =
      bRelCup (j.cont t) A (rel j a x) (app X a y)

/-- Scaling of the winding class of Gm (target of the Tate(-1) map). -/
def Wire.Marked {s t : R →+* ℂ} {A : Type} [CommRing A] {l : Filter I}
    (w : Wire s t A l) (m : I → A) : Prop :=
  ∀ᶠ a in l, w.app (gm R) a ((gmMark s).winding A) = m a • (gmMark t).winding A

end BSD.Plate.QP

namespace BSD.Plate.QP
open BSD.Common AlgebraicGeometry CategoryTheory

open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {c : ℕ}

theorem origin_codim_fin (R : Type) [CommRing R] (c : ℕ) :
    ClosedCodim (origin R (Fin c)) c := by
  simpa using origin_codim R (Fin c)

theorem gm_complement (R : Type) [CommRing R] : Complement (gaZero R) (gmIncl R) where
  closed := inferInstance
  opened := inferInstance
  field {k} _ {s} x :=
    (range_gmIncl s x).trans (isUnit_iff_ne_zero.trans
      (not_congr ⟨fun h => ⟨(), h.symm⟩, by rintro ⟨u, rfl⟩; rfl⟩))

/--
In punctured (c+1)-space there is a smooth codimension c copy of Gm,
with complement also the complement of a copy of Ga in the affine space.
-/
theorem punctured_axis {V : QP R} {j : V ⟶ affine R (Fin (c+1))}
    (t : Complement (origin R (Fin (c+1))) j) :
    ∃ (f : gm R ⟶ V) (g : ga R ⟶ affine R (Fin (c+1)))
      (U : QP R) (u : U ⟶ V),
      ClosedCodim f c ∧ ClosedCodim g c ∧ Complement f u ∧ Complement g (u ≫ j) := by
  let g := affineLift (fun (_ : Fin (c+1)) => 𝟙 (ga R))
  have sec : g ≫ affineπ R 0 = 𝟙 _ := rfl
  let π := affineπ R (0 : Fin (c+1))
  have : IsClosedImmersion (g.hom.scheme.left ≫ π.hom.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, ← comp_hom, sec]
    infer_instance
  have : IsClosedImmersion g.hom.scheme.left :=
    IsClosedImmersion.of_comp _ π.hom.scheme.left
  have hg : ClosedCodim g c :=
    .of_dim (ga_dim R) (affine_dim R _) (by simp [add_comm])
  have q : PB (𝟙 _) (gaZero R) (origin R (Fin (c+1))) g :=
    ⟨rfl, fun h _ => h, fun x _ h => ⟨x, rfl, congrFun h 0⟩⟩
  let f := t.map (gm_complement R) q
  have pb : PB (gmIncl R) f g j := (t.map_pb ..).flip
  have := t.opened
  have hf := pb.codim hg
  have := hf.closed
  have s := f.outside_spec
  refine ⟨f, g, _, f.outsideι, hf, hg, s, ⟨hg.closed, ?_, ?_⟩⟩
  · rw [comp_hom, Sch.scheme_comp, Over.comp_left]; infer_instance
  · intro k _ a x
    constructor
    · rintro ⟨z, rfl⟩ h
      exact (s.field _).mp ⟨z, rfl⟩ ((pb.range _).mpr h)
    · intro hx
      obtain ⟨v, rfl⟩ := (t.field x).mpr (by
        rintro ⟨p, rfl⟩
        exact hx ⟨(gaZero R).hom.app _ p, rfl⟩)
      obtain ⟨z, rfl⟩ := (s.field v).mpr (fun h => hx ((pb.range _).mp h))
      exact ⟨z, rfl⟩

open Filter

/-- To check an eventual statement uniformly at all points,
it suffices to check it on each purity chart. -/
theorem ClosedCodim.eventually_all {Y X : QP R} {i : Y ⟶ X} (h : ClosedCodim i c)
    {K : Type} [Field K] {t : R →+* K} {I : Type*} {l : Filter I}
    {P : I → Y.space.pt t → Prop}
    (patch : ∀ {Y' X' : QP R} (p : Y' ⟶ Y) (q : X' ⟶ X) (i' : Y' ⟶ X')
      (f : X' ⟶ affine R (Fin c)), ClosedCodim i' c →
      PB p i' i q → PB Y'.toTrivial i' (origin R _) f →
      ∀ᶠ b in l, ∀ y, P b (p.hom.app t y)) :
    ∀ᶠ b in l, ∀ y, P b y := by
  suffices ∀ᶠ b in l, ∀ y, Y.space.support y ∈ Set.univ → P b y from
    this.mono fun _ g y => g y True.intro
  refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ hy => hy.elim
  · exact fun _ _ e hs => hs.mono fun _ g y hy => g y (e hy)
  · intro _ _ h₁ h₂
    filter_upwards [h₁, h₂] with _ a b y hy using hy.elim (a y) (b y)
  · intro z _
    obtain ⟨_, _, _, y, rfl⟩ := Sch.exists_support_field z
    obtain ⟨_, _, p, q, i', f, op, _, yp, pb, pb'⟩ := h.local_origin y
    have : IsOpenImmersion p.hom.scheme.left := pb.flip.prop _ op
    refine ⟨p.hom.scheme.left.opensRange, mem_nhdsWithin_of_mem_nhds
      (p.hom.scheme.left.opensRange.isOpen.mem_nhds
        ((p.hom.range_app_local y).mp yp)), ?_⟩
    filter_upwards [patch p q i' f (pb.codim h) pb pb'] with b hb z hz
    obtain ⟨w, rfl⟩ := (p.hom.range_app_local z).mpr hz
    exact hb w

open Sing

/-! ## Calibration in affine space

We use only exact sequences; the precise sign is unimportant. -/

/-- Residue of axis Gysin image of a generator generates. -/
theorem calibrate_axis {V : QP ℤ} {j : V ⟶ affine ℤ (Fin (c+1))}
    (t : Complement (origin ℤ _) j) :
    ∃ (f : gm ℤ ⟶ V) (hf : ClosedCodim f c) (z : ℤ), ∀ (s : ℤ →+* ℂ),
      z • (origin_codim_fin ℤ _).residue t s ℤ (hf.gysin s ℤ ((gmMark s).winding ℤ)) =
        bOne _ ℤ := by
  obtain ⟨f, g, U, u, hf, hg, tf, tg⟩ := punctured_axis t
  let s := Int.castRingHom ℂ
  have qa : ((affine ℤ (Fin (c+1))).B s ℤ).Single 0 :=
    Betti_single_contractible _ _
  have qb : ((ga ℤ).B s ℤ).Single 0 := Betti_single_contractible _ _
  have q : (U.B s ℤ).Vanishes (2*c+1) :=
    .of_exact (hg.gysin_les tg s ℤ).right
      (qa.vanishes (by omega)) (qb.vanishes (by omega))
  let h := origin_codim_fin ℤ (c+1)
  obtain ⟨x, dx, hx⟩ := (h.residue t s ℤ).lift_deg (deg_bOne _ _)
    (((h.gysin_les t s ℤ).left _).mp
      (qa.vanishes (by omega) ((h.gysin s ℤ).deg (deg_bOne _ _))))
  have dx : (V.B s ℤ).Deg (2*c+1) x := dx.cast (by omega)
  obtain ⟨y, dy, rfl⟩ := (hf.gysin s ℤ).lift_deg dx
    (((hf.gysin_les tf s ℤ).middle x).mp (q ((u.B s ℤ).deg₀ dx)))
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, y = z • (gmMark s).winding ℤ :=
    ⟨_, ((gmMark s).evalLoop_smul_winding (dy.cast (by omega))).symm⟩
  refine ⟨f, hf, z, fun s' => ?_⟩
  rw [Subsingleton.elim s' s, ← hx, map_zsmul, map_zsmul]

variable (R)

theorem calibrate_succ (c : ℕ) :
    ∃ (V : QP R) (j : V ⟶ affine R (Fin (c+1))) (t : Complement (origin R _) j)
      (f : gm R ⟶ V) (hf : ClosedCodim f c)
      (z : ℤ),
      ∀ (s : R →+* ℂ) (A : Type) [CommRing A],
        z • (origin_codim_fin R _).residue t s A (hf.gysin s A ((gmMark s).winding A)) =
          bOne _ A := by
  let h := origin_codim_fin ℤ (c+1)
  have := h.closed
  have t := (origin ℤ (Fin (c+1))).outside_spec
  obtain ⟨f, hf, z, hz⟩ := calibrate_axis t
  let a := Int.castRingHom R
  refine ⟨_, _, t.bc a, f.bc a, hf.bc a, z, fun s A _ => ?_⟩
  rw [← (gmMark s).bCoeff_winding (Int.castRingHom A)]
  have p := congrArg (bCoeff _ (Int.castRingHom A).toAddMonoidHom) (hz (s.comp a))
  rw [map_zsmul, ClosedCodim.coeff_residue, ClosedCodim.coeff_gysin, bCoeff_bOne] at p
  exact p

theorem calibrate_zero :
    ∃ z : ℤ,
      ∀ (s : R →+* ℂ) (A : Type) [CommRing A],
        (origin_codim_fin R 0).gysin s A (bOne _ A) = z • bOne _ A ∧
        Function.Injective ((origin_codim_fin R 0).gysin s A) := by
  let h := origin_codim_fin ℤ 0
  let s₀ := Int.castRingHom ℂ
  obtain ⟨z, hz⟩ := (bCnst_bijective _ _).surjective
    (h.gysin s₀ ℤ (bOne _ ℤ))
  refine ⟨z, fun s A _ => ⟨?_, ?_⟩⟩
  · let t := s.comp (Int.castRingHom R)
    rw [Subsingleton.elim s₀ t] at hz
    have p : h.gysin t ℤ (bOne _ ℤ) = z • bOne _ ℤ := by
      rw [← hz, bOne, ← map_zsmul]
      simp
    have q := congrArg (bCoeff _ (Int.castRingHom A).toAddMonoidHom) p
    rw [ClosedCodim.coeff_gysin, map_zsmul, bCoeff_bOne, bCoeff_bOne] at q
    exact q
  · let h := origin_codim_fin R 0
    have := h.closed
    have t := (origin R (Fin 0)).outside_spec
    have : IsEmpty ((origin R (Fin 0)).outside.pt s) :=
      ⟨fun x => (t.field _).mp ⟨x, rfl⟩ ⟨(), funext fun i => i.elim0⟩⟩
    exact ((h.gysin_les t s A).bijective_iff.mpr fun _ => Subsingleton.elim ..).injective

end BSD.Plate.QP

namespace BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

open Sing Filter Function

namespace Wire

variable {k : Type} [Field k] {s t : k →+* ℂ} {A : Type} [CommRing A]
  {I : Type*} {l : Filter I} (w : Wire s t A l)
variable {X Y U : QP k} {i : Y ⟶ X} {j : U ⟶ X}
variable {X' Y' U' : QP k} {i' : Y' ⟶ X'} {j' : U' ⟶ X'}
variable {c : ℕ}

section
variable (h : ClosedCodim i c) (d : Complement i j)

/-- Transport on relative cohomology induces another transport on Y
via the purity isomorphism. -/
def shadow (a : I) : (Y.B s A).Hom (Y.B t A) :=
  ((h.purityInv d t A).compose ((w.rel j a).composeLeft (h.purity d s A))).cast (by omega)

theorem purity_shadow (a x) :
    h.purity d t A (w.shadow h d a x) = w.rel j a (h.purity d s A x) :=
  h.purity_inv d t _

theorem shadow_natural (h' : ClosedCodim i' c) (d' : Complement i' j')
    {g : Y' ⟶ Y} {f : X' ⟶ X} (q : PB g i' i f) :
    ∀ᶠ a in l, ∀ x, w.shadow h' d' a (g.B s A x) =
      g.B t A (w.shadow h d a x) := by
  have e := (d.map_comp d' q).symm
  filter_upwards [w.rel_natural e] with a ha x
  apply (h'.purity_bijective d' t A).injective
  rw [purity_shadow, ← h.pull_purity d _ h' d' q e,
    ← h.pull_purity d _ h' d' q e, ha, purity_shadow]

theorem gysin_shadow :
    ∀ᶠ a in l, ∀ x, h.gysin t A (w.shadow h d a x) = w.app X a (h.gysin s A x) := by
  filter_upwards [w.rel_out j] with a ha x
  rw [← h.out_purity d, ← h.out_purity d, purity_shadow, ha]

theorem shadow_residue :
    ∀ᶠ a in l, ∀ x, w.shadow h d a (h.residue d s A x) = h.residue d t A (w.app U a x) := by
  filter_upwards [w.rel_in j] with a ha x
  apply (h.purity_bijective d t A).injective
  rw [purity_shadow, h.purity_residue, h.purity_residue, ha]

theorem shadow_cup :
    ∀ᶠ a in l, ∀ x y, w.shadow h d a (bCup _ _ x (i.B s A y)) =
      bCup _ _ (w.shadow h d a x) (w.app Y a (i.B s A y)) := by
  filter_upwards [w.rel_cup j, w.natural i] with a ha ia x y
  apply (h.purity_bijective d t A).injective
  rw [purity_shadow, ia, h.purity_cup, h.purity_cup, ha, purity_shadow]
end

variable (m : I → A)

/-- The desired scaling of the shadow transport. -/
def Scale (h : ClosedCodim i c) (d : Complement i j) : Prop :=
  ∀ᶠ a in l, ∀ x, w.shadow h d a x = m a ^ c • w.app Y a x

/-- Desired scaling on the unit. -/
def Scale1 (h : ClosedCodim i c) (d : Complement i j) : Prop :=
  ∀ᶠ a in l, w.shadow h d a (bOne _ A) = m a ^ c • bOne _ A

section
variable {w m} {h : ClosedCodim i c} {d : Complement i j}

theorem Scale.gysin (hs : w.Scale m h d) :
    ∀ᶠ a in l, ∀ x, w.app X a (h.gysin s A x) = m a ^ c • h.gysin t A (w.app Y a x) := by
  filter_upwards [hs, w.gysin_shadow h d] with a ha g x
  rw [← g, ha, (h.gysin_linear _ _ A).map_smul]

/-- With a retraction, scaling on the unit suffices. -/
theorem Scale1.scale (hs : w.Scale1 m h d) (r : X ⟶ Y) (hr : i ≫ r = 𝟙 _) :
    w.Scale m h d := by
  filter_upwards [hs, w.shadow_cup h d] with a ha cup x
  specialize cup (bOne _ A) (r.B s A x)
  rw [i.B_leftInverse s A _ hr x, bOne_bCup, ha, ← bCnst_eq_smul,
    bCup_bCnst_left] at cup
  exact cup

variable (h' : ClosedCodim i' c) (d' : Complement i' j')
  {g : Y' ⟶ Y} {f : X' ⟶ X} (q : PB g i' i f)
include q

theorem Scale1.pull (hs : w.Scale1 m h d) : w.Scale1 m h' d' := by
  filter_upwards [hs, w.shadow_natural h d h' d' q] with a ha p
  specialize p (bOne _ A)
  rw [bPull_bOne, ha, (g.B_linear _ _ A).map_smul, bPull_bOne] at p
  exact p

theorem Scale.pull (hs : w.Scale m h d) (hg : Surjective (g.B s A)) :
    w.Scale m h' d' := by
  filter_upwards [hs, w.shadow_natural h d h' d' q, w.natural g] with a ha p t x'
  obtain ⟨x,rfl⟩ := hg x'
  rw [p, ha, t, (g.B_linear _ _ A).map_smul]

variable (h d) {h' d'}

theorem Scale.of_pull (hs : w.Scale m h' d') (hg : Injective (g.B t A)) :
    w.Scale m h d := by
  filter_upwards [hs, w.shadow_natural h d h' d' q, w.natural g] with a ha p n x
  apply hg
  rw [← p, ha, n, (g.B_linear _ _ A).map_smul]
end

/-- The scaling problem at the affine origin. -/
def Start (c : ℕ) : Prop :=
  ∃ (U : QP k) (j : U ⟶ affine k (Fin c)) (d : Complement (origin k _) j),
    w.Scale1 m (origin_codim_fin k c) d

variable {w m}

/-- From scaling at affine origin to scaling on the unit for any pair,
by local pullback squares. -/
theorem Start.loc (b : w.Start m c) (h : ClosedCodim i c) (d : Complement i j) :
    w.Scale1 m h d := by
  have k : ∀ᶠ a in l, ∀ y : Y.pt t,
      bAtPt y (w.shadow h d a (bOne _ A)) = bAtPt y (m a ^ c • bOne _ A) := by
    obtain ⟨_, _, _, s⟩ := b
    apply h.eventually_all
    intro _ _ g _ i' _ h' q q'
    have := h'.closed
    have d' := i'.outside_spec
    filter_upwards [s.pull h' d' q', w.shadow_natural h d h' d' q] with a ha p y
    change bAtPt ((g.pt t) y) _ = bAtPt ((g.pt t) y) _
    rw [← bAtPt_bPull _ (g.cont t), ← bAtPt_bPull _ (g.cont t),
      ← p, bPull_bOne, ha, (g.B_linear _ _ A).map_smul, bPull_bOne]
  filter_upwards [k] with a ha
  exact bAtPt_ext ((w.shadow ..).deg₀ (deg_bOne ..)) ((deg_bOne ..).smul _) ha

/-- From scaling at affine origin to scaling on all classes.
Use deformation to the normal cone to reduce to a closed embedding
with retraction. -/
theorem Start.full (b : w.Start m c) (h : ClosedCodim i c) (d : Complement i j) :
    w.Scale m h d := by
  have : CharZero k := ⟨fun _ _ e => by simpa using congrArg s e⟩
  obtain ⟨_, g, hg, ⟨_,one⟩, _, v, hv, ⟨_,zero⟩, r, hr⟩ := exists_dnc h
  have := hg.closed
  have := hv.closed
  have sc := (b.loc hv v.outside_spec).scale r hr
  have sc' := sc.of_pull hg g.outside_spec zero.flip (B_atZero t A Y).injective
  exact sc'.pull h d one.flip (B_atOne s A Y).surjective

theorem start_zero (w : Wire s t A l) (m : I → A) : w.Start m 0 := by
  obtain ⟨z,hz⟩ := calibrate_zero k
  have h := origin_codim_fin k 0
  have d := (origin k (Fin 0)).outside_spec
  refine ⟨_, _, d, ?_⟩
  filter_upwards [w.gysin_shadow h d, w.one (affine k (Fin 0))] with a g o
  apply (hz t A).2
  rw [g, (hz s A).1, map_zsmul, o, pow_zero, one_smul, (hz t A).1]

theorem Start.succ (hm : w.Marked m) (b : w.Start m c) : w.Start m (c+1) := by
  obtain ⟨V, j, d, f, hf, z, hz⟩ := calibrate_succ k c
  have h := origin_codim_fin k (c+1)
  have := hf.closed
  refine ⟨V, j, d, ?_⟩
  filter_upwards [(b.full hf f.outside_spec).gysin, w.shadow_residue h d, hm]
    with a g r tate
  rw [← hz s, ← hz t, map_zsmul, r, g, tate,
    (hf.gysin_linear _ _ A).map_smul, ← mul_smul,
    (h.residue_linear _ _ _ A).map_smul, pow_succ, smul_comm z]

theorem start_all (hm : w.Marked m) : w.Start m c := by
  induction c with
  | zero => exact w.start_zero m
  | succ _ b => exact b.succ hm

theorem Marked.purity (hm : w.Marked m) (h : ClosedCodim i c) (d : Complement i j) :
    ∀ᶠ a in l, ∀ x, w.rel j a (h.purity d s A x) =
      m a ^ c • h.purity d t A (w.app Y a x) := by
  filter_upwards [(start_all hm).full h d] with a ha x
  rw [← purity_shadow, ha, (h.purity_linear _ _ _ A).map_smul]

theorem Marked.gysin (hm : w.Marked m) (h : ClosedCodim i c) :
    ∀ᶠ a in l, ∀ x, w.app X a (h.gysin s A x) =
      m a ^ c • h.gysin t A (w.app Y a x) := by
  have := h.closed
  exact ((start_all hm).full h i.outside_spec).gysin

/-- Over an algebraically closed field: trace scales, if transport
is also semilinear (just for the point suffices). -/
theorem Marked.trace [IsAlgClosed k] (hm : w.Marked m) (σ : I → (A →+* A))
    (hs : ∀ᶠ a in l, (w.app (trivial k) a).Semilinear (σ a))
    (p : X.Proj) (h : X.Dim c) :
    ∀ᶠ a in l, ∀ x, X.trace p t A (w.app X a x) =
      m a ^ c * σ a (X.trace p s A x) := by
  have lc := X.pointClass_lc s A
  have step : ∀ᶠ a in l, ∀ v ∈ Set.range (X.pointClass s (M := A)), ∀ b,
      X.trace p t A (w.app X a (v b)) = m a ^ c * σ a b := by
    apply (eventually_all_finite lc.range_finite).mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := X.space.component_contains_point s x
    let i := QP.const (trivial k) y
    have e : X.pointClass s (M := A) x = X.pointClass s (i.pt s ()) :=
      lc.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent hy
    filter_upwards [hm.gysin (point_codim h i), hs, w.one (trivial k)] with a g ha o b
    rw [e, ← X.gysin_point h, g, bCnst_eq_smul, ha.map_smul, o, ← bCnst_eq_smul, map_smul,
      X.trace_gysin_point p h, smul_eq_mul]
  filter_upwards [step] with a ha x
  rw [← X.trace_part p h t, DG.Hom.part_apply₀, ← X.trace_part p h s]
  exact X.top_induction p h s
    (P := fun y => X.trace p t A (w.app X a y) = m a ^ c * σ a (X.trace p s A y))
    (by simp)
    (fun y b => by rw [ha _ (Set.mem_range_self y), X.trace_pointClass p h])
    (fun y z hy hz => by rw [map_add, map_add, hy, hz, map_add, map_add, mul_add])
    (DG.deg_part ..)

end Wire
end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
