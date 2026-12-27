module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Thews
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Et
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale
import OAI.NumberTheory.BirchSwinnertonDyer.Top
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Finite étale division

We describe the cover of the modular curve dividing a marking,
its relation to full level, and unit distribution.

Finite étale covers, realizing stencil factors with the family's
abscissa differences after raising level, and descent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter _root_.Topology Topology AlgebraicGeometry
open BSD.Common BSD.Plate
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Garden

open Edge Polar Y Y.Bracer

lemma cover_criterion {K : Type} [Field K] {X Y : QP K} (r : K →+* ℂ)
    (f : X ⟶ Y) (hp : IsProperMap (f.hom.app r))
    (hf : ∀ x, ∃ g, (X.scene r).toStage.LocalIso (Y.scene r).toStage (f.hom.app r) g x) :
    f.IsEtCover := by
  have h : Etale f.hom.scheme.left := by
    refine Sch.descend_left @Etale (ff_field r) _ ((f.bc r).hom.etale_iff_tangent_ac.mpr ?_)
    intro x
    have g := (hf x).choose_spec.bijective
    erw [f.hom.D_app] at g
    exact g
  have := (X.scene r).t2
  exact .of_etale_top h (.of_proper hp (f.hom.isLocalHomeomorph_app r))

variable {D L : ℕ} [Tall D] [Tall L]

lemma down_cover (d : D ∣ L) (t) : (down d t).IsEtCover :=
  cover_criterion _ _ (proper_down d (algebraMap ℚ ℂ) t) (local_down d _)

lemma times_cover (D t N : ℕ) [Tall D] [NeZero N] : (times D t N).IsEtCover :=
  cover_criterion _ _ (proper_times D t N (algebraMap ℚ ℂ)) (local_times _ N)

private lemma descend {X Y Z : QP ℚ} (r : ℚ →+* ℂ)
    (f : X ⟶ Y) (hf : f.IsEtCover) (hs : Function.Surjective (f.hom.app r))
    (g : X ⟶ Z) (hg : ∀ x y, f.hom.app r x = f.hom.app r y → g.hom.app r x = g.hom.app r y) :
    ∃ v, f ≫ v = g := by
  have hs' : Surjective f.hom.scheme.left := by
    apply Sch.descend_left @Surjective (ff_field r) _
    change Surjective (f.bc r).hom.scheme.left
    have := (hf.bc r).finite
    constructor
    intro z
    apply closure_minimal _ ((f.bc r).hom.scheme.left.isClosedMap.isClosed_range)
      ((Sch.dense_support (X := (Y.bc r).space)) z)
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (show Function.Surjective ((f.bc r).hom.app (.id ℂ)) from hs) y
    exact ⟨_,(Sch.support_app (f.bc r).hom x).symm⟩
  have := hf.smooth
  let s := hf.fiberSmooth f
  have t := QP.fiberSquare s
  have eq : QP.fiberFst s ≫ g = QP.fiberSnd s ≫ g :=
    ext_pt r fun z => hg _ _ ((t.top r).w z)
  obtain ⟨v,e⟩ := Sch.FpqcEpi.desc (Sch.fpqcEpi_smooth f.hom) g.hom (fun j x y e => by
    obtain ⟨z,rfl,rfl⟩ := t.lift x y e
    exact congrArg (fun u => u.hom.app j z) eq)
  exact ⟨⟨v⟩,QP.hom_ext e⟩

variable {c : ℕ}

variable (r : ℚ →+* ℂ) {U : QP ℚ}

private def clear (c : ℕ) (f : U ⟶ vine D 1) : Prop :=
  ∀ y, ∃ M z x, 0 < z.im ∧ c • x ≠ 0 ∧ f.hom.app r y = ch r M z (fun _ => x)

private lemma sprig_alg (hc : c.Coprime 6) (h : Fold D c)
    (f : U ⟶ vine D 1) (hf : clear r c f) :
    ∃ u : U ⟶ QP.gm ℚ, ∀ y M (z : ℂ) x, 0 < z.im → c • x ≠ 0 →
      f.hom.app r y = ch r M z (fun _ => x) →
      gmval (u.hom.app r y) = sprig z (spot M h) x := by
  let g (a : Tile D) : U ⟶ vine D 1 :=
    f ≫ linear (fun _ _ => 1) (fun _ => a)
  have eg a y M (z : ℂ) x (hz : 0 < z.im) (e : f.hom.app r y = ch r M z (fun _ => x)) :
      (g a).hom.app r y = ch r M z (fun _ => x + spot M a) := by
    rw [show g _ = _ from rfl, QP.comp_hom,Sch.comp_app,e,linear_ch _ _ _ _ hz]
    simp
  have hp (M : Label D) : c • spot M h = 0 := by rw [← map_nsmul,h.2.1,map_zero]
  have hn (M : Label D) : spot M h ≠ 0 := (map_ne_zero_iff _ (spot_injective M)).mpr h.2.2
  have hh := low_double hc h.2.1 h.2.2
  obtain ⟨u,hu⟩ := alg_W hh r (g h) (fun y => by
    obtain ⟨M,z,x,hz,hx,e⟩ := hf y
    exact ⟨M,z,_,hz,low_ord1 (hp M) hx,eg _ _ _ _ _ hz e⟩)
  obtain ⟨v,hv⟩ := alg_W hh r (g (h+h)) (fun y => by
    obtain ⟨M,z,x,hz,hx,e⟩ := hf y
    refine ⟨M,z,_,hz,?_,eg _ _ _ _ _ hz e⟩
    rw [map_add]
    exact low_ord2 (hp M) hx)
  let w : U.space ⟶ (GS.Gm ℚ).space :=
    { app := fun {S} _ r x => (show Sˣ from u.hom.app r x) / (show Sˣ from v.hom.app r x)
      naturality := by
        intro S T _ _ r s i hi x
        rw [u.hom.naturality i hi,v.hom.naturality i hi]
        exact ((Units.map i.toMonoidHom).map_div ..).symm }
  refine ⟨⟨w⟩,fun y M z x hz hx e => ?_⟩
  obtain ⟨b,hb,eq⟩ := frame_compare hz (low_double hc (hp M) (hn M)) (frame_W hh M)
  have eu := eg h y M z x hz e
  have ev := eg (h+h) y M z x hz e
  rw [map_add] at ev
  have a := low_ord1 (hp M) hx
  have d := low_ord2 (hp M) hx
  refine (Units.val_div_eq_div_val (α := ℂ) (u.hom.app r y) (v.hom.app r y)).trans ?_
  change gmval _ / gmval _ = _
  rw [hu y _ _ _ hz (ord_eq_zero.mp a).1 eu,
      hv y _ _ _ hz (ord_eq_zero.mp d).1 ev,
      eq _ a,eq _ d,mul_div_mul_left _ _ hb]
  rfl

private def IsThere (c : ℕ) (f : U ⟶ vine D 1) : Prop :=
  ∃ u : U ⟶ QP.gm ℚ, ∀ y M (z : ℂ) x, 0 < z.im → c • x ≠ 0 →
    f.hom.app r y = ch r M z (fun _ => x) →
    gmval (u.hom.app r y) = thetaAt c z x

private lemma upper (hc : c.Coprime 6) (hd : c ∣ D)
    (f : U ⟶ vine D 1) (hf : clear r c f) : IsThere r c f := by
  let := Fintype.ofFinite (Fold D c)
  choose u hu using fun h => sprig_alg r hc h f hf
  let v : U.space ⟶ (GS.Gm ℚ).space :=
    { app := fun {S} _ r y => show Sˣ from ∏ h, ((u h).hom.app r y : Sˣ)
      naturality := by
        intro S T _ _ r s i hi y
        simp_rw [fun h => (u h).hom.naturality i hi]
        exact (map_prod (Units.map i.toMonoidHom) ..).symm }
  refine ⟨⟨v⟩,fun y M z x hz hx e => ?_⟩
  rw [thetaAt, ← finprod_comp_equiv (Equiv.ofBijective _ (Fold.pt_bijective hd M)),
    finprod_eq_prod_of_fintype]
  exact (Units.coe_prod (fun h => ((u h).hom.app r y : ℂˣ)) Finset.univ).trans
    (Finset.prod_congr rfl fun h _ => hu h y _ _ _ hz hx e)

private lemma lower (hc : c.Coprime 6) (d : D ∣ L) (hd : c ∣ L)
    (f : U ⟶ vine D 1) (hf : clear r c f) : IsThere r c f := by
  let s := (down_cover d 1).fiberSmooth f
  let m := QP.fiberSnd s
  let g := QP.fiberFst s
  have pb := (QP.fiberSquare s).top r
  have hs : Function.Surjective (m.hom.app r) := by
    intro y
    obtain ⟨p,e⟩ := down_surjective d r 1 (f.hom.app r y)
    obtain ⟨z,-,eq⟩ := pb.exists_lift p y e
    exact ⟨z,eq⟩
  have raise y M (z : ℂ) (x : Tor) (hz : 0 < z.im)
      (e : f.hom.app r (m.hom.app r y) = ch r M z (fun _ => x)) :
      ∃ N, g.hom.app r y = ch r N z (fun _ => x) := by
    obtain ⟨N,-,eq⟩ := (down_fiber d r M hz _ _).mp ((pb.w y).trans e)
    exact ⟨N,eq.symm⟩
  obtain ⟨u,hu⟩ := upper r hc hd g (fun y => by
    obtain ⟨M,z,x,hz,hx,e⟩ := hf (m.hom.app r y)
    obtain ⟨N,en⟩ := raise _ _ _ _ hz e
    exact ⟨N,z,x,hz,hx,en⟩)
  have ev y M (z : ℂ) (x : Tor) (hz : 0 < z.im) (hx : c • x ≠ 0)
      (e : f.hom.app r (m.hom.app r y) = ch r M z (fun _ => x)) :
      gmval (u.hom.app r y) = thetaAt c z x := by
    obtain ⟨N,en⟩ := raise _ _ _ _ hz e
    exact hu y N z x hz hx en
  obtain ⟨v,e⟩ := descend r m ((down_cover d 1).fiberSnd f) hs u (fun y y' e => by
    obtain ⟨M,z,x,hz,hx,eq⟩ := hf (m.hom.app r y)
    exact Units.ext ((ev _ _ _ _ hz hx eq).trans (ev y' M z x hz hx (by rwa [← e])).symm))
  refine ⟨v,fun y M z x hz hx eq => ?_⟩
  obtain ⟨y,rfl⟩ := hs y
  rw [← e] at ev
  exact ev y M z x hz hx eq

/-- Pull back theta to an algebraic unit. -/
lemma theta_alg (hc : c.Coprime 6) (f : U ⟶ vine D 1)
    (hf : ∀ y, ∃ M z x, 0 < z.im ∧ c • x ≠ 0 ∧
      f.hom.app r y = ch r M z (fun _ => x)) :
    ∃ u : U ⟶ QP.gm ℚ, ∀ y M (z : ℂ) x, 0 < z.im → c • x ≠ 0 →
      f.hom.app r y = ch r M z (fun _ => x) →
      gmval (u.hom.app r y) = thetaAt c z x := by
  have := six_neZero hc
  have := Tall.of_dvd (dvd_mul_right D c)
  exact lower r hc (dvd_mul_right D c) (dvd_mul_left _ _) f hf

end BSD.P6.Esis.Garden

namespace BSD.P6.Esis.Garden

open Edge Polar

variable {D L c : ℕ} [Tall D] [Tall L]

lemma exists_unit (c : ℕ) (P : Tile D) :
    ∃ u : vine D 0 ⟶ QP.gm ℚ, c.Coprime 6 → c • P ≠ 0 →
      ∀ r M (z : ℂ), 0 < z.im →
        gmval (u.hom.app r (rootPt r M z)) = thetaAt c z (spot M P) := by
  by_cases h : c.Coprime 6 ∧ c • P ≠ 0
  swap
  · exact ⟨(vine D 0).toTrivial ≫ QP.gmOne ℚ, fun a b => (h ⟨a,b⟩).elim⟩
  let s := algebraMap ℚ ℂ
  obtain ⟨u,hu⟩ := theta_alg s h.1 (sectionOf (fun _ => P)) (fun y => by
    obtain ⟨M,z,hz,rfl⟩ := onto_rootPt s y
    exact ⟨M,z,_,hz,nsmul_spot_ne h.2 M,sectionOf_rootPt _ _ _ hz⟩)
  refine ⟨u,fun _ _ r M z hz => ?_⟩
  obtain rfl : r = s := Subsingleton.elim ..
  exact hu _ M z _ hz (nsmul_spot_ne h.2 M) (sectionOf_rootPt _ _ _ hz)

/-- Unit at a marking. -/
def unit (c : ℕ) (P : Tile D) :=
  (exists_unit c P).choose

lemma unit_rootPt {P : Tile D} (hc : c.Coprime 6) (hp : c • P ≠ 0)
    (r) (M) {z : ℂ} (hz : 0 < z.im) :
    gmval ((unit c P).hom.app r (rootPt r M z)) = thetaAt c z (spot M P) :=
  (exists_unit c P).choose_spec hc hp r M z hz

variable (N : ℕ) [NeZero N] (P : Tile D)

lemma shadeSmooth :
    QP.FiberSmooth (times D 1 N) (sectionOf (fun _ => P)) :=
  (times_cover D 1 N).fiberSmooth _

/-- Cover adjoining an N-division of P. -/
def shade : QP ℚ := QP.fiberProd _ _ (shadeSmooth N P)

/-- The division point itself. -/
def shadeKey : shade N P ⟶ vine D 1 :=
  QP.fiberFst (shadeSmooth N P)

def shadeMap : shade N P ⟶ vine D 0 :=
  QP.fiberSnd (shadeSmooth N P)

lemma shadePB :
    QP.PB (shadeKey N P) (shadeMap N P) (times D 1 N) (sectionOf (fun _ => P)) :=
  QP.fiberSquare _

lemma shadeKey_foot : shadeKey N P ≫ foot D 1 = shadeMap N P := by
  rw [← times_foot D 1 N, ← Category.assoc,(shadePB N P).comm, Category.assoc,
    sectionOf_foot, Category.comp_id]

lemma shade_cover : (shadeMap N P).IsEtCover :=
  (times_cover D 1 N).pull (shadePB N P)

instance sectionOf_closed {t} (P : Fin t → Tile D) :
    IsClosedImmersion (sectionOf P).hom.scheme.left := by
  have h : IsClosedImmersion ((sectionOf P).hom.scheme.left ≫ (foot D t).hom.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, ← QP.comp_hom, sectionOf_foot]
    infer_instance
  exact .of_comp _ (foot D t).hom.scheme.left

instance shadeKey_closed : IsClosedImmersion (shadeKey N P).hom.scheme.left :=
  (shadePB N P).flip.prop _ (sectionOf_closed _)

variable {N P} (r : ℚ →+* ℂ)

lemma exists_shadePt (M) (z : ℂ) (x : Tor) (hx : N • x = spot M P) :
    ∃ y, 0 < z.im → (shadeKey N P).hom.app r y = ch r M z (fun _ => x) := by
  obtain ⟨w,hw,he⟩ : ∃ w : ℂ, 0 < w.im ∧ (0 < z.im → w = z) :=
    if h : 0 < z.im then ⟨z,h,fun _ => rfl⟩ else ⟨Complex.I,by simp,fun a => (h a).elim⟩
  obtain ⟨y,e,_⟩ := (shadePB N P).top r |>.exists_lift
    (ch r M w (fun _ => x)) (rootPt r M w) (by
      rw [times_ch _ _ _ hw, sectionOf_rootPt _ _ _ hw]
      exact congrArg _ (funext fun _ => hx))
  exact ⟨y,fun hz => by rw [← he hz]; exact e⟩

/-- Cover point specified on the chart. -/
def shadePt (M) (z : ℂ) (x : Tor) (hx : N • x = spot M P) :
    (shade N P).space.pt r :=
  (exists_shadePt r M z x hx).choose

lemma shadePt_ch (M) {z : ℂ} (hz : 0 < z.im) (x : Tor) (hx : N • x = spot M P) :
    (shadeKey N P).hom.app r (shadePt r M z x hx) = ch r M z (fun _ => x) :=
  (exists_shadePt r M z x hx).choose_spec hz

lemma map_shadePt (M) {z : ℂ} (hz : 0 < z.im) (x : Tor) (hx : N • x = spot M P) :
    (shadeMap N P).hom.app r (shadePt r M z x hx) = rootPt r M z := by
  rw [← shadeKey_foot, QP.comp_hom, Sch.comp_app, shadePt_ch _ _ hz, foot_ch _ _ hz]

lemma fiber_shadePt (M) {z : ℂ} (hz : 0 < z.im) (q) :
    (shadeMap N P).hom.app r q = rootPt r M z ↔
      ∃ x, ∃ hx : N • x = spot M P, shadePt r M z x hx = q := by
  refine ⟨fun e => ?_,by rintro ⟨x,hx,rfl⟩; exact map_shadePt _ _ hz x hx⟩
  have w := ((shadePB N P).top r).w q
  rw [e,sectionOf_rootPt _ _ _ hz,times_fiber _ _ _ hz] at w
  obtain ⟨x,hx,g⟩ := w
  refine ⟨x 0,congrFun hx 0,((shadeKey N P).hom.isEmbedding_app r).injective ?_⟩
  rw [shadePt_ch _ _ hz, ← g]
  exact congrArg _ (funext (Fin.forall_fin_one.mpr rfl))

lemma inj_shadePt (M) {z : ℂ} (hz : 0 < z.im) {x y : Tor}
    {hx : N • x = spot M P} {hy : N • y = spot M P}
    (e : shadePt r M z x hx = shadePt r M z y hy) : x = y := by
  have w := congrArg ((shadeKey N P).hom.app r) e
  rw [shadePt_ch _ _ hz,shadePt_ch _ _ hz] at w
  exact congrFun (inj_ch r M hz w) 0

lemma onto_shadePt (q : (shade N P).space.pt r) :
    ∃ M z x, ∃ hx : N • x = spot M P, 0 < z.im ∧ shadePt r M z x hx = q := by
  obtain ⟨M,z,hz,e⟩ := onto_rootPt _ ((shadeMap N P).hom.app r q)
  obtain ⟨x,hx,f⟩ := (fiber_shadePt _ _ hz q).mp e.symm
  exact ⟨M,z,x,hx,hz,f⟩

lemma continuousAt_shadePt (M) {z : ℂ} (hz : 0 < z.im)
    (x : Tor) (hx : N • x = spot M P) :
    ContinuousAt (fun w => shadePt r M w x hx) z := by
  apply ((shadeKey N P).hom.isEmbedding_app r).isInducing.continuousAt_iff.mpr
  refine ((continuousAt_ch r M hz (fun _ : Fin 1 => x)).comp
    (f := fun w => (w,fun _ => x))
    (continuousAt_id.prodMk_nhds continuousAt_const)).congr ?_
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
  exact (shadePt_ch _ _ hw x hx).symm

section Units

omit [NeZero N] in
lemma nsmul_shadePt (hp : c • P ≠ 0) (M) (x : Tor) (hx : N • x = spot M P) :
    c • x ≠ 0 :=
  fun e => nsmul_spot_ne hp M (by rw [← hx,smul_comm c N,e,smul_zero])

variable (N)

lemma exists_shadeUnit (c : ℕ) (P : Tile D) :
    ∃ u : shade N P ⟶ QP.gm ℚ, c.Coprime 6 → c • P ≠ 0 →
      ∀ r M (z : ℂ), 0 < z.im → ∀ x (hx : N • x = spot M P),
        gmval (u.hom.app r (shadePt r M z x hx)) = thetaAt c z x := by
  by_cases h : c.Coprime 6 ∧ c • P ≠ 0
  swap
  · exact ⟨(shade N P).toTrivial ≫ QP.gmOne ℚ, fun a b => (h ⟨a,b⟩).elim⟩
  let r := algebraMap ℚ ℂ
  obtain ⟨u,hu⟩ := theta_alg r h.1 (shadeKey N P) (fun y => by
    obtain ⟨M,z,x,hx,hz,rfl⟩ := onto_shadePt r y
    exact ⟨M,z,x,hz,nsmul_shadePt h.2 M x hx,shadePt_ch _ _ hz x hx⟩)
  refine ⟨u,fun _ _ r' M z hz x hx => ?_⟩
  obtain rfl : r' = r := Subsingleton.elim ..
  exact hu _ M z x hz (nsmul_shadePt h.2 M x hx) (shadePt_ch _ _ hz x hx)

/-- Theta evaluated at the key point. -/
def shadeUnit (c : ℕ) (P : Tile D) :=
  (exists_shadeUnit N c P).choose

lemma shadeUnit_pt (hc : c.Coprime 6) (hp : c • P ≠ 0)
    (r) (M) {z : ℂ} (hz : 0 < z.im) (x : Tor) (hx : N • x = spot M P) :
    gmval ((shadeUnit N c P).hom.app r (shadePt r M z x hx)) = thetaAt c z x :=
  (exists_shadeUnit N c P).choose_spec hc hp r M z hz x hx

lemma norm_shadeUnit (hc : c.Coprime 6) (hN : c.Coprime N) (hp : c • P ≠ 0)
    (r) (q : (vine D 0).space.pt r) :
    ∏ᶠ y : {y // (shadeMap N P).hom.app r y = q},
      gmval ((shadeUnit N c P).hom.app r y) = gmval ((unit c P).hom.app r q) := by
  obtain ⟨M,z,hz,rfl⟩ := onto_rootPt r q
  rw [unit_rootPt hc hp _ _ hz, ← thetaAt_div hc hz N hN (nsmul_spot_ne hp M)]
  let a := {y // (shadeMap N P).hom.app r y = rootPt r M z}
  let b := {x // N • x = spot M P}
  let f (x : b) : a := ⟨_, map_shadePt r M hz _ x.2⟩
  have h : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (inj_shadePt _ _ hz (hx := x.2) (hy := y.2)
      (congrArg Subtype.val h)),fun ⟨y,hy⟩ => ?_⟩
    obtain ⟨x,hx,rfl⟩ := (fiber_shadePt _ _ hz y).mp hy
    exact ⟨⟨x,hx⟩,rfl⟩
  rw [← finprod_comp_equiv (Equiv.ofBijective f h)]
  exact finprod_congr (fun x => shadeUnit_pt N hc hp _ _ hz _ x.2)

end Units

section Full

variable (d : D ∣ L) (e : L = D*N) {Q : Tile L} (hp : redTile d Q = P)
include d e hp

omit [NeZero N] in
lemma full_eq (M) : N • spot M Q = spot (redLabel d M) P := by
  rw [nsmul_spot e, hp]

omit [NeZero N] in
lemma full_comm :
    (sectionOf (fun _ => Q) ≫ down d 1) ≫ times D 1 N =
      down d 0 ≫ sectionOf (fun _ => P) :=
  ext_rootPt (algebraMap ℚ ℂ) fun M z hz => by
    rw [QP.comp_hom,QP.comp_hom,QP.comp_hom,Sch.comp_app,Sch.comp_app,Sch.comp_app,
      sectionOf_rootPt _ _ _ hz,down_ch _ _ _ hz,times_ch _ _ _ hz,down_rootPt _ _ _ hz,
      sectionOf_rootPt _ _ _ hz]
    exact congrArg _ (funext fun _ => full_eq d e hp M)

/-- From full higher level by specifying a label lifting P. -/
def shadeFull : vine L 0 ⟶ shade N P :=
  QP.fiberLift _ _ _ (full_comm d e hp)

lemma shadeFull_map : shadeFull d e hp ≫ shadeMap N P = down d 0 := rfl

lemma shadeFull_key :
    shadeFull d e hp ≫ shadeKey N P = sectionOf (fun _ => Q) ≫ down d 1 := rfl

lemma shadeFull_cover : (shadeFull d e hp).IsEtCover :=
  .of_comp (by rw [shadeFull_map]; exact down_cover _ _) (shade_cover N P)

lemma shadeFull_rootPt (r) (M) {z : ℂ} (hz : 0 < z.im) :
    (shadeFull d e hp).hom.app r (rootPt r M z) =
      shadePt r (redLabel d M) z (spot M Q) (full_eq d e hp M) := by
  apply ((shadeKey N P).hom.isEmbedding_app r).injective
  rw [shadePt_ch _ _ hz, ← Sch.comp_app, ← QP.comp_hom, shadeFull_key, QP.comp_hom,
    Sch.comp_app, sectionOf_rootPt _ _ _ hz, down_ch _ _ _ hz]

lemma shadeFull_unit (hc : c.Coprime 6) (h : c • P ≠ 0) :
    shadeFull d e hp ≫ shadeUnit N c P = unit c Q :=
  ext_rootPt (algebraMap ℚ ℂ) fun M z hz => by
    have hn : c • Q ≠ 0 := fun g => h (by rw [← hp, ← map_nsmul,g,map_zero])
    rw [QP.comp_hom,Sch.comp_app,shadeFull_rootPt d e hp _ _ hz]
    apply Units.ext
    change gmval _ = gmval _
    rw [shadeUnit_pt N hc h _ _ hz,unit_rootPt hc hn _ _ hz]

end Full

end BSD.P6.Esis.Garden

end OAI.NumberTheory.BirchSwinnertonDyer
