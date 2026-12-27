module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameRecover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Recovery


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P3.Selvage
open P2 SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut
-- Uniform exactness and index hypotheses across the private helpers.

variable {I T U : Type*} [Finite I] [LinearOrder I]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/--
* `U`: target twists. `Q`: proposed sections of target frame.
* `T`: lifts. We use mostly a subset `S`.
* `F`: exact faithful (e.g., constant sequence into an ultralimit D).
* `R`: complex diagram as yielded by the approximations.
* `match_h0`: we have already recognized its H⁰ as `Q`.
-/
structure Survey (τ : TMap T U) (S : T → Prop) (r : RayData I W T) (s : RayData I W U)
    (Q : U ⥤ C) (F : C ⥤ D) (R : ChDiagram T D) : Prop where
  down {x y} : x ≤ y → S y → S x
  bumps {x} : S x → ∀ c (w : Cut W), S (x + r.bump c w.val)
  onto u : ∃ x, S x ∧ τ x = u
  step (x c) (w : Cut W) : τ (x + r.bump c w.val) = τ x + s.bump c w.val
  ge x : (R.obj x).IsGE 0
  recovers : r.Recovers R
  high {x} : S x → ∀ᶠ w : Cut W in atTop, ∀ c, InZero (R.obj (x + r.bump c w.val))
  match_h0 : Nonempty (includePred S ⋙ H0 R ≅ includePred S ⋙ τ.functor ⋙ Q ⋙ F)

namespace Survey
variable {r : RayData I W T} {s : RayData I W U} {τ : TMap T U}
variable {S : T → Prop} {R : ChDiagram T D} {Q : U ⥤ C}
variable {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Faithful]
variable {J : Type*} [Category* J]

variable (h : Survey τ S r s Q F R)

private def join {x : T} (hx : S x) {u : U} (e : τ x = u) :
    (H0 R).obj x ≅ (Q ⋙ F).obj u :=
  e ▸ (show (H0 R).obj x ≅ (Q ⋙ F).obj (τ x) from h.match_h0.some.app ⟨x, hx⟩)

private theorem join_natural {I T U : Type*} [Finite I] [LinearOrder I]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {r : RayData I W T} {s : RayData I W U} {τ : TMap T U}
    {S : T → Prop} {R : ChDiagram T D} {Q : U ⥤ C}
    {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Faithful] (h : Survey τ S r s Q F R)
    {x y : T} (hx : S x) (hy : S y) {u v : U} (e : τ x = u)
    (d : τ y = v) (f : x ⟶ y) (g : u ⟶ v) :
    (H0 R).map f ≫ (h.join hy d).hom = (h.join hx e).hom ≫ (Q ⋙ F).map g := by
  subst u v
  exact h.match_h0.some.hom.naturality (show (⟨x, hx⟩ : Subtype S) ⟶ ⟨y, hy⟩ from homOfLE f.le)

private def joins {x : T} (hx : S x) (w : Cut W) :
    r.bumpDia x w ⋙ H0 R ≅ s.bumpDia (τ x) w ⋙ Q ⋙ F :=
  NatIso.ofComponents (fun c => h.join (h.bumps hx c w) (h.step ..))
    (fun _ => h.join_natural ..)

/- At degree zero, opposite-ray CRT on `R` gives pullback squares on H⁰
since negative cohomology vanishes. Thus ray bumps give limiting cones.
We get the same for `Q`, since the whole finite diagram compares after F.
-/

omit [Abelian D] in
private theorem refl_iso [Abelian D] {F : C ⥤ D} [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Faithful] :
    F.ReflectsIsomorphisms := by
  constructor
  intro X Y f _
  have : Mono f := F.mono_of_mono_map inferInstance
  have : Epi f := F.epi_of_epi_map inferInstance
  exact isIso_of_mono_of_epi _

include h

private theorem isLimit (u) (w : Cut W) : Nonempty (IsLimit (s.bumpCone Q u w)) := by
  obtain ⟨x, hx, rfl⟩ := h.onto u
  have pb : r.Pullbacks (H0 R) :=
    fun i a b => (SlotAcyclic.nonneg (h.recovers i a b)).cartSq h.ge
  let k := (IsLimit.postcomposeHomEquiv (h.joins hx w) _).symm (pb.isLimit_bump x w)
  have : F.ReflectsIsomorphisms := refl_iso
  have : ReflectsLimitsOfShape (Chart I) F := reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact ⟨isLimitOfReflects F (k.ofIsoLimit
    (Cone.ext (h.join hx rfl) (fun _ => h.join_natural ..)))⟩

omit h

/- A windowed diagram: let both degree and bump parameter vary. -/

private def reel (r : RayData I W T) (t : J ⥤ T) (w : J ⥤ Cut W) :
    J ⥤ Chart I ⥤ T where
  obj j := r.bumpDia (t.obj j) (w.obj j)
  map f := {
    app := fun c => homOfLE
      (add_le_add (t.map f).le (OrderHomClass.monotone (r.bump c) (w.map f).le)) }

open Functor

variable (t : J ⥤ T) (w : J ⥤ Cut W)

include h

private theorem pulse (good : ∀ j, S (t.obj j)) (high : ∀ j c,
    InZero (R.obj (t.obj j + r.bump c (w.obj j).val))) :
    DQRel (t ⋙ R) (cpost F (RΓ (reel s (t ⋙ τ.functor) w ⋙ (whiskeringRight _ _ _).obj Q))) := by
  let Z := reel r t w ⋙ (whiskeringRight _ _ _).obj R
  let Y := reel s (t ⋙ τ.functor) w ⋙ (whiskeringRight _ _ _).obj Q
  let n : t ⋙ R ⟶ Z ⋙ (cech I).totalFunctor :=
    { app := fun _ => Cech.aug (r.bumpCone R _ _)
      naturality := by
        intro i j f
        refine Cech.aug_naturality (r.bumpCone R _ _) (r.bumpCone R _ _)
          (Z.map f) (R.map (t.map f)) ?_
        intro c
        change R.map _ ≫ R.map _ = R.map _ ≫ R.map _
        rw [← R.map_comp, ← R.map_comp]
        rfl }
  refine (DQRel.step n (fun _ => Recovery.bump_aug h.recovers ..)).trans ?_
  refine DQRel.trans ?_ (.iso (isoWhiskerLeft Y ((cech I).cochainNatIso F).symm))
  refine Recovery.centered Z high (Y := (Sh.push F).obj Y)
    (NatIso.ofComponents (fun j => h.joins (good j) _) ?_)
  intro i j f
  exact NatTrans.ext (funext fun _ => h.join_natural ..)

omit h

/- Window diagrams on sections: the following comparison is induced by the
increase of bump parameter. Both diagrams compute `R` after applying `F`,
not just separately but together with that arrow (`pulse`). -/

private def windows (s : RayData I W U) (Q : U ⥤ C) (u : U) : Cut W ⥤ Chart I ⥤ C :=
  (s.paths.obj u ⋙ (whiskeringRight _ _ _).obj Q).flip

private abbrev Clear (r : RayData I W T) (R : ChDiagram T D) (x : T) (v : Cut W) : Prop :=
  ∀ c, InZero (R.obj (x + r.bump c v.val))

include h

private theorem stable {x} (hx : S x) {v v'} (a : Clear r R x v) (b : Clear r R x v')
    (f : v ⟶ v') : QuasiIso ((RΓ (windows s Q (τ x))).map f) := by
  have : F.ReflectsIsomorphisms := refl_iso
  refine (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).mp ?_
  let z : Subtype (Clear r R x) ⥤ T := (const _).obj x
  let g : (⟨v, a⟩ : Subtype (Clear r R x)) ⟶ ⟨v', b⟩ := homOfLE f.le
  exact ((h.pulse z (includePred _) (fun _ => hx) (fun j => j.2)).quasiIso_map g).mp
    (by change QuasiIso (R.map (𝟙 x)); infer_instance)

omit h

variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]

private def leg (s : RayData I W U) (Q : U ⥤ C) (u : U) (v : Cut W) :
    (windows s Q u).obj v ⟶ (s.loc Q).obj u :=
  (pointwiseCocone (windows s Q u)).ι.app v

include h

private theorem qi {x} (hx : S x) {v} (a : Clear r R x v) :
    QuasiIso ((cech I).cochainFunctor.map (leg s Q (τ x) v)) := by
  let k := isColimitOfPreserves (cech I).cochainFunctor
    (pointwiseIsColimit (windows s Q (τ x)))
  obtain ⟨w, hw⟩ := eventually_atTop.mp (h.high hx)
  obtain ⟨u, hu, uv⟩ := exists_ge_ge w v
  let l := ((cech I).cochainFunctor.mapCocone (pointwiseCocone (windows s Q (τ x))))
  have hlast : QuasiIso (l.ι.app u) :=
    Recovery.qi_leg k u (fun _ f => h.stable hx (hw u hu) (hw _ (hu.trans f.le)) f)
  have : QuasiIso ((windows s Q (τ x) ⋙ (cech I).cochainFunctor).map (homOfLE uv)) :=
    h.stable hx a (hw u hu) (homOfLE uv)
  change QuasiIso (l.ι.app v)
  rw [← l.w (homOfLE uv)]
  exact (quasiIso_iff_comp_left _ _).mpr hlast

omit h [Abelian C] in
private theorem iso_right [Abelian C] {J : Type*} [Category* J]
    {A B : J ⥤ C} (e : A ≅ B) {i j} (f : i ⟶ j)
    (hf : IsIso (A.map f)) : IsIso (B.map f) := by
  rw [← Iso.inv_comp_eq (e.app i) |>.mpr (e.hom.naturality f)]
  infer_instance

theorem unit : IsIso (s.unit Q) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro u
  obtain ⟨x, hx, rfl⟩ := h.onto u
  obtain ⟨v, a⟩ := (h.high hx).exists
  have := h.qi hx (v := v) a
  let L := windows s Q (τ x)
  let k : IsLimit (s.bumpCone Q (τ x) v) := (h.isLimit _ _).some
  let e : Q.obj (τ x) ≅ limit (L.obj v) :=
    k.conePointUniqueUpToIso (limit.isLimit _)
  have : IsIso (lim.map (leg s Q (τ x) v)) :=
    iso_right (Cech.zeroNatIso I C) _
      (by change IsIso (HomologicalComplex.homologyMap _ _); infer_instance)
  have eq : (s.unit Q).app (τ x) = e.hom ≫ lim.map (leg s Q (τ x) v) := by
    apply Γ_hom_ext
    intro c
    rw [s.unit_π]
    erw [Category.assoc, limMap_π, ← Category.assoc]
    erw [k.conePointUniqueUpToIso_hom_comp (limit.isLimit _) c]
    exact (s.rise_locι ..).symm
  rw [eq]
  exact (e ≪≫ @asIso _ _ _ _ _ this).isIso_hom

/-- Comparison on any finite diagram: finite Čech models witnessing agreement
with the ultralimit also witnessing agreement with localized Čech. -/
theorem finite [Finite J] (good : ∀ j, S (t.obj j)) :
    DQRel (t ⋙ R) (cpost F (t ⋙ τ.functor ⋙ RΓ (s.loc Q))) := by
  obtain ⟨v, a⟩ := (eventually_all.mpr (fun j => h.high (good j))).exists
  let f := t ⋙ τ.functor
  let Y := reel s f ((const J).obj v) ⋙ (whiskeringRight _ _ _).obj Q
  let α : Y ⟶ f ⋙ s.loc Q :=
    { app := fun _ => leg s Q _ v
      naturality := fun _ _ g => NatTrans.ext
        (funext fun c => (s.locι_map (f.map g) c v).symm) }
  have rel : DQRel (RΓ Y) (RΓ (f ⋙ s.loc Q)) :=
    .step (whiskerRight α (cech I).cochainFunctor) (fun j => h.qi (good j) (a j))
  exact (h.pulse t ((const J).obj v) good a).trans (rel.base F)

private theorem slot_compare [Finite J] (good : ∀ j, S (t.obj j)) (ps : List (Cut T)) :
    DQRel (t ⋙ KSlot R ps) (t ⋙ KSlot (cpost F (τ.functor ⋙ RΓ (s.loc Q))) ps) := by
  let p := slotFormal ps
  let d := uncurry.obj (t ⋙ p.shifts)
  have hd (j) : S (d.obj j) := h.down
    (show t.obj j.1 + p.weight j.2 ≤ t.obj j.1 from add_le_of_nonpos_right
      (neg_nonpos.mpr (Finset.sum_nonneg (fun i _ => (ps.get i).2))))
    (good j.1)
  exact (h.finite d hd).map (curry ⋙ (whiskeringRight _ _ _).obj p.cell.totalFunctor)
    (fun f hf j => p.cell.quasiIso_totalMap ((curry.map f).app j)
      (fun i => hf (j, i)))

/-- Test vanishing of a slot arrow (also useful just on identity arrows).
`ps` gives the chosen lifts. Only need the top degree in `S`. -/
theorem zero {x y} (hy : S y) (f : x ⟶ y) (ps : List (Cut T)) (n : ℤ) :
    (cohom (KSlot R ps) n).map f = 0 ↔
    (cohom (KSlot (RΓ (s.loc Q)) (ps.map τ.cut)) n).map (τ.functor.map f) = 0 := by
  let z : Bool ⥤ T :=
    Monotone.functor (f := fun b => if b then y else x)
      (by rintro (_ | _) (_ | _) l; exact le_rfl; exact f.le; cases l rfl; exact le_rfl)
  have good : ∀ j, S (z.obj j) := by rintro (_ | _); exact h.down f.le hy; exact hy
  let g : false ⟶ true := homOfLE (by decide)
  have k := (h.slot_compare z good ps).map_zero n g
  exact k.trans (((slot_zero_post F f).trans F.map_eq_zero_iff).trans
    (zero_of_iso (cohomIso (KSlot.precomp τ _ ps) n) f))

end Survey
end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
