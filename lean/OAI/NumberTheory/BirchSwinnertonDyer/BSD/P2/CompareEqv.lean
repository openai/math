module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Absolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cancel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.SeamBounds

/-!
# Lifting equivalences

Comparison of systems on a cofinal sub-layout detects sections.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}

variable {D U : Twist A P S} {h : G ≤ H}

namespace ScalarCore.Eqv

variable {X Y : ScalarCore H L M}

lemma restrict_injective (h : G ≤ H) (c : G.Cofinal H) :
    Function.Injective (fun g : X.Eqv Y => g.restrict h) := by
  intro g k e
  ext1 D d
  obtain ⟨_,u,i⟩ := c.point d
  have t : g.rawApp (h.good u) = k.rawApp (h.good u) :=
    congrArg (fun l => l.rawApp u) e
  rw [← cancel_mono (Y.rawMap d (h.good u) i), ← g.naturality, ← k.naturality, t]

variable (g : (X.restrict h).Eqv (Y.restrict h))

/-- Range compatibility at a twist. -/
@[expose] def Ranges (d : H.Good D) : Prop :=
  ∀ ⦃U⦄ (u : G.Good U) (i : D ≤ U),
    SameRange (g.rawInc d u i) (Y.rawMap d (h.good u) i)

lemma ranges_old (d : G.Good D) : g.Ranges (h.good d) := by
  intro U u i
  have t := g.rawInc_out (h.good d) d u le_rfl i
  rw [rawInc_self] at t
  rw [← t]
  exact SameRange.pre_iso (g.rawApp d) _

@[reassoc]
lemma rawInc_out' {V} (d : H.Good D) (u : G.Good U) (v : G.Good V)
    (i : D ≤ U) (j : U ≤ V) :
    g.rawInc d u i ≫ Y.rawMap (h.good u) (h.good v) j = g.rawInc d v (i.trans j) :=
  g.rawInc_out d u v i j

lemma ranges_test (a : G.HasBounds) (d : H.Good D)
    (u : G.Good U) (i : D ≤ U) (t : SameRange (g.rawInc d u i) (Y.rawMap d (h.good u) i)) :
    g.Ranges d := by
  intro V v j
  obtain ⟨_,z,l,m⟩ := a.point u v
  apply SameRange.cancel (Y.rawMap (h.good v) (h.good z) m)
  simpa only [g.rawInc_out' d u z, g.rawInc_out' d v z, rawMap_comp] using t.comp (Y.rawMap (h.good u) (h.good z) l)

lemma ranges_solve (a : G.HasBounds) (c : G.Cofinal H) (d : H.Good D) (t : g.Ranges d) :
    ∃ f : X.raw d ⟶ Y.raw d, IsIso f ∧
      ∀ {U} (u : G.Good U) (i : D ≤ U), f ≫ Y.rawMap d (h.good u) i = g.rawInc d u i := by
  obtain ⟨_,u,i⟩ := c.point d
  obtain ⟨f,hf⟩ := (t u i).1
  refine ⟨f,(t u i).isIso hf,?_⟩
  intro V v j
  obtain ⟨_,z,l,m⟩ := a.point u v
  rw [← cancel_mono (Y.rawMap (h.good v) (h.good z) m)]
  simpa only [Category.assoc, rawMap_comp, g.rawInc_out' d u z, g.rawInc_out' d v z]
    using congrArg (· ≫ Y.rawMap (h.good u) (h.good z) l) hf

lemma extend_of_ranges (a : G.HasBounds) (c : G.Cofinal H)
    (t : ∀ D (d : H.Good D), g.Ranges d) :
    ∃ k : X.Eqv Y, k.restrict h = g := by
  choose f iso comp using fun D d => g.ranges_solve a c d (t D d)
  refine ⟨⟨fun {D} => f D, ?_, ?_⟩, ?_⟩
  · intro D E d e j
    obtain ⟨_,u,i⟩ := c.point e
    rw [← cancel_mono (Y.rawMap e (h.good u) i), Category.assoc, Category.assoc,
      rawMap_comp, comp _ _ u, comp _ _ u, g.rawInc_in]
  · intro _ _ _ _ d
    obtain ⟨_,u,i⟩ := c d
    apply VP.LiftWith.iso _ (fun _ => iso _ _)
    apply VP.lifts_split_of_comp (Y.map d (h.fits u) i) (g.inc d u i) inferInstance
    intro j
    rw [raw_map, raw_inc]
    exact comp _ _ _ _
  · ext1 D d
    have l := comp D (h.good d) d le_rfl
    rw [rawMap_id, Category.comp_id, rawInc_self] at l
    exact l

end ScalarCore.Eqv

namespace Scalar.Eqv

variable {X Y : Scalar H L M}

lemma restrict_injective (h : G ≤ H) (c : G.Cofinal H) :
    Function.Injective (fun g : X.Eqv Y => g.restrict h) := by
  intro g k e
  apply ext
  exact ScalarCore.Eqv.restrict_injective h c (congrArg toEqv e)

variable (g : (X.restrict h).Eqv (Y.restrict h))

@[reassoc]
lemma hereApp_old {s}
    (k : X.toScalarCore.Eqv Y.toScalarCore) (hk : k.restrict h = g.toEqv)
    (d : H.On s D) (u : G.On s U) (i : D ≤ U) :
    k.hereApp d ≫ Y.hereMap d (u.inc h) i = g.hereInc d u i := by
  rw [← hk]
  exact (k.hereApp_naturality d (u.inc h) i).symm

lemma extend_core (a : G.HasBounds) (c : G.Cofinal H)
    (k : X.toScalarCore.Eqv Y.toScalarCore) (hk : k.restrict h = g.toEqv) :
    ∃ j : X.Eqv Y, j.restrict h = g ∧ j.toEqv = k := by
  suffices ∃ j : X.Eqv Y, j.toEqv = k by
    obtain ⟨j,rfl⟩ := this
    exact ⟨j,ext hk,rfl⟩
  refine ⟨⟨k, ?_, ?_⟩,rfl⟩
  · intro _ _ d hD
    obtain ⟨_,u,i⟩ := c.on d
    rw [← cancel_mono (Y.hereMap d (u.inc h) i), Category.assoc, g.hereApp_old k hk d u,
      Y.laws.unit_nat]
    exact g.hereUnit_inc d u hD i
  · intro _ _ _ x _ _ _ d e f p
    obtain ⟨_,u,i⟩ := c.on d
    obtain ⟨_,v,j⟩ := c.on e
    obtain ⟨_,f',l⟩ := c.on f
    obtain ⟨_,w,m,q⟩ := a.on f' (u.boxplus v x)
    rw [← cancel_mono (Y.hereMap f (w.inc h) (l.trans m)), Category.assoc, Category.assoc,
      ← Y.laws.mul_nat x d e f (u.inc h) (v.inc h) (w.inc h) p q i j (l.trans m),
      ← Category.assoc _ _ (Y.hereMul ..), ← Kronecker.map_comp, g.hereApp_old k hk f w,
      g.hereApp_old k hk d u, g.hereApp_old k hk e v]
    exact g.hereMul_inc x d e f u v w p q i j (l.trans m)

/-- A comparison between scalar systems on a cofinal sub-layout extends
uniquely if it identifies the section ranges. -/
lemma extend_of_ranges (a : G.HasBounds) (c : G.Cofinal H)
    (t : ∀ D (d : H.Good D),
      ScalarCore.Eqv.Ranges (X := X.toScalarCore) (Y := Y.toScalarCore) g.toEqv d) :
    ∃! k : X.Eqv Y, k.restrict h = g := by
  obtain ⟨k,hk⟩ := ScalarCore.Eqv.extend_of_ranges _ a c t
  obtain ⟨j,hj,_⟩ := g.extend_core a c k hk
  exact ⟨j,hj,fun _ m => restrict_injective h c (m.trans hj.symm)⟩

end Scalar.Eqv

section

variable {C : Type*} [Category* C] {D E F Z W T : C}
variable {i : D ⟶ E} {j : D ⟶ F} {l : E ⟶ Z} {m : F ⟶ Z}

lemma range_pullback_post (p : IsPullback i j l m) (n : Z ⟶ W) [Mono n] (f : T ⟶ W) :
    RangeLE f (i ≫ l ≫ n) ↔ RangeLE f (l ≫ n) ∧ RangeLE f (m ≫ n) := by
  constructor
  · intro h
    refine ⟨h.trans (.pre ..), ?_⟩
    rw [p.w_assoc] at h
    exact h.trans (.pre ..)
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    obtain ⟨x,hx,_⟩ := p.exists_lift a b (by rw [← cancel_mono n,
      Category.assoc, Category.assoc, ha, hb])
    exact ⟨x, by rw [← Category.assoc, hx, ha]⟩

end

namespace ScalarCore.Eqv

variable {E F Z : Twist A P S} {X Y : ScalarCore H L M}

lemma ranges_pullback (g : (X.restrict h).Eqv (Y.restrict h))
    (a : G.HasBounds) (c : G.Cofinal H)
    (d : H.Good D) (e : H.Good E) (f : H.Good F) (z : H.Good Z)
    (i : D ≤ E) (j : D ≤ F) (l : E ≤ Z) (m : F ≤ Z)
    (he : g.Ranges e) (hf : g.Ranges f)
    (px : IsPullback (X.rawMap d e i) (X.rawMap d f j)
      (X.rawMap e z l) (X.rawMap f z m))
    (py : IsPullback (Y.rawMap d e i) (Y.rawMap d f j)
      (Y.rawMap e z l) (Y.rawMap f z m)) :
    g.Ranges d := by
  obtain ⟨_,u,k⟩ := c.point z
  apply g.ranges_test a d u (i.trans (l.trans k))
  have hx {T} := range_pullback_post (T := T) px (g.rawInc z u k)
  have hy {T} := range_pullback_post (T := T) py (Y.rawMap z (h.good u) k)
  simp only [rawInc_in, rawMap_comp] at hx hy
  specialize he u (l.trans k)
  specialize hf u (m.trans k)
  constructor
  · obtain ⟨a,b⟩ := (hx _).mp (.refl _)
    exact (hy _).mpr ⟨a.trans he.1, b.trans hf.1⟩
  · obtain ⟨a,b⟩ := (hy _).mp (.refl _)
    exact (hx _).mpr ⟨a.trans he.2, b.trans hf.2⟩

end ScalarCore.Eqv
end BSD.P2

namespace BSD.P2.Widen.Unicity
open _root_.CategoryTheory CategoryTheory Log SharedCat Twist

lemma cofinal {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P]
    {r : P} {hr : 0 ≤ mass r} :
    (WideNullLayout A Seam hr).Cofinal (WideLayout A Seam hr) := by
  intro ι c Ω D h
  have l := (wide_le_local hr).fits h
  obtain ⟨_,u,i,_⟩ := Seam.ceiling.exists_wide_upper hr l l
  exact ⟨_,u,i⟩

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [Controls P] [ControlsMass P] [ControlsLattice P]
variable [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}


variable {I : Type} [Finite I] (k : AxBlock A I)
  {a b : Cut (Twist I P Seam)}

variable {X Y : ScalarCore (WideLayout A Seam hr) L M} [X.Framed] [Y.Framed]
variable (e : (X.restrict (wideNull_le_wide hr)).Eqv (Y.restrict (wideNull_le_wide hr)))

variable {D : Twist I P Seam}

private lemma step (t : Contact a b) (d : D.Wide) (f : (D+a.val).Wide)
    (g : (D+b.val).Wide) (z : (D+a.val+b.val).Wide)
    (i : e.Ranges (f.on k hr).good)
    (j : e.Ranges (g.on k hr).good) :
    e.Ranges (d.on k hr).good := by
  let w := WideTwist P Seam (0 : I → ℝ)
  have l : (⟨_,d⟩ : w) ≤ ⟨_,f⟩ := show D ≤ _ from le_add_of_nonneg_right a.2
  have m : (⟨_,d⟩ : w) ≤ ⟨_,g⟩ := show D ≤ _ from le_add_of_nonneg_right b.2
  have n : (⟨_,f⟩ : w) ≤ ⟨_,z⟩ := show D+_ ≤ _ from le_add_of_nonneg_right b.2
  have o : (⟨_,g⟩ : w) ≤ ⟨_,z⟩ :=
    show D+_ ≤ _ from add_le_add_left (show D ≤ _ from l) _
  have t (W : ScalarCore (WideLayout A Seam hr) L M) [W.Framed] :=
    (((W.isProjectiveFrame_min k).pullback (fun _ h => h.cartSq_H0 t) rfl rfl rfl
      (homOfLE l) (homOfLE m) (homOfLE n) (homOfLE o)).map (RawOver.forget _)).isPullback
  exact e.ranges_pullback (Seam.ceiling.wideNull_hasBounds hr) cofinal _ _ _
    (z.on k hr).good (inflate_mono r k.k l) (inflate_mono r k.k m)
    (inflate_mono r k.k n) (inflate_mono r k.k o) i j (t X) (t Y)

lemma wide (d : D.Wide) : e.Ranges (d.on k hr).good := by
  induction D,d using Wide.cancel_induction with
  | null D d n =>
    have g : D.Green := ⟨n,n.wide_iff.mp d⟩
    exact e.ranges_old (g.on k.k hr).good
  | step D d i j ij _ s t q _ _ f g z l m =>
    exact step k e (.separated (s:=s) (t:=t) ij q) d f g z l m

lemma ranges (E : Twist A P Seam) (u : (WideLayout A Seam hr).Good E) :
    e.Ranges u := by
  let k := AxBlock.of (Function.Embedding.subtype (· ∈ E.live r))
  have : Finite (E.live r) := u.1
  have m : E.live r ⊆ Set.range k.k := fun _ h => ⟨⟨_,h⟩,rfl⟩
  have w : E.Wide := u.2
  have q := wide k e (w.paid.restrict k.k m).wide
  revert u
  rw [← inflate_restrict r k.k m]
  exact fun _ => q

lemma unique (X Y : Scalar (WideLayout A Seam hr) L M) [X.Framed] [Y.Framed]
    (e : (X.restrict (wideNull_le_wide hr)).Eqv (Y.restrict (wideNull_le_wide hr))) :
    ∃! g : X.Eqv Y, g.restrict (wideNull_le_wide hr) = e :=
  e.extend_of_ranges (Seam.ceiling.wideNull_hasBounds hr) cofinal (ranges _)

end BSD.P2.Widen.Unicity

end OAI.NumberTheory.BirchSwinnertonDyer
