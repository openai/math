module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Aperture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorSystem.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.RankDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Initial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.SeamBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.DualMono

/-!
# The induction predicate

For all stages in the cycle of descending and dualizing, keep
the VP splitting laws, and in every test:

* all rows superb;
* all increases through.

The latter then are actual kernel shifts, and the dual increases are
as well. In particular rank equivalence holds across all increases.
To mirror we must know superbness transfers to the dual; this
already works for a lone superb row.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d : Stage}

open SharedCat
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

section

variable {V W : Net (I → Pole) C} {f : V ⟶ W} {c : ℝ} {s t : SeamTuple I Seam}

theorem make_shift (l : VolumeLaw s.offset c V) (r : Measured t.offset c W)
    (e : s ≤ t) (m : ∀ x, IsSplitMono (f.app x)) (h : Through f (t - s)) :
    Shift t.offset c f (t - s) where
  nonneg := sub_nonneg.mpr e
  target := r
  volume := by rw [SeamTuple.offset_sub, sub_sub_cancel]; exact l
  mono x := by have := m x; infer_instance
  through := h

variable {o : I → ℝ}

theorem Shift.of_iso (l : Shift o c f s) {V' W' : Net (I → Pole) C} {f' : V' ⟶ W'}
    (i : V' ≅ V) (j : W' ≅ W) (w : f' ≫ j.hom = i.hom ≫ f) :
    Shift o c f' s := by
  rw [show f' = (i.hom ≫ f) ≫ j.inv by rw [← w]; simp]
  refine ⟨l.nonneg,l.target.of_iso j,(l.source.of_iso i).volume,
    ?_,(l.through.pre i.hom).post j.inv⟩
  intro x
  have := l.mono x
  simp only [NatTrans.comp_app]
  infer_instance

theorem Shift.dualImageLaw (h : Shift o c f s) :
    DualImageLaw (o - s.offset) o f s := by
  intro _ F G a e
  obtain ⟨l,r,i,j,w⟩ := e
  exact ((h.of_iso i j w).dual l r (map_zero _)).image

variable {F G : Net (I → Arc Pole) C} {k : Pole}

theorem Superb.exists_shift (v : Superb o c (secsNet F)) (g : ArcLaw o F)
    (hs : 0 ≤ s) (ns : s.Null) :
    ∃ G, ArcLaw (o - s.offset) G ∧ ∃ a : G ⟶ F, Shift o c (secsNat a) s := by
  have : ∃ U, ∃ f : U ⟶ secsNet F, Shift o c f s :=
    ⟨_,_,((v.shift hs ns).full v.volume).shift v.toMeasured hs⟩
  obtain ⟨U,f,l⟩ := this
  obtain ⟨G,h,-,rfl⟩ := l.source.box.exists_arced Classical.ofNonempty
  obtain ⟨a,rfl⟩ := (h.secsNat_bij g).surjective f
  exact ⟨G,h,a,l⟩

theorem Superb.dual (v : Superb o c (secsNet F)) (g : ArcLaw o F) (hk : mass k = 0) :
    Superb (-o) c (secsNet (dualNet k F)) := by
  refine ⟨g.dual_measured v.volume hk,fun s hs ns => ?_⟩
  obtain ⟨G,h,a,l⟩ := v.exists_shift g hs ns
  have m := (l.eqv v.excellent ns).dualRanks g h k
  have e : -(o - s.offset) - s.offset = -o := by abel
  rw [← e]
  exact (l.dual h g hk).reflect (by rw [e]; exact m.symm)

variable {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [Length.Complete C']
  (T : C ⥤ C') [T.Additive]

theorem Arch.through_map {F G : Net (I → Arc Pole) C} {o p : I → ℝ} {a : F ⟶ G}
    (e : Arch o p a f) (h : Through f s) :
    Through (Functor.whiskerRight f T) s := by
  cases e.secs
  apply (through_ports (e.left.post T) (e.right.post T) (Functor.whiskerRight a T)).mpr
  intro i j ij x y v z A B l r lx ry
  change T.map (a.app _) = _
  rw [(through_ports e.left e.right a).mp h i j ij x y v l r lx ry,T.map_zero]

theorem Superb.post (v : Superb o c V)
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] (len : T.LenPres) :
    Superb o c (V ⋙ T) :=
  v.of_ranks (ranks_exact _ len) (v.box.post T)

theorem Arch.dual_through_post {a : F ⟶ G} {p} (e : Arch o p a f)
    (h : Through f s) (hk : mass k = 0) (U : Cᵒᵖ ⥤ C') [U.Additive] :
    Through (Functor.whiskerRight (secsNat (dualNat k a)) U) s := by
  cases e.secs
  exact Arch.through_map (a := dualNat k a) U
    ⟨e.right.dual hk,e.left.dual hk,.refl⟩ (h.dual e.left e.right hk)

end

abbrev testWin (d : Stage) (W : ScalarCore (d.page A r) L M) (T : Raw R ⥤ C) (k : I ↪ A) :=
  rawWin d W k ⋙ (Functor.whiskeringRight _ _ _).obj T

variable {W : ScalarCore (d.page A r) L M} {T : Raw R ⥤ C}

theorem testWin_split
    {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    (W : ScalarCore (d.page A r) L M) (T : Raw R ⥤ C)
    (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) (x) :
    IsSplitMono (((testWin d W T k).go h).app x) := by
  have := rawWin_split W k h x
  change IsSplitMono (T.map (((rawWin d W k).go h).app x))
  infer_instance

structure Bright (d : Stage) (W : ScalarCore (d.page A r) L M) (T : Raw R ⥤ C) : Prop where
  superb {I : Type} [Finite I] (k : I ↪ A) (s : d.Row I) :
    Superb s.val.offset (factor I (mass r)) ((testWin d W T k).obj s)
  through {I : Type} [Finite I] (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) :
    Through ((testWin d W T k).go h) (t.val-s.val)

theorem Bright.shift (B : Bright d W T) (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) :
    Shift t.val.offset (factor I (mass r)) ((testWin d W T k).go h) (t.val-s.val) :=
  make_shift (B.superb k s).volume (B.superb k t).toMeasured h (testWin_split W T k h)
    (B.through k h)

theorem Bright.rank (B : Bright d W T) (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) :
    RankEq s.val.offset ((testWin d W T k).obj s) t.val.offset ((testWin d W T k).obj t) := by
  have m := (B.shift k h).eqv (B.superb k t).excellent (t.property.null.sub s.property.null)
  rw [SeamTuple.offset_sub, sub_sub_cancel] at m
  exact m.symm

section
variable (X : Scalar (RectLayout A Seam r) L M) (h : RectLaw X.toScalarCore)
variable [T.Additive]
include h

theorem SpareInputs.bright (hr : 0 < mass r) (u : len (T.obj (standard R 1)) = 1)
    (s : SpareInputs X T) :
    Bright .rect X.toScalarCore T where
  superb k a := by
    obtain ⟨a,e⟩ := a
    change a = 0 at e; subst a
    simpa only [SeamTuple.offset_zero] using! s.superb h hr u k
  through k a b e := by
    have v : a = b := Subtype.ext ((show a.val = 0 from a.property).trans
      (show b.val = 0 from b.property).symm)
    subst b
    rw [sub_self]
    exact through_zero _

theorem Bright.nullOutputs (hr : 0 < mass r)
    (V : Scalar (NullLayout A Seam r) L M)
    (e : (V.restrict rect_le_null).Eqv X)
    (B : Bright .full V.toScalarCore T) : NullOutputs X V T where
  volume k s := (B.superb k s).volume
  kernel k s := (B.superb k s).kernel
  image k _ _ l := (B.shift k l).image
  raises k s t l := (B.through k l).raises (B.superb k s).box (B.superb k t).box
  dual k s t l := by
    rw [← show t.val.offset - (t.val - s.val).offset = s.val.offset by
      rw [SeamTuple.offset_sub, sub_sub_cancel]]
    exact (B.shift k l).dualImageLaw
  propagate {I _} k s i j ij _ _ _ _ _ v := by
    let z : Rows I := ⟨0,Stage.ok_zero _⟩
    let u : Rows I := ⟨(Seam.ceiling.ceiling (⟨0,s.val⟩ : Twist I Pole Seam)).seam,
      fun _ _ => Seam.ceiling.null _⟩
    have r₁ := B.rank k (show z ≤ u from fun _ _ => Seam.ceiling.nonneg _)
    have r₂ := B.rank k (show s ≤ u from fun _ _ => Seam.ceiling.le _)
    have g : (nullWin V k).obj z ≅ rawRect X.toScalarCore k :=
      NatIso.ofComponents (fun x => let iso := asIso (e.rawApp (Stage.rect.keyGood r k ⟨0,rfl⟩ x)); iso)
        (fun _ => e.naturality _ _ _)
    have g' := ranks_iso (Functor.isoWhiskerRight g T)
    have m : RankEq 0 (rectTest X T k) s.val.offset ((testWin .full V.toScalarCore T k).obj s) := by
      unfold RankEq; rw [← g', ← show z.val.offset = 0 by simp [z]]
      exact r₁.trans r₂.symm
    exact m.propagate (v.rectTest h hr ij)

end

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
