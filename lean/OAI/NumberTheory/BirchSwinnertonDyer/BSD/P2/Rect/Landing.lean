module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Bench
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.SeamBounds

/-!
Negative extension after obtaining the scalar:
apply window recovery to the split inclusions.
Here we first derive the test properties (`Bright`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc SharedCat
attribute [local instance 2000] Preorder.smallCategory

open Stage _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d e : Stage}
variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]
variable {F : SensorSystem R C} {rk : Rank R}

variable {W : Bench r L M F d e}


theorem Stage.Grow.bounds (g : d.Grow e) : (d.page A r).HasBounds := by
  cases g
  · exact rect_hasBounds
  · exact pos_hasBounds

theorem Stage.Grow.high {I : Type} [Finite I] {d e : Stage}
    (g : d.Grow e) (s : e.Row I) :
    ∃ t : d.Row I, s.val ≤ t.val := by
  cases g
  · exact ⟨⟨0,rfl⟩,s.property.2⟩
  · let t : SeamTuple I Seam :=
      (Seam.ceiling.ceiling (⟨0,s.val⟩ : Twist I Pole Seam)).seam
    exact ⟨⟨t,fun _ _ => Seam.ceiling.null _,fun _ _ => Seam.ceiling.nonneg _⟩,
      fun _ _ => Seam.ceiling.le _⟩

theorem Stage.Grow.highV {I ι : Type} [Finite I] {b : Budget ι} {d e : Stage}
    (g : d.Grow e) (s : e.RowV I b) :
    ∃ t : d.RowV I b, s.val ≤ t.val := by
  cases g
  · exact ⟨⟨0,rfl⟩,s.property.2⟩
  · let a j := (Seam.ceiling.ceiling
      (⟨0,atSeam j s.val⟩ : Twist I Pole Seam)).seam
    let t : Sv I b :=
      { atPair i l := ⟨fun j => a j i l,Seam.ceiling.controlled (s.val i l).controlled⟩
        diagonal i := Ctrl.ext (funext fun j => (a j).diagonal i)
        symm i l := Ctrl.ext (funext fun j => (a j).symm i l) }
    exact ⟨⟨t,fun _ _ _ => Seam.ceiling.null _,fun _ _ _ => Seam.ceiling.nonneg _⟩,
      fun _ _ _ => Seam.ceiling.le _⟩

/-- An extension that realizes new rows as kernels in old rows. -/
structure Landing (W : Bench r L M F d e) where
  Y : Scalar (e.page A r) L M
  link : (Y.restrict W.g.le).Eqv W.X
  arrives {I : Type} [Finite I] (k : I ↪ A) (s : e.Row I) (t : d.Row I)
    (h : s.val ≤ t.val) (B : I → Pole) (z : D) :
    imageSubobject ((F.eval z).map
      (ScalarCore.Eqv.rawInc (V := Y.toScalarCore) link.toEqv
        (e.keyGood r k s B) (d.keyGood r k t B) (winKey_mono k h le_rfl))) =
      seamKernel ((testWin d W.old (F.eval z) k).obj t) B (t.val - s.val)

namespace Landing
variable (P : Landing W)
abbrev fresh := P.Y.toScalarCore

section
variable (k : I ↪ A) (s : e.Row I) (t : d.Row I) (h : s.val ≤ t.val)

def jump :
    (rawWin e P.fresh k).obj s ⟶ (rawWin d W.old k).obj t where
  app B := ScalarCore.Eqv.rawInc (V := P.fresh) P.link.toEqv
    (e.keyGood r k s B) (d.keyGood r k t B) (winKey_mono k h le_rfl)
  naturality {a _} f :=
    (ScalarCore.Eqv.rawInc_in (V := P.fresh) P.link.toEqv (e.keyGood r k s a)
      _ _ (winKey_mono k (le_refl s.val) f.le) _).trans
      (ScalarCore.Eqv.rawInc_out (V := P.fresh) P.link.toEqv _ _ _
        (winKey_mono k h le_rfl) (winKey_mono k (le_refl t.val) f.le)).symm

variable (z : D)
abbrev jumpTest :
    (testWin e P.fresh (F.eval z) k).obj s ⟶
      (testWin d W.old (F.eval z) k).obj t :=
  Functor.whiskerRight (P.jump k s t h) (F.eval z)

theorem jump_shift : Shift t.val.offset (factor I (mass r))
    (P.jumpTest k s t h z) (t.val - s.val) := by
  have im : ImageLaw (P.jumpTest k s t h z) (t.val - s.val) :=
    fun B => P.arrives k s t h B z
  have m (B) : IsSplitMono ((P.jumpTest k s t h z).app B) := by
    change IsSplitMono ((F.eval z).map (ScalarCore.Eqv.rawInc (V := P.fresh) P.link.toEqv
      (e.keyGood r k s B) (d.keyGood r k t B) (winKey_mono k h le_rfl)))
    infer_instance
  refine make_shift (fun B => ?_) ((W.lit.bright z).superb k t).toMeasured h m
    (fun B => (im B).le)
  rw [← W.kernel_size k s t h,← im B,size_imageSubobject,rk_of_mono]

variable {s t} {u : e.Row I}

theorem jump_closure (l : s ≤ u) (m : u.val ≤ t.val) :
    (testWin e P.fresh (F.eval z) k).go l ≫ P.jumpTest k u t m z =
      P.jumpTest k s t (le_trans (α := SeamTuple I Seam) l m) z := by
  refine NatTrans.ext (funext fun B => ?_)
  have v := ScalarCore.Eqv.rawInc_in (V := P.fresh) P.link.toEqv (e.keyGood r k s B)
    (e.keyGood r k u B) (d.keyGood r k t B)
    (winKey_mono k l le_rfl) (winKey_mono k m le_rfl)
  apply_fun (F.eval z).map at v
  rw [Functor.map_comp] at v
  exact v

end
end Landing

section
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup

variable {T : Type*} [Category* T] [Abelian T] [Length T] [Length.Complete T]
  {V X : Net (I → Pole) T} {f : V ⟶ X} {s t u : SeamTuple I Seam} {c : ℝ}

/-- Include a further kernel through an existing shift. -/
theorem Shift.push_further (g : Shift t.offset c f (t-u))
    (b : Superb u.offset c V) (h : s ≤ u) (n : (u-s).Null) (B) :
    push (f.app B) (seamKernel V B (u-s)) = seamKernel X B (t-s) := by
  have r : Full u.offset c V (u-s) := fun B => b.kernel B _ (sub_nonneg.mpr h) n
  have l := r.shift b.toMeasured (sub_nonneg.mpr h)
  rw [show u.offset = t.offset - (t-u).offset by rw [SeamTuple.offset_sub,sub_sub_cancel]] at l
  have e := (g.comp l).image B
  change imageSubobject ((imposeι V (u-s)).app B ≫ f.app B) = _ at e
  rw [image_comp,l.image B,sub_add_sub_cancel] at e
  exact e

end

namespace Landing
variable (P : Landing W)

theorem superb (z : D) (k : I ↪ A) (s : e.Row I) :
    Superb s.val.offset (factor I (mass r)) ((testWin e P.fresh (F.eval z) k).obj s) := by
  obtain ⟨t,h⟩ := W.g.high s
  have p := (P.jump_shift k s t h z).superb ((W.lit.bright z).superb k t).excellent
    (t.property.null.sub s.property.null)
  rwa [SeamTuple.offset_sub, sub_sub_cancel] at p

theorem bright (z : D) : Bright e P.fresh (F.eval z) where
  superb := P.superb z
  through k s u h B := by
    obtain ⟨t,m⟩ := W.g.high u
    have g := P.jump_shift k u t m z
    have := g.mono B
    refine le_of_eq (Subobject.push_injective ((P.jumpTest k u t m z).app B) ?_)
    rw [g.push_further (P.superb z k u) h (u.property.null.sub s.property.null),
      ← Subobject.image_comp,← NatTrans.comp_app,P.jump_closure]
    exact (P.jump_shift ..).image B

variable (k : ι → I ↪ A) (s : e.RowV I b) (t : d.RowV I b) (h : s.val ≤ t.val)

theorem gauge : Gauge F P.fresh k s :=
  fun j z => ((P.bright z).superb (k j) (rowAt j s)).volume

def jumpV : pane P.fresh k s ⟶ pane W.old k t where
  app B := ScalarCore.Eqv.inc (V := P.fresh) P.link.toEqv
    (e.keyFits r k s B) (d.keyFits r k t B)
    (fun j => winKey_mono _ (fun l i => h l i j) le_rfl)
  naturality {a b} f := by
    refine VP.Hom.ext (fun j => ?_)
    rw [VP.Hom.raw_comp,VP.Hom.raw_comp]
    exact (P.jump (k j) (rowAt j s) (rowAt j t) (fun l i => h l i j)).go_naturality
      (atPole_mono j f.le)

theorem jumpV_split (B) : IsSplitMono ((P.jumpV k s t h).app B) := by
  change IsSplitMono (ScalarCore.Eqv.inc (V := P.fresh) P.link.toEqv _ _ _)
  infer_instance

theorem jumpV_image (B) (j z) :
    imageSubobject ((feel F j z).map ((P.jumpV k s t h).app B)) =
      W.kernel k s t B j z :=
  P.arrives (k j) (rowAt j s) (rowAt j t) (fun l i => h l i j) (atPole j B) z

theorem jumpV_closure (u : e.RowV I b) (l : s ≤ u) (m : u.val ≤ t.val) :
    (vpWin e P.fresh b k).go l ≫ P.jumpV k u t m = P.jumpV k s t h := by
  refine NatTrans.ext (funext fun B => VP.Hom.ext fun j => ?_)
  rw [NatTrans.comp_app,VP.Hom.raw_comp]
  exact ScalarCore.Eqv.rawInc_in (V := P.fresh) P.link.toEqv
    (e.keyGood r (k j) (rowAt j s) (atPole j B))
    (e.keyGood r (k j) (rowAt j u) (atPole j B))
    (d.keyGood r (k j) (rowAt j t) (atPole j B))
    (winKey_mono _ (rowAt_mono j l) le_rfl) (winKey_mono _ (fun l i => m l i j) le_rfl)

/-- Evaluate new sections in an old slot. -/
def flash {B x} (a : sections B ≤ x) :
    (pane P.fresh k s).obj B ⟶ (W.H.ink k t).obj x :=
  (P.jumpV k s t h).app B ≫ (W.H.ink k t).go (i := sections B) a

theorem flash_square {B B' x x'} (a : sections B ≤ x) (a' : sections B' ≤ x')
    (l : B ≤ B') (m : x ≤ x') :
    (pane P.fresh k s).go l ≫ P.flash k s t h a' =
      P.flash k s t h a ≫ (W.H.ink k t).go m := by
  rw [flash,flash,NatTrans.go_naturality_assoc,← W.H.ink_go,Category.assoc]
  exact congrArg ((P.jumpV k s t h).app B ≫ ·)
    (((W.H.ink k t).go_go (sections_mono l) a').trans ((W.H.ink k t).go_go a m).symm)

variable {ρ : ErrorRate ι} (hρ : ErrorRate.near b.u ≤ ρ)
include hρ

theorem flash_iso {B m x} (tape : Tape m (t.val - s.val)) (w : widths s.val B = m)
    (a : sections B ≤ x) (e : x = reading B tape.nn) :
    IsIso ((W.rank.Q ρ).map (P.flash k s t h a)) := by
  subst x
  exact W.read_near k s t h ((P.jumpV k s t h).app B) (P.jumpV_split ..) (P.jumpV_image k s t h B)
    tape w hρ

omit hρ in theorem pane_split {B B'} (l : B ≤ B') :
    IsSplitMono ((pane P.fresh k s).go l) := by
  change IsSplitMono (P.fresh.map _ _ _)
  infer_instance

theorem flash_lower {B B' x x'} (a : sections B ≤ x) (a' : sections B' ≤ x')
    (l : B ≤ B') (m : x ≤ x')
    (size : ∀ j, (x j).span (rent t.val j) = (widths s.val B j)⁺)
    (iso : IsIso ((W.rank.Q ρ).map (P.flash k s t h a'))) :
    IsIso ((W.rank.Q ρ).map (P.flash k s t h a)) := by
  apply full_near_of_eq W.sound hρ
  · refine splitMono_left _ ((W.rank.Q ρ).map ((W.H.ink k t).go m)) ?_
    rw [← Functor.map_comp,← P.flash_square k s t h a a' l m,Functor.map_comp]
    have := P.pane_split k s l
    infer_instance
  · intro j z
    rw [(P.gauge k s).heft_pane,(W.gauge k t).heft_ink]
    simp only [size]; rfl

end Landing
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
