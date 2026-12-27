module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rotation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.EventsDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Basic

/-! Recording measured positions. -/

/-!
### View

Data format for refined measured diagrams up to canonical isomorphism.
Positions are images in ordinary sections, one at each comparison D ≤ U.

Against a **fixed** ordinary Y, with increases and identifications included
(a View), positions suffice to encode refined sections. For:
every D has an ordinary envelope U; to read an arrow use a common envelope.

The encoding is full, too: a morphism Y → Y' comes from a compatible
morphism of the refined diagrams iff it sends positions into positions,
and that lift is unique. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat

open Track

variable {p : Nat.Primes} {I : Type}
  {C : Type*} [Category* C]

def envelope (D : Fine p I) : Plain I :=
  ⟨fun i => (D.pole i).ceil, D.seam⟩

lemma envelope_le (D : Fine p I) : D ≤ zoom p (envelope D) :=
  ⟨fun _ => RefinedPole.le_ceil _, le_rfl⟩

structure View (X : Fine p I ⥤ C) (Y : Plain I ⥤ C) where
  leg {D U} : D ≤ zoom p U → (X.obj D ⟶ Y.obj U)
  pre {D D' U} (h : D ≤ D') (l : D' ≤ zoom p U) : X.map (homOfLE h) ≫ leg l = leg (h.trans l)
  post {D U U'} (l : D ≤ zoom p U) (h : U ≤ U') :
    leg l ≫ Y.map (homOfLE h) = leg (l.trans (map_rel _ h))
  monic {D U} (l : D ≤ zoom p U) : Mono (leg l)
  full U : IsIso (leg (le_refl (zoom p U)))

attribute [instance] View.monic View.full
attribute [reassoc] View.pre View.post

namespace View

variable {X X' X'' : Fine p I ⥤ C} {Y Y' Y'' : Plain I ⥤ C}
  {D D' : Fine p I} {U U' : Plain I}

variable (A : View X Y) (B : View X' Y') (F : View X'' Y'')

lemma full_eq (q : D = zoom p U) : IsIso (A.leg q.le) := by subst D; infer_instance

include A in
lemma mono (h : U ⟶ U') : Mono (Y.map h) := by
  let l := le_refl (zoom p U)
  change Mono (Y.map (homOfLE h.le))
  rw [← Iso.inv_comp_eq (asIso (A.leg l)) |>.mpr (A.post l h.le).symm]
  infer_instance

def position (l : D ≤ zoom p U) : Subobject (Y.obj U) :=
  Subobject.mk (A.leg l)

/-- Compatibility relative to given ordinary map η. -/
def Tracks (η : Y ⟶ Y') (u : X ⟶ X') : Prop :=
  ∀ ⦃D U⦄ (l : D ≤ zoom p U), u.app D ≫ B.leg l = A.leg l ≫ η.app U

variable {A B F} {η : Y ⟶ Y'} {u u' : X ⟶ X'}

lemma Tracks.unique (h : Tracks A B η u) (h' : Tracks A B η u') : u = u' := by
  ext D
  rw [← cancel_mono (B.leg (envelope_le D)), h, h']

lemma Tracks.id : Tracks A A (𝟙 Y) (𝟙 X) := by intro D U l; simp

lemma Tracks.comp {η' : Y' ⟶ Y''} {v : X' ⟶ X''}
    (h : Tracks A B η u) (h' : Tracks B F η' v) :
    Tracks A F (η ≫ η') (u ≫ v) := by
  intro D U l
  rw [NatTrans.comp_app, Category.assoc, h', ← Category.assoc, h, Category.assoc]
  rfl

variable [Abelian C]
open Subobject

variable (A)

lemma position_image (l : D ≤ zoom p U) :
    A.position l = imageSubobject (A.leg l) :=
  (imageSubobject_mono _).symm

lemma position_post (l : D ≤ zoom p U) (h : U ≤ U') :
    (A.position l).push (Y.map (homOfLE h)) =
      A.position (l.trans (map_rel _ h)) := by
  rw [position_image, position_image, ← image_comp, post]

lemma position_pull (l : D ≤ zoom p U) (h : U ≤ U') :
    (A.position (l.trans (map_rel _ h))).pull (Y.map (homOfLE h)) = A.position l := by
  have := A.mono (homOfLE h)
  rw [← A.position_post l h, pull_push_of_mono]

omit [Abelian C] in
lemma position_congr {l : D ≤ zoom p U} {l' : D' ≤ zoom p U}
    (h : D = D') : A.position l = A.position l' := by subst D; rfl

variable (B η)

def Sends : Prop :=
  ∀ ⦃D U⦄ (l : D ≤ zoom p U), (A.position l).push (η.app U) ≤ B.position l

lemma push_position_iff (l : D ≤ zoom p U) (k : D' ≤ zoom p U) :
    (A.position l).push (η.app U) ≤ B.position k ↔
      ∃ f, f ≫ B.leg k = A.leg l ≫ η.app U := by
  rw [position_image, ← image_comp, image_le_iff, position, mk_factors_iff]
  rfl

variable {A B η}

lemma Tracks.sends (h : Tracks A B η u) : Sends A B η :=
  fun _ _ l => (push_position_iff ..).mpr ⟨_, h l⟩

theorem Sends.exists_tracks (h : Sends A B η) : ∃ u, Tracks A B η u := by
  have point (D : Fine p I) :
      ∃ u, ∀ {U} (l : D ≤ zoom p U), u ≫ B.leg l = A.leg l ≫ η.app U := by
    obtain ⟨u, hu⟩ := (push_position_iff ..).mp (h (envelope_le D))
    refine ⟨u, fun {U} l => ?_⟩
    obtain ⟨V, a, b⟩ := exists_ge_ge (envelope D) U
    have := B.mono (homOfLE b)
    rw [← cancel_mono (Y'.map (homOfLE b)), Category.assoc, post, Category.assoc,
      ← η.naturality, post_assoc, ← B.post (envelope_le D) a, ← Category.assoc,
      hu, Category.assoc, ← η.naturality, post_assoc]
  choose u hu using point
  refine ⟨⟨u, ?_⟩, hu⟩
  intro D D' h
  change X.map (homOfLE h.le) ≫ _ = _ ≫ X'.map (homOfLE h.le)
  rw [← cancel_mono (B.leg (envelope_le D')), Category.assoc, Category.assoc, pre,
    hu, hu, pre_assoc]

/-- Positions encode sections up to unique compatible isomorphism. -/
theorem iso_exists (e : Y ≅ Y')
    (h : ∀ {D U} (l : D ≤ zoom p U), (A.position l).push (e.hom.app U) = B.position l) :
    ∃! u : X ≅ X', Tracks A B e.hom u.hom := by
  have f : Sends A B e.hom := fun _ _ l => (h l).le
  obtain ⟨u, hu⟩ := f.exists_tracks
  have r : Sends B A e.inv := by
    intro D U l
    rw [← h, ← push_comp, Iso.hom_inv_id_app, push_id]
  obtain ⟨v, hv⟩ := r.exists_tracks
  have a := hu.comp hv
  have b := hv.comp hu
  rw [e.hom_inv_id] at a
  rw [e.inv_hom_id] at b
  exact ⟨⟨u, v, a.unique Tracks.id, b.unique Tracks.id⟩, hu,
    fun w k => Iso.ext (hu.unique k).symm⟩

end View

end BSD.P3.Timepiece.Escapement

end

/-!
### Rephase

Discrete rephasing formula. Ingredient for normalization.
A clock event transports the positions into the rotated positions
of another view and vice versa, on a fiber of displayed time.
Joining such pieces reconstructs the positions. -/

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

namespace View

open Track Filter MeasureTheory Subobject
open scoped Topology ERankMetric

variable {p : Nat.Primes} {I : Type}
  {C : Type*} [Category* C]
variable {X X' X'' : Fine p I ⥤ C} {Y Y' Y'' : Plain I ⥤ C}
  {D D' : Fine p I} {U U' : Plain I}

lemma twist_zoom (α : ℝ) (p : Nat.Primes) (U : Plain I) :
    twistRot α (zoom p U) = zoom p U :=
  Twist.ext (funext fun _ => poleRot_ordinary ..) rfl

lemma turn (α : ℝ) (l : D ≤ zoom p U) : twistRot α D ≤ zoom p U :=
  (map_rel (twistRot α) l).trans_eq (twist_zoom ..)

def wound (α : ℝ) (X : Fine p I ⥤ C) : Fine p I ⥤ C :=
  (twistRot α).monotone'.functor ⋙ X

def wind (α : ℝ) (A : View X Y) : View (wound α X) Y where
  leg l := A.leg (turn α l)
  pre h l := A.pre (map_rel (twistRot α) h) (turn α l)
  post _ h := A.post _ h
  monic _ := A.monic _
  full _ := A.full_eq (twist_zoom ..)

variable [Abelian C] (A : View X Y) (e : Events ℝ (End Y)) (g : SimpleFunc ℝ ℝ)

/-- Rephase A by a simple clock angle. -/
def rephase (l : D ≤ zoom p U) : Subobject (Y.obj U) :=
  g.range.sup fun α => (A.position (turn α l)).push ((e (g ⁻¹' {α})).app U)

lemma fibers_cover : (∑ α ∈ g.range, e (g ⁻¹' {α})) = 1 := by
  rw [← e.biUnion_finset]
  · convert e.univ using 2
    ext; simp
  · exact fun i _ => g.measurableSet_fiber i
  · exact fun _ _ _ _ n => Set.disjoint_left.mpr fun _ a b => n (Eq.trans (Eq.symm a) b)

private lemma combine (S T : Subobject (Y.obj U)) {ι : Type*}
    (f : ι → End Y) (s : Finset ι) (h : ∀ i ∈ s, S.push ((f i).app U) ≤ T) :
    S.push ((∑ i ∈ s, f i).app U) ≤ T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change S.push 0 ≤ T
    rw [push_zero]; exact bot_le
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    rw [Finset.forall_mem_insert] at h
    exact (push_add_le ..).trans (sup_le h.1 (ih h.2))

theorem rephase_eq (B : View X' Y)
    (fw : ∀ α, B.Sends (wind α A) (e (g ⁻¹' {α})))
    (bw : ∀ α, A.Sends (wind (-α) B) (e (g ⁻¹' {α})))
    (l : D ≤ zoom p U) :
    A.rephase e g l = B.position l := by
  apply le_antisymm
  · refine Finset.sup_le fun α _ => (bw α (turn α l)).trans_eq ?_
    apply B.position_congr
    change twistRot (-α) (twistRot α D) = D
    rw [← twistRot_add, add_neg_cancel, twistRot_zero]
  · rw [← push_id (B.position l)]
    change (B.position l).push ((1 : End Y).app U) ≤ _
    rw [← fibers_cover e g]
    refine combine _ _ _ _ fun α h => ?_
    set a := (e (g ⁻¹' {α})).app U
    have sq : a ≫ a = a := congrArg (fun f : End Y => f.app U) (e.idempotent _)
    rw [← sq, push_comp]
    exact (push_mono _ (fw α l)).trans (Finset.le_sup (f := fun α =>
      (A.position (turn α l)).push ((e (g ⁻¹' {α})).app U)) h)

theorem preserves_rephase (η : End Y) (ha : A.Sends A η) (comm : e.CommutesWith η)
    (l : D ≤ zoom p U) :
    (A.rephase e g l).push (η.app U) ≤ A.rephase e g l := by
  unfold rephase
  rw [push_finset_sup]
  refine Finset.sup_mono_fun ?_
  intro α _
  set a := (e (g ⁻¹' {α})).app U
  have sq : a ≫ η.app U = η.app U ≫ a :=
    congrArg (fun f : End Y => f.app U) (comm (g ⁻¹' {α})).eq.symm
  rw [← push_comp, sq, push_comp]
  exact push_mono _ (ha _)

end BSD.P3.Timepiece.Escapement.View

end

end OAI.NumberTheory.BirchSwinnertonDyer
