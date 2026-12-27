module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Glasses.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Bough
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Truss
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Manual

/-!
# Sprigs and separation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement.Glasses

/-! ## Low shelf at the summit -/

section

open P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type} {H : Hinge R p I}

open Ramp Cast Trio

/-- One tall branch, with its profile. -/
structure Sprig (H : Hinge R p I) where
  b : Bough H.w H.i
  f : Prof p
  fits : b.Fits f
  tall : b.Tall H.box

namespace Sprig
variable (u : Sprig H)

abbrev leaf := u.b.leaf
abbrev axis := u.b.Y.wet R
abbrev box := H.box u.leaf
abbrev edge := win u.box
abbrev hi := u.box.lo + u.b.width / u.b.Y.kappa R

variable {s t : State p I}

theorem nonneg : 0 ≤ u.b.width := u.fits.2 ▸ wd_nonneg u.fits.1

theorem rim_box : Rim.act u.axis u.edge = H.rim u.leaf := by
  rw [Hinge.rim, u.b.leaf_wet]; rfl

/-- Vertical variation at a central configuration. -/
theorem vertical_exists (hs : H.Here s) :
    ∃ l, Vertical l u.leaf u.axis ∧ l u.edge = s := by
  classical
  refine ⟨fun x => State.rect (Function.update s.rim u.leaf (Rim.act u.axis x)), ?_, ?_⟩
  · exact ⟨fun x => by simp, fun x y => ⟨rfl, fun h => by simp [h]⟩⟩
  · exact State.ext (by simp [u.rim_box, ← hs.rest u.b.ne.symm]) hs.seam.symm

variable [R.World] [Fintype I] [LinearOrder I] (A : Drama R z c p n) (B : Block z I)

abbrev ideal := A.forkIdeal B u.b u.f

theorem billed :
    A.Trussed B H.i u.leaf u.b.X.rate u.b.Y.rate (u.ideal A B) u.b.width := by
  rw [← u.fits.2]
  intro s b hl
  exact ((A.sync_license B u.b.X u.b.Y b hl).strong u.fits.1).toBilled

inductive Shelf : ∀ s, Subobject (A.obj B s) → Prop
  | atLine {l : Act → State p I} (v : Vertical l u.leaf u.axis) :
      Shelf (l u.edge) (A.batten B v u.box u.box.lo u.hi)

theorem shelf_exists (hs : H.Here s) : ∃ p, u.Shelf A B s p := by
  obtain ⟨l, v, rfl⟩ := u.vertical_exists hs
  exact ⟨_, .atLine v⟩

theorem shelf_canvas :
    u.Shelf A B (State.canvas H.w H.box) (A.foot B H.box u.b) := by
  have q := A.pane_transfer B H.w (i := u.leaf) H.box u.box.lo u.hi (u.Shelf A B)
  rw [u.b.leaf_wet] at q
  exact q (fun v => .atLine v)

def low (hs : H.Here s) := (u.shelf_exists A B hs).choose

theorem shelf (hs : H.Here s) : u.Shelf A B s (u.low A B hs) :=
  (u.shelf_exists A B hs).choose_spec

section
variable {u A B} {p₁ : Subobject (A.obj B s)}

theorem Shelf.push {p₂ : Subobject (A.obj B t)}
    (h₁ : u.Shelf A B s p₁) (h₂ : u.Shelf A B t p₂) (h : s ≤ t) :
    p₁.push (A.arr B h) ≤ p₂ := by
  obtain ⟨v⟩ := h₁
  obtain ⟨w⟩ := h₂
  exact A.batten_push B v w (v.cross_le w h) ..

theorem Shelf.unique {p₂} (h₁ : u.Shelf A B s p₁) (h₂ : u.Shelf A B s p₂) :
    p₁ = p₂ :=
  le_antisymm (by simpa using h₁.push h₂ le_rfl) (by simpa using h₂.push h₁ le_rfl)

theorem Shelf.compl (hs : H.Here s) (h : u.Shelf A B s p₁) :
    IsCompl p₁ (u.ideal A B s) := by
  obtain ⟨v⟩ := h
  refine Drama.Trussed.compl (u.billed A B) u.b.ne u.nonneg v u.box
    (mul_nonneg (u.b.X.kappa_pos R).le (H.box H.i).w_nonneg) u.tall hs.live ?_
  rw [hs.depth, Hinge.rim, u.b.root_wet, Rim.depth_roll_wet]

end

theorem low_canvas :
    u.low A B H.here_canvas = A.foot B H.box u.b :=
  (u.shelf A B _).unique (u.shelf_canvas ..)

theorem compl (hs : H.Here s) : IsCompl (u.low A B hs) (u.ideal A B s) :=
  (u.shelf A B hs).compl hs

/-- Projection along the synchronized ideal onto the low shelf. -/
def cut (hs : H.Here s) : End (A.obj B s) :=
  Subobject.splitProj (u.compl A B hs)

theorem cut_move (hs : H.Here s) (ht : H.Here t) (h : s ≤ t) :
    u.cut A B hs ≫ A.arr B h = A.arr B h ≫ u.cut A B ht :=
  (Subobject.comm_splitProj_iff _ _ _).mpr
    ⟨(u.shelf A B hs).push (u.shelf A B ht) h,
      A.sync_push B h (hs.live H.i) (hs.live u.leaf) u.b.X u.b.Y u.f⟩

def pivot : End (H.summit A B) where
  app d := u.cut A B (H.here d)
  naturality _ _ f := (u.cut_move A B _ _ (H.middle_mono f.le)).symm

end Sprig

end

/-! ## Anchored projection -/

section

open P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type} {H : Hinge R p I}

open Ramp Cast Trio

namespace Sprig
variable (u : Sprig H) {s : State p I}

theorem wing_line {l} (v : Vertical l u.leaf u.axis) (hs : H.Here (l u.edge)) (x) :
    H.Wing u.leaf (l x) := by
  have root := (v.solo x u.edge).rim u.b.ne
  refine ⟨?_, ?_, fun h k => ((v.solo x u.edge).rim k).trans (hs.rest h), ?_⟩
  · rw [State.Live, root]
    exact hs.live _
  · rw [root, hs.depth]
  · simp [(v.solo x u.edge).seam, hs.seam]

variable [LinearOrder I]

theorem wing_source (hs : H.Here s) (q : Print u.b.X u.b.Y u.f) :
    H.Wing u.leaf (q.src H.i u.leaf s) := by
  classical
  refine ⟨(q.live_src ..).mpr (hs.live _), (q.depth_src ..).trans hs.depth, ?_, ?_⟩
  · intro k hi hj
    simp [Print.src, Print.light, State.rim_shade, hi, hj]
    exact hs.rest hi
  · simp only [Print.src, Print.light, State.seam_restore, State.seam_bend,
      State.seam_shade, hs.seam, zero_add]
    split
    · simp [SeamTuple.pair_apply, u.b.ne.symm]
    · simp

variable [R.World] [Fintype I] {A : Drama R z c p n} {B : Block z I}
variable (e : H.Effect A B u.leaf)

theorem ideal_effect (hs : H.Here s) :
    (u.ideal A B s).push (e.app (hs.wing _)) ≤ u.ideal A B s := by
  unfold ideal Drama.forkIdeal
  rw [Drama.sync, Subobject.push_iSup]
  refine iSup_le fun q => ?_
  rw [← Subobject.image_comp, e.nat (u.wing_source hs q) (hs.wing _)]
  exact (imageSubobject_comp_le ..).trans (A.step_le_sync ..)

variable {u} in
theorem Shelf.effect {p₁} (hs : H.Here s) (h : u.Shelf A B s p₁) :
    p₁.push (e.app (hs.wing _)) ≤ p₁ := by
  obtain ⟨v⟩ := h
  have nat (f : Hop (Cinema R) u.edge u.edge) :
      A.runOn B v f ≫ e.app (hs.wing _) = e.app (hs.wing _) ≫ A.runOn B v f :=
    (A.player B v).nat (A.player B v) (fun x => e.app (u.wing_line v hs x))
      (fun g => e.nat _ _ (v.mono g)) f
  rw [Drama.batten, ← Subobject.image_comp, nat]
  exact imageSubobject_comp_le ..

theorem anchored : H.Anchored A B u.leaf (u.pivot A B) :=
  fun e d => (Subobject.comm_splitProj_iff _ _ _).mpr
    ⟨(u.shelf A B _).effect e (H.here d), u.ideal_effect e (H.here d)⟩

end Sprig

end

/-! ## Separation by polarized commutation -/

section

open P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type} {H : Hinge R p I}

open Subobject

theorem separation {C : Type*} [Category* C] [Abelian C] {X : C}
    {P K Q J : Subobject X} (a : IsCompl P K) (b : IsCompl Q J)
    (h : splitProj a ≫ splitProj b = splitProj b ≫ splitProj a) :
    P ⊓ Q ⊓ (K ⊔ J) = ⊥ := by
  have upper : K ⊔ J ≤ kernelSubobject (splitProj a ≫ splitProj b) := by
    apply sup_le
    · rw [kernel_comp]
      exact (kernel_splitProj a).ge.trans (kernel_le_pull ..)
    · rw [h, kernel_comp]
      exact (kernel_splitProj b).ge.trans (kernel_le_pull ..)
  have disj : Disjoint (imageSubobject (splitProj a ≫ splitProj b))
      (kernelSubobject (splitProj a ≫ splitProj b)) := by
    apply (isCompl_image_kernel ?_).disjoint
    rw [Category.assoc, ← Category.assoc (splitProj b), ← h,
      Category.assoc, splitProj_idem, splitProj_idem_assoc]
  apply (disj.mono ?_ upper).eq_bot
  let r := (P ⊓ Q).arrow
  have hr : imageSubobject r = P ⊓ Q := by rw [← push_top]; exact push_arrow_top _
  have p := (image_le_image_idem_iff r (splitProj_idem a)).mp (by
    rw [hr, image_splitProj]; exact inf_le_left)
  have q := (image_le_image_idem_iff r (splitProj_idem b)).mp (by
    rw [hr, image_splitProj]; exact inf_le_right)
  rw [← hr]
  exact (show r ≫ splitProj a ≫ splitProj b = r by rw [← Category.assoc, p, q]) ▸
    imageSubobject_comp_le r _

open Trio

namespace Sprig
variable {u v : Sprig H}

def sides (h : u.b.Joint v.b) : Sides H :=
  ⟨_, _, u.b.ne, v.b.ne, h.ne, h.all⟩

variable (u) in
theorem size_pos : 0 < (H.target u.leaf).size.val := by
  have pos := lt_of_le_of_lt (add_nonneg (mul_nonneg (u.b.X.kappa_pos R).le
    (H.box H.i).w_nonneg) u.nonneg) u.tall
  have m := pos_of_mul_pos_right pos (u.b.Y.kappa_pos R).le
  change 0 < mass (RefinedPole.ofDuration (H.rim u.leaf).depth)
  rw [RefinedPole.mass_ofDuration, Hinge.rim, Rim.depth_roll, Duration.mass_smul, Wet.mass_val]
  exact mul_pos m R.b_pos

variable [R.World] [Fintype I] [LinearOrder I] (A : Drama R z c p n) (B : Block z I)

/-- The two projections commute. -/
theorem double
    (joint : u.b.Joint v.b) :
    Commute (u.pivot A B) (v.pivot A B) :=
  (sides joint).commute u.size_pos v.size_pos
    u.anchored v.anchored

variable (u v)

theorem corner_canvas (h : Commute (u.pivot A B) (v.pivot A B)) :
    A.foot B H.box u.b ⊓ A.foot B H.box v.b ⊓
      (A.fork B H.box u.b u.f ⊔ A.fork B H.box v.b v.f) = ⊥ := by
  rw [← u.low_canvas A B, ← v.low_canvas A B]
  apply separation (u.compl A B _) (v.compl A B _)
  suffices hh : ∀ {s} (hs : H.Here s), Commute (u.cut A B hs) (v.cut A B hs) from
    (hh H.here_canvas).symm
  intro s hs
  have em : ∀ d {t} (ht : H.Here t), H.middle d = t →
      Commute (u.cut A B ht) (v.cut A B ht) := by
    rintro d t ht rfl
    exact NatTrans.congr_app h d
  exact em _ hs hs.return_eq

theorem single :
    IsCompl (A.foot B H.box u.b) (A.fork B H.box u.b u.f) :=
  (u.shelf_canvas A B).compl H.here_canvas

end Sprig

variable [R.World] [Fintype I] [LinearOrder I] (A : Drama R z c p n) (B : Block z I)

theorem lowCorner (H : Hinge R p I) :
    A.CornerLaw B H.box H.w H.i where
  single {u f} fit tall := (Sprig.mk (H := H) u f fit tall).single A B
  double {u v f g} joint hf hg tu tv :=
    (Sprig.mk (H := H) u f hf tu).corner_canvas ⟨v, g, hg, tv⟩ A B
      (Sprig.double A B joint)

end

end BSD.P3.Timepiece.Escapement.Glasses

end OAI.NumberTheory.BirchSwinnertonDyer
