module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound.Systems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Kernel


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound
open _root_.CategoryTheory CategoryTheory SharedCat Log P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd

variable (R : Realization) [R.World]

section Unary
variable (P : Primary)

/-- For sufficiently long intervals the Betti image is given by an integral
idempotent. Specialize the jointly tame, two-axis-supported theorem from
the seed construction. -/
theorem split_sheet (hp : P.Low) :
    ∃ β, 2 ≤ β ∧ ∀ (x : ℝ) (b : Backdrop) {a s t}, 0 < a →
      s ≤ b.mass - β * a → b.mass + β * a ≤ t →
      Split (R.sheet x P b a s t) := by
  obtain ⟨β,hβ,pack⟩ := Seed.has_zero_low R P hp
  refine ⟨β,hβ,?_⟩
  intro x b a s t ha hs ht
  let B := (b.mass - s) / a
  obtain ⟨g⟩ := pack B
  let r : Seed.Request β B :=
    ⟨x,x+1,b,a,s,t,by linarith,ha,by linarith,(div_mul_cancel₀ _ ha.ne').ge,ht⟩
  exact ⟨g.map r, g.idem r, funext fun p => funext fun n => g.range r p n⟩

/-- Get arbitrary readings from the long ones by tail intersection and
prefix restriction. No width bound on the unary reading. -/
theorem pp_sheet (hp : P.Low) (x : ℝ) (b : Backdrop) {a} (ha : 0 < a) (s t : ℝ) :
    PP (R.sheet x P b a s t) := by
  obtain ⟨β,-,be⟩ := split_sheet R P hp
  let l := min s (b.mass - β * a)
  let u := max t (b.mass + β * a)
  have big : PP (R.sheet x P b a l u) :=
    (be x b ha (min_le_right ..) (le_max_right ..)).pp
  have tail : pull (R.cropL x _ s u l u) (R.sheet x P b a l u) = R.sheet x P b a s u :=
    funext fun p => funext fun n => R.sheet_tail_core _ _ _ _ (min_le_left ..)
  have short : push (R.cropL x _ s u s t) (R.sheet x P b a s u) = R.sheet x P b a s t :=
    funext fun p => funext fun n => R.sheet_shorten_core _ _ _ _ (le_max_left ..)
  rw [← short, ← tail]
  exact (big.pull _).push _

end Unary

/-! ## Adding spectators -/

/-- Choice of a modified axis (test name `x`, at location `phy x`) and
a set of spectator axes. -/
structure Cast where
  x : ℝ
  A : Set (Refinement.Axis 0)
  skip : phy x ∉ A

abbrev paint (A : Set (Refinement.Axis 0)) :=
  R.palette (Refinement.incl 0 '' A)

abbrev stage (p : Nat.Primes) (n : ℕ) (A : Set (Refinement.Axis 0)) :
    Stage p n (paint R A) :=
  ⟨(R.refine p).palettePlus n A, fun _ h =>
    (R.refine p).le_plus n A (R.reduce_Asupport _ h)⟩

namespace Cast

variable (c : Cast)

abbrev axis := R.palette {realAxis c.x}
abbrev all := insert (phy c.x) c.A

omit [R.World] in
theorem cross : Cross (c.axis R) (paint R c.A) (paint R c.all) :=
  R.palette.cross
    ⟨Set.singleton_subset_iff.mpr
        (Set.mem_image_of_mem _ (Set.mem_insert (phy c.x) c.A)),
    Set.image_mono (Set.subset_insert ..),
    Set.disjoint_singleton_left.mpr (by
      rintro ⟨y, hy, e⟩
      exact c.skip ((show y = phy c.x from (Refinement.incl 0).injective e) ▸ hy))⟩

theorem stageCross (p n) :
    Cross (solo (R.booth c.x p n)).S (stage R p n c.A).S (stage R p n c.all).S :=
  ((R.refine p).palettePlus n).cross
    ⟨Set.singleton_subset_iff.mpr (Set.mem_insert (phy c.x) _),
     Set.subset_insert .., Set.disjoint_singleton_left.mpr c.skip⟩

/-- Spectator projectives. -/
abbrev Audience := RawOver (paint R c.A)

variable (P : Primary) (b : Backdrop) (a s t : ℝ)

/-- The arch band on its native support; forget to obtain `archL`. -/
abbrev unary : RawOver (c.axis R) :=
  RawOver.sum (fun _ : P.obj.ι => R.arch c.x s t)

/-- Multi-axis slot. -/
abbrev slot (y : c.Audience R) : Raw R.A :=
  (tens (c.cross R) (c.unary R P s t)).obj y

abbrev source (p n) :=
  (soloEv (R.booth c.x p n) (b.atDepth s)).obj
    ((R.booth c.x p n).X (Sense.singleW P a))

abbrev master (p n) :
    Shot (solo (R.booth c.x p n)) (c.source R P b a s p n) (c.unary R P s t) :=
  soloShot (R.booth c.x p n) (Sense.singleW P a) ((b.loads s).files t)

theorem master_fire (p n) :
    (c.master R P b a s t p n).fire = R.write c.x P p n b a s t :=
  soloShot_fire _ _ _

theorem master_hit (p n) :
    (c.master R P b a s t p n).hit = R.sheet c.x P b a s t p n := by
  have e := congrArg (fun f => Limits.imageSubobject f)
    (soloShot_fire (R.booth c.x p n) (Sense.singleW P a) ((b.loads s).files t))
  exact e.trans (R.sheet_post _ _ _ _).symm

abbrev reading (y : c.Audience R) (p n) :=
  (c.master R P b a s t p n).product (stage R p n c.A) (stage R p n c.all)
    (c.cross R) (c.stageCross R p n) y

/-- Betti images for all prime powers. -/
abbrev betti (y : c.Audience R) : Family (c.slot R P s t y) :=
  fun p n => (c.reading R P b a s t y p n).hit

theorem maps {y y' : c.Audience R} (f : y ⟶ y') :
    Maps ((tens (c.cross R) (c.unary R P s t)).map f)
      (c.betti R P b a s t y) (c.betti R P b a s t y') :=
  fun p n => (c.master R P b a s t p n).maps_multi
    (stage R p n c.A) (stage R p n c.all) (c.cross R) (c.stageCross R p n) f

theorem bounces_unit :
    Bounces (c.betti R P b a s t (vunit _)) (R.sheet c.x P b a s t) := by
  refine bounces_iso (unit (c.cross R) (c.unary R P s t)) ?_
  funext p n
  erw [push, ← c.master_hit R]
  exact (c.master R P b a s t p n).push_multi_one
    (stage R p n c.A) (stage R p n c.all) (c.cross R) (c.stageCross R p n)

theorem bounces (y : c.Audience R) :
    Bounces (c.betti R P b a s t y) (c.betti R P b a s t (vunit _)) := by
  obtain ⟨I,hI,l,r,eq⟩ := RawOver.generated y
  let F := tens (c.cross R) (c.unary R P s t)
  refine ⟨I,hI,fun i => F.map (l i),fun i => F.map (r i),?_,
    fun i => c.maps R P b a s t (l i), fun i => c.maps R P b a s t (r i)⟩
  erw [← F.map_id y, ← eq, F.map_sum]
  simp

variable {a} in
/-- All systems of equations admitting these Betti tests are still PP:
combine with `pp_ker`, `PP.pull`, `PP.push`, `PP.inf`. -/
theorem pp_betti (hp : P.Low) (ha : 0 < a) (y : c.Audience R) :
    PP (c.betti R P b a s t y) :=
  (c.bounces R P b a s t y).pp <|
    (c.bounces_unit R P b a s t).pp (pp_sheet R P hp c.x b ha s t)

end Cast

/-- Long readings simultaneously split at all prime powers. -/
theorem split_betti (P : Primary) (hp : P.Low) :
    ∃ β, 2 ≤ β ∧ ∀ (c : Cast) (y : c.Audience R) (b : Backdrop) {a s t}, 0 < a →
      s ≤ b.mass - β * a → b.mass + β * a ≤ t →
      Split (c.betti R P b a s t y) := by
  obtain ⟨β,hβ,be⟩ := split_sheet R P hp
  exact ⟨β,hβ, fun c y b a s t ha hs ht => (c.bounces R P b a s t y).split <|
    (c.bounces_unit R P b a s t).split (be c.x b ha hs ht)⟩

/-! ## Several readings of one section -/

namespace Cast

variable (c : Cast) (P : Primary) (b : Backdrop) (a s : ℝ)

abbrev cut (t u : ℝ) : c.unary R P s t ⟶ c.unary R P s u :=
  RawOver.sumMap fun _ => Pane.crop _ (R.sWire (realAxis c.x)) s t s u

abbrev crop (y : c.Audience R) (t u : ℝ) : c.slot R P s t y ⟶ c.slot R P s u y :=
  ((c.cross R).kron.biAdd.map (c.cut R P s t u) (𝟙 y)).raw

/-- Can take one common long reading and use fixed integral restrictions. -/
theorem crop_reading (y : c.Audience R) {t u : ℝ} (h : u ≤ t) (p n) :
    (c.reading R P b a s t y p n).fire ≫ (R.eye p n).map (c.crop R P s y t u) =
      (c.reading R P b a s u y p n).fire := by
  exact (c.master R P b a s t p n).product_sq (stage R p n c.A) (stage R p n c.all)
    (c.cross R) (c.stageCross R p n) y (c.master R P b a s u p n) (c.cut R P s t u) (by
      erw [c.master_fire R P b a s t, c.master_fire R P b a s u]
      exact R.write_crop _ P p n (b := b) (a := a) (s := s) h)

end Cast

/-! ## The minimal Tate prefix -/

private theorem critical {p : Nat.Primes} (S : Sense R p Unit) (b : Backdrop) {a s}
    (ha : 0 < a) (hs : s ≤ b.mass + a) :
    IsIso (soloShot S (Sense.singleW Primary.tate a)
      ((b.loads s).files (b.mass + a))).arrow := by
  let w := Sense.singleW Primary.tate a
  let z := APcut p s (b.mass + a)
  have hw : (b.atDepth s - (AP s (b.mass + a)).depth).width = -a := by
    rw [Sense.ap_width]
    simp [posPart_eq_self.mpr (sub_nonneg.mpr hs)]
  have k : IsIso ((soloEv S (b.atDepth s)).map (S.π w [z])) := by
    apply (S.reg w z).iso_sections
    · erw [Sense.ap_sub]
      exact S.zero_path w (by rw [hw]; simp [w, Sense.singleW, Real.exp_log ha])
    · erw [Sense.ap_sub]
      exact (S.conc_path w (by rw [hw]; simp [w, Sense.singleW, Real.exp_log ha])).isZero 1 one_ne_zero
  change IsIso ((soloEv S (b.atDepth s)).map (S.π w [z]) ≫
    (readIso S w ((b.loads s).files (b.mass + a))).hom)
  infer_instance

open Limits

private theorem img_iso {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : IsIso (f ≫ g)) :
    IsIso ((imageSubobject f).arrow ≫ g) := by
  let e := factorThruImageSubobject f
  have m : IsIso (e ≫ (imageSubobject f).arrow ≫ g) := by
    simpa [e]
  have : Mono e := mono_of_mono _ ((imageSubobject f).arrow ≫ g)
  have : IsIso e := isIso_of_mono_of_epi e
  exact IsIso.of_isIso_comp_left e _

/-- Ending at the cutoff (relative to the backdrop) already gives an
isomorphism on the Tate Betti image at each prime power. We do not claim
an integral inverse. -/
theorem Cast.prefix_iso (c : Cast) (y : c.Audience R) (b : Backdrop) {a s t}
    (ha : 0 < a) (hs : s ≤ b.mass + a) (ht : b.mass + a ≤ t) (p n) :
    IsIso ((c.betti R Primary.tate b a s t y p n).arrow ≫
      (R.eye p n).map (c.crop R Primary.tate s y t (b.mass + a))) := by
  apply img_iso (c.reading R Primary.tate b a s t y p n).fire
  erw [c.crop_reading R Primary.tate b a s y ht]
  exact (c.master R Primary.tate b a s (b.mass + a) p n).product_iso
    (stage R p n c.A) (stage R p n c.all) (c.cross R) (c.stageCross R p n) y
      (critical R (R.booth c.x p n) b ha hs)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound
