module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Yard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Cost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Clear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Move

/-!
# Dividing by tracking stamps

In a comparison of two tracking approximations, after insertion
of the common filler, a single guard annihilates each *event*
stamp quotient. Thus one can divide by each of the filled stamps,
even simultaneously on all axes (compose the division arrows).
On objects and arrows we express all these compatibilities as
`Sat.Slides`, i.e., saturated arrows becoming ordinary increase
after clearing the stated denominator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

namespace Track

open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Selvage
open scoped Cut RootOrder ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

/-!
## Geometry of loom costs

Target twists give the full intended shape of the approximant; the
common source used to compare two approximants gives its `shadow`,
with free-axis widths reduced by `6ε`.

Thus, uniformly in the (possibly large) fillers, we can price the move
from the source to the target.
-/

namespace Loom
variable {I : Type} [Fintype I]

-- Uniformly use the axis hypotheses of Stage.

def shadow (s : Shape I) (ε : ℝ) : Shape I :=
  s - ∑ i ∈ axes I, bar i (6*ε)

@[simp] theorem shadow_zero [LinearOrder I] (s : Shape I) : shadow s 0 = s := by simp [shadow]

@[simp] theorem shadow_fst [LinearOrder I] (s : Shape I) (ε : ℝ) (i) :
    (shadow s ε).1 i = s.1 i - 6*ε := by
  simp only [shadow, Prod.fst_sub, Pi.sub_apply, Prod.fst_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (mem_axes _), bar_self]
  exact fun _ _ h => bar_ne _ _ h.symm _

@[simp] theorem shadow_snd [LinearOrder I] (s : Shape I) (ε : ℝ) :
    (shadow s ε).2 = s.2 := by simp [shadow, Prod.snd_sum]

def breadth (s : Shape I) : Option I → ℝ
  | none => 0
  | some i => s.1 i

variable [LinearOrder I] {p : Nat.Primes} {b : ℝ}
variable {s : Shape I} {D : Root I} {M ε : ℝ}

theorem width_breadth (h : shapeZ D = s) (i) (hi : i ∈ workset I) :
    D.width i = breadth s i := by
  subst s
  cases i with
  | none => simp at hi
  | some _ => rfl

theorem breadth_cost (s : Shape I) (hε : 0 ≤ ε) :
    ∑ i ∈ workset I, |breadth s i - breadth (shadow s ε) i| =
      Fintype.card I * (6*ε) := by
  calc
    _ = ∑ _i ∈ workset I, 6*ε := by
      apply Finset.sum_congr rfl
      rintro (_|i) hi
      · simp at hi
      · simp [breadth, abs_of_nonneg, hε]
    _ = _ := by simp [workset_card]

theorem breadth_vol (c : ℝ) (s : Shape I) :
    c * ∏ i ∈ workset I, breadth s i = vol c s := by
  have e : workset I = (axes I).map free := by
    ext (_|i) <;> simp
  rw [e, Finset.prod_map]
  rfl

structure Reserve (s : Shape I) (M : ℝ) : Prop where
  one : 1 ≤ M
  bound (i) : |s.1 i| + 6 ≤ M
  fits : s.2.Fits Set.univ (fun _ => M)

omit [LinearOrder I] in
theorem reserve [LinearOrder I] (s : Shape I) : ∃ M, Reserve s M := by
  obtain ⟨b,h⟩ := s.2.exists_fits
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => max (|s.1 i|+6) (b i))).bddAbove
  have e (i) : |s.1 i| + 6 ≤ max 1 M ∧ b i ≤ max 1 M :=
    max_le_iff.mp (le_max_of_le_right (hM ⟨i,rfl⟩))
  exact ⟨max 1 M, le_max_left .., fun i => (e i).1, h.mono fun i _ => (e i).2⟩

theorem Reserve.shadow_budget (h : Reserve s M)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hd : shapeZ D = shadow s ε) :
    Budget (workset I) D (breadth (shadow s ε)) M where
  width := width_breadth hd
  bound := by
    rintro (_|i) hi
    · simp at hi
    · rw [breadth, shadow_fst]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ 6 * ε by positivity)]
      linarith [h.bound i]
  fits := by
    have e : (workset I : Set (Option I)) = Set.range free := by
      ext (_|i) <;> simp [Set.mem_range]
    rw [e, ← SeamTuple.fits_restrict_univ_iff]
    change (shapeZ D).2.Fits Set.univ (fun _ => M)
    rw [hd, shadow_snd]
    exact h.fits

theorem Reserve.budget (h : Reserve s M) (hd : shapeZ D = s) :
    Budget (workset I) D (breadth s) M := by
  simpa using h.shadow_budget le_rfl zero_le_one (hd.trans (shadow_zero s).symm)

/-! ## Targets and sources -/

theorem touch_sprout (a : Cut (Plain I)) : Touch (workset I) (sprout a).val where
  pole i hi := by
    simp only [mem_workset, not_not] at hi
    subst i
    exact Twist.pole_extend_outside _ _ (by simp [Set.mem_range])
  seam i j hi hj := by
    simp only [mem_workset, not_not] at hi hj
    subst i j
    simp

theorem touch_bundle (x : I → Stamp) : Touch (workset I) (bundle x).val := by
  rw [bundle, cut_sum_val]
  refine Finset.sum_induction _ _ (fun _ _ => Touch.add) Touch.zero (fun i _ => ?_)
  rw [stamp_def, Nonneg.coe_add]
  exact (Touch.unary (by simp) _).add (Touch.pair (.inl (by simp)) _)

/-- Decrease used in the approximate kernel. -/
def aim (q : Cut (Fine p I)) (x : I → Stamp) : Cut (Root I) :=
  sprout (trunk q) + bundle x

theorem touch_aim (q : Cut (Fine p I)) (x : I → Stamp) :
    Touch (workset I) (aim q x).val :=
  (touch_sprout _).add (touch_bundle _)

structure Shot (D : Root I) (s : Shape I) (x : Cut (Root I)) : Prop where
  touch : Touch (workset I) x.val
  target : shapeZ (D - x.val) = s

variable {q : Cut (Fine p I)}

theorem shot (D : Root I) {x : I → Stamp}
    (hx : ∀ i, Good p (mass (frond i q).val) (x i)) :
    Shot D (shapeZ D - shape q.val) (aim q x) where
  touch := touch_aim q x
  target := by
    rw [aim, Nonneg.coe_add, map_sub, map_add, shapeZ_sprout, shape_bundle hx, trunk_bars]

omit [LinearOrder I] in
theorem shape_shadow [LinearOrder I] {p : Nat.Primes} {ε : ℝ} {q : Cut (Fine p I)}
    (D : Root I) {t u : I → Stamp}
    (ht : ∀ i, Active p (t i))
    (hu : ∀ i, Good p (weight (t i) + (mass (frond i q).val + 6*ε)) (u i)) :
    shapeZ (D + (bundle t).val - (aim q u).val) =
      shadow (shapeZ D - shape q.val) ε := by
  have tg (i) : Good p (weight (t i)) (t i) := ⟨ht i, rfl⟩
  rw [aim, Nonneg.coe_add, map_sub, map_add, map_add, shapeZ_sprout, shape_bundle tg,
    shape_bundle hu, shadow, ← trunk_bars q]
  simp_rw [map_add, Finset.sum_add_distrib]
  abel

end Loom

/-! ## Passing fee annihilation -/

namespace Stage

open QSlot
variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes} {b : ℝ}
variable {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {C : Type*} [Category* C] [Preadditive C]
variable {X : Sh (Option I) (Root I) (Obj C)}
variable {r : Pole} {c : ℝ} {P : Obj C ⥤ A}
variable [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
variable {a : RayData (Option I) ℝ (Root I)}

variable (h : Stage b X r c P a)
include h

private theorem rule_kills {x y g : Cut (Root I)} (hg : Rule x y g) :
    Killed (QSlot X [x,y]) g := by
  cases hg with
  | @aug x y g hg a b =>
    have m : QSlot.Move X [x,y] [x+a,y+b] (a+b).val := by
      refine ⟨(a+b).property, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl|rfl)
      · exact (killed X List.mem_cons_self).mono (add_le_add le_rfl le_self_add)
      · exact (killed X (List.mem_cons_of_mem _ List.mem_cons_self)).mono
          (add_le_add le_rfl le_add_self)
    rw [add_assoc]
    exact m.killed (h.priced.frame.killed_pair h.sh hg)

section

variable {T C' D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C'] [Abelian C'] [Category* D] [Abelian D]
variable {Y : T ⥤ C'} {Z : T ⥤ D}

omit h in
/-- Transfer annihilation to a quotient after change of coefficients. -/
private theorem transfer_kill {ps : List (Cut T)} {q : Cut T}
    (hq : Killed (QSlot Y ps) q)
    (B : C' ⥤ D) [B.Additive] [PreservesFiniteColimits B]
    (f : Y ⋙ B ⟶ Z) [Epi f]
    (hp : ∀ p ∈ ps, Killed Z p) :
    Killed Z q := by
  have k : Killed (QSlot (Y ⋙ B) ps) q :=
    (hq.map B).of_iso (asIso (comparison Y ps B)).symm
  have : Epi (down ps f hp) := by
    have : Epi (π _ ps ≫ down ps f hp) := by rw [π_down]; infer_instance
    exact epi_of_epi (π _ ps) _
  exact k.of_epi (down ps f hp)

end

variable {E : Sh (Option I) (Root I) A}

private theorem kills_event (v : Retract E (yard b p X P))
    {x y g : Cut (Root I)} (hg : Rule x y g) (ky : Killed E y) :
    Killed (QSlot E [x]) g := by
  let f : (Sh.push P).obj X ⟶ yard b p X P := (Sh.push P).map (π X [seat p b])
  have : Epi f := (Sh.push P).map_epi _
  let B := (Functor.whiskeringRight (Chart (Option I)) _ _).obj P
  have : PreservesFiniteColimits B := ⟨fun _ _ _ => by infer_instance⟩
  let e : X ⋙ B ⟶ QSlot E [x] := f ≫ v.r ≫ π E [x]
  have : Epi e := inferInstanceAs (Epi (f ≫ v.r ≫ π E [x]))
  apply transfer_kill (h.rule_kills hg) B e
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl|rfl)
  · exact killed E List.mem_cons_self
  · exact ky.of_epi (π E _)

private theorem reg_stamp (p : Nat.Primes) (i : I) (x : Stamp) :
    Reg (yard b p X P) (stamp i x) := by
  have hu : Reg (QSlot X [seat p b]) (stamp i x) :=
    h.regular_pair (h.stamp_expected p i x) _ _ (.refl _)
  exact regular_singleton.mp ((regular_singleton.mpr hu).push P)

omit h in
private theorem slide_sum {J T C' : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* C']
    {Y : T ⥤ C'} (s : Finset J) (w u : J → Cut T)
    (hs : ∀ i, Sat.Slides Y ((u i).val - (w i).val) (w i)) :
    Sat.Slides Y ((∑ i ∈ s, u i).val - (∑ i ∈ s, w i).val) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sat.Slides.nonneg Y (le_refl 0) 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa [add_sub_add_comm] using (hs i).add ih

private theorem bundle_slide (v : Retract E (yard b p X P)) {y : Cut (Root I)}
    (ky : Killed E y) {x t u : I → Stamp}
    (hr : ∀ i, Rule (stamp i (t i + x i)) y (stamp i (u i))) :
    Sat.Slides E ((bundle u).val - (bundle t + bundle x).val) (bundle t + bundle x) := by
  simp only [bundle, ← Finset.sum_add_distrib, ← map_add]
  refine slide_sum _ _ _ fun i => Sat.Slides.of_killed ?_ (h.kills_event v (hr i) ky)
  exact reg_retract v (h.reg_stamp p i _)

end Stage

/-! ## Threads -/

namespace Loom
variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes} {b : ℝ}
variable {A : Type*} [Category* A]

/-- Drawing the sections together through a common source `d`, with clearance at
`T`. The clearance twist can be enormous! No quantitative estimates use that
twist itself. -/
structure Stitch (E : Sh (Option I) (Root I) A) (D : Root I) (s : Shape I)
    (ε : ℝ) (d T : Root I) (x : Cut (Root I)) : Prop extends Shot D s x where
  source : shapeZ d = shadow s ε
  low : d ≤ T
  lowTouch : Touch (workset I) (T - d)
  high : D ≤ T
  highTouch : Touch (workset I) (T - D)
  thread : ∃ f : Sat E E (D - x.val - d),
    f.app d T ((add_sub_cancel d _).le.trans ((sub_le_self _ x.property).trans high)) =
      E.map (homOfLE low)

variable {E : Sh (Option I) (Root I) A} {D d T : Root I} {s : Shape I}
variable {ε : ℝ} {x : Cut (Root I)}

private theorem of_slide (hx : Shot D s x) (src : shapeZ d = shadow s ε)
    (low : d ≤ T) (lt : Touch (workset I) (T - d))
    (high : D ≤ T) (ht : Touch (workset I) (T - D))
    (z : Cut (Root I)) (hz : D - x.val + z.val ≤ T)
    (h : Sat.Slides E (D - x.val - d) z) :
    Stitch E D s ε d T x := by
  refine ⟨hx, src, low, lt, high, ht, h.sat, ?_⟩
  have e := (h.refines d (D - x.val) (by simp)).post_eq
    (homOfLE ((sub_le_self _ x.property).trans high)) hz
  rw [Sat.post] at e
  exact e

end Loom

namespace Stage
open Loom
variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes} {b : ℝ}
variable {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {C : Type*} [Category* C] [Preadditive C]
variable {X : Sh (Option I) (Root I) (Obj C)}
variable {r : Pole} {c : ℝ} {P : Obj C ⥤ A}
variable [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
variable {a : RayData (Option I) ℝ (Root I)}
variable (h : Stage b X r c P a)
include h

variable {ε : ℝ} {q : Cut (Fine p I)}
variable {E : Sh (Option I) (Root I) A} {n : ℕ} {B : PhaseBlock p n}

theorem stitch (v : Retract E (yard b p X P))
    (kw : QSlot.Killed E (wedge b B)) (D : Root I) {x y : I → Stamp}
    (hx : ∀ i, Good p (mass (frond i q).val) (x i))
    (hy : ∀ i, Good p (mass (frond i q).val) (y i))
    (hl : ∀ i, CommonLower b B (mass (frond i q).val + 6*ε) i (x i) (y i)) :
    ∃ d T,
      Stitch E D (shapeZ D - shape q.val) ε d T (aim q x) ∧
      Stitch E D (shapeZ D - shape q.val) ε d T (aim q y) := by
  choose t u ht hu hxt hyt using hl
  let T := D + (bundle t).val
  let d := T - (aim q u).val
  suffices ∀ x : I → Stamp, (∀ i, Good p (mass (frond i q).val) (x i)) →
      (∀ i, Rule (stamp i (t i + x i)) (wedge b B) (stamp i (u i))) →
      Stitch E D (shapeZ D - shape q.val) ε d T (aim q x)
    from ⟨d, T, this x hx hxt, this y hy hyt⟩
  clear x y hx hy hxt hyt
  intro x hx hxt
  refine of_slide (shot D hx) (shape_shadow D ht hu)
    (sub_le_self _ (aim q u).property) ?_
    (le_add_of_nonneg_right (bundle t).property) ?_ (bundle t + bundle x) ?_ ?_
  · simpa [d] using touch_aim q u
  · simpa [T] using touch_bundle t
  · calc
      _ = T - (sprout (trunk q)).val := by
        rw [aim, Nonneg.coe_add, Nonneg.coe_add]; unfold T; abel
      _ ≤ _ := sub_le_self _ (sprout (trunk q)).property
  · have e : D - (aim q x).val - d = (bundle u).val - (bundle t + bundle x).val := by
      unfold d T aim
      simp only [Nonneg.coe_add]
      abel
    rw [e]
    exact h.bundle_slide v kw hxt

end Stage

/-! ## Pricing the yarn -/

namespace Loom
variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes} {b : ℝ}
variable {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {D : Root I} {s : Shape I} {ε : ℝ}

def bulk (E : Sh (Option I) (Root I) A) (D : Root I) : ℝ :=
  (elen ((Γ E).obj D)).toReal

def toll (I : Type) [Fintype I] (c M : ℝ) : ℝ :=
  c * (2*M)^(Fintype.card I) * (Fintype.card I * 6)

theorem shot_mono {E : Sh (Option I) (Root I) A}
    (w : Wallet (workset I) E)
    {x : Cut (Root I)} (h : Shot D s x) :
    Mono (QSlot.inc (Γ E) x D) :=
  w.mono_inc _ (by simpa using h.touch)

namespace Stitch
variable {E : Sh (Option I) (Root I) A} {d T : Root I} {x y : Cut (Root I)}

private theorem clear (h : Stitch E D s ε d T x) (w : Wallet (workset I) E) :
    Clear (workset I) h.thread.choose (add_sub_cancel d (D - x.val)).le := by
  refine w.clear_div _ _ h.low ((sub_le_self _ x.property).trans h.high)
    h.lowTouch ?_ h.thread.choose_spec
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  exact h.highTouch.add h.touch

omit [LengthInf A] in
private theorem lift_source (h : Stitch E D s ε d T x) :
    ∃ g : (Γ E).obj d ⟶ (Γ E).obj (D - x.val),
      g ≫ QSlot.inc (Γ E) x D ≫ (Γ E).map (homOfLE h.high) =
        (Γ E).map (homOfLE h.low) := by
  obtain ⟨f,hf⟩ := h.thread
  let t := (sections (Option I) A)
  use t.map (f.app _ _ (add_sub_cancel d (D - x.val)).le)
  rw [QSlot.inc, ← Functor.map_comp]
  change _ ≫ t.map (E.map _) = t.map (E.map _)
  rw [← t.map_comp, Sat.post, hf]

/-- The *same* source embeds through each decrease. -/
theorem both (w : Wallet (workset I) E)
    (hx : Stitch E D s ε d T x) (hy : Stitch E D s ε d T y) :
    ∃ f : (Γ E).obj d ⟶ (Γ E).obj D,
      Mono f ∧ (∃ g, g ≫ QSlot.inc (Γ E) x D = f) ∧
        ∃ g, g ≫ QSlot.inc (Γ E) y D = f := by
  obtain ⟨g,hg⟩ := hx.lift_source
  obtain ⟨f,hf⟩ := hy.lift_source
  have hs := w.mono_inc (homOfLE hx.low) hx.lowTouch
  have ht := w.mono_inc (homOfLE hx.high) hx.highTouch
  refine ⟨_, ?_, ⟨g,rfl⟩, f, ?_⟩
  · have : Mono ((g ≫ QSlot.inc (Γ E) x D) ≫ (Γ E).map (homOfLE hx.high)) := by
      rw [Category.assoc, hg]
      exact hs
    exact mono_of_mono _ ((Γ E).map (homOfLE hx.high))
  · rw [← cancel_mono ((Γ E).map (homOfLE hx.high)),
      Category.assoc, hf, Category.assoc, hg]

end Stitch

variable {J : Type*} [Fintype J] {c M : ℝ}
variable {E : J → Sh (Option I) (Root I) A}

private theorem shots_ledger
    (w : Ledger (workset I) E (fun _ => D) c)
    {x : J → Cut (Root I)} (hx : ∀ j, Shot D s (x j)) :
    Ledger (workset I) E (fun j => D - (x j).val) c :=
  w.down (fun _ => sub_le_self _ (x _).property)
    (fun j => by simpa using (hx j).touch)

private theorem ofReal_sum_bulk
    (w : ∀ j, Wallet (workset I) (E j)) (D : J → Root I) :
    ENNReal.ofReal (∑ j, bulk (E j) (D j)) =
      ∑ j, elen ((Γ (E j)).obj (D j)) := by
  unfold bulk
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_toReal ((w j).finite _)

private theorem sum_bulk_le {d d' : J → Root I}
    (w : ∀ j, Wallet (workset I) (E j))
    (f : ∀ j, (Γ (E j)).obj (d j) ⟶ (Γ (E j)).obj (d' j))
    {q : ℝ} (hq : 0 ≤ q)
    (h : ∑ j, elen (cokernel (f j)) ≤ ENNReal.ofReal q) :
    ∑ j, bulk (E j) (d' j) ≤ ∑ j, bulk (E j) (d j) + q := by
  have hn : 0 ≤ ∑ j, bulk (E j) (d j) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg hn hq), ENNReal.ofReal_add hn hq,
    ofReal_sum_bulk w, ofReal_sum_bulk w]
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← erk_add_elen_cokernel (f j)]
  exact add_le_add (erk_le_elen_source _) le_rfl

theorem sum_cost (w : Ledger (workset I) E (fun _ => D) c)
    (hM : Reserve s M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {d T : J → Root I} {x : J → Cut (Root I)}
    (hx : ∀ j, Stitch (E j) D s ε (d j) (T j) (x j)) :
    ∑ j, bulk (E j) (D - (x j).val) ≤ ∑ j, bulk (E j) (d j) + ε * toll I c M := by
  refine sum_bulk_le w.wallet (fun j =>
    (sections _ _).map ((hx j).thread.choose.app _ _ (add_sub_cancel _ _).le)) ?_ ?_
  · have := w.nonneg
    have : 0 ≤ M := zero_le_one.trans hM.one
    unfold toll
    positivity
  have w' := shots_ledger w (fun j => (hx j).toShot)
  refine le_trans (w'.cost w.wallet hM.one
    (fun j => hM.shadow_budget hε hε1 (hx j).source)
    (fun j => hM.budget (hx j).target) _ _
    (fun j => (hx j).clear (w.wallet j))) ?_
  rw [breadth_cost s hε, workset_card]
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold toll; ring))

theorem sum_bulk_eq (w : Ledger (workset I) E (fun _ => D) c)
    (hs : Fits s)
    {x : J → Cut (Root I)} (hx : ∀ j, Shot D s (x j)) :
    ∑ j, bulk (E j) (D - (x j).val) = vol c s := by
  have volnn : 0 ≤ vol c s := mul_nonneg w.nonneg (Finset.prod_nonneg fun i _ => hs.nn i)
  have sum_nn : 0 ≤ ∑ j, bulk (E j) (D - (x j).val) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_eq_ofReal_iff sum_nn volnn, ofReal_sum_bulk w.wallet, ← breadth_vol]
  refine (shots_ledger w hx).rectangle ?_ (fun j => width_breadth (hx j).target) ?_
  · intro j
    have hn := hs.null
    rw [← (hx j).target] at hn
    rintro (_|i) hi
    · simp at hi
    rintro (_|k) hk
    · simp at hk
    exact hn i k
  · rintro (_|i) hi
    · simp at hi
    exact hs.nn i

end Loom
end Track
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
