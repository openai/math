import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import OAI.CategoryTheory.BigradedDG.LayerModules

/-!
Successively removing simple summands bounds the multiplicities of the graded layers seen by the
detectors.
-/

namespace OAI.CategoryTheory.BigradedDG.GradedLayers

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S : Morita.BundledCategory} {I : Type} {f : I → S} {x y z : S} {d e : Degree}
  {X Y Z : Cochain}

structure DetectorFamily (f : I → S) where
  lines : S.PositiveGenerators f
  atGen : ∀ i, Detector f i

namespace DetectorFamily
open Function
variable (R : DetectorFamily f)

def peak (x : S) (i : I) (d : Degree) :=
  Support (evalChain (R.atGen i).module x) (-d)

lemma allowed_of_peak {ok i} (b : S.GeneratedInDegrees f ok x) (p : R.peak x i d) : ok i d := by
  obtain ⟨j, e, h, m⟩ := support_at_generator _ b p
  obtain ⟨rfl, v⟩ := (R.atGen i).support_generator j _ m
  simpa only [neg_add_eq_zero.mp v] using h

lemma finite_peaks (x : S) : Set.Finite {p : I × Degree | R.peak x p.1 p.2} := by
  obtain ⟨_, h, b⟩ := exists_finite_build (R.lines.generates.build R.lines.isComplete x)
  exact h.subset (fun _ p => R.allowed_of_peak b p)

/-- Total multiplicity space as a product. -/
abbrev Layers (x : S) := ∀ i, (R.atGen i).module.cohomology () x

def map (a : S.cohomology x y) : R.Layers y →ₗ[ℂ] R.Layers x where
  toFun v i := v i ◁ a
  map_add' u v := funext fun i => by rw [Pi.add_apply,map_add]; rfl
  map_smul' c u := funext fun i => by rw [Pi.smul_apply,map_smul]; rfl

def size (x : S) : ℕ := Module.finrank ℂ (R.Layers x)

lemma map_injective {a : S.cohomology x y} {b} (h : a ⋄ b = S.underlying.one y) :
    Injective (R.map a) :=
  fun _ _ e => funext fun i => act_inj h (congrFun e i)

/-- Multiplicity space for a shifted generator. -/
lemma one_line {i} (c : S.ShiftedIso (f i) z d) :
    ∃ b : R.Layers z, b i = (R.atGen i).unit ◁ c.inv ∧
      ∀ v : R.Layers z, ∃ a : ℂ, v = a • b := by
  classical
  let b : R.Layers (f i) := Pi.single i (R.atGen i).unit
  have hi : b i = (R.atGen i).unit := Pi.single_eq_same ..
  refine ⟨R.map c.inv b, congrArg (· ◁ c.inv) hi, fun v => ?_⟩
  obtain ⟨a, h⟩ := (R.atGen i).span R.lines (v i ◁ c.val)
  refine ⟨a, R.map_injective c.cancel.1 ?_⟩
  have e : R.map c.val (R.map c.inv b) = b := by
    funext j
    change (b j ◁ c.inv) ◁ c.val = _
    rw [Morita.rightAction_assoc, c.cancel.2, Morita.rightAction_one]
  rw [map_smul, e]
  funext j
  by_cases n : j = i
  · subst j
    rw [Pi.smul_apply, hi]
    exact h
  · exact ((R.atGen j).gen_zero n _).trans ((R.atGen j).gen_zero n _).symm

variable {a : S.cohomology x y} {b : S.cohomology y z} {w : S.cohomology z x}

lemma lift_left (t : S.PerfectTriangle a b w) : Exact (R.map a) (R.map w) := by
  intro v
  constructor
  · intro h
    choose u e using fun i => (t.right (R.atGen i).module ()).fg.lift (y := v i) (congrFun h i)
    exact ⟨u, funext e⟩
  · rintro ⟨u, rfl⟩
    exact funext fun i => (t.right (R.atGen i).module ()).fg.comp (u i)

lemma lift_mid (t : S.PerfectTriangle a b w) : Exact (R.map b) (R.map a) := by
  intro v
  constructor
  · intro h
    choose u e using fun i => (t.right (R.atGen i).module ()).hf.lift (y := v i) (congrFun h i)
    exact ⟨u, funext e⟩
  · rintro ⟨u, rfl⟩
    exact funext fun i => (t.right (R.atGen i).module ()).hf.comp (u i)

lemma finite (x : S) : Module.Finite ℂ (R.Layers x) := by
  induction R.lines.generates.build R.lines.isComplete x with
  | cell i d _ z c =>
    obtain ⟨v, _, h⟩ := R.one_line c
    exact .of_surjective ((LinearMap.id (R := ℂ) (M := ℂ)).smulRight v)
      (fun u => (h u).imp fun _ => Eq.symm)
  | zero x hx =>
    have : Subsingleton (R.Layers x) :=
      ⟨fun _ _ => funext fun _ => (act_zero hx _).trans (act_zero hx _).symm⟩
    infer_instance
  | retract r _ i => exact .of_injective (R.map r.out) (R.map_injective r.id)
  | ext t _ _ i j =>
    obtain ⟨a, b, _, t⟩ := t.perfectTriangle
    refine .of_exact (f := R.map b) (g := (R.map a).rangeRestrict)
      (fun v => ?_) (LinearMap.surjective_rangeRestrict _)
    exact (Subtype.ext_iff ..).trans (R.lift_mid t v)

lemma size_lt (t : S.PerfectTriangle a b w) {i} (c : S.ShiftedIso (f i) z d)
    (n : ((R.atGen i).unit ◁ c.inv) ◁ b ≠ 0) :
    R.size x < R.size y ∧ ∀ j e, R.peak x j e → R.peak y j e := by
  obtain ⟨v, vi, span⟩ := R.one_line c
  have ne : R.map b v ≠ 0 := fun h => n (by rw [← vi]; exact congrFun h i)
  -- Thus injected last layer, so surjection middle onto first.
  have nil (u : R.Layers x) : R.map w u = 0 := by
    have h : R.map b (R.map w u) = 0 :=
      funext fun j => (t.right (R.atGen j).module ()).gh.comp (u j)
    obtain ⟨k, hk⟩ := span (R.map w u)
    rw [hk, map_smul] at h
    rw [hk, (smul_eq_zero.mp h).resolve_right ne, zero_smul]
  constructor
  · have := R.finite x
    have := R.finite y
    have s : Surjective (R.map a) := fun u => (R.lift_left t u).mp (nil u)
    refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_surjective s) (fun e => ?_)
    have k := (R.lift_mid t _).mpr ⟨v, rfl⟩
    exact ne ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm).mpr s
      (k.trans (map_zero _).symm))

  · classical
    rintro j e ⟨u, g, ne⟩
    have k : (Pi.single j u : R.Layers x) j ◁ w = 0 := congrFun (nil (Pi.single j u)) j
    rw [Pi.single_eq_same] at k
    obtain ⟨v, gv, rfl⟩ := (t.right (R.atGen j).module ()).fg.graded_zero g k
    exact ⟨v, gv, fun h => ne (by rw [h, map_zero, LinearMap.zero_apply])⟩

end DetectorFamily

end

end OAI.CategoryTheory.BigradedDG.GradedLayers

namespace OAI.CategoryTheory.BigradedDG.GradedLayers

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S : Morita.BundledCategory} {I : Type} {f : I → S} {x y z : S} {d e : Degree}
  {X Y Z : Cochain}

namespace DetectorFamily
variable (R : DetectorFamily f)

/-! ## Cutting off a layer -/

lemma exists_top_peak (x : S) (n : S.one x ≠ 0) :
    ∃ i d, R.peak x i d ∧ HomQBound f x (-d.2) ∧
      ∀ j e, R.peak x j e → e.2 ≤ d.2 ∧ (e.2 = d.2 → totalDegree e ≤ totalDegree d) := by
  obtain ⟨i, e, ⟨v, g, ne⟩, F⟩ := exists_hom_to_generator R.lines n
  have m : R.peak x i (-e) := by
    rw [peak, neg_neg]
    exact ⟨_, ((R.atGen i).quotient.mapCohomology (i := ()) (j := x)).map_degree g,
      fun h => ne ((R.atGen i).injective_below_bound F le_rfl _ g h)⟩
  let U := {a : I × Degree | R.peak x a.1 a.2 ∧ a.2.2 = -e.2}
  have non : U.Nonempty := ⟨(i, -e), m, rfl⟩
  have finite : U.Finite := (R.finite_peaks x).subset fun _ h => h.1
  obtain ⟨⟨j, d⟩, ⟨m', h⟩, mx⟩ := U.exists_max_image (fun p => totalDegree p.2) finite non
  change d.2 = -e.2 at h
  refine ⟨j, d, m', by rwa [h, neg_neg], fun k b p => ?_⟩
  rw [h]
  refine ⟨?_, fun eq => mx (k, b) ⟨p, eq⟩⟩
  have h : e.2 + 0 ≤ -b.2 := bound R.lines F (R.atGen k).generator_q_nonnegative p
  omega

lemma peak_of_triangle (t : S.FormsTriangle x y z) {i} (p : R.peak y i d) :
    R.peak x i d ∨ R.peak z i d := by
  obtain ⟨_, _, _, u⟩ := t.perfectTriangle
  exact (support_mid (u.right (R.atGen i).module ()).rotate.rotate p).symm

lemma not_peak_of_zero (t : S.one x = 0) {i} : ¬ R.peak x i d :=
  R.allowed_of_peak (ok := fun _ _ => False) (.zero _ t)

structure TopLayer (x y z : S) (i : I) (d : Degree) : Prop where
  tri : S.FormsTriangle x y z
  peak : R.peak y i d
  sub j e : R.peak x j e → R.peak y j e
  top j e : R.peak y j e → e.2 ≤ d.2 ∧ (e.2 = d.2 → totalDegree e ≤ totalDegree d)
  hom_supported : Support (S.homComplex y (f i)) (-d)

set_option backward.isDefEq.respectTransparency false in
lemma induction_top_layer (P : S → Prop) (nil : ∀ x, S.one x = 0 → P x)
    (stepCase : ∀ x y z i d, S.ShiftedIso (f i) z d → R.TopLayer x y z i d → P x → P y)
    (y : S) : P y := by
  induction y using (measure R.size).wf.induction with
  | h y ih =>
    by_cases n : S.one y = 0
    · exact nil y n
    obtain ⟨i, d, p, F, mx⟩ := R.exists_top_peak y n
    obtain ⟨v, g, ne⟩ := p
    obtain ⟨w, gw, rfl⟩ := (R.atGen i).surjective_below_bound (d := -d) F le_rfl v g
    have wn : w ≠ 0 := fun e => ne (by rw [e, map_zero])
    let c := R.lines.isComplete.shift.some.iso d (f i)
    have gb : Morita.Homogeneous 0 (c.val ⋄ w) := by simpa using c.gr.mul gw
    obtain ⟨x, _, _, u⟩ := R.lines.isComplete.perfectTriangle_middle gb
    obtain ⟨lt, sub⟩ := R.size_lt u c (by
      rw [Morita.rightAction_assoc, ← Morita.cohomComp_assoc, c.cancel.2, Morita.id_cohomComp,
          Detector.act_unit]
      exact ne)
    exact stepCase x y _ i d c
      ⟨u.formsTriangle, ⟨_, g, ne⟩, sub, mx, ⟨w, gw, wn⟩⟩ (ih x lt)

lemma build (x : S) : S.GeneratedInDegrees f (R.peak x) x := by
  induction x using R.induction_top_layer with
  | nil x n => exact .zero x n
  | stepCase x y z i d c s h =>
    exact .ext s.tri (build_mono s.sub h) (.cell i d s.peak z c)

end DetectorFamily

end

end OAI.CategoryTheory.BigradedDG.GradedLayers

namespace OAI.CategoryTheory.BigradedDG.GradedLayers

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S : Morita.BundledCategory} {I : Type} {f : I → S} {x y z : S} {d e : Degree}
  {X Y Z : Cochain}

namespace DetectorFamily
variable (R : DetectorFamily f)

lemma peak_cell {i j} (c : S.ShiftedIso (f i) z d) (p : R.peak z j e) : j = i ∧ e = d :=
  R.allowed_of_peak (ok := fun j e => j = i ∧ e = d) (.cell i d ⟨rfl, rfl⟩ _ c) p

include R in
lemma delta_nonnegative {i j} (m : Support (S.homComplex (f i) (f j)) d) : 0 ≤ totalDegree d := by
  rcases (h_nonpositive R.lines m).2 with h|⟨rfl,_⟩
  · exact h.le
  · exact le_rfl

lemma above (x : S) (n : ℤ) :
    (∃ i d, R.peak x i d ∧ n < totalDegree d) →
    ∃ i d, R.peak x i d ∧ n < totalDegree d ∧ Support (S.homComplex x (f i)) (-d) := by
  induction x using R.induction_top_layer with
  | nil x h =>
    rintro ⟨_, _, p, _⟩
    exact (R.not_peak_of_zero h p).elim
  | stepCase x y z i d c s ih =>
    rintro ⟨j, e, p, t⟩
    by_cases best : n < totalDegree d
    · exact ⟨i, d, s.peak, best, s.hom_supported⟩

    have px : R.peak x j e := by
      refine (R.peak_of_triangle s.tri p).resolve_right (fun q => ?_)
      obtain ⟨_, rfl⟩ := R.peak_cell c q
      exact best t
    obtain ⟨k, b, q, t', m⟩ := ih ⟨j, e, px, t⟩
    obtain ⟨_, _, _, u⟩ := s.tri.perfectTriangle
    have qy := s.sub k b q
    refine ⟨k, b, qy, t', support_second (u.pre _).rotate.rotate (fun bad => ?_) m⟩
    have clash := h_nonpositive R.lines (act_support (M := S.yoneda (f k)) c.cancel.1 c.gr bad)
    rcases clash.2 with h | ⟨h,_⟩
    · rw [totalDegree_add, totalDegree_add, totalDegree_step] at h
      change 0 < -b.1 + -b.2 + 1 + (d.1 + d.2) at h
      unfold totalDegree at best t'
      omega
    · have qeq : -b.2 + 0 + d.2 = 0 := congrArg Prod.snd h
      have := (s.top k b qy).2 (by omega)
      omega

lemma below (x : S) (n : ℤ) :
    (∃ i d, R.peak x i d ∧ totalDegree d < n) →
    ∃ i d, R.peak x i d ∧ totalDegree d < n ∧ Support (S.homComplex (f i) x) d := by
  induction x using R.induction_top_layer with
  | nil x h =>
    rintro ⟨_, _, p, _⟩
    exact (R.not_peak_of_zero h p).elim
  | stepCase x y z i d c s ih =>
    obtain ⟨_, _, _, u⟩ := s.tri.perfectTriangle
    rintro ⟨j, e, p, t⟩
    by_cases earlier : ∃ k b, R.peak x k b ∧ totalDegree b < n
    · obtain ⟨k, b, q, t', m⟩ := ih earlier
      have qy := s.sub k b q

      refine ⟨k, b, qy, t', support_first (u.post _) (fun bad => ?_) m⟩
      have a := post_support c.cancel.1 c.grInv bad

      obtain ⟨h, best⟩ := s.top k b qy
      have q0 : 0 ≤ (b.2 - 0) + -d.2 := q_nonnegative R.lines a
      have d0 : 0 ≤ (b.1 - 1 + -d.1) + ((b.2 - 0) + -d.2) := R.delta_nonnegative a
      unfold totalDegree at best
      omega
    have td : totalDegree d < n := by
      have q := (R.peak_of_triangle s.tri p).resolve_left (fun a => earlier ⟨j, e, a, t⟩)
      rwa [← (R.peak_cell c q).2]
    -- Lift an identity.
    have id : Support (S.homComplex (f i) z) d := by
      rw [← zero_add d]
      exact post_support c.cancel.2 c.gr ⟨_, S.underlying.one_degree _, R.lines.nonzero _⟩
    refine ⟨i, d, s.peak, td, support_second (u.post _) (fun bad => ?_) id⟩
    obtain ⟨k, b, q, a⟩ := support_at_target_generator (R.build x) bad
    have big : ¬ totalDegree b < n := fun v => earlier ⟨k, b, q, v⟩
    rcases (h_nonpositive R.lines a).2 with h|⟨h,_⟩
    · change 0 < (d.1+1-b.1) + (d.2+0-b.2) at h
      unfold totalDegree at td big
      omega
    · have qeq : d.2 + 0 - b.2 = 0 := congrArg Prod.snd h
      have := (s.top k b (s.sub k b q)).2 (by omega)
      omega

lemma depth (a : Morita.BundledCategory.diagonalZero (R.peak x))
    (b : Morita.BundledCategory.diagonalZero (R.peak y)) :
    Morita.VanishesBelow (S.homComplex x y) 0 := by
  intro d t
  exact fun _ g => by
    by_contra n
    obtain ⟨i, e, h, m⟩ := support_at_source_generator (R.build x) ⟨_, g, n⟩
    obtain ⟨j, k, v, p⟩ := support_at_target_generator (R.build y) m
    have h₁ := a _ _ h
    have h₂ := b _ _ v
    have h₃ : 0 ≤ (d.1 + e.1 - k.1) + (d.2 + e.2 - k.2) := R.delta_nonnegative p
    unfold totalDegree at t h₁ h₂
    omega

lemma split (t : S.FormsTriangle x y z) (h : ∀ i d e, R.peak x i d → ¬ R.peak z i e)
    (i d) : R.peak y i d ↔ R.peak x i d ∨ R.peak z i d := by
  obtain ⟨_, _, _, u⟩ := t.perfectTriangle
  refine ⟨R.peak_of_triangle t, ?_⟩
  let seq := (u.right (R.atGen i).module ()).rotate.rotate
  rintro (p|p)
  · exact support_second seq (by simpa only [peak, neg_neg] using h i d (-(-d+step)) p) p
  · have n : ¬ R.peak x i (-(-d-step)) := fun q => h _ _ _ q p
    exact support_first seq (by simpa only [peak, neg_neg] using n) p

def peaks : S.ShiftSupport f where
  occurs := R.peak
  builds x _ := ⟨fun b _ _ => R.allowed_of_peak b, fun h => build_mono h (R.build x)⟩
  fin := R.finite_peaks
  below := R.below
  above := R.above
  nonnegativeHoms _ _ a b := ⟨R.depth a b, R.depth b a⟩
  split := R.split

end DetectorFamily

end

end OAI.CategoryTheory.BigradedDG.GradedLayers

/-! We follow the q-filtration/layer argument with concrete models for reading layer
multiplicities. -/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open GradedLayers

def GradedLayers.detectorFamily {S : Morita.BundledCategory} {I : Type} (f : I → S)
    (l : S.PositiveGenerators f) :
    DetectorFamily f :=
  ⟨l, fun i => (detector l i).some⟩

def layerDetectors : Morita.BundledCategory.HasShiftSupport where
  shiftSupport f l := (detectorFamily f l).peaks

end

end OAI.CategoryTheory.BigradedDG
