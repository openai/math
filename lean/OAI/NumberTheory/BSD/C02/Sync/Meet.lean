module
public import OAI.NumberTheory.BSD.C02.Sync.Tune
import OAI.NumberTheory.HeckeWeil.G.Pivot
import OAI.NumberTheory.HeckeWeil.AR.Escape
import OAI.NumberTheory.HeckeWeil.AR.Fold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sync

open HeckeWeil.AR HeckeWeil.G Web Emp Filter
open scoped Topology

variable {F : Frame} [Copies F] {A B : F}

section

variable {X : Web F} [Lat X] [Blocks X]

lemma Test.capped (m : Test A) : Capped (m.eval X) := by
  induction m with
  | anchor _ _ => simp
  | act _ _ ih => simp only [eval]; exact ih.gact _
  | ten _ _ ih j => simp only [eval]; exact ih.gten j
  | stack I _ ih =>
    simp only [eval]
    obtain ⟨t,h⟩ := (eventually_all.mpr fun i => (ih i).eventually).exists
    exact (inCap_stack I h).capped
  | mix I g _ ih =>
    obtain ⟨a,b,h,k⟩ := ih
    refine ⟨a,b, ?_, ?_⟩
    · simpa using (mix_le_iff I g _ _).mpr h
    · simpa using (mix_le_iff I g _ _).mpr k

def screen (t : ℝ) (z w : X A) :=
  shift z (2*t) ⊕ᵍ shift w (-(2*t))

lemma screen_dist (t : ℝ) (z w : X A) :
    dist (screen t z w) (screen t 0 0) = dist (z ⊕ᵍ w) (0 ⊕ᵍ 0) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [screen, dist_sq_pairStack]

variable [Conic X] {x y z w : X A}

lemma screen_elim {t : ℝ} (hx : InCap (-t) t x) (hy : InCap (-t) t y)
    (hz : InCap (-t) t z) (hw : InCap (-t) t w) :
    pair (shear x y) (screen t z w) =
    (pair (x ⊓ y) (shift z (2*t)) + pair (x ⊔ y) (shift w (-(2*t)))) / 2 := by
  have a : anchor t ≤ shift z (2*t) := by
    simpa only [show -t + 2*t = t by ring] using (hz.shift (2*t)).1
  have b : shift w (-(2*t)) ≤ anchor (-t) := by
    simpa only [show t + -(2*t) = -t by ring] using (hw.shift (-(2*t))).2
  have h := congrArg (fun u => pair u (screen t z w))
    (shear_cadd x y _ _ (b.trans hx.1) (b.trans hy.1) (hx.2.trans a) (hy.2.trans a))
  simp only [screen, pair_cadd_left, add_right_inj] at h
  rw [screen, pair_comm, h, pair_comm, pair_pairStack]

lemma screen_limit (hx : Tight x) (hy : Tight y) (hz : Capped z) (hw : Capped w) :
    Tendsto (fun t => pair (shear x y) (screen t z w) - pair (shear x y) (screen t 0 0))
      atTop (𝓝 ((pair (x ⊓ y) z + pair (x ⊔ y) w) / 2)) := by
  let a (t) := clip x (-t) t
  let b (t) := clip y (-t) t
  have approx : Tendsto (fun t => shear (a t) (b t)) atTop (𝓝 (shear x y)) := by
    -- as in Pivot.touch_shear
    refine ((continuous_mix ..).tendsto _).comp (tendsto_stack _ ?_)
    rintro (_|_)
    · exact hx.tendsto_clip
    · exact hy.tendsto_clip
  have s := (((hx.tendsto_clip.inf_nhds hy.tendsto_clip).pair (tendsto_const_nhds (x := z))).add
    ((hx.tendsto_clip.sup_nhds hy.tendsto_clip).pair (tendsto_const_nhds (x := w)))).div_const 2
  have d := (tendsto_iff_dist_tendsto_zero.mp approx).mul_const (dist (z ⊕ᵍ w) (0 ⊕ᵍ 0))
  rw [zero_mul] at d
  refine s.congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ d
  filter_upwards [eventually_ge_atTop (0 : ℝ), hz.eventually, hw.eventually,
    (capped_zero (X := X A)).eventually] with t ht hz' hw' h0
  have ha : InCap (-t) t (a t) := inCap_clip _ (by linarith)
  have hb : InCap (-t) t (b t) := inCap_clip _ (by linarith)
  have e : (pair (a t ⊓ b t) z + pair (a t ⊔ b t) w) / 2 =
      pair (shear (a t) (b t)) (screen t z w) - pair (shear (a t) (b t)) (screen t 0 0) := by
    rw [screen_elim ha hb hz' hw', screen_elim ha hb h0 h0]
    simp only [pair_shift_right, pair_zero_right]
    ring
  rw [e, Real.dist_eq, ← screen_dist t]
  have h := abs_cross_le (shear (a t) (b t)) (shear x y) (screen t z w) (screen t 0 0)
  rw [cross_eq] at h
  convert h using 2
  ring

end

variable {J : Type} [Fintype J] [Nonempty J]
  {W : J → Web F} [∀ i, Lat (W i)] [∀ i, Blocks (W i)] [∀ i, Conic (W i)]

lemma Attuned.sort {x y : prod W A} (hx : Tight x) (hy : Tight y)
    (h : Attuned (shear x y)) :
    Attuned (x ⊓ y) ∧ Attuned (x ⊔ y) := by
  have total (m n : Test A) (i j : J) :
      pair (pr i (x ⊓ y)) (m.eval (W i)) + pair (pr i (x ⊔ y)) (n.eval (W i)) =
      pair (pr j (x ⊓ y)) (m.eval (W j)) + pair (pr j (x ⊔ y)) (n.eval (W j)) := by
    have e (k : J) := screen_limit ((tight_iff _).mp hx k) ((tight_iff _).mp hy k)
      m.capped n.capped
    simp only [pr_inf, pr_sup]
    refine (div_left_inj' (show (2:ℝ) ≠ 0 by norm_num)).mp
      (tendsto_nhds_unique_of_eventuallyEq (e i) (e j) (.of_forall fun t => ?_))
    have s (p q : Test A) :
        pair (shear (pr i x) (pr i y)) (screen t (p.eval (W i)) (q.eval (W i))) =
        pair (shear (pr j x) (pr j y)) (screen t (p.eval (W j)) (q.eval (W j))) := by
      simpa [screen, pr_shear, stack_two, Test.eval_slide] using
        h.agrees (.stack Slots.two (Slots.lr (p.slide (2*t)) (q.slide (-(2*t))))) i j
    exact congrArg₂ (· - ·) (s m n) (by simpa using s (.anchor _ 0) (.anchor _ 0))
  constructor
  · exact ⟨hx.inf hy, fun m i j => by simpa using total m (.anchor _ 0) i j⟩
  · exact ⟨hx.sup hy, fun m i j => by simpa using total (.anchor _ 0) m i j⟩

namespace Towers

/-! Binary trees of finite meets (or joins), filtered by height. -/

def node {L : Type*} [Lattice L] : Bool → L → L → L
  | false => (· ⊓ ·)
  | true => (· ⊔ ·)

inductive Level {X : Web F} [Lat X] (s : SetsOf X) (p : Bool) {A : F} :
    ℕ → X A → Prop
  | leaf {x} (hx : x ∈ s A) : Level s p 0 x
  | fork {n} {x y} (hx : Level s p n x) (hy : Level s p n y) :
    Level s p (n+1) (node p x y)

def anyLevel {X : Web F} [Lat X] (s : SetsOf X) (p : Bool) : SetsOf X :=
  fun _ => {x | ∃ n, Level s p n x}

namespace Level

variable {s : SetsOf (prod W)} {p : Bool} {m n : ℕ} {x : prod W A}

omit [Copies F] [∀ i, Blocks (W i)] [∀ i, Conic (W i)] in
lemma up (hx : Level s p n x) (e : n ≤ m) : Level s p m x := by
  induction e with
  | refl => exact hx
  | step _ ih =>
    have h := fork ih ih
    rwa [show node p x x = x by cases p <;> simp [node]] at h

variable (b : Book s)
include b

omit b [Copies F] [∀ i, Blocks (W i)] [∀ i, Conic (W i)] in
lemma lift (hx : Level s p n x) (f : prod W A → prod W B)
    (hf : ∀ u v, f (node p u v) = node p (f u) (f v))
    (hs : ∀ z ∈ s A, Level s p m (f z)) :
    Level s p (m+n) (f x) := by
  induction hx with
  | leaf hx => exact hs _ hx
  | fork _ _ i j => rw [hf]; exact fork i j

omit b [Copies F] [∀ i, Blocks (W i)] [∀ i, Conic (W i)] in
lemma map (hx : Level s p n x) (f : prod W A → prod W B)
    (hf : ∀ u v, f (node p u v) = node p (f u) (f v))
    (hs : Set.MapsTo f (s A) (s B)) :
    Level s p n (f x) := by
  rw [← zero_add n]
  exact hx.lift f hf fun _ hz => leaf (hs hz)

lemma gate (g : A ⟶ᵍ B) (hx : Level s p n x) : Level s p n (g ▷ᵍ x) :=
  hx.map _ (fun u v => by cases p <;> simp [node, Lat.act_inf, Lat.act_sup])
    (fun _ => b.gate g)

lemma mixing (I : Slots) (g : I.GLQ) {x : prod W (F.copy I ▣ A)} (hx : Level s p n x) :
    Level s p n (mix I g x) :=
  hx.map _ (fun u v => by cases p <;> simp [node, Blocks.mix_inf, mix_sup])
    (fun _ => b.mixing I g)

lemma scale (t : ℝ) (hx : Level s p n x) : Level s p n (dil t x) :=
  hx.map _ (fun u v => by cases p <;> simp [node, dil_inf, dil_sup])
    (fun _ hz => b.dilation hz t)

lemma tensor (hx : Level s p n x) {y : prod W B} (hy : Level s p m y) :
    Level s p (m+n) (x ⊗ᵍ y) :=
  hx.lift (· ⊗ᵍ y) (fun u v => by cases p <;> simp [node, Lat.inf_ten, Lat.sup_ten])
    fun z hz => hy.map (z ⊗ᵍ ·) (fun u v => by cases p <;> simp [node, ten_inf, ten_sup])
      (fun _ => b.tensor hz)

lemma array (I : Slots) {x : I → prod W A} (hx : ∀ i, Level s p n (x i)) :
    Level s p n (stack I x) := by
  induction n generalizing x with
  | zero =>
    apply leaf
    apply b.array I
    have h {z : prod W A} : Level s p 0 z → z ∈ s A
      | leaf h => h
    exact fun i => h (hx i)
  | succ n ih =>
    have h {z : prod W A} : Level s p (n+1) z →
        ∃ u v, Level s p n u ∧ Level s p n v ∧ z = node p u v
      | fork hu hv => ⟨_, _, hu, hv, rfl⟩
    choose u v hu hv e using fun i => h (hx i)
    have k : stack I x = node p (stack I u) (stack I v) := by
      rw [funext e]
      cases p
      · exact Blocks.stack_inf ..
      · exact Blocks.stack_sup ..
    rw [k]; exact fork (ih hu) (ih hv)

lemma attuned (hx : Level s p n x) : Attuned x := by
  induction n generalizing A with
  | zero =>
    cases hx with
    | leaf h => exact b.attuned h
  | succ n ih =>
    cases hx with
    | @fork _ u v hu hv =>
      have g : Level s p n (shear u v) := by
        apply mixing b
        apply array b
        rintro (_|_)
        · exact hu
        · exact hv
      have e := Attuned.sort (ih hu).tight (ih hv).tight (ih g)
      cases p
      · exact e.1
      · exact e.2

end Level

variable {s : SetsOf (prod W)}

lemma extend (b : Book s) (p : Bool) : Book (anyLevel s p) where
  test m := ⟨_, .leaf (b.test m)⟩
  attuned := by rintro _ _ ⟨n,h⟩; exact h.attuned b
  tensor := by rintro _ _ _ _ ⟨n,h⟩ ⟨m,k⟩; exact ⟨_, h.tensor b k⟩
  dilation := by rintro _ _ ⟨n,h⟩ t; exact ⟨_, h.scale b t⟩
  gate := by rintro _ _ g _ ⟨n,h⟩; exact ⟨_, h.gate b g⟩
  mixing := by rintro _ I g _ ⟨n,h⟩; exact ⟨_, h.mixing b I g⟩
  array := by
    intro _ I x hx
    choose n h using show ∀ i, ∃ k, Level s p k (x i) from hx
    obtain ⟨m,l⟩ := Finite.exists_le n
    exact ⟨m, Level.array b I fun i => (h i).up (l i)⟩

lemma node_mem (h : Maximal Book s) (p : Bool) {x y} (hx : x ∈ s A) (hy : y ∈ s A) :
    node p x y ∈ s A :=
  h.2 (extend h.1 p) (fun _ _ hz => ⟨_, .leaf hz⟩)
    _ ⟨_, .fork (.leaf hx) (.leaf hy)⟩

end Towers

namespace Book

variable {s : SetsOf (prod W)} (h : Maximal Book s)
include h

lemma inf_mem {x y} (hx : x ∈ s A) (hy : y ∈ s A) : x ⊓ y ∈ s A :=
  Towers.node_mem h false hx hy

lemma sup_mem {x y} (hx : x ∈ s A) (hy : y ∈ s A) : x ⊔ y ∈ s A :=
  Towers.node_mem h true hx hy

lemma shift_mem {x} (hx : x ∈ s A) (t : ℝ) : shift x t ∈ s A :=
  h.1.slide h.1.toRotClosed hx t

lemma len_pr {x} (hx : x ∈ s A) (i : J) : len (pr i x) = len x :=
  (h.1.attuned hx).longitude i

lemma call_pr {x y} (hx : x ∈ s A) (hy : y ∈ s A) (i : J) :
    call (pr i x) (pr i y) = call x y := by
  ext t
  rw [call, call, gap_eq, gap_eq, ← pr_shift, ← pr_inf, len_pr h hy,
    len_pr h (inf_mem h hy (shift_mem h hx t))]

lemma dist_pr {x y} (hx : x ∈ s A) (hy : y ∈ s A) (i : J) :
    dist (pr i x) (pr i y) = dist x y := by
  have u := h.1.attuned hx
  have v := h.1.attuned hy
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← (area_exact_iff u.tight).mpr v.tight,
    ← (area_exact_iff (u.pr_tight i)).mpr (v.pr_tight i)]
  simp only [area, call_pr h hx hy, call_pr h hy hx]

lemma size_pr {x} (hx : x ∈ s A) (i : J) : size (pr i x) = size x :=
  dist_pr h hx (h.1.zero _) i

lemma center {x} (hx : x ∈ s A) (i : J) [TrivialCenter (W i)] (hx0 : len x = 0) :
    Center x := by
  rw [Center, ← size_pr h hx i, ← size_pr h (h.1.tensor hx hx) i, pr_ten]
  exact TrivialCenter.center _ ((len_pr h hx i).trans hx0)

lemma half_mem {x y} (hx : x ∈ s A) (hy : y ∈ s A) :
    halfChord x y ∈ s A := by
  suffices (halfChord x y, halfChord x y) ∈ s A ×ˢ s A from this.1
  refine closure_minimal ?_ ((closed h A).prod (closed h A))
    (Fold.limit (h.1.attuned hx).tight (h.1.attuned hy).tight)
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact ⟨hx, hy⟩
  | cons t l ih =>
    have a := shift_mem h ih.1 t
    have b := shift_mem h ih.2 (-t)
    exact ⟨inf_mem h a b, sup_mem h a b⟩

lemma geoconvex (A : F) : Geoconvex (s A) := by
  intro x hx y hy
  refine halfTime_induction _ ((closed h A).preimage
    (show Continuous (chord x y) by fun_prop)) (by simpa using hx) (by simpa using hy) ?_
  intro _ _ a b
  rw [chord_convexComb]
  exact half_mem h a b

end Book

end OAI.NumberTheory.BSD.C02.Sync
