module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Trials.LimitBasic

/-!
# Boxes in the quotient

A frequency upper bound means: some representative satisfies the bound
with error O(η) eventually. We use these predicates separately for each
signed coordinate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE

namespace Trials

open Filter

variable {ι T σ : Type} [Fintype ι] {K : ℝ} {B : T → Band ι} {E : Set (Word T)}
    {P : σ → Rect ι} (N : Trials K B E P)

def half (j : Face ι) (b : ℝ) (x : N.R) : Prop :=
  ∃ (y : N.Rep) (r : ℝ), N.classOf y = x ∧
    ∀ᶠ i in N.l, (N.s i).X.Bound home (normal (N.s i).e j)
      (b + r * (N.s i).η) (N.eval i y)

def freq (j : Face ι) : Gauge N.R ℝ where
  cell b := {
    carrier := {x | N.half j b x}
    zero_mem' := by
      refine ⟨0,0,map_zero _,Eventually.of_forall fun i => ?_⟩
      rw [map_zero]
      exact Gauge.Cap.zero
    neg_mem' := by
      rintro _ ⟨x,r,rfl,hx⟩
      refine ⟨-x,r,map_neg ..,hx.mono fun i h => ?_⟩
      rw [map_neg]
      exact h.neg
    add_mem' := by
      rintro _ _ ⟨x,r,rfl,hx⟩ ⟨y,s,rfl,hy⟩
      refine ⟨x+y,max r s,map_add ..,?_⟩
      filter_upwards [hx,hy] with i h₁ h₂
      have hn := (N.fits i).η_pos.le
      rw [map_add]
      exact Gauge.Cap.add
        (h₁.mono (by gcongr; exact le_max_left ..))
        (h₂.mono (by gcongr; exact le_max_right ..)) }
  growing := by
    rintro _ _ h _ ⟨x,r,rfl,hx⟩
    exact ⟨x,r,rfl,hx.mono fun _ hi => hi.mono (by gcongr)⟩
  unit := by
    refine ⟨1,0,map_one _,Eventually.of_forall fun i => ?_⟩
    rw [map_one, zero_mul, add_zero]
    exact Gauge.Cap.one
  prod := by
    rintro a b _ _ ⟨x,r,rfl,hx⟩ ⟨y,s,rfl,hy⟩
    refine ⟨x*y,r+s,map_mul ..,?_⟩
    filter_upwards [hx,hy] with i h₁ h₂
    rw [map_mul]
    exact (h₁.mul h₂).mono (by apply le_of_eq; ring)

abbrev lies (j : Face ι) := (N.freq j).Cap

theorem lies_iff (j : Face ι) (b : ℝ) (x : N.R) :
    N.lies j b x ↔ N.half j b x := Iff.rfl

theorem cut_keeps {j : Face ι} {b : ℝ} {x : N.R}
    (hx : N.lies j b x) (a : ℝ) :
    N.lies j b (N.cut a x) := by
  obtain ⟨x,r,rfl,he⟩ := (N.lies_iff ..).mp hx
  exact ⟨N.cutRep a x,r,rfl,he.mono fun _ h => h.sliced radial a⟩

/-- A single slice above any eventually valid face kills the class. -/
theorem tail_kill {j : Face ι} {b : ℝ} {x : N.R} (hx : N.lies j b x)
    (g : N.I → ℝ)
    (hg : ∀ r : ℝ, ∀ᶠ i in N.l, b + r * (N.s i).η < g i) :
    N.screen (fun i => [(-normal (N.s i).e j,-g i)]) x = 0 := by
  obtain ⟨x,r,rfl,he⟩ := (N.lies_iff ..).mp hx
  rw [screen_class, ← map_zero N.classOf]
  apply N.eq_of_eventually
  filter_upwards [he,hg r] with i h₁ h₂
  rw [map_zero, eval_screen, Sky.screen_cons, Sky.screen_nil, Sky.slice_flip]
  exact sub_eq_zero.mpr (h₁.edge h₂).fixed.symm

theorem conflict {j : Face ι} {a b : ℝ} {x : N.R}
    (ha : N.lies j a x) (hb : N.lies (flipSide j) b x) (h : a+b < 0) :
    x = 0 := by
  obtain ⟨r,har,hrb⟩ := exists_between (show a < -b by linarith)
  have hk := N.tail_kill ha (fun _ => r) (fun s =>
    (N.error_small s (sub_pos.mpr har)).mono (fun _ hs => by linarith only [hs]))
  obtain ⟨y,s,rfl,hy⟩ := (N.lies_iff ..).mp hb
  rw [screen_class] at hk
  refine Eq.trans (N.eq_of_eventually ?_) hk
  filter_upwards [hy,N.error_small s (show 0 < -r-b by linarith)] with i hi hs
  rw [normal_flip] at hi
  exact (hi.edge (show _ < -r by linarith only [hs])).fixed.symm

theorem fixes (b : Face ι → ℝ) {x : N.R} (hx : ∀ j, N.lies j (b j) x) :
    N.project b x = x := by
  obtain ⟨x,rfl⟩ := N.onto x
  symm
  rw [project, screen_class, ← sub_eq_zero, ← map_sub, N.null]
  intro a
  have hall (j : Face ι) :
      ∀ᶠ i in N.l, (N.s i).X.Tick (N.s i).c (a * (N.s i).β)
        ((N.s i).X.slice home (-(normal (N.s i).e j)) (-(b j + N.pad i)) (N.eval i x)) := by
    have hk := N.tail_kill (hx j) (fun i => b j + N.pad i)
      (fun r => (N.pad_large r).mono (fun _ h => by gcongr))
    rw [screen_class, N.null] at hk
    exact hk a
  filter_upwards [eventually_all.mpr hall] with i hi
  rw [map_sub, eval_screen]
  exact Sky.tick_outside hi

abbrev lo := N.freq (none,true)
abbrev hi := N.freq (none,false)

def boxGauge : Gauge N.R (Band ι) where
  cell w := {
    carrier := {x | ∀ i s, N.lies (some i,s) (edge (i,s) w) x}
    zero_mem' := fun _ _ => Gauge.Cap.zero
    neg_mem' := fun hx i s => (hx i s).neg
    add_mem' := fun hx hy i s => (hx i s).add (hy i s) }
  growing := fun _ _ h _ hx i s => (hx i s).mono (edge_mono _ h)
  unit := by intro i s; rw [map_zero]; exact Gauge.Cap.one
  prod := by
    intro a b x y hx hy i s
    rw [map_add]
    exact (hx i s).mul (hy i s)

abbrev boxed := N.boxGauge.Cap

theorem packed_iff (l h : ℝ) (w : Band ι) (x : N.R) :
    (∀ j, N.lies j (edges l h w j) x) ↔
    N.hi.Cap (-l) x ∧ N.lo.Cap h x ∧ N.boxed w x := by
  constructor
  · exact fun hx => ⟨hx (none,false), hx (none,true), fun i s => hx (some i,s)⟩
  · rintro ⟨hl,hh,hb⟩ (⟨_|i, s⟩)
    · cases s
      · exact hl
      · exact hh
    · exact hb i s

theorem boxed_inf {w w' : Band ι} {x : N.R} (h : N.boxed w x) (h' : N.boxed w' x) :
    N.boxed (w ⊓ w') x := by
  intro i s
  rw [edge_inf]
  rcases le_total (edge (i,s) w) (edge (i,s) w') with hl|hl
  · rw [inf_eq_left.mpr hl]
    exact h i s
  · rw [inf_eq_right.mpr hl]
    exact h' i s

theorem cut_box {w : Band ι} {x : N.R} (h : N.boxed w x) (a : ℝ) :
    N.boxed w (N.cut a x) :=
  fun i s => N.cut_keeps (h i s) a

theorem box_empty (w : Band ι) (i : ι) (hw : (w i).1 + (w i).2 < 0)
    (x : N.R) (h : N.boxed w x) : x = 0 :=
  N.conflict (h i true) (h i false) hw

theorem high_zero (x : N.R) : N.hi.Cap 0 x := by
  obtain ⟨x,rfl⟩ := N.onto x
  refine ⟨x,0,rfl,Eventually.of_forall fun i => ?_⟩
  rw [zero_mul, add_zero]
  exact ((N.s i).X.positive home _).bound

theorem cut_low (b : ℝ) (x : N.R) : N.lo.Cap b (N.cut b x) := by
  obtain ⟨x,rfl⟩ := N.onto x
  refine ⟨N.cutRep b x,0,rfl,Eventually.of_forall fun i => ?_⟩
  rw [zero_mul, add_zero]
  exact ((N.s i).X.slice_lo ..).bound

theorem cut_high (b : ℝ) (x : N.R) : N.hi.Cap (-b) (x - N.cut b x) := by
  obtain ⟨x,rfl⟩ := N.onto x
  rw [cut_class, ← map_sub]
  refine ⟨_,0,rfl,Eventually.of_forall fun i => ?_⟩
  rw [zero_mul, add_zero, map_sub]
  exact ((N.s i).X.slice_hi home radial _ _).bound

end Trials
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
