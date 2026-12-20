module

public import OAI.NumberTheory.BSD.C09.Mask.Plans
public import OAI.NumberTheory.BSD.C09.Mask.Tags
public import OAI.NumberTheory.BSD.C09.Mask.Smooth
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Mesh penalty calculus

Inside the finite-mesh proof we use cell penalties, always charging
all cells (even the ones not in any portion). For cells that miss all
portions the target is the top cut and there is no effect on the degree.

Paint a cell's hard constraint over (the cylinder of) the previous mask.
`cond_paint` isolates the new condition with its target.

Also collect the arithmetic of error budgets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C09.Mask

open HeckeWeil.AR Filter

variable {α β L M N : Type*}

def Exact (d : Plan) (P : Tags α) : Prop :=
  ∀ p ∈ P, d.Exact p.1

lemma Exact.on {d : Plan} {P : Tags α} (h : Exact d P) (f : α → β) :
    Exact d (P.on f) := by
  intro _ hq
  obtain ⟨p,hp,rfl⟩ := (P.mem_on ..).mp hq
  exact h _ hp

lemma eventually_exact_tags (P : Tags α) : ∀ᶠ i in (ultra : Filter Index), Exact (plan i) P := by
  induction P with
  | nil => simp [Exact]
  | cons p ps ih =>
    filter_upwards [eventually_exact p.1, ih] with i hp hps
    exact List.forall_mem_cons.mpr ⟨hp,hps⟩

def penalties [Top α] (l : List Cell) (P : Tags α) : Penalty α :=
  ⟨charges l P⟩

@[simp] lemma penalties_nil [Top α] (P : Tags α) : penalties [] P = 0 := rfl

lemma penalties_cons [Top α] (c : Cell) (l : List Cell) (P : Tags α) :
    penalties (c::l) P = Penalty.one c.h (target c P) + penalties l P := by
  ext
  simp [penalties,charges]

lemma penalties_on [Top α] [Top β] (l : List Cell) (P : Tags α) (f : α → β) (h : f ⊤ = ⊤) :
    penalties l (P.on f) = (penalties l P).push f :=
  Penalty.ext (charges_on l P f h)

lemma Exact.penalize [RankLat L] {d : Plan} {P : Tags L} (h : Exact d P)
    (ha : P.Apart) (D : Degree L) :
    D.penalize (penalties d.cells P) = D.penalize P.penalty :=
  D.penalize_congr fun x _ =>
    charge_exact ha h (gap x) (gap_of_le le_top)

lemma Exact.smooth [RankLat L] {d : Plan} {P : Tags L} (h : Exact d P)
    (ha : P.Apart) (D : Degree L) (X : L) (t : ℝ) :
    D.smoothPressure X d.n t (penalties d.cells P) =
      D.smoothPressure X d.n t P.penalty := by
  unfold Degree.smoothPressure Degree.pressureBetween
  rw [h.penalize ha D]

section

open scoped NNReal

variable [CompleteLattice M]

structure Pattern (m : Portion → M) : Prop where
  inside {p q : Portion} : p.Inside q → m q ≤ m p
  glue (a b c : ℝ≥0) : m ⟨a,b+c⟩ = m ⟨a,b⟩ ⊓ m ⟨a+b,c⟩
  empty (a) : m ⟨a,0⟩ = ⊤

lemma Pattern.top : Pattern (fun _ => (⊤ : M)) where
  inside _ := le_rfl
  glue _ _ _ := (inf_idem _).symm
  empty _ := rfl

variable {m : Portion → M}

lemma Pattern.map [CompleteLattice N] (hm : Pattern m) (f : M → N)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (ht : f ⊤ = ⊤) :
    Pattern (fun p => f (m p)) where
  inside h := by
    rw [← inf_eq_left, ← hi, inf_eq_left.mpr (hm.inside h)]
  glue a b c := by rw [hm.glue, hi]
  empty a := by rw [hm.empty, ht]

def paint (m : Portion → M) (c : Cell) (D : M) (p : Portion) : M :=
  m p ⊓ (if c.x ∈ p then D else ⊤)

lemma Pattern.paint (hm : Pattern m) (c : Cell) (D : M) : Pattern (paint m c D) where
  inside {p q} h := inf_le_inf (hm.inside h) (by
    by_cases hx : c.x ∈ p
    · simp [hx,h.mem hx]
    · simp [hx])
  glue a b d := by
    unfold C09.Mask.paint
    rw [hm.glue, inf_inf_inf_comm (m ⟨a,b⟩)]
    split_ifs <;> simp_all [Portion.mem_add]
  empty a := by
    unfold C09.Mask.paint
    rw [hm.empty]
    simp [Portion.mem_iff]
end

lemma cond_paint [RankLat L] [RankLat M] [RankLat N]
    (T : Rect L M N) (m : Portion → M) (c : Cell) (D : M)
    {P : Tags L} (ha : P.Apart) :
    P.cond T (paint m c D) = P.cond T m ⊓ T.cross (target c P) D := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · exact P.inf_mono fun _ _ => T.cross_mono le_rfl inf_le_left
  · by_cases h : ∃ p ∈ P, c.x ∈ p.1
    · obtain ⟨p,hp,hx⟩ := h
      rw [target_of_hit ha hp hx]
      exact (Tags.cond_le _ _ hp).trans (T.cross_mono le_rfl (by
        rw [paint, ite_eq_left hx]
        exact inf_le_right))
    · push Not at h
      rw [target_of_miss h, T.cross_top_left]
      exact le_top
  · refine (Tags.le_cond_iff ..).mpr fun p hp => ?_
    rw [paint, T.cross_inf_right]
    apply inf_le_inf (Tags.cond_le _ _ hp)
    split
    · rename_i hx; rw [target_of_hit ha hp hx]
    · rw [T.cross_top_right]
      exact le_top

/-! ## Error invariant

During the finite-mesh induction use this estimate with

* f(z): soft pressure as function of width, at translation z;
* x: rank of the masked probe with tags.

At the base of the induction (empty cell list), there are no penalties,
and the star theorem gives convergence.
-/

open Hardening
open scoped Topology

variable {Z : Type*} {late : Filter Z}

def Estimate (late : Filter Z) (B : ℝ) (n : ℕ) (l : List Cell) (t x : ℝ)
    (f : Z → ℝ → ℝ) : Prop :=
  ∀ᶠ z in late, |x - smooth n t (f z)| ≤
    (B+B) / (n:ℝ) + (total l : ℝ) * (K B / n)

variable {B t x : ℝ} {n : ℕ} {l : List Cell} {f g : Z → ℝ → ℝ}

lemma Estimate.nil (hB : 0 < B) (hn : 0 < n)
    (hs : ∀ z, |f z t - smooth n t (f z)| ≤ B / n)
    (hf : Tendsto (fun z => f z t) late (𝓝 x)) :
    Estimate late B n [] t x f := by
  have h := (Metric.tendsto_nhds.mp hf) (B / n) (by positivity)
  filter_upwards [h] with z hz
  simpa [add_div] using
    (abs_sub_le x (f z t) (smooth n t (f z))).trans
      (add_le_add (by rw [← Real.dist_eq, dist_comm]; exact hz.le) (hs z))

lemma Estimate.cons (c : Cell) (h : Estimate late B n l t x g)
    (hs : ∀ᶠ z in late, |smooth n t (f z) - smooth n t (g z)| ≤ c.h * (K B / n)) :
    Estimate late B n (c::l) t x f := by
  filter_upwards [h,hs] with z hz hg
  refine (abs_sub_le x (smooth n t (g z)) _).trans ?_
  rw [abs_sub_comm (smooth n t (g z)), total_cons, NNReal.coe_add]
  cash only [hz,hg]

def rate (B : ℝ) : ℝ := 3 * B + K B

lemma Estimate.final {d : Plan} (h : Estimate late B d.n d.cells t x f)
    (hB : 0 ≤ B)
    (hs : ∀ z, |f z t - smooth d.n t (f z)| ≤ B / d.n) :
    ∀ᶠ z in late, |x - f z t| ≤ rate B * d.err := by
  filter_upwards [h] with z hz
  refine (abs_sub_le x (smooth d.n t (f z)) _).trans ?_
  rw [abs_sub_comm (smooth ..)]
  refine (add_le_add hz (hs z)).trans ?_
  unfold rate Plan.err
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  cash only [hB,K_nonneg hB,NNReal.coe_nonneg (total d.cells)]

end OAI.NumberTheory.BSD.C09.Mask
