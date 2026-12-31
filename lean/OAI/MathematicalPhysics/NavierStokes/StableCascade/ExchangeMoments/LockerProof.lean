module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Shelf
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.AsymptoticField.Entropy.JetEntropy
import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated


open OAI.Analysis.AsymptoticField Entropy
open Hyperfinite SeparatedParameters
open SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol

namespace Code

open scoped FastVector

section Recovery

variable [Scale]

/-! ### Recovering from value codes

Recovery lemma. Periodic fields on a timeline, valuation modeling up
to spatial grade `m`, with raw spare derivative moderately bounded.
Coding their *values* uniformly to each polynomial accuracy suffices.
The decoder does not have to use genuine tape data or satisfy bounds:
we may renovate its result using a spare-order candidate.
-/

variable [p : Params] {m : ℕ}

abbrev length := scalePower (p.S 218)
abbrev Tape (m : ℕ) (i : ℕ) := SmTime m (length i)
abbrev Map := ℝ → R3 → R3

/-- Spatial box. -/
def room (i : ℕ) : Set R3 := {x | ‖x‖ ≤ length i}

def close (i : ℕ) (E : ℝ) (f : Tape m i) (g : Map) : Prop :=
  ∀ t, ∀ x ∈ room i, ‖f t x - g t x‖ ≤ scalePower E i

/-- Decode through one value accuracy on the entire timeline, in a periodic box. -/
def reads (E : ℝ) (f : ∀ i, Tape m i) (g : RepresentativeSequence Map) : Prop :=
  Ev i, close i E (f i) (g i)

theorem reads_of_growth {C E : ℝ} {f : ∀ i, Tape m i} {g : RepresentativeSequence Map} (hCE : C < E)
    (h : ∀ (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3), (Ev i, x i ∈ room i) →
      (fun i => f i (t i) (x i) - g i (t i) (x i)) ≼ scalePower C) : reads E f g :=
  holds_all_dep.mpr fun t => holds_all_dep.mpr fun x =>
    holds_imp.mpr fun hx => growth_iff_le_scalePower.mp (h t x hx) _ hCE

def stamped (i : ℕ) (K : ℝ) (f : Tape m i) : Prop := ‖f.order (m + 1)‖ ≤ scalePower K i

abbrev loss (m : ℕ) := interpCost 1 ^ (m + 1) * 2

def fine (m : ℕ) (K A : ℝ) : ℝ :=
  ((m : ℝ) + 1) * A - m * K

theorem restore {i} {A K : ℝ} {u v : Tape m i} {g}
    (h : stamped i K u) (hu : close i (fine m K A) u g)
    (k : stamped i K v) (hv : close i (fine m K A) v g) :
    ‖u - v‖ ≤ loss m * scalePower A i := by
  apply SmTime.norm_le_iff.mpr
  intro t
  have hi : ‖(u.order (m + 1)) t - (v.order (m + 1)) t‖ ≤ 2 * scalePower K i := by
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add
      ((SmTime.norm_apply_le ..).trans h) ((SmTime.norm_apply_le ..).trans k))
  have hjet : JetBoundOn (m + 1) 1 1 (⇑((u - v) t)) univ (2 * scalePower K i) :=
    SolX.norm_le_iff.mp hi
  have low (x) : ‖(u - v) t x‖ ≤ 2 * scalePower (fine m K A) i := by
    have hL : 0 < length i := scalePower_pos ..
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
    have hb : x + perShift (length i) k ∈ room i :=
      (norm_le_of_mem_perBox_three hL.le hk).trans (by linarith)
    rw [← ((u - v) t).per.perShift _ k, two_mul]
    rw [SmTime.sub_apply, SolX.sub_apply,
      ← sub_sub_sub_cancel_right _ _ (g t (x + perShift (length i) k))]
    exact (norm_sub_le ..).trans (add_le_add (hu t _ hb) (hv t _ hb))
  let θ : ℝ := (m : ℝ) / (m + 1)
  apply SolX.norm_le_iff.mpr
  intro x _
  refine ((hjet.subset (subset_univ _)).interp zero_lt_one (fun y _ => low y)
    (show 0 ≤ θ by unfold θ; positivity)
    (by unfold θ; rw [div_le_one (by positivity)]; linarith)
    (by push_cast; unfold θ; rw [div_mul_cancel₀ _ (by positivity)])).weaken ?_
  have he : fine m K A * (1 - θ) + K * θ = A := by
    unfold fine θ
    field_simp
    ring
  have pw (a b) : (2 * scalePower a i) ^ b = (2 : ℝ) ^ b * scalePower (a * b) i := by
    rw [Real.mul_rpow (by norm_num) (scalePower_pos ..).le]
    rw [scalePower, scalePower, Real.rpow_mul (Scale.pos i).le]
  rw [pw, pw, mul_mul_mul_comm, ← scalePower_add_apply, he, ← Real.rpow_add (by norm_num),
    sub_add_cancel, Real.rpow_one, ← mul_assoc]

def eligible (s : Set (FPath m)) : Set (∀ i, Tape m i) :=
  {f | ∃ x ∈ s, Represents f x}

def volume (s : Set (FPath m)) (K : ℕ) : Set (FPath m) :=
  {x | x ∈ s ∧ ∃ f, Represents f x ∧ (Ev i, stamped i K (f i))}

theorem recover {s : Set (FPath m)} {d : ℝ}
    (hs : ∀ x ∈ s, Spare x)
    (h : ∀ C, Decodes d (reads C) (eligible s)) : LowBits d s := by
  -- Work in countably many volumes, imposing a uniform spare-order bound.
  suffices ∀ K, LowBits d (volume s K) by
    refine (LowBits.iUnion this).subset fun x hx => ?_
    obtain ⟨f, hf, A, hA⟩ := hs _ hx
    obtain ⟨K, hK⟩ := exists_nat_gt A
    exact mem_iUnion.mpr ⟨K, hx, f, hf, growth_iff_le_scalePower.mp hA _ hK⟩
  intro K
  apply LowBits.of_precision
  intro A
  let C := fine m K A
  -- Replace a fine value code by an arbitrary compatible spare-class tape.
  let P (i) (g) (u : Tape m i) := stamped i K u ∧ close i C u g
  refine (h C).map (fun i g => Classical.epsilon (P i g)) ?_
  rintro x ⟨hx, f, hf, hcost⟩
  refine ⟨f, ⟨x, hx, hf⟩, fun g hg => ?_⟩
  rw [← sub_add_sub_cancel _ f]
  refine Growth.add ?_ (((hf.eq_iff (represents_reprSeq _)).mp rfl) A)
  have hl : 0 < loss m := by
    have := interpCost_pos 1
    unfold loss; positivity
  apply BoundedBy.growth
  refine ⟨loss m, hl, ?_⟩
  unfold reads at hg
  filter_upwards [hg, hcost] with i hgt hi
  obtain ⟨hf, hv⟩ := Classical.epsilon_spec (p := P i (g i)) ⟨f i, hi, hgt⟩
  rw [abs_scalePower]
  exact restore hf hv hi hgt

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

def shelf (s : Set Y) : ℕ → Set Y
  | 0 => s ∪ {0}
  | n + 1 =>
    let t := shelf s n
    t ∪ (fun z : Y × Y => z.1 + z.2) '' (t ×ˢ t) ∪
      (fun z : 𝓡 × Y => z.1 • z.2) '' (univ ×ˢ t)

omit p in
theorem span_low [ModelVectorSpace Y Y₀] {s : Set Y} {d : ℝ} (hd : 0 ≤ d) (hs : LowBits d s) :
    LowBits d (Submodule.span 𝓡 s : Set Y) := by
  have r : LowBits d (univ : Set 𝓡) := by
    apply LowBits.of_finrank hd
    refine Growth.mono_scalePower ?_ hd
    rw [scalePower_zero]
    exact Growth.const _
  have mono : Monotone (shelf s) := monotone_nat_of_le_succ fun _ _ h => Or.inl (Or.inl h)
  have bits (n) : LowBits d (shelf s n) := by
    induction n with
    | zero => exact hs.union (LowBits.singleton _ hd)
    | succ n ih =>
      exact (ih.union ((ih.prod ih).image (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd))).union
        ((r.prod ih).image (NearlyInternalOn.id.fst.smul NearlyInternalOn.id.snd))
  refine (LowBits.iUnion bits).subset fun x hx => mem_iUnion.mpr ?_
  exact Submodule.span_induction (p := fun x _ => ∃ n, x ∈ shelf s n)
    (fun _ h => ⟨0, Or.inl h⟩) ⟨0, Or.inr rfl⟩
    (fun x y _ _ ⟨i, hi⟩ ⟨j, hj⟩ =>
      ⟨max i j + 1, Or.inl (Or.inr
        ⟨(x, y), ⟨mono (le_max_left ..) hi, mono (le_max_right ..) hj⟩, rfl⟩)⟩)
    (fun a y _ ⟨i, hi⟩ => ⟨i + 1, Or.inr ⟨(a, y), ⟨trivial, hi⟩, rfl⟩⟩)
    hx

end
end Recovery

/-!
### Power-time charts

For fixed exponent n, read times on each side as
$a + (b-a)z^{n+1}/2$ or $b - (b-a)z^{n+1}/2$. A Prism
fee then covers from the center to within $N^{-n-1}$ (relative)
of either edge, at a price *independent* of n.
-/

section
variable {K : Type} [Field K]

def reach (n : ℕ) (a b z : K) := ((b - a) / 2) * z ^ (n + 1)

def chart (side : Bool) (n : ℕ) (a b z : K) :=
  if side then b - reach n a b z else a + reach n a b z

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem reach_bounds (side : Bool) (n : ℕ) {a b z : K} (hab : a < b) (hz : z ∈ Ioc 0 1) :
    0 < reach n a b z ∧
    reach n a b z ≤ chart side n a b z - a ∧
    reach n a b z ≤ b - chart side n a b z := by
  have h := half_pos (sub_pos.mpr hab)
  refine ⟨mul_pos h (pow_pos hz.1 _), ?_⟩
  have : reach n a b z ≤ (b - a) / 2 :=
    mul_le_of_le_one_right h.le (pow_le_one₀ hz.1.le hz.2)
  have hr : reach n a b z ≤ b - a - reach n a b z :=
    le_sub_iff_add_le.mpr ((add_le_add this this).trans_eq (add_halves _))
  unfold chart
  split
  · rw [sub_right_comm, sub_sub_cancel]
    exact ⟨hr, le_rfl⟩
  · rw [add_sub_cancel_left, ← sub_sub]
    exact ⟨le_rfl, hr⟩

theorem chart_mem (side : Bool) (n : ℕ) {a b z : K} (hab : a < b) (hz : z ∈ Ioc 0 1) :
    chart side n a b z ∈ Ioo a b := by
  obtain ⟨h, h₁, h₂⟩ := reach_bounds side n hab hz
  exact ⟨sub_pos.mp (h.trans_le h₁), sub_pos.mp (h.trans_le h₂)⟩

end

lemma hitReach (n : ℕ) {a b z t : ℝ} (hab : a < b) (hz : z ∈ Ioc 0 1)
    (ht : t ∈ Icc 0 ((b - a) / 2)) :
    ∃ y ∈ Icc z 1, |t - reach n a b y| ≤ (b - a) * z ^ (n + 1) := by
  have h : 0 < (b - a) * z ^ (n + 1) := mul_pos (sub_pos.mpr hab) (pow_pos hz.1 _)
  rcases le_total t (reach n a b z) with hle | hle
  · refine ⟨z, ⟨le_rfl, hz.2⟩, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    unfold reach
    linarith only [ht.1, h]
  · obtain ⟨y, hy, he⟩ := intermediate_value_Icc hz.2 (f := reach n a b)
      (by unfold reach; fun_prop) (show t ∈ _ from ⟨hle, by simpa [reach] using ht.2⟩)
    exact ⟨y, hy, by rw [he, sub_self, abs_zero]; exact h.le⟩

variable [Scale]

def Hit (n : ℕ) (i : ℕ) (a b t : ℝ) (x : Bool × ℝ) : Prop :=
  x.2 ∈ Icc (scalePower (-1) i) 1 ∧
  |t - chart x.1 n a b x.2| ≤ (b - a) * scalePower (-1) i ^ (n + 1)

theorem hit (n i : ℕ) {a b t : ℝ} (hab : a < b) (ht : t ∈ Ico a b) :
    ∃ x, Hit n i a b t x := by
  have hc {t} := hitReach (t := t) (z := scalePower (-1) i) n hab
    ⟨scalePower_pos .., by simpa [scalePower_zero] using scalePower_mono (show (-1 : ℝ) ≤ 0 by norm_num) i⟩
  rcases le_total (t - a) ((b - a) / 2) with h | h
  · obtain ⟨y, hy, h⟩ := hc ⟨sub_nonneg.mpr ht.1, h⟩
    exact ⟨(false, y), hy, by simpa [chart, ← sub_sub] using h⟩
  · obtain ⟨y, hy, h⟩ := hc ⟨sub_nonneg.mpr ht.2.le, by linarith⟩
    refine ⟨(true, y), hy, ?_⟩
    rw [abs_sub_comm]
    simpa only [chart, ↓reduceIte, sub_right_comm b] using h

def clip (n i) (a b t : ℝ) := Classical.epsilon (Hit n i a b t)

variable [p : Params]

/-! ### The bit budget -/

abbrev Space := Fin 3 → ℝ
abbrev ticks (q : ℝ) := 8 * q
abbrev Input := ℝ × Space
abbrev Raster := Input → Space

def studio (i : ℕ) : Set Space := {x | ‖x‖ ≤ length i}

theorem studio_k : KSet (shadow studio : Set AsymptoticVector3) := by
  exact ⟨studio, fun _ hx => poly_iff_represents.mp (Growth.of_le_scalePower hx).polyGrowth, rfl⟩

theorem studio_of {i} {x : R3} (h : x ∈ room i) : x.ofLp ∈ studio i :=
  le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j =>
    PiLp.norm_apply_le x j) h

def glass (i : ℕ) : Set Input := Icc (scalePower (-1) i) 1 ×ˢ studio i
def pane : Set (𝓡 × AsymptoticVector3) := shadow glass

abbrev rounds (q : ℝ) : Set (𝓡 × AsymptoticVector3) := {y | ‖y‖ ≤ Real.exp (-q)}

theorem one_le_length (i : ℕ) : 1 ≤ length i := by
  simpa [scalePower_zero] using scalePower_mono (p.S_pos 218).le i

theorem glass_bound {i z} (hz : z ∈ glass i) : ‖z‖ ≤ length i := by
  refine max_le ?_ hz.2
  rw [Real.norm_of_nonneg ((scalePower_pos ..).le.trans hz.1.1)]
  exact hz.1.2.trans (one_le_length _)

theorem pane_range {x} (h : x ∈ pane) : x.1 ∈ Icc (cpowN (-1)) 1 := by
  obtain ⟨z, hz, hx⟩ := h
  exact ⟨(represents_cpowN _).le hx.fst (hz.mono fun _ h => h.1.1),
    hx.fst.le Represents.one (hz.mono fun _ h => h.1.2)⟩

theorem pane_pos {x} (h : x ∈ pane) : x.1 ∈ Ioc 0 1 :=
  ⟨lt_of_lt_of_le (cpowN_pos _) (pane_range h).1, (pane_range h).2⟩

omit [Scale] p in
theorem finrank_input : Module.finrank ℝ Input = 4 := by simp [Input, Space]

theorem prism {q d} (hq : p.S 218 ≤ q / 2) (hd : ticks q ≤ d) :
    Decodes d (fun (f : 𝓡 × AsymptoticVector3 → AsymptoticVector3) g => RepOn g f pane)
      (JetEntropy.lit q pane) := by
  have convex (i) : Convex ℝ (glass i) := by
    refine (convex_Icc ..).prod ?_
    simpa only [studio, Metric.closedBall, dist_zero_right] using
      convex_closedBall (0 : Space) (length i)
  exact JetEntropy.shadows
    (show 0 < q by linarith [p.S_pos 218])
    (d := d) (by rw [finrank_input]; push_cast; unfold ticks at hd; linarith)
    (holds_of_all convex)
    (holds_of_all fun _ _ hz => (glass_bound hz).trans (scalePower_mono hq _))

variable {m : ℕ} {a b : Hyper ℝ} {f : FPath m}

/-! ### Staying within budget -/

section
variable (side : Bool) (n : ℕ)

def scan (a b : Hyper ℝ) (x : 𝓡 × AsymptoticVector3) :=
  (chart side n a.col b.col x.1, x.2)

def feel (f : FPath m) :=
  fun t => SolX.evalLift (SmTime.trace f t)

def image (f : FPath m) (a b : Hyper ℝ) :=
  sheet a b (feel f) ∘ scan side n a b

omit p in
theorem scan_regular : Regular (scan side n a b) := by
  cases side <;> unfold scan chart reach <;> simp <;> fun_prop

structure Terms (q d : ℝ) : Prop where
  depth : Real.exp (-q) ≤ rateGT * Real.exp (-1)
  width : Real.exp (-q) ≤ widthGT
  base : p.S 218 ≤ q / 2
  pay : ticks q ≤ d

variable {q d : ℝ}

/-- Power-chart jets carry uniform rounds within the taps paid at this time.
Indeed the distance reached from the edge is proportional to $z^{n+1}$;
positive jets in directions of relative size $s≤1$ in $z$ cost at most
$s$ times the distance reached (valuation norms). -/
theorem scan_jet (h : Terms q d) (hab : Span a b) {x} (hx : x ∈ pane) :
    PositiveOrderJetBound (rounds q) (scan side n a b) x
      (taps2 a b rateGT widthGT (chart side n a.col b.col x.1)) := by
  let r := Real.exp (-q)
  have pos : 0 ≤ r := (Real.exp_pos _).le
  have hp := rateGT_pos (p := p) |>.le
  have bound : r ≤ rateGT * ‖x.1‖ :=
    h.depth.trans (mul_le_mul_of_nonneg_left
      ((norm_cpowN _).ge.trans (norm_mono (cpowN_pos _).le (pane_range hx).1)) hp)
  have rz : r ≤ ‖x.1‖ :=
    bound.trans (mul_le_of_le_one_left (norm_nonneg _) rateGT_le)
  have m : PositiveOrderJetBound (rounds q) (fun y => y) x
      ({v | ‖v‖ ≤ r} ×ˢ {v | ‖v‖ ≤ widthGT}) :=
    PositiveOrderJetBound.id (by simpa using And.intro pos (pos.trans h.width))
      (fun v hv => ⟨(norm_fst_le v).trans hv, ((norm_snd_le v).trans hv).trans h.width⟩)
  have reachJet := ((CJetOffset.ofMap m.fst pos).pow (n + 1)).const_mul ((b.col - a.col) / 2)
  have reach : CJetOffset (rounds q) (fun y => reach n a.col b.col y.1) x
      (tiny a b rateGT (chart side n a.col b.col x.1)) := by
    obtain ⟨h₁, h₂, h₃⟩ := reach_bounds side n hab.pos (pane_pos hx)
    refine reachJet.mono (le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_min (norm_mono h₁.le h₂) ((norm_mono h₁.le h₃).trans_eq (norm_sub_rev ..))) hp))
    rw [max_eq_right rz, Nat.add_sub_cancel, reach, norm_mul, norm_pow, pow_succ',
      mul_left_comm rateGT, ← mul_assoc rateGT]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right bound (by positivity)) (norm_nonneg _)
  cases side
  · exact (reach.const_add a.col).toMap.prod m.snd
  · exact (reach.const_sub b.col).toMap.prod m.snd

theorem lit (h : Terms q d) (hf : Tucked a b f) :
    image side n f a b ∈ JetEntropy.lit q pane := by
  have hab := hf.span
  obtain ⟨A, w⟩ := hf.warp
  have reg := scan_regular side n (a := a) (b := b)
  refine ⟨_, A, ?_,
    ((OpenRep.Ioo a.col b.col).prod .univ).preimage reg.ni,
    w.reg.comp (reg.mono (subset_univ _)) (fun _ => id), ?_⟩
  · exact fun x hx => ⟨chart_mem side n hab.pos (pane_pos hx), trivial⟩
  · intro x hx
    have J := w.jet (chart_mem side n hab.pos (pane_pos hx)) x.2
    exact J.comp (f := scan side n a b) (scan_jet side n h hab hx)

end

/-!
### Decoding

Clip time on each edge before reading; powers give arbitrarily
fine clips at the same bit exponent. To any prescribed polynomial
accuracy, a fixed clip suffices (depending on the tape) by
`KSet`-uniform continuity of the shadow. Then the raw storage
lemma.
-/

def pick (u : Raster × Raster) (s : Bool) : Raster := if s then u.2 else u.1

/-- Value decoder: clip any time in the interval onto one of the two charts;
read the corresponding prism code. -/
def output (a b : Hyper ℝ) (n i : ℕ) (u : Raster × Raster) : Map :=
  fun t x => if t ∈ Ico (a.seq i) (b.seq i) then
    let y := clip n i (a.seq i) (b.seq i) t
    WithLp.toLp 2 (pick u y.1 (y.2, x.ofLp))
  else 0

def trim (a b : Hyper ℝ) (n : ℕ) := (b.col - a.col) * cpowN (-1) ^ (n + 1)

def Fits (f : FPath m) (a b : Hyper ℝ) (E : ℝ) (n : ℕ) : Prop :=
  ∀ {t}, t ∈ Ico a b → ∀ {u}, u ∈ Icc a.col b.col →
    ‖t.col - u‖ ≤ ‖trim a b n‖ → ∀ x ∈ shadow studio,
    ‖feel f t x - sheet a b (feel f) (u, x)‖ ≤ Real.exp E

theorem fits_exists {f : FPath m} (h : Tucked a b f) (E : ℝ) : ∃ n, Fits f a b E n := by
  obtain ⟨_, w⟩ := h.warp
  obtain ⟨δ, hδ, g⟩ := Metric.uniformContinuousOn_iff.mp
    ((kSet_Icc.prod studio_k).uniformContinuousOn
      (w.ni.mono (Set.prod_mono Subset.rfl (subset_univ _))))
    _ (Real.exp_pos E)
  have hl : Tendsto (fun n => ‖trim a b n‖) atTop (𝓝 0) := by
    simp only [trim, norm_mul, pow_succ, norm_pow, norm_cpowN]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))
    simpa using (ht.mul_const _).const_mul _
  obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds hδ)).exists
  refine ⟨n, fun {t} ht {u} hu hd x hx => ?_⟩
  have hg := g (t.col, x) ⟨h.span.icc ht, hx⟩ (u, x) ⟨hu, hx⟩ (by
    simpa [Prod.dist_eq, ← dist_eq_norm] using hd.trans_lt hn)
  rw [w.pay ht, dist_eq_norm] at hg
  exact hg.le

omit p [Scale] in
theorem mem_raw (t : RepresentativeSequence ℝ) :
    Hyper.mk t ∈ Ico a b ↔ (Ev i, t i ∈ Ico (a.seq i) (b.seq i)) := by
  constructor <;> intro h <;> transfer i [h] <;> exact h

omit p in
lemma selected (h : Span a b) {t : RepresentativeSequence ℝ} (ht : Hyper.mk t ∈ Ico a b) (n) :
    let c i := clip n i (a.seq i) (b.seq i) (t i)
    ∃ (side : Bool) (z : 𝓡), (Ev i, (c i).1 = side ∧ (c i).2 ∈ Icc (scalePower (-1) i) 1) ∧
      Represents (fun i => (c i).2) z ∧
      ‖(Hyper.mk t).col - chart side n a.col b.col z‖ ≤ ‖trim a b n‖ := by
  intro c
  have hits : Ev i, Hit n i (a.seq i) (b.seq i) (t i) (c i) := by
    filter_upwards [(mem_raw _).mp ht] with i hi
    exact Classical.epsilon_spec (hit n i (hi.1.trans_lt hi.2) hi)
  obtain ⟨s, hs⟩ : ∃ s, Ev i, (c i).1 = s := by
    by_cases h : Ev i, (c i).1 = true
    · exact ⟨_, h⟩
    exact ⟨false, by simpa using holds_not.mpr h⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝓡, Represents (fun i => (c i).2) z := by
    apply poly_iff_represents.mp
    apply (PolyGrowth.const (1 : ℝ)).mono
    filter_upwards [hits] with i hi
    rw [norm_one, Real.norm_of_nonneg ((scalePower_pos ..).le.trans hi.1.1)]
    exact hi.1.2
  refine ⟨s, z, hs.and (hits.mono fun _ h => h.1), hz, ?_⟩
  have ht' : Represents t (Hyper.mk t).col := Hyper.projectsTo_mk.mp (h.mod ht).represents
  have ha : Represents a.seq a.col := h.left.represents
  have hb : Represents b.seq b.col := h.right.represents
  have hu : Represents (fun i => chart s n (a.seq i) (b.seq i) (c i).2)
      (chart s n a.col b.col z) := by
    have h2 : Represents (fun _ => 2) (2 : 𝓡) := by
      simpa only [one_add_one_eq_two] using (Represents.one (𝕜 := ℝ)).add Represents.one
    have r := ((hb.sub ha).div h2 (by norm_num)).mul (hz.pow (n + 1))
    cases s
    · exact ha.add r
    · exact hb.sub r
  rw [← norm_abs_eq_norm]
  refine norm_mono (abs_nonneg _)
    ((ht'.sub hu).abs.le
      ((hb.sub ha).mul ((represents_cpowN _).pow _)) ?_)
  filter_upwards [hits, hs] with i hi hj
  exact hj ▸ hi.2

theorem feel_represents (hm : 1 ≤ m) {g} (hg : Represents g f)
    (t : RepresentativeSequence ℝ) {x y} (hx : VRep x y) :
    VRep (fun i => g i (t i) (x i)) (feel f (Hyper.mk t) y) :=
  SolX.evalLift_represents hm (SmTime.trace_at hg rfl) hx

/-- The decoder works at value precision $E$ provided the clip loss is tiny
for this cassette (its sheet moves by valuation norm at most $\exp(E-1)$). -/
theorem serve {f : FPath m} {g} (hm : 1 ≤ m) (hf : Tucked a b f) (hg : Represents g f)
    {E n} (hfit : Fits f a b (E - 1) n) {book : RepresentativeSequence (Raster × Raster)}
    (heq : ∀ s, RepOn (fun i => pick (book i) s) (image s n f a b) pane) :
    reads E g (fun i => output a b n i (book i)) := by
  apply reads_of_growth (sub_lt_self E zero_lt_one)
  intro t x hx
  obtain ⟨y, hy⟩ := VRep.of_poly (x := x) (Growth.of_le_scalePower hx).polyGrowth
  have rd := feel_represents hm hg t hy
  by_cases ht : Hyper.mk t ∈ Ico a b
  · let c i := clip n i (a.seq i) (b.seq i) (t i)
    obtain ⟨s, z, hs, hz, hd⟩ := selected hf.span ht n
    have hxy := hx.mono (fun _ => studio_of)
    have hz' : Represents (fun i => ((c i).2, (x i).ofLp)) (z, y) := hz.prod hy
    have hp : (z, y) ∈ pane := ⟨_, (hs.mono fun _ => And.right).and hxy, hz'⟩
    have hu := chart_mem s n hf.span.pos (pane_pos hp)
    have got : VRep (fun i => output a b n i (book i) (t i) (x i)) (image s n f a b (z, y)) := by
      refine (heq s hp hz').congr ?_
      filter_upwards [hs, (mem_raw _).mp ht] with i hi hj
      rw [output, ite_eq_left hj]
      dsimp only
      rewrite [hi.1]
      rfl
    exact (VRep.sub rd got).norm_le_exp_iff.mp
      (hfit ht (Ioo_subset_Icc_self hu) hd _ ⟨_, hxy, hy⟩)
  · have got : VRep (fun i => output a b n i (book i) (t i) (x i)) 0 := by
      apply VRep.zero.congr
      rw [mem_raw] at ht
      filter_upwards [holds_not.mpr ht] with i hi
      rw [output, ite_eq_right hi]
    apply (VRep.sub rd got).norm_le_exp_iff.mp
    rw [sub_zero, feel, hf.zero _ ht]
    exact (SolX.evalLift_bound hm _ _).trans (by rw [norm_zero]; exact (Real.exp_pos _).le)

/-- Pays one budget for all cassettes: countable union over clipping powers. -/
theorem coded {q d} (h : Terms q d) (hm : 1 ≤ m) (E : ℝ) :
    Decodes d (reads E) (eligible {f : FPath m | Tucked a b f}) := by
  let S n := eligible {f : FPath m | Tucked a b f ∧ Fits f a b (E - 1) n}
  refine (Decodes.iUnion (S := S) ?_).subset ?_
  · intro n
    have cost := prism h.base h.pay
    apply (cost.prod cost).map (output a b n)
    rintro g ⟨f, ⟨hf, hfit⟩, hg⟩
    refine ⟨(_, _), ⟨lit false n h hf, lit true n h hf⟩, fun book hx =>
      serve (book := book) hm hf hg hfit ?_⟩
    rintro (_ | _)
    · exact hx.1
    · exact hx.2
  · rintro g ⟨f, hf, hg⟩
    obtain ⟨n, hn⟩ := fits_exists hf (E - 1)
    exact mem_iUnion.mpr ⟨n, f, ⟨hf, hn⟩, hg⟩

theorem cheap {q d} (h : Terms q d) (hd : 0 ≤ d) (hm : 1 ≤ m) :
    LowBits d (locker m a b : Set (FPath m)) :=
  (span_low hd (recover (fun _ hf => hf.spare) (coded h hm))).closure

end Code

public theorem shelfStep : WStep () (: ShelfLaw) := by
  filter_upwards [eventually_isSeparated] with p hp
  intro _
  have t : Code.Terms (p.B 997) (p.B 998) :=
    ⟨by rw [rateGT, ← Real.exp_neg, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by separate),
     by rw [widthGT, priceGT, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by separate),
     by separate, by unfold Code.ticks; separate⟩
  have hb := (p.B_pos 998).le
  have one : LowBits (p.B 998) (univ : Set 𝓡) := LowBits.of_finrank hb <| by
    simpa using! growth_scalePower hb
  have b (a b) := Code.cheap (a := a) (b := b) (m := 1000000) t hb (by decide)
  have f (a b) := Code.cheap (a := a) (b := b) (m := 1000200) t hb (by decide)
  have two : LowBits (p.B 998) (univ : Set (𝓡 × 𝓡)) := univ_prod_univ ▸ one.prod one
  constructor
  · exact ((locker_closed ..).prod isClosed_univ).prod <|
      (locker_closed ..).prod <| (locker_closed ..).prod (locker_closed ..)
  · exact ((locker_closed ..).prod isClosed_univ).prod <|
      (locker_closed ..).prod (locker_closed ..)
  · exact ((b _ _).prod one).prod <|
      (f _ _).prod <| (f _ _).prod (f _ _)
  · exact ((b _ _).prod two).prod <|
      (f _ _).prod (f _ _)

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
