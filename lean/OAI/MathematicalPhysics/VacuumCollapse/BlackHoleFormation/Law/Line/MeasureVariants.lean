module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawExactLine

/-!
# Peak variants

The exponents in §20 can also use signed readings, aimed signals, emitter
restrictions and clock deadlines. Peaks among *all* variants in the two
experiments agree up to bounded error; also the round deadline up to
sublinear error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter Real
open scoped Topology

variable (l : Line)

/-- `none`: unrestricted; `some`: only the indicated emitter. -/
def scope (h : ℝ) : Option Bool → Set (l.s h).M
  | none => univ
  | some i => (l.s h).emit i '' (l.s h).I i

/-- `none`: visible; `some`: signaling in one particular direction. -/
def aim (h : ℝ) : Option (sph 2) → Set (l.s h).M
  | none => (l.s h).sky.visible
  | some n => {x | ∃ t, (l.s h).sky.sendsChron x (t, n)}

/-- Signal to direction n strictly before u. -/
def before (n : sph 2) (u : ℝ) : Set (l.s 0).M :=
  {x | ∃ t < u, (l.s 0).sky.sendsChron x (t, n)}

/-- Log reading with the specified sign (absolute for `none`). -/
def logRead (σ : Option Bool) (K : ℝ) := log (1 + max (polarity σ K) 0)

/-- The set of logs, whose supremum is the peak. -/
def logs {h} (S : Set (l.s h).M) (i σ : Option Bool) : Set ℝ :=
  (fun x => logRead σ ((l.s h).g.kretsch x)) '' (S ∩ l.scope h i)

/-- One of the variants in the two experiments; the deadline uses the
clock's **first** arrival (available by `Patch.Valid.forward`). -/
inductive Trial (p : l.Patch) (d : ℝ) : Set ℝ → Prop
  | hidden (n i σ) : Trial p d (l.logs (l.aim (exp (-d)) n) i σ)
  | clock (w n u i σ) (hw : w ∈ p.set) (stop : p.First w (-exp (-d)) n u) :
      Trial p d (l.logs (l.before n u) i σ)

/-- Round deadline at Bondi time d/κ. -/
def Round (d : ℝ) (S : Set ℝ) : Prop :=
  ∃ n i σ, S = l.logs (l.before n (d / l.kappa 0)) i σ

structure MatchesPeak (d : ℝ) (S : Set ℝ) (err : ℝ) : Prop where
  nonempty : S.Nonempty
  bounded : BddAbove S
  close : |sSup S - l.peak d| ≤ err

structure Variants (p : l.Patch) : Prop where
  trial : ∃ C, ∀ᶠ d in atTop, ∀ S, l.Trial p d S → l.MatchesPeak d S C
  round (ε : ℝ) : 0 < ε → ∀ᶠ d in atTop, ∀ S, l.Round d S → l.MatchesPeak d S (ε * d)
  clock_time (ε : ℝ) : 0 < ε → ∀ᶠ d in atTop, ∀ w ∈ p.set, ∀ n u,
    p.First w (-exp (-d)) n u → |l.kappa 0 * u / d - 1| ≤ ε

lemma peak_is_variant (d : ℝ) :
    l.peak d = sSup (l.logs (l.aim (exp (-d)) none) none none) := by
  simp [logs, logRead, scope, aim, polarity]
  rfl

variable {l}

/-- All variants give exactly the same exponent set, even with choices depending on d. -/
lemma Variants.same_limits {p : l.Patch} (v : l.Variants p)
    (S : ℝ → Set ℝ) (h : ∀ᶠ d in atTop, l.Trial p d (S d) ∨ l.Round d (S d))
    (r : ℝ) :
    MapClusterPt r atTop (fun d => sSup (S d) / d) ↔
      MapClusterPt r atTop (fun d => l.peak d / d) := by
  have diff : Tendsto (fun d => sSup (S d) / d - l.peak d / d) atTop (𝓝 0) := by
    obtain ⟨C, t⟩ := v.trial
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨δ, hp, hδ⟩ := exists_between he
    filter_upwards [t, v.round _ hp, h, eventually_gt_atTop 0,
      eventually_gt_atTop (C / ε)] with d t k h hd high
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hd, div_lt_iff₀ hd]
    rcases h with t' | r'
    · exact (t _ t').close.trans_lt ((div_lt_iff₀' he).mp high)
    · exact (k _ r').close.trans_lt (mul_lt_mul_of_pos_right hδ hd)
  rw [mapClusterPt_iff_ultrafilter, mapClusterPt_iff_ultrafilter]
  refine exists_congr fun _ => and_congr_right fun hu => ⟨fun t => ?_, fun t => ?_⟩
  · simpa using t.sub (diff.mono_left hu)
  · simpa using (diff.mono_left hu).add t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line
