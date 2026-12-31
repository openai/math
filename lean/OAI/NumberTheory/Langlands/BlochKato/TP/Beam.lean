module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Beacon

/-!
# A beam of hooks, and the asymptotic swap inequality

For a finite list and a precision, the criterion offers a rectangle profile and a coin
of positive width, for which swaps against the pin list have the right budget (for **any**
finite hook list subordinate to the rectangle profile). Here we swap against all pins by
another compactness index, using rough bounds off-list.

The remaining input is making, for the individual rectangle profile, hook lists
testing arbitrarily large head and tail mass.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Beam

open ArithmeticIntersections FundamentalCurve Join Filter

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

abbrev Hooks (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] :=
  Finset (BigPole K × Shutters K)

structure Cast (q : LieQuotient K) (f : Profile q.G) (δ R : ℝ) (h t : Hooks K) : Prop where
  seam : ∀ p, p ∈ h ∨ p ∈ t → SeamHook q f p
  head_large : ∀ x ∈ h, δ ≤ (BigPole.piers K).mass x.1
  tail_large : ∀ x ∈ t, (Shutters K).width x.2 ≤ -δ
  head_many : ∃ ne : h.Nonempty, (Shutters K).width (h.inf' ne Prod.snd) ≤ -R
  tail_many : ∃ ne : t.Nonempty, R ≤ (BigPole.piers K).mass (t.sup' ne Prod.fst)

variable (K) in
def Throw :=
  ∀ (E : GField) (f : Profile (LieQuotient.artin K E).G), Continuous f →
  ∀ δ : ℝ, 0 < δ → δ < f.mass → δ < f.moment →
    ∀ R, ∃ h t, Cast (LieQuotient.artin K E) f δ R h t

private theorem nonneg {q : LieQuotient K} {f : Profile q.G} {p} (h : SeamHook q f p) :
    0 ≤ p.1 := by
  obtain ⟨a, ha, -, eq, -⟩ := h
  rw [eq, Pole.large_nonneg]
  exact ⟨le_rfl, ha⟩

private theorem disjoint {q : LieQuotient K} {f : Profile q.G} {p} (h : SeamHook q f p)
    (g : Pin) (hg : 0 ≤ g) :
    p.1 ⊓ (BigPole.piers K).pin g = 0 := by
  obtain ⟨a, ha, -, eq, -⟩ := h
  have e : Pole.anchor a ⊓ Pole.pin K g = 0 :=
    Prod.ext (inf_eq_left.mpr hg) (inf_eq_right.mpr ha)
  rw [eq, BigPole.piers_pin, BigPole.pin_apply, ← Pole.large_inf, e, map_zero]

end

noncomputable section
open scoped Classical

abbrev Key := Finset Pin × ℕ

def u : UFrame Key := ⟨.of atTop⟩

theorem ev (n : Key) : ∀ᶠ m in u.f, n ≤ m :=
  Ultrafilter.of_le atTop (eventually_ge_atTop n)

def eps (n : Key) : ℝ := 1 / (n.2 + 1 : ℝ)

theorem eps_pos (n) : 0 < eps n := by unfold eps; positivity

theorem tends : Tendsto Prod.snd u.f atTop :=
  tendsto_atTop.2 fun R => (ev (∅, R)).mono fun _ h => h.2

theorem grows (R : ℝ) : ∀ᶠ n in u.f, R ≤ (n.2 : ℝ) :=
  (tendsto_natCast_atTop_atTop.comp tends).eventually (eventually_ge_atTop R)

def playlist (n : Key) := n.1.filter (fun g => 0 < Pin.width g)

theorem playlist_pos (n) : ∀ g ∈ playlist n, 0 < Pin.width g :=
  fun _ h => (Finset.mem_filter.mp h).2

theorem plays (g : Pin) (hg : 0 < Pin.width g) : ∀ᶠ n in u.f, g ∈ playlist n := by
  filter_upwards [ev ({g}, 0)] with n hn
  exact Finset.mem_filter.mpr ⟨hn.1 (Finset.mem_singleton_self _), hg⟩

def rate (n : Key) (g : Pin) : ℝ :=
  if g ∈ playlist n then Pin.width g + eps n else 2 * max (Pin.width g) 0

theorem rate_nonneg (n g) : 0 ≤ rate n g := by
  unfold rate
  split
  · exact add_nonneg (playlist_pos _ _ ‹_›).le (eps_pos n).le
  · exact mul_nonneg (by norm_num) (le_max_right _ _)

theorem rate_limit (g) (hg : 0 < Pin.width g) :
    Tendsto (fun n => rate n g) u.f (nhds (Pin.width g)) := by
  have h : Tendsto eps u.f (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp tends
  have t := h.const_add (Pin.width g)
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [plays g hg] with n hn
  exact (ite_eq_left hn).symm

variable {B : Base} (T : Tower B)

structure Beat (n : Key) where
  E : GField
  f : Profile (LieQuotient.artin T.K E).G
  e : Pin
  pos : 0 < Pin.width e
  h : Hooks T.K
  t : Hooks T.K
  cast : Cast (LieQuotient.artin T.K E) f (Pin.width e) n.2 h t
  budget : ∀ (k : Beacon (BigPole T.K) (Shutters T.K)) (i : k.I), k.coin i = e →
    k.head i = h → k.tail i = t →
    ∀ g, 0 < Pin.width g → ProbeBudget T k i g (Pin.width e * rate n g)

theorem beat (crit : BeaconCriterion T) (th : Throw T.K) (n : Key) :
    Nonempty (Beat T n) := by
  obtain ⟨E, f, e, cf, pos, fee1, fee2, chk⟩ :=
    crit.finite _ (playlist_pos n) _ (eps_pos n)
  obtain ⟨h, t, cast⟩ := th E f cf _ pos fee1 fee2 n.2
  refine ⟨⟨E, f, e, pos, h, t, cast, ?_⟩⟩
  intro k i coin head tail g hg
  unfold rate
  split
  · rename_i hm
    refine chk k i coin (fun p hp => cast.seam p ?_) g hm
    rwa [← head, ← tail, ← k.mem_hooks]
  · have eq : k.δ i = Pin.width e := congrArg Pin.width coin
    have hp : 0 < k.δ i := eq.symm ▸ pos
    rw [max_eq_left hg.le, ← mul_assoc, ← eq, mul_comm _ 2]
    intro I U y rise
    exact fun hy hx => crit.rough k i hp g hg rise hy hx

variable {T} (d : ∀ n, Beat T n)

def shine : Beacon (BigPole T.K) (Shutters T.K) where
  I := Key
  u := u
  coin n := (d n).e
  fee n g := Pin.width (d n).e * rate n g
  head n := (d n).h
  tail n := (d n).t

theorem valid : (shine d).Valid (BigPole.piers T.K) where
  pos n := (d n).pos
  fee_nonneg n g := mul_nonneg (d n).pos.le (rate_nonneg ..)
  tendsto_fee g hg := by
    refine (rate_limit g hg).congr (fun n => ?_)
    exact (mul_div_cancel_left₀ _ (d n).pos.ne').symm
  nonneg n h := nonneg ((d n).cast.seam _ ((shine d).mem_hooks.mp h.property))
  disjoint n h := disjoint ((d n).cast.seam _ ((shine d).mem_hooks.mp h.property))
  head_large n := (d n).cast.head_large
  tail_large n := (d n).cast.tail_large
  head_many R := (grows R).mono fun n hn => by
    obtain ⟨h, hh⟩ := (d n).cast.head_many
    exact ⟨h, hh.trans (neg_le_neg hn)⟩
  tail_many R := (grows R).mono fun n hn => by
    obtain ⟨h, hh⟩ := (d n).cast.tail_many
    exact ⟨h, hn.trans hh⟩

variable [B.Valid] [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K]

theorem law (torque : MarkerTorque) (crit : BeaconCriterion T) (th : Throw T.K) :
    BeaconLaw T := by
  intro I U a rise y hy
  let d : ∀ n, Beat T n := fun n => (beat T crit th n).some
  refine ⟨_, shine d, valid d, ?_⟩
  intro μ _ _
  obtain ⟨x, hx, stage⟩ := torque rise μ
  refine ⟨(fun i => (a i).N), (fun i => (a i).rawMarker (x i)), ?_⟩
  exact {
    pos i := (a i).pos
    wide := rise.N
    stage := stage
    test n g hg := (d n).budget (shine d) n rfl rfl rfl g hg rise hy hx
  }

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Beam

