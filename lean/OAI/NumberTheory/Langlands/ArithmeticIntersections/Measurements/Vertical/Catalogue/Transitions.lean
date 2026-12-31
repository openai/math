module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood

/-!
# Reading transition data, and choosing depth witnesses at insertion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator OC

variable {p : ℕ} [Fact p.Prime] {L : Type}

variable {M : Osc p L} {R : ℝ → L → L → Prop} {t : ℝ}

open MvPolynomial

/-- Chart to raw, arbitrary side choices at simultaneous transitions.
If constantly false this is `M.fromChart`. -/
def expand (M : Osc p L) (t : ℝ) (side : Var → Bool) (l : L) :
    Poly p Var →ₐ[QpBar p] Poly p Var :=
  bind₁ fun x => M.coord t (side x) x l

/-- Arbitrary-sides version of `Osc.Good.live_fromSide`.
The raw polynomial is live if given by a record-controlled polynomial
in the current coordinates of active oscillators. -/
lemma expand_live (h : M.Good R) {Q : Signal p L}
    (hu : ∀ l, Uses (Q l) (M.active t))
    (hc : ∀ {l k}, R t l k → Q l = Q k) (side : Var → Bool) :
    M.Live t (R t) (fun l => expand M t side l (Q l)) where
  here l := Osc.here_bind_on (hu l) fun _ hx => (h.live_coord hx _).here l
  control {l k} hr := by
    rw [hc hr]
    apply Uses.congr (f := (M.chart t l).comp (expand M t side l))
      (g := (M.chart t k).comp (expand M t side k)) (hu k)
    intro x hx
    simpa [expand] using (h.live_coord hx (side x)).control hr

/-- When attaching a new oscillator at any stage, the depth and level
witnesses can be furnished automatically. Analog of `Kit.Live.exists_ready`
parameterized by actual record-equivalence at each site. -/
lemma exists_transition [Finite L]
    (h : M.Good R) {o} (ho : o ∉ M.dom)
    {row power : ℝ} (ht : t ∈ Set.Ioo (min row power) (max row power))
    {Z : Signal p L} (hz : M.Live t (R t) Z) (bRow bPower : ℝ) :
    ∃ level base,
      (M.insert o ⟨row, power, t, bRow, bPower, level, base⟩ Z).Good R := by
  obtain ⟨b, hb⟩ := exists_gauss_all M.base Z
  let d := min b (min bRow bPower)
  have : d ≤ b ∧ d ≤ bRow ∧ d ≤ bPower := by simp [d]
  refine ⟨M.nextLevel, d - 2, h.insert ho (Osc.ready_high h.toValid ?_ le_rfl ?_ hz)⟩
  · exact ⟨ht, by simpa using this.2.1, by simpa using this.2.2⟩
  · exact fun l => (hb l).mono (by simpa using this.1)

/-- Conversely, a transition really is given by a polynomial in earlier
active current coordinates (default choices) controlled by records. -/
lemma read_transition (h : M.Good R) (o : Var) :
    let t := (M.port o).cut
    ∃ Q : Signal p L,
      (∀ l, Uses (Q l) (M.prior o ∩ M.active t)) ∧
      (∀ {l k}, R t l k → Q l = Q k) ∧
      (∀ l, expand M t (fun _ => false) l (Q l) = M.delta o l) := by
  intro t
  have low := h.toValid.lower
  exact ⟨fun l => M.chart t l (M.delta o l),
    fun _ => low.chartSide_delta.inter (h.here o _),
    h.control o, fun _ => low.from_chart _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
