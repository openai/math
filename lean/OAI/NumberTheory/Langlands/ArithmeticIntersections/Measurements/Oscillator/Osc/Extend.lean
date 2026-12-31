module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc.Live

/-!
Liveness and validity under subgraphs, unions, and fresh oscillators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open MvPolynomial

namespace Osc

variable {p : ℕ} [Fact p.Prime] {L : Type} {M : Osc p L} {R : ℝ → L → L → Prop}
variable {o a : Var} {l : L} {t : ℝ} {b : Bool} {P : Poly p Var}

variable {N : Osc p L} {Z : L → Poly p Var} {r : L → L → Prop}

namespace Sub

lemma active_mono (h : M.Sub N) : M.active t ⊆ N.active t :=
  fun _ ha ↦ ⟨h.dom ha.1, by rw [h.port _ ha.1]; exact ha.2⟩

lemma prior_mono (h : M.Sub N) (ho : o ∈ M.dom) : M.prior o ⊆ N.prior o :=
  fun _ ha ↦ ⟨h.dom ha.1, by rw [h.port _ ho,h.port _ ha.1]; exact ha.2⟩

lemma base (h : M.Sub N) : Set.EqOn N.base M.base M.dom :=
  fun _ ho ↦ congrArg Port.base (h.port _ ho)

lemma gauss (h : M.Sub N) (hP : Uses P M.dom) {c : ℝ} (hp : Gauss M.base P c) :
    Gauss N.base P c :=
  hp.mono_on hP fun _ ho ↦ (h.base ho).symm.le

lemma power (h : M.Sub N) (ho : o ∈ M.dom) : N.power o = M.power o := by
  funext l
  rw [Osc.power,Osc.power,h.delta _ ho]

lemma coord (h : M.Sub N) (ho : o ∈ M.dom) : N.coord t b o = M.coord t b o := by
  funext l
  rw [Osc.coord, Osc.coord, h.power ho, h.port _ ho]
  rfl

lemma fromSide (h : M.Sub N) (hP : Uses P M.dom) :
    N.fromSide t b l P = M.fromSide t b l P :=
  hP.congr fun _ ho ↦ by rw [fromSide_X,fromSide_X,h.coord ho]

lemma chartSide (h : M.Sub N) (hM : M.Lower) (hN : N.Lower) (hP : Uses P M.dom) :
    N.chartSide t b l P = M.chartSide t b l P := by
  apply hN.triangular (t := t) (b := b) (l := l) |>.injective
  rw [hN.from_chartSide,h.fromSide (hM.chartSide_dom hP),hM.from_chartSide]

lemma chart (h : M.Sub N) (hM : M.Lower) (hN : N.Lower) (hP : Uses P M.dom) :
    N.chart t l P = M.chart t l P :=
  h.chartSide hM hN hP

lemma here (h : M.Sub N) (hM : M.Lower) (hN : N.Lower) (hh : M.Here t l P) :
    N.Here t l P := by
  rw [Here, h.chart hM hN (hh.dom_of_lower hM)]
  exact Uses.mono hh h.active_mono

lemma live (h : M.Sub N) (hM : M.Lower) (hN : N.Lower) (hl : M.Live t r Z) :
    N.Live t r Z where
  here l := h.here hM hN (hl.here l)
  control {l l'} hr := by
    rw [h.chart hM hN ((hl.here l).dom_of_lower hM),
      h.chart hM hN ((hl.here l').dom_of_lower hM)]
    exact hl.control hr

end Sub

lemma Here.extend (hh : M.Here t l P) (h : M.Sub N) (hM : M.Valid) (hN : N.Valid) :
    N.Here t l P :=
  h.here hM.lower hN.lower hh

lemma Live.extend (hl : M.Live t r Z) (h : M.Sub N) (hM : M.Valid) (hN : N.Valid) :
    N.Live t r Z :=
  h.live hM.lower hN.lower hl

/-- Data to attach one (possibly already present) oscillator to a subgraph. -/
structure Ready (M : Osc p L) (R : ℝ → L → L → Prop)
    (r : Port) (Z : L → Poly p Var) : Prop where
  port : r.Good
  prior : ∀ l, Uses (Z l) {o | o ∈ M.dom ∧ (M.port o).level < r.level}
  gauss : ∀ l, Gauss M.base (Z l) (r.base + 2)
  live : M.Live r.cut (R r.cut) Z

lemma Good.ready (h : M.Good R) (ho : o ∈ M.dom) : M.Ready R (M.port o) (M.delta o) :=
  ⟨h.good o ho, h.prior o, h.gauss o, h.delta_live o⟩

lemma good_of_ready (hh : ∀ o ∈ N.dom, ∃ M : Osc p L,
    M.Sub N ∧ M.Valid ∧ M.Ready R (N.port o) (N.delta o)) : N.Good R := by
  have hprior : N.Lower := by
    intro o l
    by_cases ho : o ∈ N.dom
    · obtain ⟨M,h,_,hr⟩ := hh o ho
      exact (hr.prior l).mono fun _ ha ↦
        ⟨h.dom ha.1, by rw [h.port _ ha.1]; exact ha.2⟩
    · rw [delta_outside ho]; exact uses_zero
  have hlive (o) : N.Live (N.port o).cut (R (N.port o).cut) (N.delta o) := by
    by_cases ho : o ∈ N.dom
    · obtain ⟨M,h,hm,hr⟩ := hh o ho
      exact h.live hm.lower hprior hr.live
    · rw [delta_outside ho]
      exact live_zero
  refine ⟨⟨?_,hprior,?_,fun o ↦ (hlive o).here⟩,fun o ↦ (hlive o).control⟩
  · intro o ho
    obtain ⟨M,_,_,hr⟩ := hh o ho
    exact hr.port
  · intro o l
    by_cases ho : o ∈ N.dom
    · obtain ⟨M,h,hm,hr⟩ := hh o ho
      exact h.gauss (hr.live.dom hm l) (hr.gauss l)
    · rw [delta_outside ho]
      exact gauss_zero

lemma good_empty : (empty : Osc p L).Good R := good_of_ready (by simp)

lemma valid_empty : (empty : Osc p L).Valid :=
  (good_empty (R := fun _ _ _ ↦ False)).toValid

private lemma ready_old (h : M.Sub N) (hm : M.Good R) (ho : o ∈ M.dom) :
    ∃ M' : Osc p L, M'.Sub N ∧ M'.Valid ∧ M'.Ready R (N.port o) (N.delta o) := by
  rw [h.port _ ho, h.delta _ ho]
  exact ⟨M,h,hm.toValid,hm.ready ho⟩

lemma Good.union (hm : M.Good R) (hn : N.Good R) (h : M.Compat N) :
    (M.union N).Good R :=
  good_of_ready fun _ ho ↦ (Finset.mem_union.mp ho).elim
    (ready_old sub_union_left hm) (ready_old h.sub_union_right hn)

lemma Valid.union (hm : M.Valid) (hn : N.Valid) (h : M.Compat N) :
    (M.union N).Valid :=
  (hm.good_false.union hn.good_false h).toValid

lemma Good.insert (hm : M.Good R) {r : Port} (ho : o ∉ M.dom) (hr : M.Ready R r Z) :
    (M.insert o r Z).Good R := by
  apply good_of_ready
  intro a ha
  rw [insert_dom] at ha
  rcases Finset.mem_insert.mp ha with rfl|ha
  · rw [insert_port ho, insert_delta ho]
    exact ⟨M,sub_insert,hm.toValid,hr⟩
  · exact ready_old sub_insert hm ha

lemma Ready.extend {r : Port} (hr : M.Ready R r Z)
    (h : M.Sub N) (hm : M.Valid) (hn : N.Valid) : N.Ready R r Z where
  port := hr.port
  prior l := (hr.prior l).mono fun _ ha ↦
    ⟨h.dom ha.1, by rw [h.port _ ha.1]; exact ha.2⟩
  gauss l := h.gauss (hr.live.dom hm l) (hr.gauss l)
  live := hr.live.extend h hm hn

lemma Ready.mono {r : Port} (hr : M.Ready R r Z) {R' : ℝ → L → L → Prop}
    (hle : ∀ {t l l'}, R' t l l' → R t l l') : M.Ready R' r Z :=
  ⟨hr.port, hr.prior, hr.gauss, hr.live.mono (fun hh ↦ hle hh)⟩

lemma ready_zero {r : Port} (hr : r.Good) : M.Ready R r 0 :=
  ⟨hr, fun _ ↦ uses_zero, fun _ ↦ gauss_zero, live_zero⟩

lemma good_single_zero {r : Port} (hr : r.Good) : (single (p := p) (L := L) o r 0).Good R := by
  have h := (good_empty (p := p) (R := R)).insert (o := o) (by simp) (ready_zero hr)
  simpa [Osc.insert] using h

lemma valid_single_zero {r : Port} (hr : r.Good) : (single (p := p) (L := L) o r 0).Valid :=
  (good_single_zero (R := fun _ _ _ ↦ False) hr).toValid

def nextLevel (M : Osc p L) : ℕ :=
  (M.dom.sup (fun o ↦ (M.port o).level)) + 1

lemma level_lt_nextLevel (ho : o ∈ M.dom) : (M.port o).level < M.nextLevel :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun o ↦ (M.port o).level) ho)

lemma ready_high (hm : M.Valid) {r : Port} (hr : r.Good) (hn : M.nextLevel ≤ r.level)
    (hg : ∀ l, Gauss M.base (Z l) (r.base + 2))
    (hl : M.Live r.cut (R r.cut) Z) : M.Ready R r Z :=
  ⟨hr,
    fun l ↦ (hl.dom hm l).mono fun _ ha ↦ ⟨ha, (level_lt_nextLevel ha).trans_le hn⟩,
    hg, hl⟩

end Osc
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
