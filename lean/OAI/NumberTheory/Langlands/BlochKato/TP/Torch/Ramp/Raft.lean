module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Beacon

/-!
# Parameters for a many-place ramp
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

structure Raft (a : μ → ℝ) (d : Pin) (r δ : ℝ) where
  dpos : 0 < d
  pos : 0 < δ
  lt : δ < r
  N : ℕ
  many : 0 < N
  fine : r / N < δ / 8
  C : ℝ
  cn : 0 ≤ C
  P : Plank a
  h : ℝ
  hp : 0 < h
  eq : P.η * h = r
  y : Fin N → K
  partners : Beacon d h C y
  b : ℝ
  b_le : N ≤ b
  bp : 0 < b
  pays (v : PinPoint) (i j : Fin N) :
    v.abv (root i - root j)⁻¹ ≤ Real.exp b
  tiny : P.η * (C + 2*N + 4) ≤ δ
  sharp (v : PinPoint) (hv : 0 < d v) :
    P.η * (C + 3*b + 7) ≤ δ/4 * d v

variable {d : Pin} {r δ : ℝ}

/-- Arbitrarily thin by reblocking. -/
theorem thin_plank [Nonempty μ] (ha : ∀ i, 0 < a i) (hr : ∀ i, Ruler (a i)) {ε : ℝ}
    (he : 0 < ε) : ∃ P : Plank a, P.η < ε := by
  obtain ⟨i⟩ := ‹Nonempty μ›
  obtain ⟨m,hm⟩ := exists_nat_gt (a i / ε)
  have pos := (div_pos (ha i) he).trans hm
  exact ⟨⟨i,m,Nat.cast_pos.mp pos,ha,hr _⟩,(div_lt_comm₀ pos he).mpr hm⟩

theorem floor_exists (hd : 0 < d) : ∃ l : ℝ, 0 < l ∧ ∀ v, 0 < d v → l ≤ d v := by
  obtain ⟨v,hv⟩ := not_forall.mp hd.not_ge
  have h := d.finite_range.inter_of_left (Set.Ioi 0)
  obtain ⟨l,hl,min⟩ := Finset.exists_min_image h.toFinset id
    ⟨d v,h.mem_toFinset.mpr ⟨⟨v,rfl⟩,lt_of_not_ge hv⟩⟩
  exact ⟨l,(h.mem_toFinset.mp hl).2,fun w hw => min _ (h.mem_toFinset.mpr ⟨⟨_,rfl⟩,hw⟩)⟩

theorem raft [InkAPI] [Nonempty μ] (ha : ∀ i, 0 < a i) (hr : ∀ i, Ruler (a i))
    (hd : 0 < d) (pos : 0 < δ) (lt : δ < r) :
    Nonempty (Raft a d r δ) := by
  have rp := pos.trans lt
  have dp : 0 < δ / 8 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (r / (δ/8))
  have many := (div_pos rp dp).trans hN
  obtain ⟨C,cn,light⟩ := beacon hd.le N
  obtain ⟨q,hq⟩ := toll_exists N
  obtain ⟨c,hc⟩ := q.bdd
  let b := max (N:ℝ) c
  have bp : 0 < b := many.trans_le (le_max_left ..)
  obtain ⟨l,lp,hl⟩ := floor_exists hd
  obtain ⟨P,hP⟩ := thin_plank ha hr
    (ε:=min (δ/(C+2*N+4)) (δ/4*l/(C+3*b+7))) (by positivity)
  have hp := div_pos rp P.thin
  obtain ⟨y,hy⟩ := light _ hp.le
  obtain ⟨tiny,sharp⟩ := le_min_iff.mp hP.le
  refine ⟨⟨hd,pos,lt,N,Nat.cast_pos.mp many,(div_lt_comm₀ many dp).mpr hN,C,cn,P,_,
    hp,mul_div_cancel₀ _ P.thin.ne',y,hy,b,le_max_left ..,bp,?_,?_,?_⟩⟩
  · exact fun v i j => (hq.pays v i j).trans (Real.exp_le_exp.mpr
      (((le_abs_self _).trans (hc v)).trans (le_max_right ..)))
  · exact (le_div_iff₀ (by positivity)).mp tiny
  · exact fun v hv => ((le_div_iff₀ (by positivity)).mp sharp).trans
      (mul_le_mul_of_nonneg_left (hl v hv) (by positivity))

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
