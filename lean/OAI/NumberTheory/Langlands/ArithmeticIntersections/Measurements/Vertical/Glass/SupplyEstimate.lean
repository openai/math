module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Feed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Blocks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Socket

/-!
Vertical gate bound over supplied grades, via the bound at default grades
on the residue gates from removing blocks of length `q`. The removed powers
are available as a single tag by the tray calculus. Default-grade loss on
residues is order `q`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

open scoped NNRat
open Socket Blocks MvPolynomial

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

variable {J : Type}

section

variable [Fintype J]

omit [Fintype J] in
private theorem limit_degree (f : Frame s)
    {C : s.ι → Set (Poly p J)} (h : Tame s C)
    {q : ℚ≥0} (hq : 0 < q) :
    ∃ m, ∀ᶠ i in s.U, ∀ P ∈ C i, P.totalDegree < m * f.len q i := by
  obtain ⟨d,hd⟩ := h.degree
  obtain ⟨m,hm⟩ := exists_nat_gt ((d : ℝ) * f.m / q)
  rw [div_lt_iff₀ (by positivity)] at hm
  use m
  filter_upwards [hd, f.cast_len q, f.mul_k] with i hi he he' P hp
  apply lt_of_le_of_lt (hi P hp)
  rw [← he', ← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [he, ← mul_assoc, ← mul_assoc (m : ℝ)]
  exact mul_lt_mul_of_pos_right hm (Nat.cast_pos.mpr (f.k_pos _))

variable (c : LocalScene p N)

private abbrev menu (q : ℚ≥0) (m : ℕ) (Z : J → Signal p L) (d : J → ℝ) :
    Tray c.s p L where
  I := J → Fin m
  score := expense q d
  val b := ∏ j, power c.frame q (Z j) ^ (b j : ℕ)

variable {c} [Finite L] {K : Kit c.s p N L} {G : Gate c.s p L}
    {Z : J → Signal p L} {d : J → ℝ} {Q : Script G J}

private theorem ready [Process] [Helpers] (q : ℚ≥0) (m : ℕ) {P : Probe c.D.data L}
    {x : Book N} (h : K.Good)
    (hs : ∀ j, Supply c P K x (Z j) (d j)) :
    ReadyTray c P K x (menu c q m Z d) := by
  classical
  refine ⟨h,fun b ↦ ?_⟩
  suffices ∀ t : Finset J, Available c P K
      ⟨x, ∑ j ∈ t, ((b j : ℕ) : ℝ) * (q * d j),
          ∏ j ∈ t, power c.frame q (Z j) ^ (b j : ℕ)⟩ from this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact .one h
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj,Finset.prod_insert hj]
    exact (Available.pow ((hs j).step q) (b j : ℕ)).mul ih

private theorem via_blocks
    (h : Fed K G Z Q) (paid : PaidScript c.frame G Q d)
    (d' : J → ℝ) (base : ∀ j l, Gauss K.osc.base (Z j l) (d' j))
    {q : ℚ≥0} (hq : 0 < q) :
    ∃ m : ℕ, ∃ S : Residue G (menu c q m Z d),
      Fit K.osc (gate G (menu c q m Z d) S) c.frame (K.RelV G.time) (q * loss d d') ∧
      Rebuild G (menu c q m Z d) S := by
  obtain ⟨m,hm⟩ := limit_degree c.frame h.tame hq
  let A := menu c q m Z d
  let k := c.frame.len q
  let v (l) := bind₁ (fun j ↦ Z j l)
  let S : Residue G A := fun l t i y x ↦ v l (residual (k i) t.1 (Q l t.2 i y x))
  let H := gate G A S
  let Q' : Script H J := fun l t i y x ↦ residual (k i) t.1 (Q l t.2 i y x)
  have fed : Fed K H Z Q' := by
    refine ⟨h.src,h.dst,h.grade,h.live,?_,?_,fun _ _ _ _ _ ↦ rfl⟩
    · apply (residual_tame h.tame k m).subset
      rintro i _ ⟨l,t,y,x,rfl⟩
      exact ⟨t.1,_,⟨l,t.2,y,x,rfl⟩,rfl⟩
    · intro l l' hr
      unfold Q'
      rw [h.control hr]
  refine ⟨m,S,⟨fed.legal,?_,?_⟩,?_⟩
  · intro a ha
    filter_upwards [paid _ (sub_pos.mpr ha),c.frame.len_pos hq,c.frame.cast_len q]
      with i hi hk he l t y x
    have r := residual_gauss (hi l t.2 y x) _ hk _ he d' t.1
    have e : H.total t i y x - a =
        G.total t.2 i y x - (a - q * loss d d') - expense q d t.1 - q * loss d d' := by
      unfold Gate.total
      change G.src.score i x + G.dst.score i y + (G.score t.2 - expense q d t.1) - a = _
      ring
    rw [e]
    exact r.bind (fun j ↦ base j l)
  · exact Eventually.of_forall fun i l l' hr t y x ↦ (fed.live_val t i y x).control hr
  · intro l t
    filter_upwards [hm,c.frame.len_pos hq] with i hi hk y x
    change G.val l t i y x =
      ∑ᶠ b : J → Fin m, A.val b l i * v l (residual (k i) b (Q l t i y x))
    classical
    rw [h.val,finsum_eq_sum_of_fintype]
    apply (congrArg (v l) (rebuild (Q l t i y x) _ hk (hi _ ⟨l,t,y,x,rfl⟩))).trans
    simp [v,A,power,k]

end

private theorem small (u : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℚ≥0, 0 < q ∧ (q : ℝ) * u ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|u| / ε)
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  rw [div_lt_iff₀ he] at hn
  have : 0 < n := Nat.cast_pos.mp hn0
  refine ⟨(n : ℚ≥0)⁻¹,by positivity,?_⟩
  push_cast
  exact (inv_mul_le_iff₀ hn0).mpr ((le_abs_self _).trans hn.le)

/-- Vertical gate estimate over any supplied signals. -/
public theorem supply_estimate [Finite J] [Nontrivial N] [Finite L] [Process] [Helpers]
    {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
    {T : Stamp c.s p N L} {G : Gate c.s p L}
    {Z : J → Signal p L} {d : J → ℝ} {Q : Script G J}
    (h : K.Good) (ht : T.Legal K.osc)
    (fed : Fed K G Z Q) (paid : PaidScript c.frame G Q d)
    (hs : ∀ j, Supply c P K (0,G.time) (Z j) (d j)) :
    P * c.frame.quoteGate c.reader K.osc T G ≤ total c P K T := by
  let := Fintype.ofFinite J
  choose d' hd' using fun j ↦ exists_gauss_all K.osc.base (Z j)
  refine Probe.le_of_le_shift fun ε he ↦ ?_
  obtain ⟨q,hq,hq'⟩ := small (loss d d') he
  obtain ⟨m,S,hf,r⟩ := via_blocks fed paid d' hd' hq
  exact (estimate h ht fed.legal (ready q m h hs) hf r).trans
    (Probe.shift_mono le_rfl (EReal.coe_le_coe_iff.mpr hq'))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
