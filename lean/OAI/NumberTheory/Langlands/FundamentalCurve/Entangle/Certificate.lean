module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.PacketLedger
public import OAI.NumberTheory.Langlands.FuelChainDefs

/-!
# A Lorentz certificate

Suppose at each usable chain we have a weak energy bound `balance ≤ C rest`
for one direction. Refining there gives stronger, direction-independent
certificates via a Lorentz inequality. Moreover the proof is sharp enough
to propagate these certificates even after charging at an arbitrary
regular cut, because the refinements can approximate majorants of degree.

This file isolates the argument by requiring suitably good refinements for
the scalar degrees in question; these are constructed separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped ENNReal
open Filter Topology

namespace Ledger

variable {L : Type*} [CompleteLattice L] [Ranked L]
  {n} (G : FlagChain L n)

def total (p : L → Prop) (d : L → ℝ) := (G.chainFuel p d).toReal

def rest (p : L → Prop) (d : L → ℝ) := total G p d - gram G d d

structure Usable (p : L → Prop) (d : L → ℝ) : Prop where
  raw : GoodRaw p d
  all : All G p
  finite : G.chainFuel p d ≠ ∞

/-- Tests guaranteed when refining for d. -/
structure Polish {m} (H : FlagChain L m) (p : L → Prop) (d : L → ℝ)
    (ε : ℝ) : Prop where
  all : All H p
  exact : H.chainFuel p d = G.chainFuel p d
  error : |rest H p d| ≤ ε
  test {f} (hf : Usable G p f) {t : ℝ} (ht : 0 ≤ t) :
    2*t*(gram H d f - gram G d f) - t^2*(gram H d d - gram G d d) ≤ rest G p f
  major {x} (hx : p x) : d x ≤ gram H d (ticket x) + ε

variable {G} in
lemma Polish.test_unit {m} {H : FlagChain L m} {p d ε}
    (h : Polish G H p d ε) {f} (hf : Usable G p f) :
    2 * gram H d f - gram H d d ≤ total G p f := by
  have h1 := h.test hf zero_le_one
  have h2 := gram_nonneg G (d + (-1 : ℝ) • f)
  simp only [add_gram,gram_add,smul_gram,gram_smul] at h2
  rw [gram_sym G f d] at h2
  unfold rest at h1
  linarith

/-- Admissible scalar direction with refinement property at all chains
of a given class. -/
structure Trusted (ok : ∀ {n}, FlagChain L n → Prop)
    (p : L → Prop) (d : L → ℝ) : Prop where
  usable {n : ℕ} {G : FlagChain L n} : ok G → Usable G p d
  refine {n : ℕ} {G : FlagChain L n} : ok G → ∀ {ε : ℝ}, 0 < ε →
    ∃ m : Fin n → ℕ, ∃ F : ∀ i, FlagChain (G.Cell i) (m i),
      ok (G.flatten F) ∧ Polish G (G.flatten F) p d ε

end Ledger

namespace Packet

open Ledger Lor

variable {α L : Type*} [Fintype α] [CompleteLattice L] [Ranked L]

variable (ok : ∀ {n}, FlagChain L n → Prop) (reg : L → Prop) (P : Packet L α)

def Certified : Prop :=
  ∀ ⦃p⦄, Timelike p → ∀ {n} {G : FlagChain L n}, ok G →
    4 * Q p * P.balance G ≤ rest G reg (P.dot p)

def Weak (q : Lor α) : Prop :=
  ∃ C : ℝ, ∀ {n} {G : FlagChain L n}, ok G →
    P.balance G ≤ C * rest G reg (P.dot q)

variable {ok reg P}

lemma Certified.weak (hc : Certified ok reg P) {q} (hq : Timelike q) :
    Weak ok reg P q := by
  refine ⟨(4*Q q)⁻¹,fun hg => ?_⟩
  exact (le_inv_mul_iff₀ (mul_pos (by norm_num) hq.2)).mpr (hc hq hg)

private lemma cert_approx (a b C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + C * ε) : a ≤ b := by
  have ht : Tendsto (fun ε => b + C * ε) (𝓝[>] (0 : ℝ)) (𝓝 (b+C*0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
  simpa using ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

variable [CutOK L]

lemma Weak.bound {q} (hw : Weak ok reg P q) (hq : Causal q) (hne : q ≠ 0)
    (hq' : Trusted ok reg (P.dot q))
    {p} (hp : Timelike p) {n} {G : FlagChain L n} (hg : ok G)
    {x} (hx : reg x) {s : ℝ} (hs : 0 ≤ s)
    (hf : Usable G reg (P.dot p + s • ticket x)) :
    4 * Q p * P.balance G +
      2 * (2 * Q p / pair p q) * s *
        (P.dot q x - gram G (P.dot q) (ticket x)) ≤
      rest G reg (P.dot p + s • ticket x) := by
  let t := 2 * Q p / pair p q
  have hp0 := hp.2
  have ht : 0 ≤ t := (div_pos (by positivity) (hp.pair_pos hq hne)).le
  obtain ⟨C,hC⟩ := hw
  refine cert_approx _ _ (4 * Q p * |C| + 2*t*s) ?_
  intro ε hε
  obtain ⟨m,F,hg',hr⟩ := hq'.refine hg hε
  have hB : P.balance (G.flatten F) ≤ |C| * ε :=
    (hC hg').trans ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hr.error (abs_nonneg _)))
  have hD := P.balance_difference G F hp hq hne
  have hT := hr.test hf ht
  simp only [gram_add,gram_smul] at hT
  dsimp at hD
  linear_combination 4 * Q p * hB + hD + hT + 2*t*s*(hr.major hx)

def Safe (ok : ∀ {n}, FlagChain L n → Prop) (reg : L → Prop) (P : Packet L α) : Prop :=
  ∀ ⦃p⦄, Timelike p → Trusted ok reg (P.dot p)

lemma Weak.certified {q} (hw : Weak ok reg P q) (hq : Causal q) (hne : q ≠ 0)
    (hq' : Trusted ok reg (P.dot q))
    (hs : Safe ok reg P) : Certified ok reg P := by
  intro p hp n G hg
  have hu := (hs hp).usable hg
  simpa using hw.bound hq hne hq' hp hg hu.raw.bot (s:=0) le_rfl (by simpa using hu)

omit [CutOK L] in
lemma dot_one (P : Packet L α) (x) (p r) :
    (P.one x r).dot p = P.dot p + pair p r • ticket x := by
  funext y
  simp [dot,one,ticket,mul_comm]

lemma Certified.null (hc : Certified ok reg P) (hs : Safe ok reg P)
    {x} (hx : reg x) {r} (hr : Causal r) (h0 : Q r = 0)
    (hs' : Safe ok reg (P.one x r)) :
    Certified ok reg (P.one x r) := by
  by_cases hz : r = 0
  · have : P.one x r = P := by simp [hz,one,dot]
    rwa [this]
  intro p hp n G hg
  have hf := (hs' hp).usable hg
  rw [dot_one] at hf
  rw [balance_null _ _ _ h0, dot_one]
  let s := pair p r
  have hp0 : 0 < s := hp.pair_pos hr hz
  let d q := P.dot q x - gram G (P.dot q) (ticket x)
  let R := rest G reg (P.dot p + s • ticket x)
  let B := 4 * Q p * P.balance G
  change 4 * Q p * (P.balance G + d r) ≤ R
  apply le_of_mul_le_mul_left _ hp0
  refine cert_approx _ _
    (pair p p * (R - B) - 4 * Q p * s * d p) ?_
  intro ε hε
  let q := ε • p + r
  have hq : Timelike q := (hp.smul hε).add hr
  have h : B + 2 * (2*Q p / pair p q) * s * d q ≤ R :=
    (hc.weak hq).bound hq.1 hq.ne (hs hq) hp hg hx hp0.le hf
  have hpos := hp.pair_pos hq.1 hq.ne
  have he1 : d q = ε * d p + d r := by
    have e : P.dot q = ε • P.dot p + P.dot r := by
      funext y; simp [q,dot]
    dsimp only [d]; rw [e,add_gram, smul_gram]
    simp; ring
  have he2 : pair p q = ε * pair p p + s := by simp [q,s]
  have h' : pair p q * B + 4 * Q p * s * d q ≤ pair p q * R := by
    linear_combination pair p q * h -
      2 * s * d q * (div_mul_cancel₀ (2*Q p) hpos.ne')
  rw [he1,he2] at h'
  linear_combination h'

def Permit (reg : L → Prop) (x : L) (r : Lor α) : Prop :=
  reg x ∧ Causal r

lemma Certified.reach (hc : Certified ok reg P)
    (hs : ∀ {R}, P.Reach (Permit reg) R → Safe ok reg R)
    {R} (h : P.Reach (Permit reg) R) : Certified ok reg R := by
  induction h with
  | refl => exact hc
  | @one R x p h hp ih =>
    obtain ⟨a,b,ha,ha0,hb,hb0,rfl⟩ := hp.2.split
    rw [←one_add]
    have ha' : P.Reach (Permit reg) (R.one x a) := h.one ⟨hp.1,ha⟩
    have ca := ih.null (hs h) hp.1 ha ha0 (hs ha')
    exact ca.null (hs ha') hp.1 hb hb0 (hs (ha'.one ⟨hp.1,hb⟩))

omit [CutOK L] [Ranked L] [CompleteLattice L] in
lemma dot_line (P : Packet L α) (t : ℝ) : P.dot (t,1,0) = P.a + t • P.b := by
  funext x; simp [dot,pair,a,b, add_comm]

omit [CutOK L] in
/-- The interior version of the rectangle inequality. -/
lemma Certified.line (hc : Certified ok reg P) (hs : Safe ok reg P)
    {n} {G : FlagChain L n} (hg : ok G) {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    total G reg (P.a + δ • P.b) + 2*(t-δ)*P.e ≤
      total G reg (P.a + t • P.b) := by
  let d := P.a + δ • P.b
  let f := P.a + t • P.b
  have hd : Trusted ok reg d :=
    by simpa only [dot_line] using hs (timelike_axial hδ zero_lt_one)
  have hf : Trusted ok reg f :=
    by simpa only [dot_line] using hs (timelike_axial (hδ.trans_le ht) zero_lt_one)
  obtain ⟨C,hC⟩ := hc.weak (timelike_axial hδ zero_lt_one)
  refine cert_approx _ _ (1 + 2*(t-δ)*|C|) fun ε hε => ?_
  obtain ⟨m,F,hg',hr⟩ := hd.refine hg hε
  let H := G.flatten F
  have hb : P.e - P.quadratic H ≤ |C| * ε := by
    have h := hC hg'
    rw [dot_line] at h
    exact h.trans ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hr.error (abs_nonneg _)))
  have hq : P.quadratic H ≤ gram H d P.b := by
    apply (P.quadratic_le H).trans
    dsimp [d]; rw [add_gram, smul_gram]
    exact le_add_of_nonneg_right (mul_nonneg hδ.le (gram_nonneg ..))
  have hgd : total G reg d - gram H d d ≤ ε := by
    rw [total, ←hr.exact]
    exact le_trans (le_abs_self _) hr.error
  have hgf : gram H d f = gram H d d + (t-δ) * gram H d P.b := by
    have : f = d + (t-δ) • P.b := by
      dsimp [f,d]; rw [sub_smul]; abel
    rw [this, gram_add, gram_smul]
  have htest : 2 * gram H d f - gram H d d ≤ total G reg f :=
    hr.test_unit (hf.usable hg)
  rw [hgf] at htest
  have ht' := sub_nonneg.mpr ht
  change total G reg d + _ ≤ total G reg f + _
  linear_combination 2*(t-δ)*hb + 2*(t-δ)*hq + hgd + htest
