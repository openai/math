module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.HighTrip
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.LowQuote

/-!
# An aperture and width ledger
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


abbrev Stage := ℕ × ℕ × ℕ
abbrev roundOf (i : Stage) : ℕ := i.2.2

structure Ledger (u : UFrame ℕ) where
  W : UFrame ℕ
  V : UFrame ℕ
  tr : ℕ → ℕ → Trip
  seam (k j) : (tr k j).u = u
  small (k) : Tendsto (fun j => (tr k j).m) V.f (𝓝 0)
  tiny (k j) : (tr k j).Tiny

namespace Ledger
variable {u : UFrame ℕ} (d : Ledger u)

abbrev base : UFrame Stage := d.W.prod (d.V.prod u)
def w (i : Stage) : Window := (d.tr i.1 i.2.1).w (roundOf i)
def vol (i : Stage) : ℝ := (d.tr i.1 i.2.1).m

def Short (L : ℝ) : Prop :=
  ∀ᶠ k in d.W.f, ∀ᶠ j in d.V.f, Nonempty (Compass (d.tr k j) L)

def Reads (a : Stage → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun i => a i / d.vol i) d.base.f (𝓝 r)

lemma pos (i) : 0 < d.vol i := (d.tr ..).pos

lemma ev {q : Stage → Prop}
    (h : ∀ᶠ k in d.W.f, ∀ᶠ j in d.V.f, ∀ᶠ n in (d.tr k j).u.f, q (k,j,n)) :
    ∀ᶠ i in d.base.f, q i := by
  simp only [base, UFrame.eventually_prod]
  simpa only [d.seam] using h

lemma tail : Tendsto roundOf d.base.f u.f :=
  ((d.V.prodSnd u).comp (d.W.prodSnd _)).tendsto

lemma mass : d.Reads (fun i => (d.w i).mass) 1 := by
  intro s hs
  apply d.ev
  refine .of_forall fun k => .of_forall fun j => ?_
  have e := (d.tr k j).mass.div_const (d.tr k j).m
  rw [div_self (d.tr k j).pos.ne'] at e
  exact e.eventually hs

lemma falls {a : Stage → ℝ}
    (h : ∀ᶠ k in d.W.f, ∀ᶠ j in d.V.f,
      Falling (d.tr k j).u.f (d.tr k j).w (fun n => a (k,j,n))) :
    Falling d.base.f d.w a :=
  fun ε he => d.ev (h.mono fun _ hk => hk.mono fun _ hj => hj ε he)

lemma refill : Refill d.base.f d.w := by
  intro c hc s
  apply d.ev
  refine .of_forall fun k => ?_
  have e := (d.small k).const_mul c
  rw [mul_zero] at e
  filter_upwards [e.eventually (gt_mem_nhds zero_lt_two)] with j hj
  let r := c * (d.tr k j).m / 2
  have hr := mul_pos hc (d.tr k j).pos
  have hc' := ((d.tr k j).mass.const_mul c).eventually
    (Icc_mem_nhds (half_lt_self hr) hj)
  filter_upwards [hc', (d.tr k j).fresh (s r)] with n xn dis using ⟨r, half_pos hr, dis.symm, xn⟩

namespace Reads
variable {d} {a b : Stage → ℝ} {x y : ℝ}

lemma fall (ha : d.Reads a x) : Falling d.base.f d.w a ↔ x ≤ 0 :=
  Falling.normalized d.pos d.mass ha

lemma sub (ha : d.Reads a x) (hb : d.Reads b y) :
    d.Reads (fun i => a i - b i) (x - y) := by
  simpa [Reads, sub_div] using Tendsto.sub ha hb

lemma times (ha : d.Reads a x) (hb : Tendsto b d.base.f (𝓝 y)) :
    d.Reads (fun i => a i * b i) (x * y) := by
  simpa [Reads, div_mul_eq_mul_div] using Tendsto.mul ha hb

lemma scale (ha : d.Reads a x) (t : ℝ) : d.Reads (fun i => t * a i) (t * x) := by
  simp_rw [mul_comm t]
  exact ha.times tendsto_const_nhds

lemma sum {ι : Type} {s : Finset ι} {a : ι → Stage → ℝ} {x : ι → ℝ}
    (h : ∀ j ∈ s, d.Reads (a j) (x j)) :
    d.Reads (fun i => ∑ j ∈ s, a j i) (∑ j ∈ s, x j) := by
  simp only [Reads, Finset.sum_div]
  exact tendsto_finsetSum _ h

end Reads

lemma lifted {b : ℕ → ℝ} {y : ℝ} (h : Tendsto b u.f (𝓝 y)) :
    d.Reads (fun i => (d.w i).mass * b (roundOf i)) y := by
  simpa using d.mass.times (h.comp d.tail)

end Ledger

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
