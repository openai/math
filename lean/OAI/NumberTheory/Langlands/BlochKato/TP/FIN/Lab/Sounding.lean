module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Duet
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Lines
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Gauge.Factors

/-!
# The vertex kernel is closed for a coefficient gauge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF Local

variable {V : Type} [AddCommGroup V] {R : Type} [Ring R] [Module R V] (p : ℕ)

namespace Panel

lemma deep_low (Z : Module.End R V) (l) : deepPoly p Z l = Gauge.low p Z l := by
  induction l with
  | nil => simp [deepPoly,Gauge.low_nil]
  | cons i l ih =>
    rw [Gauge.low_cons,← ih,nsmul_eq_mul,mul_one,Nat.cast_mul]
    rfl

lemma high_high (Z : Module.End R V) (l) : highPoly p Z l = Gauge.high p Z l := by
  induction l with
  | nil => simp [highPoly,Gauge.high_nil]
  | cons i l ih =>
    rw [Gauge.high_cons,← ih,nsmul_eq_mul,mul_one]
    rfl

end Panel

variable {p} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Light elements preserve the unit ball. -/
def Stable (A : Gauge R p V) (a : Act (Torch p) V) : Prop :=
  ∀ g v, v ∈ A.unit → a (ignite p g) v ∈ A.unit

variable {A : Gauge R p V} {a : Act (Torch p) V}

lemma Stable.bound (h : Stable A a) (lin : Lines R a) (r) :
    A.Bound A (lin.endMap r) := by
  obtain ⟨n,g,e⟩ := (torch_clear p).clear r
  refine ⟨-(n:ℤ),fun v hv => ?_⟩
  rw [Gauge.mem_ball,neg_neg,Gauge.scale_nat,lin.endMap_apply,← act_nat a,
      ← act_mul,Nat.cast_pow,e]
  exact h _ _ hv

lemma Stable.to_mv (h : Stable A a) (lin : Lines R a)
    {u : ℕ → ι → V} {x : ι → V} (hu : ∀ i, A.To (fun n => u n i) (x i))
    (M : Matrix ι ι (Torch p)) (i) :
    A.To (fun n => mv a M (u n) i) (mv a M x i) := by
  simp only [mv_apply]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact A.to_const _
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((hu j).map (h.bound lin (M i j))).add ih

lemma Stable.iso_dvd (h : Stable A a) (lin : Lines R a) {f g : Light p}
    (dvd : f ∣ g) (hg : A.IsoBall A (lin.endMap (ignite p g))) :
    A.IsoBall A (lin.endMap (ignite p f)) := by
  obtain ⟨k,rfl⟩ := dvd
  intro v
  refine ⟨fun hv => (hg v).mp ?_,h _ _⟩
  rw [mul_comm f,map_mul,map_mul]
  exact h _ _ hv

variable (d : Panel p)

lemma low_iso (h : Stable A a) (lin : Lines R a)
    (fast : A.IsoBall A (lin.endMap d.fast)) (w : ℕ) :
    A.IsoBall A (lin.endMap (d.low ^ w)) := by
  have e : ignite p (Panel.stepJump d.l d.u ^ w) = d.low ^ w := by rw [map_pow]; rfl
  rw [← e]
  apply h.iso_dvd lin (d.bass_dvd w)
  rw [Panel.map_deepPoly,d.ignite_beat,Panel.map_deepPoly,Panel.deep_low]
  exact Gauge.low_iso fast _

lemma vertex_closed (K : Kit p ι) (h : Stable A a) (lin : Lines R a)
    (complete : A.Complete) (sep : A.Sep) (fast : A.IsoBall A (lin.endMap d.fast))
    {u : ℕ → ι → V} {x : ι → V}
    (hu : ∀ i, A.To (fun n => u n i) (x i))
    (ok : ∀ n, u n ∈ (d.display K).kernel a) :
    x ∈ (d.display K).kernel a := by
  intro i
  choose y e using fun n => AddMonoidHom.mem_range.mp (ok n i)
  apply (low_iso d h lin fast _).mem_range_of_to complete sep y
  convert h.to_mv lin hu (d.display K).low.D i using 1
  exact funext e

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
