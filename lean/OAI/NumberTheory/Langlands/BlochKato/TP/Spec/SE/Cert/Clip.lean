module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Dial

/-!
# Clipping at both stages

Clip each atom to a prescribed box. Evaluate all certificate letters using
clipped atoms and denominator signals u.

An Active setup consists of bounds and true relations supplied by Contact.
In such a setup we automatically have the right order and frequency budgets
for all clipped letter numerators. This applies at tilt 2 (before purchases),
and at final tilt after balance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

namespace Cert

variable {ι T : Type} [Fintype ι] {B : T → Band ι} {wide : Set T}
    {K C L N : ℕ} {δ : ℝ} {A Atom : Type} [Ring A]
    (c : Cert B wide K C L N δ A Atom)

variable {X Y : Sky ι} {s : ℝ≥0} {p : Dial}
    {u : Option ι → X.R} {G : Extras Atom wide → X.R}

/-- Initial order budget at tilt zero. -/
def pay (p : Dial) : Extras Atom wide → ℝ
  | .inl _ => p.a
  | .inr _ => p.η/8

theorem pricing (h : p.Tuned B wide K C L N δ)
    (i : Extras Atom wide) (w : Exp ι) (hw : w ∈ (c.g i).coeff.support) :
    w ≠ 0 ∧ -(pay p i) ≤ (∑ j, (w j : ℝ)) * (-(δ/N)) := by
  rw [mul_neg, neg_le_neg_iff]
  have hp := h.N_pos
  have hd := h.tol
  have est (n : ℕ) (hn : ∀ j, w j ≤ n) :
      (∑ j, (w j : ℝ)) * (δ/N) ≤ n*(axes ι * δ)/N := by
    have hsum : (∑ j, (w j : ℝ)) ≤ axes ι * n := by
      simpa [axes] using (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => show (w j : ℝ) ≤ n by exact_mod_cast hn j))
    refine (mul_le_mul_of_nonneg_right hsum (show 0 ≤ δ/N by positivity)).trans ?_
    exact le_of_eq (by ring)
  cases i with
  | inl i =>
    obtain ⟨hne,hn⟩ := c.g_bound i w hw
    exact ⟨hne, (est _ hn).trans h.price⟩
  | inr t =>
    obtain ⟨hne,hn⟩ := c.g_wide t w hw
    refine ⟨hne, (est _ hn).trans (le_trans ?_ h.special)⟩
    rw [Nat.cast_mul, div_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)

/-- Frequency target on ordinary atoms. -/
def cube (p : Dial) (i : Atom) : ℝ :=
  if c.passenger i then p.P else p.D

def target (p : Dial) : Extras Atom wide → Face ι → ℝ
  | .inl i => fun _ => c.cube p i
  | .inr t => caption B K p.η t

def clip (p : Dial) (G : Extras Atom wide → X.R) (i : Extras Atom wide) : X.R :=
  X.select home (normal p.e) (c.target p i) (G i)

def writeLetter (p : Dial) (u : Option ι → X.R) (G : Extras Atom wide → X.R) : T → X.R :=
  c.out u (c.clip p G)

theorem clip_edge (p : Dial) (G : Extras Atom wide → X.R) (i : Extras Atom wide) (j : Face ι) :
    X.Edge home (normal p.e j) (c.target p i j) (c.clip p G i) :=
  X.select_mem ..

theorem clip_map {f : X.R →+* Y.R} (hf : Sky.Moves f)
    (p : Dial) (G : Extras Atom wide → X.R) (i : Extras Atom wide) :
    f (c.clip p G i) = c.clip p (f ∘ G) i :=
  hf.screen ..

theorem writeLetter_map {f : X.R →+* Y.R} (hf : Sky.Moves f)
    (p : Dial) (u : Option ι → X.R) (G : Extras Atom wide → X.R) (t : T) :
    f (c.writeLetter p u G t) = c.writeLetter p (f ∘ u) (f ∘ G) t :=
  c.map_out f (fun _ => rfl) (c.clip_map hf p G) t

structure Active (X : Sky ι) (s : ℝ≥0) (p : Dial) (u : Option ι → X.R)
    (G : Extras Atom wide → X.R) : Prop where
  tune : p.Tuned B wide K C L N δ
  plant : Planted X s p.e N δ u
  base (i) : X.Tick 0 (pay p i) (G i)
  genuine : c.Exact u G

namespace Active

variable {c} (r : c.Active X s p u G)

include r

theorem map {f : X.R →+* Y.R} (hf : Sky.Moves f)
    {s' : ℝ≥0} (hp : Planted Y s' p.e N δ (f ∘ u)) :
    c.Active Y s' p (f ∘ u) (f ∘ G) :=
  ⟨r.tune,hp,fun i => hf.tick (r.base i),r.genuine.map f⟩

theorem ordinary (i : Atom) : X.Tick s p.a (G (.inl i)) :=
  (r.base (.inl i)).tilt zero_le

theorem special (t : wide) : X.Tick s (p.β L) (G (.inr t)) := by
  apply Sky.tick_root' (c.k_pos t)
  rw [r.genuine.power]
  apply Gauge.Cap.poly
  intro x hx
  obtain ⟨-,hlen,h⟩ := c.power_bound t x hx
  refine ((r.plant.tick_hop _).mul
    (Gauge.Cap.list_le r.tune.a.le hlen ?_)).mono (by simp [Dial.β, mul_assoc])
  rintro (i|j) hm
  · exact r.ordinary i
  · cases (h _ hm).1

theorem tick (t : T) : X.Tick s (p.β L) (c.writeLetter p u G t) := by
  by_cases ht : t ∈ wide
  · rw [writeLetter, show t = (⟨t,ht⟩ : wide).val from rfl, out_special]
    exact (r.special _).screen ..
  · apply Gauge.Cap.poly
    intro x hx
    obtain ⟨-,hlen,h⟩ := c.direct_bound t ht x hx
    refine ((r.plant.tick_hop _).mul
      (Gauge.Cap.list_le r.tune.a.le hlen ?_)).mono (by simp [Dial.β])
    rintro (i|j) hm
    · exact (r.ordinary i).screen ..
    · cases h _ hm

/-- Hop budget, for direct or power expressions in letter t (multiplicity m),
with room reserved for ordinary atoms. -/
theorem reserved {m : ℝ} (hm : 0 < m) (t : T) {w : Exp ι}
    (hw : ∀ i, (w i : ℝ) ≤ m*(C*(N:ℝ)))
    (hs : ∀ i,
      -(B t i).2 + K - δ ≤ (w (some i) : ℝ)/N/m ∧
      (w (some i) : ℝ)/N/m ≤ (B t i).1 + K + δ)
    (j : Face ι) :
    X.Bound home (normal p.e j) (m*(caption B K p.η t j - 2*p.γ - L*p.P))
      (hop u w) := by
  have cap : center (fun i => (w i : ℝ)/N) j ≤
      m * (edges 0 0 (B t + offset K) j + δ) := by
    rcases j with ⟨_|i, b⟩
    · have hd := r.tune.tol
      cases b <;> simp only [center, edges, neg_zero, zero_add] <;> positivity
    cases b
    · simp only [center, edges, edge_minus, Pi.add_apply, Prod.snd_add, offset]
      linarith only [(le_div_iff₀ hm).mp (hs i).1]
    · simp only [center, edges, edge_plus, Pi.add_apply, Prod.fst_add, offset]
      linarith only [(div_le_iff₀ hm).mp (hs i).2]
  refine (r.plant.bound_hop r.tune.N_pos r.tune.tol.le (M := m*C)
    (by rwa [mul_assoc]) j).mono ?_
  rw [caption]
  linarith only [cap, mul_le_mul_of_nonneg_left r.tune.narrow hm.le]

theorem bound (t : T) (j : Face ι) :
    X.Bound home (normal p.e j) (caption B K p.η t j) (c.writeLetter p u G t) := by
  by_cases ht : t ∈ wide
  · rw [writeLetter, show t = (⟨t,ht⟩ : wide).val from rfl, out_special]
    exact (c.clip_edge p G (.inr ⟨t,ht⟩) j).bound
  apply Gauge.Cap.poly
  intro x hx
  obtain ⟨hw,hlen,h⟩ := c.direct_bound t ht x hx
  have hw' : ∀ i, (x.1 i : ℝ) ≤ 1*(C*(N:ℝ)) := by
    rw [one_mul]
    intro i
    exact_mod_cast hw i
  have hb := r.reserved one_pos t hw'
    (by simpa using c.direct_slot t ht x hx) j
  refine (hb.mul (Gauge.Cap.list_le r.tune.P.le hlen ?_)).mono
    (by rw [nsmul_eq_mul]; linarith only [r.tune.γ])
  rintro (i|k) hm
  · refine (c.clip_edge p G _ j).bound.mono ?_
    rw [target,cube]
    split
    · exact le_rfl
    · exact r.tune.DP
  · cases h _ hm

end Active
end Cert
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
