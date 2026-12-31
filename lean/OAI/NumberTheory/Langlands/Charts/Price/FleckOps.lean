module

public import OAI.NumberTheory.Langlands.Charts.Slides
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.BLine.HarmMax

/-! # Light moving charts under operations -/

@[expose] public section

noncomputable section
open Filter Topology Set

namespace OAI.NumberTheory.Langlands.Charts.Price


open scoped Ac
open BLine

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C}
variable {A B : Row C}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Set (BLine K)}
variable {ι : Type*}
variable {P : H.Price} {L : P.Recovery} {F : Ultrafilter ι}

namespace Fleck

def constant (x : H A) : Fleck ι K H A :=
  ⟨fun _ => x, fun _ => {x}⟩

def act (e : A.Iso B) (l : Fleck ι K H A) : Fleck ι K H B :=
  ⟨fun z => H.act e (l.x z), fun v => H.act e '' l.over v⟩

def sum (h : A.Same B) (l : Fleck ι K H A) (k : Fleck ι K H B) : Fleck ι K H h.sum :=
  ⟨fun z => H.sum h (l.x z) (k.x z), fun v => image2 (H.sum h) (l.over v) (k.over v)⟩

def mul (l : Fleck ι K H A) (k : Fleck ι K H B) : Fleck ι K H (A * B) :=
  ⟨fun z => H.mul (l.x z) (k.x z), fun v => image2 H.mul (l.over v) (k.over v)⟩

def shift (l : Fleck ι K H A) (F : Ultrafilter ι) (g : K → ℝ) : Fleck ι K H A :=
  ⟨fun z => H.shift (l.x z) (g z), fun v =>
    image2 H.shift (l.over v) {t | Tendsto (fun i => g (v i)) F (𝓝 t)}⟩

end Fleck

namespace Recovery

theorem r_act (L : P.Recovery) (e : A.Iso B) (x : H A) :
    L.r (H.act e x) = L.r x := by rw [r, r, L.map_act, L.S.rk_act]

theorem r_mul (L : P.Recovery) (x : H A) (y : H B) :
    L.r (H.mul x y) = L.r x + L.r y := by rw [r, r, r, L.map_mul, L.S.rk_mul]

theorem r_sum (L : P.Recovery) (h : A.Same B) (x : H A) (y : H B) :
    L.r (H.sum h x y) =
    h.sum.dim⁻¹ * (A.dim * L.r x + B.dim * L.r y) := by
  rw [r, r, r, L.map_sum, ← L.S.rk_sum, inv_mul_cancel_left₀ h.sum.dim_pos.ne']

theorem r_shift (L : P.Recovery) (x : H A) (t : ℝ) :
    L.r (H.shift x t) = L.r x + t := by
  rw [r, r, L.map_shift, rk_shift, L.S.mass, one_mul]

namespace Joint

variable (p : P.Good) {δ : ℝ} {M N : ℝ → ℝ} {x x' : H A} {y y' : H B}

theorem mono (h : L.Joint M δ x x') (k : ∀ J, 0 < J → M J ≤ N J) : L.Joint N δ x x' := by
  obtain ⟨z, w, t⟩ := h
  exact ⟨z, w.mono k, t⟩

include p

theorem act (e : A.Iso B) (h : L.Joint M δ x x') : L.Joint M δ (H.act e x) (H.act e x') := by
  obtain ⟨z, m, w, w', n⟩ := h
  refine ⟨_, m.act p e, p.theoryLeft.slide_act e w, p.theoryLeft.slide_act e w', ?_⟩
  simpa only [r_act] using n

theorem shift (h : L.Joint M δ x x') {t c : ℝ} (ht : |t| ≤ c) :
    L.Joint (fun J => Real.exp (c / J) * M J) δ (H.shift x t) (H.shift x' t) := by
  obtain ⟨z, m, w, w', n, n'⟩ := h
  refine ⟨_, m.shift p ht, p.theoryLeft.slide_shift le_rfl w,
    p.theoryLeft.slide_shift le_rfl w', ?_⟩
  simp only [r_shift]
  constructor <;> linarith

theorem mul (h : L.Joint M (δ / 2) x x') (k : L.Joint N (δ / 2) y y') :
    L.Joint (M * N) δ (H.mul x y) (H.mul x' y') := by
  obtain ⟨z, m, w, w', n, n'⟩ := h
  obtain ⟨a, b, c, c', d, d'⟩ := k
  refine ⟨_, m.mul p b, p.theoryLeft.slide_mul w c, p.theoryLeft.slide_mul w' c', ?_⟩
  simp only [r_mul]
  constructor <;> linarith

theorem sum (e : A.Same B) (h : L.Joint M δ x x') (k : L.Joint M δ y y') :
    L.Joint M δ (H.sum e x y) (H.sum e x' y') := by
  obtain ⟨z, m, w, w', n, n'⟩ := h
  obtain ⟨a, b, c, c', d, d'⟩ := k
  refine ⟨_, m.sum p e b, p.theoryLeft.slide_sum e w c,
    p.theoryLeft.slide_sum e w' c', ?_⟩
  simp only [r_sum]
  have := A.dim_pos
  have := B.dim_pos
  constructor <;>
    rw [inv_mul_le_iff₀ e.sum.dim_pos, mul_add, mul_inv_cancel_left₀ e.sum.dim_pos.ne',
      Row.dim_sum]
  · linear_combination A.dim * n + B.dim * d
  · linear_combination A.dim * n' + B.dim * d'

end Joint
end Recovery

namespace Fleck

variable {l : Fleck ι K H A} {k : Fleck ι K H B}

theorem Soft.weaken {M N} (h : l.Soft L F U M) (b : ∀ J, 0 < J → M J ≤ N J) : l.Soft L F U N where
  mild_x hz := (h.mild_x hz).mono b
  mild hv x hx := (h.mild hv x hx).mono b
  joint hz δ hδ := by
    obtain ⟨D, i, j⟩ := h.joint hz δ hδ
    exact ⟨D, i, fun v hv x hx => (j v hv x hx).mono b⟩


namespace Light

theorem restrict (h : l.Light L F U) {V} (i : V ⊆ U) {l' : Fleck ι K H A}
    (x : l'.x = l.x)
    (o : ∀ v, (∀ᶠ s in F, pt (v s) ∈ V) → l'.over v ⊆ l.over v) :
    l'.Light L F V := by
  obtain ⟨M, a, b, c⟩ := h.soft
  refine ⟨by rw [x]; exact h.harm.mono i, ?_, M, ?_, ?_, ?_⟩
  · intro v hv y hy
    rw [x]
    exact h.rank (hv.mono fun _ hz => i hz) y (o v hv hy)
  · intro z hz
    rw [x]
    exact a (i hz)
  · exact fun hv y hy => b (hv.mono fun _ hz => i hz) y (o _ hv hy)
  · intro z hz δ hδ
    obtain ⟨D, m, j⟩ := c (i hz) δ hδ
    rw [x]
    exact ⟨D, m, fun v hv y hy => j v (hv.mono fun _ k => ⟨k.1, i k.2⟩) y
      (o _ (eventually_and.mp hv).2 hy)⟩

theorem mono (h : l.Light L F U) {V} (i : V ⊆ U) : l.Light L F V :=
  h.restrict i rfl (fun _ _ => .rfl)

variable (p : P.Good)
include p

theorem constant (x : H A) : (Fleck.constant x).Light L F U := by
  refine ⟨harmOn_const (L.r x), ?_, P.cap x, fun _ => P.mild_cap x, ?_, ?_⟩
  · intro _ _ y hy
    have e : y = x := hy
    rw [e]
    exact tendsto_const_nhds
  · intro _ _ y hy
    have e : y = x := hy
    rw [e]
    exact P.mild_cap x
  · intro z _ δ hδ
    refine ⟨univ, univ_mem, ?_⟩
    intro _ _ y hy
    have e : y = x := hy
    rw [e]
    exact ⟨x, P.mild_cap x, p.theoryLeft.aid x, p.theoryLeft.aid x,
      le_add_of_nonneg_right hδ.le, le_add_of_nonneg_right hδ.le⟩

theorem act (e : A.Iso B) (h : l.Light L F U) : (l.act e).Light L F U := by
  obtain ⟨M, s⟩ := h.soft
  refine ⟨?_, ?_, M, fun hz => (s.mild_x hz).act p e, ?_, ?_⟩
  · simpa only [Fleck.act, L.r_act] using h.harm
  · rintro v hv _ ⟨x, hx, rfl⟩
    simpa only [Fleck.act, L.r_act] using h.rank hv _ hx
  · rintro _ hv _ ⟨x, hx, rfl⟩
    exact (s.mild hv _ hx).act p e
  · intro z hz δ hδ
    obtain ⟨D, i, j⟩ := s.joint hz δ hδ
    refine ⟨D, i, ?_⟩
    rintro v hv _ ⟨x, hx, rfl⟩
    exact (j v hv _ hx).act p e

theorem mul (h : l.Light L F U) (g : k.Light L F U) : (l.mul k).Light L F U := by
  obtain ⟨M, s⟩ := h.soft
  obtain ⟨N, t⟩ := g.soft
  refine ⟨?_, ?_, M * N, fun hz => (s.mild_x hz).mul p (t.mild_x hz), ?_, ?_⟩
  · simp only [Fleck.mul, L.r_mul]
    exact h.harm.add g.harm
  · rintro v hv _ ⟨x, hx, y, hy, rfl⟩
    simp only [Fleck.mul, L.r_mul]
    exact (h.rank hv x hx).add (g.rank hv y hy)
  · rintro _ hv _ ⟨x, hx, y, hy, rfl⟩
    exact (s.mild hv _ hx).mul p (t.mild hv _ hy)
  · intro z hz δ hδ
    obtain ⟨D, i, j⟩ := s.joint hz _ (half_pos hδ)
    obtain ⟨E, i', j'⟩ := t.joint hz _ (half_pos hδ)
    refine ⟨_, inter_mem i i', ?_⟩
    rintro v hv _ ⟨x, hx, y, hy, rfl⟩
    exact (j v (hv.mono fun _ a => ⟨a.1.1, a.2⟩) x hx).mul p
      (j' v (hv.mono fun _ a => ⟨a.1.2, a.2⟩) y hy)

theorem sum (e : A.Same B) (h : l.Light L F U) (g : k.Light L F U) : (l.sum e k).Light L F U := by
  obtain ⟨M, s⟩ := h.soft
  obtain ⟨N, t⟩ := g.soft
  have s : l.Soft L F U (M ⊔ N) := s.weaken fun _ _ => le_sup_left
  have t : k.Soft L F U (M ⊔ N) := t.weaken fun _ _ => le_sup_right
  refine ⟨?_, ?_, M ⊔ N, fun hz => (s.mild_x hz).sum p e (t.mild_x hz), ?_, ?_⟩
  · simp only [Fleck.sum, L.r_sum]
    exact ((h.harm.const_mul _).add (g.harm.const_mul _)).const_mul _
  · rintro v hv _ ⟨x, hx, y, hy, rfl⟩
    simp only [Fleck.sum, L.r_sum]
    exact (((h.rank hv x hx).const_mul _).add ((g.rank hv y hy).const_mul _)).const_mul _
  · rintro _ hv _ ⟨x, hx, y, hy, rfl⟩
    exact (s.mild hv _ hx).sum p e (t.mild hv _ hy)
  · intro z hz δ hδ
    obtain ⟨D, i, j⟩ := s.joint hz δ hδ
    obtain ⟨E, i', j'⟩ := t.joint hz δ hδ
    refine ⟨_, inter_mem i i', ?_⟩
    rintro v hv _ ⟨x, hx, y, hy, rfl⟩
    exact (j v (hv.mono fun _ a => ⟨a.1.1, a.2⟩) x hx).sum p e
      (j' v (hv.mono fun _ a => ⟨a.1.2, a.2⟩) y hy)


theorem shift [IsAlgClosed K] [CompleteSpace K] (h : l.Light L F U)
    {g : K → ℝ} (hg : HarmOn U g) {C : ℝ} (b : ∀ z, pt z ∈ U → |g z| ≤ C) :
    (l.shift F g).Light L F U := by
  obtain ⟨M, s⟩ := h.soft
  refine ⟨?_, ?_, _, fun hz => (s.mild_x hz).shift p (b _ hz), ?_, ?_⟩
  · simpa only [Fleck.shift, L.r_shift] using h.harm.add hg
  · rintro v hv _ ⟨x, hx, t, ht, rfl⟩
    simp only [Fleck.shift, L.r_shift]
    exact (h.rank hv x hx).add ht
  · rintro v hv _ ⟨x, hx, t, ht, rfl⟩
    change Tendsto _ _ _ at ht
    exact (s.mild hv _ hx).shift p (le_of_tendsto ht.abs <| hv.mono fun _ a => b _ a)
  · intro z hz δ hδ
    obtain ⟨D, i, j⟩ := s.joint hz δ hδ
    refine ⟨_, inter_mem i (hg _ hz).constant_pt, ?_⟩
    rintro v hv _ ⟨x, hx, t, ht, rfl⟩
    have e : t = g z :=
      tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hv.mono fun _ a => Eq.symm a.1.2))
    rw [e]
    exact (j v (hv.mono fun _ a => ⟨a.1.1, a.2⟩) x hx).shift p (b _ hz)

end Light
end Fleck

end OAI.NumberTheory.Langlands.Charts.Price
