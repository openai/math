module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.BoxSplit
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Width

/-!
# The slicer and snipper are unary splits

Singleton port prefixes, replacement intermediate model
(compare LAU and AV).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {d : Desk K} {b : ℕ → ℝ} {u v : Pole K}

namespace Valid

lemma pad_high (h : d.Valid) (e : b = d.b) (x : ℕ) (hu : 0 ≤ u) :
    BoxHigh b (d.pad x u) := by
  rw [e]
  exact h.pad_box x hu

lemma page_high (h : d.Valid) (e : b = d.b) (x i : ℕ) :
    BoxHigh b (d.page x i) :=
  h.pad_high e x (d.nice_run i).1

/-- Unary split for the three arguments to cut in the slicer.
Only the smaller increment needs to be nice. -/
lemma slice_split (h : d.Valid) (e : b = d.b) (x : ℕ) (hu : d.Nice u)
    (le : u ≤ v) :
    BoxSplit b x (d.outlay (v-u)) u (d.pad x v) (d.pad x u) (d.chamber x u v) where
  high := h.pad_high e x hu.1
  v_eq := d.pad_add x u v
  w_eq := rfl
  inf := d.outlay_inf (sub_nonneg.mpr le) hu
  width := by rw [e]; exact (d.pad_width x u).symm

lemma snip_split (h : d.Valid) (e : b = d.b) (x : ℕ) {i j : ℕ} (le : i ≤ j) :
    BoxSplit b x (d.outlay (d.run j - d.run i)) (d.run i) (d.page x j) (d.page x i)
      (d.chamber x (d.run i) (d.run j)) :=
  h.slice_split e x (d.nice_run i) (d.run_mono le)

lemma vol_pad (h : d.Valid) (hb : ∀ i, 0 < d.b i) (x : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u, 0 ≤ u → boxVol d.b (d.pad x u) = c * Pole.width u := by
  let t (a : ℕ →₀ Pole K) : RR.Weight :=
    ⟨d.b, boxWidth d.b a, 1, hb, a.support.finite_toSet.subset (by
      intro i hi
      exact Finsupp.mem_support_iff.mpr fun h => hi (by simp [boxWidth, h])), zero_le_one⟩
  refine ⟨_, (t d.v).coeff_nn {x}, fun u hu => ?_⟩
  have hv a : boxVol d.b a = (t a).vol := by
    simp [boxVol, RR.Weight.vol, RR.Weight.coeff, RR.Weight.factors, t]
  have hx : max ((t (d.pad x u)).w x) 0 = _ :=
    (max_eq_left (h.pad_high rfl x hu x)).trans (d.pad_width x u)
  have eq : (t (d.pad x u)).coeff {x} = (t d.v).coeff {x} := by
    refine RR.Weight.coeff_congr _ rfl rfl ?_
    intro i hi
    simp [t, boxWidth, pad, zero, Ne.symm (mt Finset.mem_singleton.mpr hi)]
  rw [hv, RR.Weight.vol_one _ x, hx, eq, mul_comm]

lemma vol_page (h : d.Valid) (hb : ∀ i, 0 < d.b i) (x : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k, boxVol d.b (d.page x k) = c * days k := by
  obtain ⟨c, hc, hv⟩ := h.vol_pad hb x
  refine ⟨c * d.S.card, mul_nonneg hc (Nat.cast_nonneg _), fun k => ?_⟩
  rw [page, hv _ (d.nice_run k).1, run_width, mul_assoc]

end Valid

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
