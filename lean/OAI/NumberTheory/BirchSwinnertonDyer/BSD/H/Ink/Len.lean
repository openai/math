module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Col

/-!
# Real-valued length API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Ink

open Font
open scoped ENNReal

variable {p : Nat.Primes}
  {M : Type*} [AddCommGroup M] [Module (Ink p) M]
  {N : Type*} [AddCommGroup N] [Module (Ink p) N]

variable {U V W U' V' : Submodule (Ink p) M}
  {ι : Type*}

/-- Valuation length of U mod V, as a real (junk if infinite). -/
def len (U V : Submodule (Ink p) M) : ℝ :=
  (col U V).toReal

/-- Finite colength. -/
def Thin (V : Submodule (Ink p) M) : Prop := col ⊤ V ≠ ⊤

lemma Thin.ne (h : Thin V) : col U V ≠ ⊤ :=
  ((col_mono (show U ≤ ⊤ from le_top) le_rfl).trans_lt (lt_top_iff_ne_top.mpr h)).ne

lemma Thin.ofReal (h : Thin V) (U : Submodule (Ink p) M) :
    ENNReal.ofReal (len U V) = col U V :=
  ENNReal.ofReal_toReal h.ne

lemma thin_of_le {c : ℝ≥0∞} (hle : col ⊤ V ≤ c) (hc : c ≠ ∞) : Thin V :=
  (hle.trans_lt (lt_top_iff_ne_top.mpr hc)).ne

lemma Thin.mono (h : Thin V) (hle : V ≤ W) : Thin W :=
  thin_of_le (col_mono le_rfl hle) h

@[simp] lemma thin_top : Thin (⊤ : Submodule (Ink p) M) := by simp [Thin]

lemma Thin.sup (h : Thin V) (W : Submodule (Ink p) M) : Thin (V ⊔ W) :=
  h.mono le_sup_left

lemma Thin.inf (hv : Thin V) (hw : Thin W) : Thin (V ⊓ W) := by
  rw [Thin, col_top_inf]
  exact ENNReal.add_ne_top.mpr ⟨hv,hw.ne⟩

@[simp] lemma thin_inf : Thin (V ⊓ W) ↔ Thin V ∧ Thin W :=
  ⟨fun h => ⟨h.mono inf_le_left,h.mono inf_le_right⟩,fun ⟨hv,hw⟩ => hv.inf hw⟩

lemma Thin.comap (h : Thin V) (f : N →ₗ[Ink p] M) : Thin (V.comap f) :=
  thin_of_le (col_top_comap_le f V) h

lemma thin_comap_surj {f : N →ₗ[Ink p] M} (hf : Function.Surjective f) :
    Thin (V.comap f) ↔ Thin V := by rw [Thin, Thin, col_top_comap_surj hf]

lemma Thin.map_equiv (h : Thin V) (e : M ≃ₗ[Ink p] N) :
    Thin (V.map (e : M →ₗ[Ink p] N)) := by rw [Thin, col_top_map_equiv]; exact h

@[simp] lemma thin_prod {W : Submodule (Ink p) N} :
    Thin (V.prod W) ↔ Thin V ∧ Thin W := by simp [Thin,col_top_prod]

lemma Thin.prod {W : Submodule (Ink p) N} (hv : Thin V) (hw : Thin W) :
    Thin (V.prod W) := thin_prod.mpr ⟨hv,hw⟩

lemma Thin.iInf_finset {s : Finset ι} {V : ι → Submodule (Ink p) M}
    (hv : ∀ i ∈ s, Thin (V i)) : Thin (⨅ i ∈ s, V i) :=
  thin_of_le (col_iInf_finset_le ..) (ENNReal.sum_ne_top.mpr hv)

lemma Thin.iInf [Finite ι] {V : ι → Submodule (Ink p) M}
    (hv : ∀ i, Thin (V i)) : Thin (⨅ i, V i) := by
  cases nonempty_fintype ι
  exact thin_of_le (col_iInf_le ..) (ENNReal.sum_ne_top.mpr fun i _ => hv i)

@[simp] lemma thin_iInf [Finite ι] {V : ι → Submodule (Ink p) M} :
    Thin (⨅ i, V i) ↔ ∀ i, Thin (V i) :=
  ⟨fun h i => h.mono (iInf_le _ i), Thin.iInf⟩

variable {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module (Ink p) (E i)]

@[simp] lemma thin_pi [Finite ι] {V : ∀ i, Submodule (Ink p) (E i)} :
    Thin (Submodule.pi Set.univ V) ↔ ∀ i, Thin (V i) := by
  cases nonempty_fintype ι
  simp only [Thin, col_top_pi, ENNReal.sum_ne_top, Finset.mem_univ, forall_true_left]

lemma Thin.pi [Finite ι] {V : ∀ i, Submodule (Ink p) (E i)}
    (h : ∀ i, Thin (V i)) : Thin (Submodule.pi Set.univ V) := thin_pi.mpr h

@[simp] lemma thin_panel (p : Nat.Primes) (k : ℕ) (b : ℝ) : Thin (panel p k b) := by
  rw [Thin,col_panel]
  exact ENNReal.mul_ne_top (by simp) (by simp)

lemma len_nonneg (U V : Submodule (Ink p) M) : 0 ≤ len U V :=
  ENNReal.toReal_nonneg

lemma len_le_of_col_le {c : ℝ} (hc : 0 ≤ c)
    (hle : col U V ≤ ENNReal.ofReal c) : len U V ≤ c :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hc)

lemma Thin.lt_ofReal (hv : Thin V) (U : Submodule (Ink p) M) {c : ℝ} :
    col U V < ENNReal.ofReal c ↔ len U V < c :=
  ENNReal.lt_ofReal_iff_toReal_lt hv.ne

lemma len_zero (h : U ≤ V) : len U V = 0 := by simp [len,col_zero h]
@[simp] lemma len_self : len U U = 0 := len_zero le_rfl
@[simp] lemma len_top : len U ⊤ = 0 := len_zero le_top
@[simp] lemma len_bot : len ⊥ V = 0 := len_zero bot_le

lemma len_inf_of_le (hU : U ≤ W) :
    len U (V ⊓ W) = len U V := by
  unfold len; rw [col_inf_of_le hU]

@[simp] lemma len_inf_right (U V : Submodule (Ink p) M) :
    len U (V ⊓ U) = len U V := by
  unfold len; rw [col_inf_right]

@[simp] lemma len_inf_left (U V : Submodule (Ink p) M) :
    len U (U ⊓ V) = len U V := by
  unfold len; rw [col_inf_left]

lemma len_sup_of_le (hW : W ≤ V) :
    len (U ⊔ W) V = len U V := by
  unfold len; rw [col_sup_of_le hW]

@[simp] lemma len_sup_right (U V : Submodule (Ink p) M) :
    len (U ⊔ V) V = len U V := by
  unfold len; rw [col_sup_right]

@[simp] lemma len_sup_left (U V : Submodule (Ink p) M) :
    len (V ⊔ U) V = len U V := by
  unfold len; rw [col_sup_left]

lemma len_map (f : M →ₗ[Ink p] N) (U : Submodule (Ink p) M) (V : Submodule (Ink p) N) :
    len (U.map f) V = len U (V.comap f) := by
  unfold len; rw [col_map]

lemma len_range (f : M →ₗ[Ink p] N) (V : Submodule (Ink p) N) :
    len f.range V = len ⊤ (V.comap f) := by
  unfold len; rw [col_range]

lemma len_map_inj {f : M →ₗ[Ink p] N} (hf : Function.Injective f) (U V : Submodule (Ink p) M) :
    len (U.map f) (V.map f) = len U V := by
  unfold len; rw [col_map_inj hf]

lemma len_comap_surj {f : M →ₗ[Ink p] N} (hf : Function.Surjective f) (U V : Submodule (Ink p) N) :
    len (U.comap f) (V.comap f) = len U V := by
  unfold len; rw [col_comap_surj hf]

lemma len_top_comap_surj {f : M →ₗ[Ink p] N} (hf : Function.Surjective f) (V : Submodule (Ink p) N) :
    len ⊤ (V.comap f) = len ⊤ V := by
  unfold len; rw [col_top_comap_surj hf]

lemma len_top_map_equiv (e : M ≃ₗ[Ink p] N) (V : Submodule (Ink p) M) :
    len ⊤ (V.map (e : M →ₗ[Ink p] N)) = len ⊤ V := by
  unfold len; rw [col_top_map_equiv]

lemma len_top_comap_equiv (e : M ≃ₗ[Ink p] N) (V : Submodule (Ink p) N) :
    len ⊤ (V.comap (e : M →ₗ[Ink p] N)) = len ⊤ V := by
  unfold len; rw [col_top_comap_equiv]

lemma len_slide {b : ℝ} (h : IsSMulRegular M (shade p b))
    (U V : Submodule (Ink p) M) :
    len (slide b U) (slide b V) = len U V := by
  unfold len; rw [col_slide h]

lemma len_mono (h : Thin V') (hU : U ≤ U') (hV : V' ≤ V) :
    len U V ≤ len U' V' :=
  ENNReal.toReal_mono h.ne (col_mono hU hV)

lemma len_le_top (U : Submodule (Ink p) M) (hv : Thin V) :
    len U V ≤ len ⊤ V := len_mono hv le_top le_rfl

lemma len_map_le (f : M →ₗ[Ink p] N) (U : Submodule (Ink p) M) (hv : Thin V) :
    len (U.map f) (V.map f) ≤ len U V :=
  ENNReal.toReal_mono hv.ne (col_map_le ..)

lemma len_comap_le (f : N →ₗ[Ink p] M) (U : Submodule (Ink p) M) (hv : Thin V) :
    len (U.comap f) (V.comap f) ≤ len U V :=
  ENNReal.toReal_mono hv.ne (col_comap_le ..)

lemma len_top_comap_le (f : N →ₗ[Ink p] M) (hv : Thin V) :
    len ⊤ (V.comap f) ≤ len ⊤ V :=
  ENNReal.toReal_mono hv.ne (col_top_comap_le ..)

lemma len_add (hv : Thin V) (hV : V ≤ W) (hW : W ≤ U) :
    len U W + len W V = len U V := by
  unfold len
  rw [← ENNReal.toReal_add (hv.mono hV).ne hv.ne, col_add hV hW]

lemma len_top_add (hv : Thin V) (h : V ≤ W) :
    len ⊤ W + len W V = len ⊤ V := len_add hv h le_top

lemma len_inf_add (U : Submodule (Ink p) M) (hw : Thin W) (hv : Thin V) :
    len U W + len (U ⊓ W) V = len U (W ⊓ V) := by
  unfold len
  rw [← ENNReal.toReal_add hw.ne hv.ne, col_inf_add]

lemma len_sup_add (U W : Submodule (Ink p) M) (hv : Thin V) :
    len U (W ⊔ V) + len W V = len (U ⊔ W) V := by
  unfold len
  rw [← ENNReal.toReal_add (hv.mono le_sup_right).ne hv.ne, col_sup_add]

lemma len_top_inf (hv : Thin V) (hw : Thin W) :
    len ⊤ (V ⊓ W) = len ⊤ V + len V W := by
  rw [← len_inf_add _ hv hw, top_inf_eq]

lemma len_swap (hv : Thin V) (hw : Thin W) :
    len ⊤ V + len V W = len ⊤ W + len W V := by
  rw [← len_top_inf hv hw, ← len_top_inf hw hv, inf_comm]

lemma len_sup_inf (hv : Thin V) (hw : Thin W) :
    len ⊤ (V ⊔ W) + len ⊤ (V ⊓ W) = len ⊤ V + len ⊤ W := by
  rw [len_top_inf hv hw, add_left_comm, len_sup_add _ _ hw, top_sup_eq]

lemma len_top_exact (f : N →ₗ[Ink p] M) (hv : Thin V) :
    len ⊤ (f.range ⊔ V) + len ⊤ (V.comap f) = len ⊤ V := by
  rw [← len_range, len_sup_add _ _ hv, top_sup_eq]

lemma len_triangle (U : Submodule (Ink p) M) (hw : Thin W) (hv : Thin V) :
    len U V ≤ len U W + len W V := by
  unfold len
  rw [← ENNReal.toReal_add hw.ne hv.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hw.ne,hv.ne⟩) (col_triangle ..)

lemma len_inf_le (U : Submodule (Ink p) M) (hv : Thin V) (hw : Thin W) :
    len U (V ⊓ W) ≤ len U V + len U W := by
  rw [← len_inf_add _ hv hw]
  exact add_le_add_right (len_mono hw inf_le_left le_rfl) _

lemma len_inf_inf_le (U U' : Submodule (Ink p) M) (hv : Thin V) (hv' : Thin V') :
    len (U ⊓ U') (V ⊓ V') ≤ len U V + len U' V' :=
  (len_inf_le _ hv hv').trans
    (add_le_add (len_mono hv inf_le_left le_rfl) (len_mono hv' inf_le_right le_rfl))

lemma len_iInf_finset_le (U : Submodule (Ink p) M) {V : ι → Submodule (Ink p) M}
    {s : Finset ι} (hv : ∀ i ∈ s, Thin (V i)) :
    len U (⨅ i ∈ s, V i) ≤ ∑ i ∈ s, len U (V i) := by
  unfold len
  rw [← ENNReal.toReal_sum (fun i hi => (hv i hi).ne)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i hi => (hv i hi).ne)
    (col_iInf_finset_le ..)

lemma len_iInf_le [Fintype ι] (U : Submodule (Ink p) M)
    {V : ι → Submodule (Ink p) M} (hv : ∀ i, Thin (V i)) :
    len U (⨅ i, V i) ≤ ∑ i, len U (V i) := by
  simpa using len_iInf_finset_le U (s := Finset.univ) (fun i _ => hv i)

lemma len_iInf_iInf_le [Fintype ι] (U : ι → Submodule (Ink p) M)
    {V : ι → Submodule (Ink p) M} (hv : ∀ i, Thin (V i)) :
    len (⨅ i, U i) (⨅ i, V i) ≤ ∑ i, len (U i) (V i) :=
  (len_iInf_le _ hv).trans (Finset.sum_le_sum fun i _ => len_mono (hv i) (iInf_le _ i) le_rfl)

lemma len_prod (U : Submodule (Ink p) M) (U' : Submodule (Ink p) N)
    (hv : Thin V) {V' : Submodule (Ink p) N} (hv' : Thin V') :
    len (U.prod U') (V.prod V') = len U V + len U' V' := by
  unfold len; rw [col_prod, ENNReal.toReal_add hv.ne hv'.ne]

lemma len_top_prod (hv : Thin V) {V' : Submodule (Ink p) N} (hv' : Thin V') :
    len ⊤ (V.prod V') = len ⊤ V + len ⊤ V' := by
  simpa using len_prod ⊤ ⊤ hv hv'

lemma len_pi [Fintype ι] (U : ∀ i, Submodule (Ink p) (E i))
    {V : ∀ i, Submodule (Ink p) (E i)} (hv : ∀ i, Thin (V i)) :
    len (Submodule.pi Set.univ U) (Submodule.pi Set.univ V) = ∑ i, len (U i) (V i) := by
  unfold len; rw [col_pi, ENNReal.toReal_sum (fun i _ => (hv i).ne)]

lemma len_top_pi [Fintype ι] {V : ∀ i, Submodule (Ink p) (E i)}
    (hv : ∀ i, Thin (V i)) :
    len ⊤ (Submodule.pi Set.univ V) = ∑ i, len ⊤ (V i) := by
  simpa using len_pi (fun _ => ⊤) hv

lemma len_panel (p : Nat.Primes) (k : ℕ) (b : ℝ) :
    len ⊤ (panel p k b) = k * b⁺ := by
  simp [len, col_panel, ENNReal.toReal_ofReal', posPart_def]

lemma len_panel_panel (p : Nat.Primes) (k : ℕ) (a b : ℝ) :
    len (panel p k a) (panel p k b) = k * (b⁺ - a⁺)⁺ := by
  rcases le_total a b with h | h
  · rw [posPart_of_nonneg (sub_nonneg.mpr (posPart_mono h)),
      mul_sub, ← len_panel p, ← len_panel p,
      ← len_top_add (thin_panel p k b) (panel_mono le_rfl h)]
    ring
  · rw [posPart_of_nonpos (sub_nonpos.mpr (posPart_mono h)), mul_zero]
    exact len_zero (panel_mono le_rfl h)

end Ink
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
