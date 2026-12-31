module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Join.Assemble

/-!
# Blocking and preservation of interval energies

Compatible restriction by a degree with smaller domain preserves
profits (scalar input). We extend from interior to all tests by
perturbation and boundedness, obtaining interval energy preservation
even without finiteness of these energies.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal
open scoped NNReal

universe u

namespace Join

open Filter Topology Chart

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]

def call (p : L → Prop) (d : L → ℝ) {x y : L} (h : x ≤ y) :=
  rawProfit (cellP p h) (cellD d h)

/-- Scalar input for blocker. -/
class CallPreservation : Prop where
  cell {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    {D E : Degree L} (h : Compatible D E) (hs : ∀ v, E v ≠ ⊥ → D v ≠ ⊥)
    {x y} (hxy : x ≤ y) (hx : E x ≠ ⊥) (hy : E y ≠ ⊥) :
    call E.rawP D.rawD hxy = call D.rawP D.rawD hxy

variable {p q : L → Prop} {d f : L → ℝ}

lemma call_congr {x y} (hxy : x ≤ y) (hx : p x)
    (he : ∀ v, p v → d v = f v) : call p d hxy = call p f hxy :=
  rawProfit_congr fun _ hz => congrArg₂ (· - ·) (he _ hz) (he _ hx)

omit [CutOK L] in
lemma cell_of_call {x y} (hxy : x ≤ y)
    (he : call q d hxy = call p d hxy) :
    cellFuel q d hxy = cellFuel p d hxy := by
  change fuel (cellP q hxy) (cellD d hxy) = fuel (cellP p hxy) (cellD d hxy)
  unfold call at he
  unfold fuel fuelKernel
  rw [he]

lemma cell_congr {x y} (hxy : x ≤ y) (hx : p x) (hy : p y)
    (he : ∀ v, p v → d v = f v) :
    cellFuel p d hxy = cellFuel p f hxy :=
  fuel_congr hy (fun _ hz => congrArg₂ (· - ·) (he _ hz) (he _ hx))

lemma call_model [CallPreservation.{u}] {D E : Degree L}
    (hm : Models p d D) (hc : Compatible D E)
    (hq : ∀ v, E v ≠ ⊥ ↔ q v) (hs : ∀ v, q v → p v)
    {x y} (hxy : x ≤ y) (hx : q x) (hy : q y) :
    call q d hxy = call p d hxy := by
  have ht := CallPreservation.cell hc
    (fun v hv => hm.ne_bot.mpr (hs _ ((hq _).mp hv)))
    hxy ((hq _).mpr hx) ((hq _).mpr hy)
  have he : E.rawP = q := funext fun v => propext (hq v)
  rwa [he,hm.domain_eq,call_congr hxy hx (fun v hv => hm.rawD_eq_on (hs _ hv)),
    call_congr hxy (hs _ hx) (fun _ => hm.rawD_eq_on)] at ht

omit [Ranked L] [CutOK L] in
private lemma restrict_raw (hd : IsRaw p d)
    (hs : ∀ v, q v → p v) (hb : q ⊥) (ht : q ⊤) :
    IsRaw q d := by
  obtain ⟨C,hC⟩ := hd.bounded
  exact ⟨hb,ht,hd.zero,C,fun v hv => hC v (hs v hv)⟩

lemma profit_boundary (hd : IsRaw p d) (hf : IsRaw p f)
    (hs : ∀ v, q v → p v) (hb : q ⊥) (ht : q ⊤)
    (he : ∀ s : ℝ, 0 < s → rawProfit q (d+s • f) = rawProfit p (d+s • f)) :
    rawProfit q d = rawProfit p d := by
  have hd' := restrict_raw hd hs hb ht
  obtain ⟨C,hC⟩ := hf.bounded
  funext t
  apply le_antisymm
  · exact hd'.profit_le (fun v hv => hd.net_le (hs _ hv) t)
  apply hd.profit_le
  intro v hv
  have hl : Tendsto (fun s : ℝ => rawProfit q d t + s*(C-f v)) (𝓝[>] 0)
      (𝓝 (rawProfit q d t)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).mul_const (C-f v)).const_add (rawProfit q d t)
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with s (hs' : 0 < s)
  have hg : IsRaw p (d+s • f) := hd.add (hf.mul hs'.le)
  have hu : rawProfit q (d+s • f) t ≤ rawProfit q d t + s*C := by
    apply (restrict_raw hg hs hb ht).profit_le
    intro w hw
    change d w + s * f w - _ ≤ _
    linear_combination hd'.net_le hw t + s*(hC w (hs w hw))
  rw [he s hs'] at hu
  have h := (hg.net_le hv t).trans hu
  change d v + s * f v - _ ≤ _ at h
  linear_combination h

variable [CallPreservation.{u}] {ι : Type} [Fintype ι]

lemma cell_chart {c : Chart L ι} {E : Degree L}
    (hq : ∀ v, E v ≠ ⊥ ↔ q v) (hs : ∀ v, q v → c.reg v)
    (hm : ∀ {X}, X ∈ interior (tests ι) →
      ∃ D, Models c.reg (c.d X) D ∧ Compatible D E)
    {X} (hX : X ∈ tests ι)
    {x y} (hxy : x ≤ y) (hx : q x) (hy : q y) :
    cellFuel q (c.d X) hxy = cellFuel c.reg (c.d X) hxy := by
  classical
  apply cell_of_call
  let Z : Test ι := 1
  have hz : Z ∈ interior (tests ι) := one_interior
  refine profit_boundary ((c.raw hX).cell hxy (hs _ hx) (hs _ hy))
    ((c.raw (interior_subset hz)).cell hxy (hs _ hx) (hs _ hy))
    (fun _ => hs _) hx hy ?_
  intro s ht
  obtain ⟨_,hm,hc⟩ := hm ((tests_cone ι).add_int hX ((tests_cone ι).smul_int ht hz))
  have he : cellD (c.d (X + s • Z)) hxy =
      cellD (c.d X) hxy + s • cellD (c.d Z) hxy := by
    funext v; simp only [cellD,d_add,d_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [←he]
  exact call_model hm hc hq hs hxy hx hy

lemma joined [CompatSymmetry.{u}] [AxialCriterion.{u}]
    {a b : Chart L ι} {D : (ι → ℤ) → Degree L}
    {κ : Fin 2 → ℝ} {e : Form (Test ι)}
    (h : Pairing a b D κ e) : Joined a b D κ e := by
  obtain ⟨E,g⟩ := blocker h
  refine ⟨closed h, ax h, ?_, ?_, ?_⟩
  · intro X hX x y hxy hx hy
    exact (cell_congr hxy hx hy (f:=a.d X)
      (fun _ hv => plus_deg_zero h.onlyA h.only hv X)).trans
      (cell_chart g.domain (fun _ hv => hv.1) g.left hX hxy hx hy)
  · intro X hX x y hxy hx hy
    exact (cell_congr hxy hx hy (f:=b.d X)
      (fun _ hv => plus_deg_one h.onlyA h.only hv X)).trans
      (cell_chart g.domain (fun _ hv => hv.2) g.right hX hxy hx hy)
  · intro z x y hxy hx hy
    have hs : ∀ v, (a.plus b).reg v → (D z).rawP v := by
      intro v hv
      unfold Degree.rawP
      rw [h.on _ _ hv.2]
      simp
    refine (cell_congr hxy hx hy (f:=(D z).rawD) ?_).trans
      (cell_of_call hxy (call_model (Models.canonical _) (g.integer z) g.domain hs hxy hx hy))
    intro v hv
    rw [Chart.d, Degree.rawD, h.on _ _ hv.2,EReal.toReal_coe,←plus_deg_one h.onlyA h.only hv]
    simp [probeB]

end Join

lemma JoinTheory.of_scalar [CompatSymmetry.{u}] [AxialCriterion.{u}]
    [Join.CallPreservation.{u}] : JoinTheory.{u} where
  join := Join.joined
