module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.MorePacket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Interior
public import OAI.NumberTheory.Langlands.FlagChain.FuelTangent

/-!
# Tangent inequality

Going to infinity with a charge along a chain.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open Filter Topology Ledger FlagChain

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {p : L → Prop} {d f : L → ℝ} {n : ℕ} {G : FlagChain L n}

omit [CutOK L] in
lemma fuel_coe {x : ℝ≥0∞} (h : x ≠ ∞) :
    (x:EReal) = (x.toReal : EReal) := by
  rw [← EReal.toReal_coe_ennreal,EReal.coe_toReal (by simpa) (by simp)]

namespace Packet

open Chart

private def blow (G : FlagChain L n) (p : L → Prop) (d : L → ℝ) (s : ℝ) : ℝ :=
  (fuel p (d + bill G.hi (fun _ => s))).toReal -
    (2*s*(∑ i, d (G.hi i)) + s^2 * G.normSq ramp)

private lemma blow_limit (hd : Warm p d) (hG : All G p) :
    Tendsto (fun s => (blow G p d s : EReal)) atTop (𝓝 ↑(G.chainFuel p d)) := by
  apply (G.fuel_tangent hd.raw hG strictAnti_ramp).congr'
  filter_upwards [eventually_ge_atTop 0] with s hs
  have he : (fun x => d x + s * G.bonus ramp x) = d + bill G.hi (fun _ => s) := by
    funext x; simp [bonus_ramp,bill,mul_comm s,Finset.sum_mul]
  dsimp only [blow]
  rw [he, G.readout_ramp _ hd.raw.zero, EReal.coe_sub,
    fuel_coe (hd.bill G.hi (fun _ => hs)).finite]

private lemma add_limit {a : EReal} {f : ℝ → EReal}
    (h : Tendsto f atTop (𝓝 a)) (b : ℝ) :
    Tendsto (fun s => f s + ↑b) atTop (𝓝 (a + ↑b)) := by
  have hc := EReal.continuousAt_add (p:=(a,(b:EReal)))
    (.inr (by simp)) (.inr (by simp))
  exact hc.tendsto.comp (h.prodMk_nhds tendsto_const_nhds)

variable {α : Type*} {P : Packet L α}

lemma Axial.tangent (hr : P.Axial p) (ha : Warm p P.a) (hb : Warm p P.b)
    (hG : All G p) {t : ℝ} (ht : 0 < t) :
    (G.chainFuel p P.a : EReal) + ↑(2*t*P.e : ℝ) ≤
      ↑(G.chainFuel p (P.a + t • P.b)) := by
  refine le_of_tendsto_of_tendsto (add_limit (blow_limit ha hG) _)
    (blow_limit (ha.add (hb.smul ht.le)) hG) ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [←EReal.coe_add, EReal.coe_le_coe_iff]
  have h := hr G.hi (fun _ => s) (fun _ => hG _) (fun _ => hs) t ht
  rw [add_right_comm P.a, ← Finset.mul_sum] at h
  simp only [blow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination h

lemma Axial.graded (hr : P.Axial p) (ha : Usable G p P.a) (hb : Usable G p P.b)
    {t : ℝ} (ht : 0 < t) :
    total G p P.a + 2*t*P.e ≤ total G p (P.a + t • P.b) := by
  have h := hr.tangent ha.warm hb.warm ha.all ht
  rw [fuel_coe ha.finite, fuel_coe (ha.add (hb.smul ht.le)).finite,
    ← EReal.coe_add,EReal.coe_le_coe_iff] at h
  exact h

end Packet

namespace AX

open Chart

variable {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}

lemma tangent (h : AX c κ e) (hG : c.IsGrade G)
    {X Y} (hx : X ∈ tests ι) (hy : Y ∈ tests ι) :
    (c.gW G X : EReal) + ↑(2*e X Y : ℝ) ≤ ↑(c.gW G (X+Y)) := by
  obtain ⟨A,hA⟩ := Probes.exists_eq hx
  obtain ⟨B,hB⟩ := Probes.exists_eq hy
  have t := Packet.Axial.tangent (Rect.axial (h.rect A B) .refl)
    (h.toBaseAX.warm A.mem) (h.toBaseAX.warm B.mem) hG zero_lt_one
  rw [mul_one,one_smul] at t
  change (c.gW G A.test : EReal) + ↑(2*e A.test B.test : ℝ) ≤
    ↑(G.chainFuel c.reg (c.d A.test + c.d B.test)) at t
  rw [←d_add] at t
  change _ ≤ (c.gW G _ : EReal) at t
  rwa [hA,hB,←map_add,gW_sym c hG,gW_sym c hG,h.sym,e.sym,h.sym,e.sym] at t

lemma finite_left (h : AX c κ e) (hG : c.IsGrade G)
    {X Y} (hx : X ∈ tests ι) (hy : Y ∈ tests ι)
    (hf : c.gW G (X+Y) ≠ ∞) : c.gW G X ≠ ∞ := by
  intro ht
  have t := h.tangent hG hx hy
  rw [ht, EReal.coe_ennreal_top, EReal.top_add_coe] at t
  simp [hf] at t

lemma good_of_finite (h : AX c κ e) (hG : c.IsGrade G)
    {X} (hx : X ∈ interior (tests ι)) (hf : c.gW G X ≠ ∞) :
    c.Good G where
  reg := hG
  finite Y hy := by
    have ht : Tendsto (fun s : ℝ => X - s • Y) (𝓝[>] 0) (𝓝 X) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).smul
        (tendsto_const_nhds (x:=Y))).const_sub X
    obtain ⟨s,hz,(hs : 0 < s)⟩ :=
      ((ht.eventually (mem_interior_iff_mem_nhds.mp hx)).and self_mem_nhdsWithin).exists
    have hp := inv_nonneg.mpr hs.le
    apply h.finite_left hG hy ((tests_cone ι).smul hp hz)
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hs.ne',one_smul,add_sub_cancel,
      gW,d_smul]
    have hu : Usable G c.reg (c.d X) := ⟨c.goodRaw (interior_subset hx),hG,hf⟩
    exact (hu.smul hp).finite
