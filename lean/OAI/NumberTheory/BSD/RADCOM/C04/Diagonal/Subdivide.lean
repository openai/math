module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Series
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.OneBand
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Subdivide to finish three-point estimate

Packet cuts on a whole band are exactly the intersection of the
preimages from subbands. We apply the quota bound to the finer bands
and sum, then let the mesh of depth steps shrink.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Filter Sheet OAI.NumberTheory.HeckeWeil.AR Topology

variable {W : Coh} [W.Zonal] [Quota]

section Excess
variable {A : W.C.Ob}
variable {ι : Type} {B : ι → W.C.Ob} {f : ι → W.C.Arr} {Y : ι → W.G.Cut}

omit [Quota] [W.Zonal] in
private theorem joint_len (hf : ∀ i, f i :ₒ A ⟶ B i)
    (s : Finset ι) (X : W.G.Cut) (hx : X ≤ (W.η.ob A).full)
    (hm : ∀ i ∈ s, (W.η.arr (f i)).map X ≤ Y i) :
    ∃ U ≤ X, (∀ i ∈ s, U ≤ (W.η.arr (f i)).ker) ∧
      len X ≤ len U + ∑ i ∈ s, len (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X, le_rfl, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨U,hu,hk,hl⟩ := ih (fun i hi => hm _ (Finset.mem_insert_of_mem hi))
    let g := W.η.arr (f i)
    refine ⟨U ⊓ g.ker, inf_le_left.trans hu, fun j hj => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_right
      · exact inf_le_left.trans (hk j hj)
    rw [Finset.sum_insert hi]
    have hn := len_mono ((g.map_mono hu).trans (hm _ (Finset.mem_insert_self ..)))
    have hu' : U ≤ g.src.full := by simpa [g,(hf i).src] using hu.trans hx
    linarith only [hn, hl, g.len_map_add hu']

private theorem joint_excess [Fintype ι] (hf : ∀ i, f i :ₒ A ⟶ B i)
    (hk : ∀ X ≤ (W.η.ob A).full, (∀ i, X ≤ (W.η.arr (f i)).ker) → X = ⊥)
    {X} (hx : W.Reg A X) (hy : ∀ i, W.Reg (B i) (Y i))
    (hm : ∀ i, (W.η.arr (f i)).map X ≤ Y i)
    (hl : (∑ i, len (Y i)) = len X) (T : ℝ) :
    excess A T X ≤ ∑ i, excess (B i) T (Y i) := by
  have iff (i) {U} (hu : W.Reg A U) :=
    Arr.map_le_iff_le_comap (f := W.η.arr (f i)) (V := Y i)
      (U := U) (by simpa [(hf i).src] using hu.le)
  have ind (s : Finset ι) : ∃ U, W.Reg A U ∧ X ≤ U ∧
      (∀ i ∈ s, U ≤ (W.η.arr (f i)).comap (Y i)) ∧
      excess A T U ≤ ∑ i ∈ s, excess (B i) T (Y i) := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨_, hx.bundle.reg_full, hx.le, by simp, by simp [excess_full hx.bundle]⟩
    | @insert i s hi ih =>
      obtain ⟨U,hu,l,h,e⟩ := ih
      have c := (hy i).comap hx.bundle (hf i)
      refine ⟨_, c.inf hu, le_inf ((iff i hx).mp (hm i)) l, fun j hj => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact inf_le_left
        · exact inf_le_right.trans (h j hj)
      rw [Finset.sum_insert hi]
      exact (excess_inf c hu T).trans
        (add_le_add (excess_comap hx.bundle (hy i) (hf i) T) e)
  obtain ⟨U,hu,l,h,e⟩ := ind Finset.univ
  obtain ⟨V,hv,hk',hlen⟩ := joint_len hf Finset.univ U hu.le
    (fun i hi => (iff i hu).mpr (h i hi))
  have h0 := hk V (hv.trans hu.le) fun i => hk' i (Finset.mem_univ i)
  have : X = U := eq_of_len l (by simpa [h0,hl] using hlen)
  rwa [this]

end Excess

omit [Quota] in
private theorem Upper.sum {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℝ} {c : ι → ℝ}
    (h : ∀ i, Upper (f i) highFilter (c i)) :
    Upper (fun n => ∑ i ∈ s, f i n) highFilter (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Upper.of_tendsto tendsto_const_nhds
  | @insert i s hi ih => simpa [hi] using (h i).add ih

namespace Series
variable {E : Curve} {K : Box → Kite W E} {Ps : GoodSet} {a : ℝ}
  (h : Series K Ps a) (B : Box)
include h

private theorem split_excess {ι : Type} [Fintype ι] {A : ι → Box} (hs : B.Split A)
    {P} (hp : P ∈ E.labels) (y T : ℝ) :
    excess (K B).amb T ((K B).atDepth a P y) ≤
    ∑ i, excess (K (A i)).amb T ((K (A i)).atDepth a P y) := by
  obtain ⟨hr,f,hf,hk,hm⟩ := h.split B hs
  refine joint_excess hf hk ((h.laws B).reg_at hp y)
    (fun i => (h.laws _).reg_at hp y) (fun i => hm i _ hp _) ?_ T
  have hl (B : Box) :
      len ((K B).atDepth a P y) = (K B).rank - (K B).rank * unitCut y :=
    by rw [← (h.laws B).cod_at hp y]; exact (sub_sub_cancel ..).symm
  simp_rw [hl, Finset.sum_sub_distrib, ← Finset.sum_mul, hr]

variable [Kite.ThinGain]

private theorem interior (m : Move E) {d : ℚ} (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) < 1) :
    Light (K B).amb (B.nuHi * a) m (fun j => (K B).atDepth a (m.point j) d) := by
  let C := B.nuHi * a
  refine Upper.zero_limit (C := (K B).rank * (Step.cap d * C)) ?_ ?_
  · intro n hn
    obtain ⟨ι,inst,A,hs,hsmall⟩ := B.exists_split_fine
      (by positivity : 0 < ((n:ℝ)⁻¹)^2)
    have ha := (h.laws B).apos.le
    have hhi i := Band.nuHi_le_nuHi (hs.le i).1
    have hlo i : (A i).nuLo * a ≤ C := mul_le_mul_of_nonneg_right
      ((A i).nuLo_lt_nuHi.le.trans (hhi i)) ha
    have hw i : (A i).nuHi * a - (A i).nuLo * a ≤ C * ((n:ℝ)⁻¹)^2 := by
      rw [← sub_mul, show C = B.nuHi * a from rfl,
        mul_right_comm B.nuHi]
      exact mul_le_mul_of_nonneg_right ((A i).dNu_lt_nuHi_mul_ell.le.trans
        (mul_le_mul (hhi i) (hsmall i) (A i).ell_pos.le B.nuHi_pos.le)) ha
    have ht := Upper.sum (s := Finset.univ)
      (fun i => Kite.oneBand (h.laws _) m hd hd' hn (hlo i) (hw i))
    rw [← Finset.sum_mul, (h.split B hs).1, ← mul_assoc] at ht
    apply ht.bound
    filter_upwards [m.high.eventually (eventually_ge_atTop 0)] with j hj
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (h.split_excess B hs (m.mem j) _ _) hj
  filter_upwards [m.high.eventually (eventually_ge_atTop 0)] with j hj
  exact div_nonneg (excess_nonneg ((h.laws B).reg_at (m.mem j) _) _) hj

private theorem allDepth (m : Move E) (d : ℚ) :
    Light (K B).amb (B.nuHi * a) m (fun j => (K B).atDepth a (m.point j) d) := by
  have k := h.laws B
  rcases le_or_gt (d:ℝ) 0 with hd | hd
  · refine tendsto_const_nhds.congr fun j => ?_
    dsimp only
    rw [Kite.atDepth, k.full (m.mem j) (mul_nonpos_of_nonneg_of_nonpos k.apos.le hd),
      excess_full k.bundle, zero_div]
  rcases lt_or_ge (d:ℝ) 1 with hd' | hd'
  · exact h.interior B m hd hd'
  have he j := k.bottom (m.mem j) (le_mul_of_one_le_right k.apos.le hd')
  simp only [Light, Kite.atDepth, he]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := excess (K B).amb 0 ⊥)).div_atTop m.high) ?_ ?_
  · filter_upwards [m.high.eventually (eventually_ge_atTop 0)] with j hj
    exact div_nonneg (excess_nonneg k.bundle.reg_bot _) hj
  filter_upwards [m.high.eventually (eventually_ge_atTop 0)] with j hj
  exact div_le_div_of_nonneg_right
    (excess_anti k.bundle.reg_bot (mul_nonneg (mul_nonneg B.nuHi_pos.le k.apos.le) hj)) hj

private theorem light : (K B).Light B a := by
  intro u hu d m
  obtain ⟨f,hf,he⟩ := h.resize B u hu
  have he' j : (K B).age u ⊔ (K B).atDepth a (m.point j) d =
      (W.η.arr f).comap ((K (B.band.box u)).atDepth a (m.point j) d) :=
    he _ (m.mem j) _
  simp_rw [he']
  exact (h.allDepth (B.band.box u) m d).comap (h.laws B).bundle
    (fun j => (h.laws _).reg_at (m.mem j) _) hf

end Series

omit [Quota] in
public theorem provideThreePoint [Quota] [Kite.ThinGain] : ThreePoint where
  light h B := h.light B

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
