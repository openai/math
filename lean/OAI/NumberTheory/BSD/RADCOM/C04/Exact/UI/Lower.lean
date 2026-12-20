module

public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform

public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost
public import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic

/-!
# Degree estimate for near-surjections with one-sided UI

Applies before we know admissibility of slots. Use relaxation in the
tape to bound degree escape in small-rank parts of a slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

open OAI.NumberTheory.HeckeWeil.AR

section
variable {W : Coh} [W.Metric] {A B : W.C.Ob} {Y : W.G.Cut} {f : W.G.Arr}

theorem Reg.call_bound (h : W.Reg B Y) (t : ℝ) :
    W.deg B Y - t * len Y ≤ (W.slope B).call t := by
  rw [h.bundle.slope_call]
  exact h.bundle.fullOn.score_le_H t h

theorem Reg.put_bound (h : W.Reg B Y) (t : ℝ) :
    t * (W.η.ob B).codim Y - (W.slope B).put t ≤ W.qdeg B Y := by
  rw [h.bundle.slope_put,← h.bundle.slope_call, Coh.qdeg]
  change t * (W.r B - len Y) - _ ≤ _
  linarith [h.call_bound t]

theorem Integral.comap_lower (hf : W.Integral A B f) (h : W.Reg B Y) (t : ℝ) :
    W.d A - W.d B + W.deg B Y -
      |t| * (W.r B - len f) - (W.slope B).put (-t) ≤ W.deg A (f.comap Y) := by
  have r : W.Reg B f.im := by rw [← hf.eta_lift]; exact h.bundle.reg_im (by wt)
  have l := (h.sup r).put_bound (-t)
  have j := hf.qdeg_comap h
  have l' : t * (W.η.ob B).codim (Y ⊔ f.im) ≤ |t| * (W.r B - len f) :=
    mul_le_mul (le_abs_self _)
      ((W.η.ob B).codim_anti (le_sup_right (a := Y) (b := f.im)))
      (Ob.codim_nonneg (h.sup r).le) (abs_nonneg _)
  unfold qdeg at l j
  linarith

end

namespace Ultra.BLink

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W : ι → Coh} {V : Coh} {L : Ultra U W V}
  {a : L.BLink} {B : ∀ i, (W i).C.Ob}
  {f : ∀ i, (W i).G.Arr} {Y : ∀ i, (W i).G.Cut} {K : V.G.Cut}

theorem cut_comap_small
    (hf : ∀ᶠ i in U, (W i).Integral (a.src i) (B i) (f i))
    (hk : a.g.Cut (fun i => (f i).ker) K)
    (small : Tendsto (fun i => len (Y i)) U (𝓝 0)) :
    a.g.Cut (fun i => (f i).comap (Y i)) K := by
  have h := a.g.cut_self (A := fun i => (f i).comap (Y i)) (by
    filter_upwards [hf,a.eta_src] with i hi e
    rw [← e, ← hi.on.src]
    exact Arr.comap_le_full ..)
  have l := hk.mono h (.of_forall fun i => Arr.ker_le_comap ..)
  have b := le_of_tendsto_of_tendsto' h.len (small.add hk.len) fun i => by
    rw [Arr.len_comap]
    exact add_le_add_left (len_mono inf_le_right) _
  rw [zero_add] at b
  rwa [eq_of_len l b]

theorem qdeg_ker_le [∀ i, (W i).Metric] [L.BundleLaws]
    (hf : ∀ᶠ i in U, (W i).Integral (a.src i) (B i) (f i))
    (hk : a.g.Cut (fun i => (f i).ker) K)
    (onto : Tendsto (fun i => (W i).r (B i) - len (f i)) U (𝓝 0))
    {d : ℝ} (deg : Tendsto (fun i => (W i).d (B i)) U (𝓝 d))
    (ui : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in U, ((W i).slope (B i)).put (-t) ≤ ε)
    (hy : ∀ᶠ i in U, (W i).Reg (B i) (Y i))
    (small : Tendsto (fun i => len (Y i)) U (𝓝 0))
    {δ : ℝ} (large : ∀ᶠ i in U, δ ≤ (W i).deg (B i) (Y i)) :
    V.Reg a.tgt K ∧ V.qdeg a.tgt K ≤ d - δ := by
  have cut := cut_comap_small hf hk small
  have each (ε : ℝ) (e : 0 < ε) : V.Reg a.tgt K ∧ V.qdeg a.tgt K ≤ d - δ + ε := by
    obtain ⟨t,ht⟩ := ui ε e
    obtain ⟨reg,l⟩ := a.relax.lower_bound cut ((hf.and hy).mono fun _ h => h.1.reg_comap h.2)
      ((((a.d.sub deg).add_const δ).sub (onto.const_mul |t|)).sub_const ε) (by
        filter_upwards [hf,hy,large,ht] with i hi y l b
        exact le_trans (sub_le_sub (sub_le_sub (add_le_add le_rfl l) le_rfl) b)
          (hi.comap_lower y t))
    rw [mul_zero,sub_zero,D_deg] at l
    exact ⟨reg, by unfold qdeg; linarith⟩
  exact ⟨(each 1 zero_lt_one).1, le_of_forall_pos_le_add fun ε e => (each ε e).2⟩

end Ultra.BLink
end OAI.NumberTheory.BSD.RADCOM.Coh
