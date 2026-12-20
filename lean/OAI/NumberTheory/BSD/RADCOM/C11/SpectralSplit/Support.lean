module
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIOpt
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Exact support via an opposed test

Let a system with EI(0) be tested at X and charged at a regular cut K
with fee c. Suppose a second test Y exactly opposes X at K, is zero in total
degree, and exactly compensates the change in X-degree at the optimizer
when charging. Then EI implies equality in the support inequality for X at K.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory Energy OAI.NumberTheory.ShaFiniteness
open scoped Topology

variable {L : Type*} [RankLat L] {B : Blocks} {v : Dims B} {X Y : Form v}
    {d : Deg L (Form v)} {K : L}

def Winner (b : Deg L ℝ) (t : ℝ) (x : L) : Prop :=
  b.Reg x ∧ ∀ y, b.Reg y → b.score t y ≤ b.score t x

lemma ae_cut_eq {b : Deg L ℝ} (h : b.EFin) (ho : b.IsOpt b.opt) :
    ∀ᵐ t, ∀ x, Winner b t x → cut b.opt t = x := by
  have hd : ∀ᵐ t, DifferentiableAt ℝ b.H t :=
    (countable_not_diff h.feasible.convexOn_H).measure_zero volume
  filter_upwards [hd, h.isOpt_iff_ae.mp ho] with t ht hc x hx
  have hs : b.Sortable := ⟨h.feasible, h.sup, h.inf, h.supermod⟩
  exact hs.opt_unique ht hc (h.feasible.opt_iff.mpr hx)

/-- Opposition at a single cut and its perturbations. -/
structure Opposes (d : Deg L (Form v)) (X Y : Form v) (K : L) : Prop where
  eigood : d.EIGood 0
  xpos : 0 ≤ X
  ypos : 0 ≤ Y
  reg : d.Reg K
  top : (d.test Y).deg ⊤ = 0
  neg : (d.test X).deg K + (d.test Y).deg K = 0
  winners {c : ℝ} : 0 ≤ c → ∀ t, ∃ x y,
    Winner (d.test X) t x ∧
    Winner ((d.test X).charge (indic K) c) t y ∧
    (d.test X).deg y + (d.test Y).deg y = (d.test X).deg x

namespace Opposes

variable (h : Opposes d X Y K) {c : ℝ}
include h

local notation "b" => d.test X
local notation "b[" c "]" => Deg.charge (d.test X) (indic K) c

private lemma eFin : (b).EFin := h.eigood.test h.xpos

private lemma ec (hc : 0 ≤ c) :
    b[c].IsOpt b[c].opt ∧ d.Adm b[c].opt ∧
    c * (d.test Y).deg K ≤ (d.test Y).fd b[c].opt := by
  let f (_ : Unit) := indic K
  let a : Side v Unit := (X, fun _ => c)
  have hf : ∀ i, d.Adm (f i) := fun i => h.eigood.adm_indic h.reg
  have ha : 0 ≤ a := ⟨h.xpos, fun _ => hc⟩
  have he : b[c] = d.side f a := Deg.charge_eq_charges ..
  rw [he]
  have hr := h.eigood.adm_opt hf ha
  refine ⟨h.eigood.isOpt hf ha, hr, ?_⟩
  rw [hr.fd_test]
  change a.2 () * Y.dot (d.deg K) ≤ _
  simpa [f, h.eigood.fd_indic] using h.eigood.fd_lower hf ha h.ypos

/-- Degree compensation at the flag level. -/
private lemma fd_compensate (hc : 0 ≤ c) :
    (b).fd b[c].opt + (d.test Y).fd b[c].opt = (b).fd (b).opt := by
  have he := h.ec hc
  unfold Deg.fd
  rw [← integral_add (he.2.1.test X).integrable (he.2.1.test Y).integrable]
  apply integral_congr_ae
  filter_upwards [ae_cut_eq h.eFin (h.eigood.isOpt_test h.xpos),
    ae_cut_eq (h.eFin.charge _ hc) he.1] with t h0 hc'
  obtain ⟨x, y, hx, hy, heq⟩ := h.winners hc t
  unfold Deg.slab
  rw [h0 _ hx, hc' _ hy, h.top, ite_self, sub_zero, ← heq, sub_add_eq_add_sub]

private lemma estimate (hc : 0 < c) :
    2 * pair (indic K) (b).opt ≤ (b).deg K + pair (indic K) b[c].opt := by
  have g : b[c].EFin := h.eFin.charge _ hc.le
  obtain ⟨ho, ha, he⟩ := h.ec hc.le
  have h1 := (g.isOpt_opt_iff.mp ho).2
  rw [(ha.test X).fd_charge, smul_eq_mul] at h1
  have h2 := h.eFin.isOpt_opt_iff.mp (h.eigood.isOpt_test h.xpos)
  have h3 := g.obj_le ((Deg.adm_charge _ _).mpr h2.1)
  rw [Deg.obj, h2.1.fd_charge, smul_eq_mul, h.eFin.size_sq_opt] at h3
  apply le_of_mul_le_mul_left _ hc
  linarith only [h1, h2.2, h3, he, h.fd_compensate hc.le,
    congrArg (fun t : ℝ => c * t) h.neg]

lemma exact_support : (b).deg K = pair (b).opt (indic K) := by
  apply le_antisymm (h.eFin.deg_le_pair h.reg)
  rw [OAI.NumberTheory.HeckeWeil.AR.pair_comm]
  have ht : Tendsto (fun c => b[c].opt) (𝓝[>] 0) (𝓝 b[0].opt) := by
    simp only [Deg.charge_eq_charges]
    exact h.eFin.tendsto_opt_charges (fun _ => le_rfl)
      (mem_of_superset self_mem_nhdsWithin fun _ (hc : 0 < _) _ => hc.le)
      (fun _ => tendsto_const_nhds) (fun _ => tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  rw [Deg.charge_zero] at ht
  have hle : 2 * pair (indic K) (b).opt ≤ (b).deg K + pair (indic K) (b).opt :=
    ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.pair ht))
      (mem_of_superset self_mem_nhdsWithin fun _ hc => h.estimate hc)
  linarith only [hle]

end Opposes
end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
