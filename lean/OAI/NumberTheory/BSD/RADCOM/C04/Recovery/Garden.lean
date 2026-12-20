module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.PetalFan
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Budget.Grid
import OAI.NumberTheory.BSD.RADCOM.C04.Budget.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Split
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Filter Topology FA Budget

variable {W : Coh} [W.Zonal] {E : Curve} {I : Type}

section
variable (D : Deck W E) (Ps : GoodSet) (v : I → QRow ℕ) (a : I → ℝ) (k : ℕ) (B : Box)

/-- Grid term at pitch depths, using outer ribs. -/
def plot (β w : ℝ) : Term I (grid E k) → W.G.Cut :=
  Term.evalK ⊥ (D.slot B w).full
    (fun i g => D.rib Ps (v i) g β (B.h + β * pitch k (a i)) B w)

/-- Budget slope. -/
def grade (β : ℝ) (t : Term I (grid E k)) : ℝ :=
  (D.fam.slot B).qrate (fun w => D.plot Ps v a k B β w t)

/-- True-packet slot kernel at critical width. -/
def garden : Term I (grid E k) → W.G.Cut :=
  Term.evalK ⊥ (D.slot B B.mass).full
    (fun i g => D.petal Ps (v i) g (pitch k (a i)) B B.mass)
end

/-- Array input. RF specified separately in case of empty array. -/
structure Nursery (D : Deck W E) (Ps : GoodSet) (C : ℝ) (v : I → QRow ℕ) (a : I → ℝ) :
    Prop where
  rf : D.fam.IsRF Ps
  ord (i : I) : D.Ordinary Ps C (v i) (a i)
  budget : D.Grid C v a

namespace Nursery

variable {D : Deck W E} {Ps : GoodSet} {v : I → QRow ℕ} {a : I → ℝ} {C : ℝ}
  {k : ℕ} {B : Box} {β : ℝ}

private lemma label (g : grid E k) : g.val ∈ E.labels :=
  E.dyadic_labels (E.grid_le_dyadic k g.2)

variable (h : D.Nursery Ps C v a)
include h

private lemma depth (i : I) : 0 ≤ pitch k (a i) :=
  (pitch_pos k (h.ord i).pos).le

local notation "plot'" => D.plot Ps v a k B β
local notation "grade'" => D.grade Ps v a k B β
local notation "tape'" => D.gridTerm v a k B β
local notation "T" => Term I (grid E k)

lemma limit (t : T) :
    Tendsto (fun β => D.plot Ps v a k B β B.mass t) atTop
      (𝓝 (D.garden Ps v a k B t)) := by
  induction t with
  | bot | top => exact tendsto_const_nhds
  | atom i g => exact (h.ord i).outer_limit (label g) (h.depth i) B B.mass
  | sup _ _ ht hu => exact ht.inf_nhds hu
  | inf _ _ ht hu => exact ht.sup_nhds hu

section
variable (hβ : 0 < β)
include hβ

lemma thread (t : T) :
    D.fam.Thread Ps B (fun w => plot' w t) (fun w => tape' w t) := by
  induction t with
  | bot => exact h.rf.thread_full B
  | top => exact h.rf.thread_bot B
  | atom i g => exact (h.ord i).rib_thread (label g) hβ ..
  | sup _ _ ht hu => exact ht.inf h.rf hu
  | inf _ _ ht hu => exact ht.sup h.rf hu

private lemma cover_le (t : T) (i : I) (g : grid E k) (w : ℝ) :
    plot' w (t.cover i) ≤ D.petal Ps (v i) g (pitch k (a i)) B w := by
  have e : plot' w (t.cover i) ≤ plot' w (.atom i g) := by
    have e' : plot' w (t.cover i) ≤ plot' w (t.cover i) := le_rfl
    unfold plot Term.evalK at e'
    exact ((t.eval_cover_le_iff (L := W.G.Cutᵒᵈ) i _).mp e').2 g
  exact e.trans ((h.ord i).outer_le_petal (label g) hβ (h.depth i) B w)

lemma grade_cover (i : I) (t : T) : grade' (t.cover i) = grade' .top := by
  apply congrArg (D.fam.slot B).qrate
  funext w
  refine (h.ord i).petal_vanish (fun g : grid E k => label g) Subtype.val_injective
    (fun _ => h.depth i) ?_ B w ((h.thread hβ _).reg w) (fun g => h.cover_le hβ t i g w)
  simp [grid, E.card_grid, pitch, mul_div_cancel₀]

lemma modular (t u : T) :
    grade' (.sup t u) + grade' (.inf t u) = grade' t + grade' u := by
  simp only [grade, Table.qrate_eq, sub_add_sub_comm, sub_right_inj]
  exact (h.rf.flow B).rate_inf_add_sup (h.thread hβ t).toStable (h.thread hβ u).toStable

lemma grade_atom (i : I) (g : grid E k) (w : ℝ) :
    grade' (.atom i g) = (D.slot B w).codim (plot' w (.atom i g)) * B.avgNu :=
  (h.ord i).rib_qrate (label g) hβ
    (add_nonneg B.h_nonneg (mul_nonneg hβ.le (h.depth i))) B w

end

lemma grade_top : grade' .top = D.rank B * B.avgNu := by
  rw [grade, Table.qrate_eq]
  change _ - (D.fam.slot B).rate (fun _ => ⊥) = _
  rw [(h.rf.flow B).rate_bot, sub_zero, h.rf.speed_slot, rank, ← B.avgNu_mul_mass]
  ring

omit h [W.Zonal] in
lemma grade_bot : grade' .bot = 0 := by
  rw [grade, Table.qrate_eq]
  exact sub_eq_zero.mpr (D.fam.slot B).rate_full.symm

variable [Fintype I]

lemma pull (hβ : 0 < β) :
    ∀ᶠ w in atTop, ∀ t : T, (W.η.arr (D.fam.eval B w)).comap (plot' w t) = tape' w t := by
  have pull0 (t : T) : ∀ᶠ w in atTop,
      (W.η.arr (D.fam.eval B w)).comap (plot' w t) = tape' w t :=
    (h.thread hβ t).pull
  filter_upwards [h.rf.eventually_epi_eval B, pull0 .bot, pull0 .top,
    eventually_all.mpr (fun i => eventually_all.mpr (fun g => pull0 (.atom i g)))]
    with w epi bot top atom
  intro t
  induction t with
  | bot => exact bot
  | top => exact top
  | atom i g => exact atom i g
  | sup t u ht hu =>
    exact (Arr.comap_inf _ _ _).trans (congrArg₂ _ ht hu)
  | inf t u ht hu =>
    exact (epi.comap_sup _ _).trans (congrArg₂ _ ht hu)

lemma corrected (hk : 0 < k) (hh : 0 < B.h) :
    ∀ᶠ β : ℝ in atTop, ∃ c : T → ℝ, Law c ∧
      c .top ≤ D.rank B * boxRate C k B B.mass ∧
      (∀ i, defect c i ≤ D.rank B * margin C k B (a i)) ∧
      (∀ t, W.qdeg (D.fam.S B B.mass) (D.plot Ps v a k B β B.mass t) ≤ c t + β⁻¹) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), h.budget k hk B hh] with β hβ bud
  obtain ⟨w, ⟨⟨⟨b, law, cap, top, mar⟩, epi⟩, pull⟩, err⟩ :=
    (((bud.and (h.rf.eventually_epi_eval B)).and (h.pull (k := k) (B := B) hβ)).and
      ((h.rf.full B).eventually (ge_mem_nhds (inv_pos.mpr hβ)))).exists
  let g := D.grade Ps v a k B β
  let x := D.plot Ps v a k B β
  let y := D.gridTerm v a k B β w
  let c (t) := b t - (w-B.mass)*g t
  refine ⟨c, law.sub_modular grade_bot (h.grade_cover hβ) (h.modular hβ) _, ?_, ?_, ?_⟩
  · dsimp only [c, g]
    rw [h.grade_top]
    unfold boxRate at *
    linear_combination top
  · intro i
    have corr (t) (flat : g t = (D.slot B w).codim (x w t) * B.avgNu) :
        c t = b t - (D.tape w).codim (y t) * deal B w := by
      have eq : (D.tape w).codim (y t) = (D.slot B w).codim (x w t) := by
        unfold y
        rw [← pull]
        exact (W.η.arr_on (h.rf.valid.eval ..)).codim_comap epi ((h.thread hβ t).reg w).le
      rw [eq, deal]
      unfold c
      rw [flat]
      ring
    refine le_trans (le_of_eq ?_) (mar i)
    apply congrArg₂ (· - ·)
    · exact Finset.sum_congr rfl (fun j _ => corr _ (h.grade_atom hβ i j w))
    · apply corr
      change D.grade .. = (D.slot B w).codim ⊥ * B.avgNu
      rw [h.grade_top, Ob.codim, Cut.len_bot, sub_zero]
      exact congrArg (· * _) (h.rf.rank_S ..).symm
  · intro t
    have loss := (h.rf.qdeg_eval epi ((h.thread hβ t).reg w)).2
    rw [pull] at loss
    have slope := (h.rf.flow B).hasRate_qdeg (h.thread hβ t).toStable B.mass w
    unfold c g grade
    linear_combination loss + err + cap t - slope

variable [SlotTheory]

lemma harvest (hk : 0 < k) (hh : 0 < B.h) :
    ∃ b : T → ℝ, Law b ∧
      b .top ≤ D.rank B * boxRate C k B B.mass ∧
      (∀ i, defect b i ≤ D.rank B * margin C k B (a i)) ∧
      (∀ t, W.qdeg (D.fam.S B B.mass) (D.garden Ps v a k B t) ≤ b t) ∧
      (∀ t, 0 ≤ b t) := by
  let U : Ultrafilter ℝ := Ultrafilter.of atTop
  have le : (U : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨c, hc⟩ := ((h.corrected hk hh).filter_mono le).choice
  have epi := h.rf.maxEval.eval_epi (B := B) le_rfl
  have pos := (eventually_gt_atTop (0:ℝ)).filter_mono le
  have err := tendsto_inv_atTop_zero.mono_left le
  have low : ∀ᶠ β in U, ∀ t, -1 ≤ c β t := by
    filter_upwards [hc, pos, err.eventually (ge_mem_nhds zero_lt_one)] with β ok hβ e t
    have n := h.rf.qdeg_S_nonneg epi ((h.thread hβ t).reg B.mass)
    linarith only [ok.2.2.2 t, n, e]
  have tops := hc.mono (fun _ ok => ok.2.1)
  have margins i := hc.mono (fun _ ok => ok.2.2.1 i)
  obtain ⟨b, law, lim⟩ := Law.ultralimit (hc.mono (fun _ ok => ok.1)) low ⟨_, tops⟩
    (fun i => ⟨_, margins i⟩)
  have cap (t : T) : W.Reg (D.fam.S B B.mass) (D.garden Ps v a k B t) ∧
      W.qdeg (D.fam.S B B.mass) (D.garden Ps v a k B t) ≤ b t := by
    apply (h.rf.bundle_S ..).limit_qdeg ((h.limit t).mono_left le)
      (by simpa using (lim t).add err : Tendsto (fun β => c β t + β⁻¹) U _)
    filter_upwards [hc, pos] with β ok hβ
    exact ⟨(h.thread hβ t).reg B.mass, ok.2.2.2 t⟩
  exact ⟨b, law, le_of_tendsto (lim _) tops,
    fun i => le_of_tendsto (tendsto_defect lim i) (margins i),
    fun t => (cap t).2,
    fun t => (h.rf.qdeg_S_nonneg epi (cap t).1).trans (cap t).2⟩

/-- Bound the cost of a Boolean event, provided the event determines
a kernel (the same evaluation for all term representatives). -/
theorem event (hk : 0 < k) (cells : Set (I → grid E k)) {x : W.G.Cut}
    (same : ∀ t : T, t.event = cells → D.garden Ps v a k B t = x) :
    W.qdeg (D.fam.S B B.mass) x ≤
      D.rank B * (boxRate C k B B.mass + 2 * ∑ i, margin C k B (a i)) := by
  rcases B.h_nonneg.eq_or_lt with hz | hh
  · have zero : D.rank B = 0 := by simp [rank, Box.mass, ← hz]
    obtain ⟨t, ht⟩ := Term.exists_event cells
    have le : x ≤ (D.slot B B.mass).full := by
      rw [← same t ht]
      exact (t.evalK_mem bot_le (fun _ _ => ⟨bot_le, petal_le⟩)).2
    have eq := OAI.NumberTheory.HeckeWeil.AR.eq_of_len le (((h.rf.rank_S ..).trans zero).le.trans
      (x.len_nonneg))
    rw [zero, zero_mul, eq]
    exact (W.qdeg_full _).le
  obtain ⟨b, law, top, mar, cap, low⟩ := h.harvest hk hh
  apply (law.grid low (fun t eq => same t eq ▸ cap t)).trans
  rw [mul_add, mul_left_comm _ 2, Finset.mul_sum _ _ (D.rank B)]
  exact add_le_add top (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mar i)
    (by norm_num))

end Nursery
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
