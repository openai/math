module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Warm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ChargeCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Certificate
public import OAI.NumberTheory.Langlands.FuelChain

/-! Adding bonuses preserves finiteness of fuel, also on grades. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L]
  {p : L → Prop} {d f : L → ℝ} {n : ℕ} {G : FlagChain L n}

open Chart Ledger

structure Bonus (f : L → ℝ) : Prop where
  zero : f ⊥ = 0
  mono : Monotone f
  supermod (x y) : f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)
  slope : ∃ C, ∀ x y, x ≤ y → f y - f x ≤ C * (rk y - rk x)

variable {K : Type} [Fintype K]

namespace Bonus

lemma cell [CutOK L] (h : Bonus f) {a b} (hab : a ≤ b) : Bonus (cellD f hab) where
  zero := sub_self _
  mono _ _ hxy := sub_le_sub (h.mono hxy) le_rfl
  supermod x y := by
    simp only [cellD,RankIcc.val_sup,RankIcc.val_inf]
    linarith [h.supermod x.val y.val]
  slope := by
    obtain ⟨C,hC⟩ := h.slope
    exact ⟨C,fun x y hxy => by
      change (f _ - _)-(f _ - _) ≤ _ * ((rk _ - _) - (rk _ - _))
      simpa only [sub_sub_sub_cancel_right] using hC _ _ hxy⟩

lemma raw (h : Bonus f) (hd : GoodRaw p d) : GoodRaw p f where
  bot := hd.bot
  top := hd.top
  zero := h.zero
  bounded := ⟨_,fun _ _ => h.mono le_top⟩
  sup := hd.sup
  inf := hd.inf
  supermod _ _ := h.supermod _ _

variable [CutOK L]

lemma finite_iff (h : Bonus f) (hd : IsRaw p d) :
    fuel p (d+f) ≠ ∞ ↔ fuel p d ≠ ∞ := by
  obtain ⟨C,hC⟩ := h.slope
  rw [←lt_top_iff_ne_top, ←lt_top_iff_ne_top]
  apply hd.fuel_add_lt_top_iff h.zero (C:=C)
  · intro x _
    rw [abs_of_nonneg (h.zero ▸ h.mono (bot_le (a:=x)))]
    simpa [h.zero] using hC _ x bot_le
  · intro x _
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg_of_le (h.mono le_top))]
    exact hC _ _ le_top

lemma warm (h : Bonus f) (hd : Warm p d) : Warm p (d+f) where
  raw := hd.raw.add (h.raw hd.raw)
  finite := (h.finite_iff hd.base).mpr hd.finite

lemma chainFinite_iff (h : Bonus f) (hd : IsRaw p d) (hG : All G p) :
    G.chainFuel p (d+f) ≠ ∞ ↔ G.chainFuel p d ≠ ∞ := by
  simp only [FlagChain.chainFuel, ENNReal.sum_ne_top, Finset.mem_univ, forall_true_left]
  apply forall_congr'
  intro i
  change fuel (cellP p (G.le i)) (cellD (d+f) _) ≠ _ ↔ _
  rw [show cellD (d+f) (G.le i) = cellD d _ + cellD f _ from
    funext fun _ => add_sub_add_comm ..]
  exact (h.cell _).finite_iff (hd.cell _ (hG _) (hG _))

lemma usable_iff (h : Bonus f) (hd : GoodRaw p d) :
    Usable G p (d+f) ↔ Usable G p d :=
  ⟨fun hf => ⟨hd,hf.all,(h.chainFinite_iff hd.toIsRaw hf.all).mp hf.finite⟩,
    fun hf => ⟨hd.add (h.raw hd),hf.all,(h.chainFinite_iff hd.toIsRaw hf.all).mpr hf.finite⟩⟩

lemma usable (h : Bonus f) (hd : Usable G p d) : Usable G p (d+f) :=
  (h.usable_iff hd.raw).mpr hd

lemma of_bill (u : K → L) {s : K → ℝ} (hs : ∀ i, 0 ≤ s i) : Bonus (bill u s) where
  zero := by simp [bill]
  mono _ _ h := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (rk_mono (inf_le_inf_right _ h)) (hs i)
  supermod x y := by
    simp only [bill,←Finset.sum_add_distrib,←add_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hs i)
    rw [←rk_sup_add_rk_inf]
    exact add_le_add (rk_mono (sup_le
      (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)))
      (by rw [inf_inf_inf_comm,inf_idem])
  slope := by
    refine ⟨∑ i, s i, fun x y h => ?_⟩
    rw [mul_comm]
    simp only [bill, ←Finset.sum_sub_distrib,←sub_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hs i)
    linarith [rk_sup_add_rk_inf x (u i), rk_sup_add_rk_inf y (u i),
      rk_mono (sup_le_sup_right h (u i))]

lemma of_ticket (x : L) {s : ℝ} (hs : 0 ≤ s) : Bonus (s • ticket x) := by
  convert of_bill (fun _ : Unit => x) (s:=fun _ => s) (fun _ => hs)
  ext y
  simp [bill, ticket, mul_comm]

end Bonus

variable [CutOK L]

lemma Warm.bill (hd : Warm p d) (u : K → L) {s : K → ℝ} (hs : ∀ i, 0 ≤ s i) :
    Warm p (d + bill u s) := (Bonus.of_bill u hs).warm hd

lemma Warm.ticket (hd : Warm p d) (x : L) {s : ℝ} (hs : 0 ≤ s) :
    Warm p (d + s • ticket x) := (Bonus.of_ticket x hs).warm hd

lemma Ledger.Usable.ticket (hd : Usable G p d) (x : L) {s : ℝ} (hs : 0 ≤ s) :
    Usable G p (d + s • ticket x) := (Bonus.of_ticket x hs).usable hd

namespace Ledger

omit [CutOK L] [Ranked L] in
lemma one_all (h : IsRaw p d) : All FlagChain.one p := by
  intro i
  simp only [FlagChain.one]
  split
  · exact h.bot
  · exact h.top

lemma one_fuel (h : IsRaw p d) : FlagChain.one.chainFuel p d = fuel p d := by
  rw [FlagChain.chainFuel_eq, Fin.sum_univ_one]
  have e : (⊥:L) ≤ ⊤ := bot_le
  change fuel (cellP p e) (cellD d e) = _
  let f : Subtype (cellP p e) → Subtype p := fun x => ⟨x.val.val,x.property⟩
  have hs : Function.Surjective f := fun x =>
    ⟨⟨⟨x.val,bot_le,le_top⟩,x.property⟩,rfl⟩
  have he : fuelKernel (cellP p e) (cellD d e) = fuelKernel p d := by
    funext t
    unfold fuelKernel rawProfit
    rw [←hs.iSup_comp]
    simp [cellD,h.zero,RankIcc.rk_eq,f]
  unfold fuel
  rw [he]

lemma one_usable (h : Warm p d) : Usable FlagChain.one p d :=
  ⟨h.raw,one_all h.base,by rw [one_fuel h.base]; exact h.finite⟩

omit [CutOK L] in
lemma chain_finite : G.chainFuel p d ≠ ∞ ↔
    ∀ i, fuel (dom G p i) (part G d i) ≠ ∞ := by
  rw [FlagChain.chainFuel, ENNReal.sum_ne_top]
  simp only [Finset.mem_univ, forall_true_left]
  rfl

omit [CutOK L] in section

omit [Ranked L] in
lemma part_add (G : FlagChain L n) (d f : L → ℝ) (i) :
    part G (d+f) i = part G d i + part G f i :=
  funext fun _ => add_sub_add_comm ..

omit [Ranked L] in
lemma part_smul (G : FlagChain L n) (d : L → ℝ) (a : ℝ) (i) :
    part G (a • d) i = a • part G d i :=
  funext fun _ => (mul_sub ..).symm

lemma Usable.total_sum (h : Usable G p d) :
    total G p d = ∑ i, (fuel (dom G p i) (part G d i)).toReal :=
  ENNReal.toReal_sum (fun i _ => chain_finite.mp h.finite i)

end

namespace Usable

lemma cell (h : Usable G p d) (i) : Warm (dom G p i) (part G d i) :=
  ⟨h.raw.cell _ (h.all _) (h.all _),chain_finite.mp h.finite i⟩

lemma warm (h : Usable G p d) : Warm p d :=
  ⟨h.raw, (lt_of_le_of_lt (G.fuel_le_chainFuel h.raw h.all)
    (lt_top_iff_ne_top.mpr h.finite)).ne⟩

lemma add (h : Usable G p d) (hf : Usable G p f) : Usable G p (d+f) :=
  ⟨h.raw.add hf.raw,h.all,chain_finite.mpr fun i => by
    rw [part_add]; exact ((h.cell i).add (hf.cell i)).finite⟩

lemma smul (h : Usable G p d) {a : ℝ} (ha : 0 ≤ a) : Usable G p (a • d) :=
  ⟨h.raw.mul ha,h.all,chain_finite.mpr fun i => by
    rw [part_smul]; exact ((h.cell i).smul ha).finite⟩

lemma total_smul (h : Usable G p d) {a : ℝ} (ha : 0 ≤ a) :
    total G p (a • d) = a^2 * total G p d := by
  rw [(h.smul ha).total_sum,h.total_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [part_smul, real_fuel_smul (h.cell i).base ha]
