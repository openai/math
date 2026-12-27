module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Money
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Lane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Fare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic

/-!
# Paying to patch a finite pattern

The purse and the tip at infinity pay transport and performance on ordinary
pieces and the last (thin) piece respectively. To separate pieces, we need
a guard; for the auxiliary local performance, we also allow a larger reserve
at the same places. At the end we only pay the infinity part of the separating
fee and none of the reserve.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide

open P2 Real Time SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound
open scoped Cut

namespace Pattern

variable {α ι : Type} {u : α → ℝ} (h : Pattern u ι)

/-! ## Money -/

def D i := exp (h.t i) * exp (h.b i)

lemma D_nn i : 0 ≤ h.D i := by unfold D; positivity

def note i := 10020 * h.D i * (h.N i + 1)

lemma note_exp : ExpLin u h.note :=
  ((ExpLin.const ..).mul (h.ht.exp.mul h.hb.exp)).mul (h.hN.add (.const ..))

lemma note_bound i : h.D i * (10002 + 2*h.N i) ≤ h.note i := by
  unfold note; nlinarith [h.nn i,h.D_nn i]

lemma note_ge i : h.D i ≤ h.note i := by
  nlinarith [h.note_bound i,h.nn i,h.D_nn i]

lemma note_nn i : 0 ≤ h.note i := (h.D_nn i).trans (h.note_ge i)

def purse := Money.purse h.note_exp h.note_nn
def tip := Money.purse (ExpLin.const u (h.ε/2)) fun _ => by linarith [h.pos]

lemma purse_cut i : h.purse.cut.val i = h.note i • Pole.H := Money.purse_cut _ _ _
lemma tip_cut i : h.tip.cut.val i = (h.ε/2) • Pole.H := Money.purse_cut _ _ _

def roof i := h.s h.last i + 1
def wide i := h.roof i - h.lo i
def tall i := exp (h.roof i) * exp (h.b i)

lemma roof_lin : Lin u h.roof := (h.hs _).add (.const ..)
lemma wide_lin : Lin u h.wide := h.roof_lin.sub h.hlo
lemma tall_exp : ExpLin u h.tall := h.roof_lin.exp.mul h.hb.exp
lemma tall_nn i : 0 ≤ h.tall i := by unfold tall; positivity
lemma wide_ge i : 4 ≤ h.wide i := by unfold wide roof; linarith [h.bounds i,h.late i]

def large i := h.tall i * (10020 + 2*h.N i + 4*h.wide i)

lemma large_exp : ExpLin u h.large :=
  h.tall_exp.mul (((ExpLin.const ..).add ((ExpLin.const ..).mul h.hN)).add
    ((ExpLin.const ..).mul h.wide_lin.expLin))

lemma large_nn i : 0 ≤ h.large i := mul_nonneg (h.tall_nn i) (by linarith [h.nn i,h.wide_ge i])

def reserve := Money.pool h.large_exp h.large_exp h.wide_lin h.large_nn h.large_nn

def tail := h.reserve.mask fun _ v => v ≠ arch

def guardFee := h.purse + h.tail

lemma reserve_arch i : h.reserve.fee i arch = h.large i := rfl
lemma reserve_fin i (p : Nat.Primes) (hp : log p.val ≤ h.wide i) :
    h.reserve.fee i (fin p) = h.large i := ite_eq_left hp
lemma tail_arch i : h.tail.fee i arch = 0 := by classical simp [tail]


lemma guard_arch i : h.guardFee.fee i arch = h.note i := by
  rw [guardFee, Money.add_fee, h.tail_arch, add_zero]
  rfl

lemma guard_fin i (p : Nat.Primes) (hp : log p.val ≤ h.wide i) :
    h.guardFee.fee i (fin p) = h.large i := by
  classical
  have e : h.purse.fee i (fin p) = 0 := Money.purse_fin _ _ _ _
  rw [guardFee, Money.add_fee, e, zero_add, tail, Money.mask_fee, ite_eq_left (by simp [arch,fin]),
    h.reserve_fin i p hp]

/-! ## Paying on a piece -/

private lemma exp_thickness {p : Seam} {b t}
    (le : ∀ z, p z ≤ exp b) (hi : ∀ x ∈ p.times, x ≤ t)
    (z) : exp z.t * p z ≤ exp t * exp b := by
  rcases le_or_gt (p z) 0 with n|n
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) n).trans (by positivity)
  · gcongr
    · exact hi _ (Seam.mem_times n)
    · exact le z

variable {j : ι}

lemma early_env (hj : j ≠ h.last) i :
    Envelope ((h.p j).val i) (h.D i) 0.6 :=
  ⟨exp_thickness (h.height j i) (fun x hx =>
    by linarith [(h.times j i hx).2,h.upper j i hj]),
   h.D_nn i, _, _, by linarith, by linarith, h.times j i⟩

lemma purse_fare (hj : j ≠ h.last) i :
    Fare ((h.p j).val i) (2*h.N i) (h.purse.bag i) := by
  apply Fare.of_span (Money.bag_nonneg _ _) (h.early_env hj i) _ (fun p hp => by linarith [logp p])
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (h.D_nn i)) (h.note_bound i)

lemma pays_purse (hj : j ≠ h.last) i :
    Pays Primary.tate ((h.p j).val i) false (h.purse.cut.val i) := by
  rw [h.purse_cut]
  refine pays_piece (h.note_nn i) (fun z => le_trans ?_ (h.note_ge i)) (h.span j i)
  change ((h.p j).val i).transpose z ≤ _
  simpa only [Seam.toProfile_transpose, Profile.transpose_apply, TimeType.R, TimeType.inv_t,
    exp_neg] using (h.early_env hj i).thickness z⁻¹

private lemma pos_inv {p : Seam} {z} (hz : 0 < p.transpose z) : 0 < p z⁻¹ := by
  rw [Seam.toProfile_transpose, Profile.transpose_apply, TimeType.R] at hz
  exact pos_of_mul_pos_right hz (by positivity)

lemma tip_fare i :
    Fare ((h.p h.last).val i).transpose (2*h.N i) (h.tip.bag i) := by
  have env : Envelope ((h.p h.last).val i).transpose (h.ε / (100000 * (h.N i + 1))) 0.6 := by
    refine ⟨fun z => ?_,by have := h.nn i; have := h.pos; positivity,
      -(h.s h.last i + 0.6), -h.s h.last i, by linarith, by linarith, ?_⟩
    · rw [Seam.toProfile_transpose, Profile.transpose_apply, TimeType.R,
        mul_inv_cancel_left₀ (exp_ne_zero _)]
      exact h.thin ..
    · rintro t ⟨c,g⟩
      obtain ⟨l,r⟩ := h.times _ _ (Seam.mem_times (pos_inv g))
      simp only [TimeType.inv_t] at l r
      exact ⟨by linarith, by linarith⟩
  apply Fare.of_span (Money.bag_nonneg _ _) env _ (fun p hp => by linarith [logp p])
  change _ ≤ h.ε / 2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [h.nn i])]
  nlinarith [h.nn i,h.pos]

lemma pays_tip i :
    Pays Primary.tate ((h.p h.last).val i) true (h.tip.cut.val i) := by
  rw [h.tip_cut]
  refine pays_piece (by linarith [h.pos]) (fun z => le_trans (h.thin i z) ?_) (h.span _ i)
  gcongr
  · exact h.pos.le
  · linarith [h.nn i]

/-! ## Separation -/

lemma center j i : h.s j i + 1 ≤ h.roof i := by
  by_cases e : j = h.last
  · subst j; exact le_rfl
  unfold roof; linarith [h.upper j i e,h.late i]

lemma window j i : ((h.p j).val i).times ⊆ Set.Icc (h.lo i) (h.roof i) := by
  intro z hz
  exact ⟨(h.lower j i).trans (h.times j i hz).1,by linarith [(h.times j i hz).2,h.center j i]⟩

variable {k : ι}

lemma spacing (ne : j ≠ k) i {x y} (hx : x ∈ ((h.p j).val i).times)
    (hy : y ∈ ((h.p k).val i).times) : 2 ≤ |x-y| := by
  obtain ⟨a,b⟩ := h.times _ _ hx
  obtain ⟨c,d⟩ := h.times _ _ hy
  rcases le_abs.mp (h.gap _ _ i ne) with l|l <;>
    linarith [le_abs_self (x-y), neg_le_abs (x-y)]

lemma disjoint (ne : j ≠ k) : apart (h.p j).val (h.p k).val := by
  intro i z
  by_contra! f
  have g := h.spacing ne i
    (Seam.mem_times (lt_of_le_of_ne ((h.p j).property i z) f.1.symm))
    (Seam.mem_times (lt_of_le_of_ne ((h.p k).property i z) f.2.symm))
  norm_num at g

private lemma big_gap (ne : j ≠ k) i (p : Nat.Primes) (wide : h.wide i < log p.val)
    {x y} (hx : x ∈ ((h.p j).val i).times) (hy : y ∈ ((h.p k).val i).times)
    (n : ℤ) : y - x ≠ n * log p.val := by
  intro e
  have g : 2 ≤ |y-x| := h.spacing ne.symm i hy hx
  have d : |y-x| ≤ h.wide i := by
    obtain ⟨l,r⟩ := h.window _ _ hx
    obtain ⟨a,b⟩ := h.window _ _ hy
    exact abs_le.mpr (by unfold Pattern.wide; constructor <;> linarith)
  by_cases hz : n = 0
  · rw [e,hz] at g
    norm_num at g
  rw [e,abs_mul,abs_of_pos (show 0 < log p.val from by linarith [logp p])] at d
  exact wide.not_ge (le_trans
    (le_mul_of_one_le_left (by linarith [logp p])
      (by exact_mod_cast (show 1 ≤ |n| from Int.one_le_abs hz))) d)

section

open P2.Guard Rx
/-- Pairwise guard paid on x, the source of transport. -/
lemma guards (ne : j ≠ k) i :
    Guards (ofSeam ((h.p j).val i)) (ofSeam ((h.p k).val i)) (h.guardFee.cut.val i) := by
  wlog ord : h.s j i + 3 ≤ h.s k i generalizing j k
  · exact (this ne.symm (by rcases le_abs.mp (h.gap _ _ i ne) with l|l <;> linarith)).symm
  let t := h.s j i + 1
  have hj : j ≠ h.last := by
    have c := h.center k i
    intro e; subst j; unfold roof at c; linarith
  have late : t + 2 ≤ h.s k i := by unfold t; linarith
  have J z (hz : 0 < (h.p j).val i z) : z.t ∈ Set.Icc (t-1) t := by
    obtain ⟨l,r⟩ := h.times _ _ (Seam.mem_times hz)
    constructor <;> unfold t <;> linarith
  have K z (hz : 0 < (h.p k).val i z) : z.t ∈ Set.Icc (h.s k i) (h.s k i+1) := by
    obtain ⟨l,r⟩ := h.times _ _ (Seam.mem_times hz)
    exact ⟨l,by linarith⟩
  obtain ⟨F,f⟩ := ((h.p j).val i).level
  obtain ⟨G,g⟩ := ((h.p k).val i).level
  refine ⟨F ⊔ G, h.guardFee.cut.property i, h.guardFee.pin i,
    ⟨f.mono le_sup_left,.zero _,.zero _⟩, ⟨g.mono le_sup_right,.zero _,.zero _⟩,
    Pole.atLevel_uniform .., fun w => ?_⟩
  rw [Money.cut_val, Pole.down_uniform, Money.bag_apply]
  cases w with
  | infinite w =>
    refine (cost_arch_early ((h.p j).property i) ((h.p k).property i)
      zero_le_one late (exp_nonneg _) (h.height j i) (h.height k i) J K).trans
        (ENNReal.ofReal_le_ofReal ?_)
    change _ ≤ h.guardFee.fee i arch
    rw [h.guard_arch]
    refine le_trans ?_ (h.note_bound i)
    unfold D
    gcongr
    · exact h.upper j i hj
    · linarith [h.nn i]
  | finite w =>
    rcases le_or_gt (log w.p.val) (h.wide i) with hp|hp
    · refine (cost_fin_early ((h.p j).property i) ((h.p k).property i)
        zero_le_one (by linarith) (exp_nonneg _) (h.height j i) (h.height k i) J K).trans
          (ENNReal.ofReal_le_ofReal ?_)
      rw [Place.below, FPlace.below_rat]
      change exp t * exp (h.b i) * (2 * (1 + log w.p.val)) ≤ h.guardFee.fee i (fin w.p)
      rw [h.guard_fin i _ hp]
      unfold large tall
      refine mul_le_mul ?_ (by linarith [h.nn i,h.wide_ge i]) (by linarith [logp w.p]) (by positivity)
      gcongr; exact h.center j i
    rw [cost_fin_zero]
    · exact bot_le
    · rintro x y px qy ⟨a,e,_⟩
      have ps : x.t ∈ ((h.p j).val i).times :=
        Seam.mem_times (z := Level.liftTime _ x) px
      have qs : y.t ∈ ((h.p k).val i).times :=
        Seam.mem_times (z := Level.liftTime _ y) qy
      exact h.big_gap ne i w.p hp ps qs a
        (by simpa [period,sub_eq_add_neg,add_comm] using e)

end

/-! ## Total page -/

variable [Fintype ι]

lemma strip_total i : strip h.total i = ∑ j, strip (h.p j) i := by
  let f : Edge u →+ Cut Seam := ⟨⟨(strip · i),rfl⟩,fun _ _ => rfl⟩
  exact map_sum f _ _

private lemma single i z (hp : 0 < h.total.val i z) :
    ∃ j, h.total.val i z = (h.p j).val i z := by
  let f : Edge u →+ ℝ := ⟨⟨(fun p => p.val i z),rfl⟩,fun _ _ => rfl⟩
  change 0 < f (∑ j, h.p j) at hp
  change ∃ j, f (∑ j, h.p j) = f (h.p j)
  rw [map_sum] at hp ⊢
  obtain ⟨j,hj⟩ : ∃ j, 0 < f (h.p j) := by
    by_contra! hn; exact hp.not_ge (Finset.sum_nonpos fun j _ => hn j)
  exact ⟨j,Fintype.sum_eq_single j (fun k e =>
    (h.disjoint e i z).resolve_right hj.ne')⟩

lemma of_total i {x} (hx : x ∈ (h.total.val i).times) :
    ∃ j, x ∈ ((h.p j).val i).times := by
  obtain ⟨c,pos⟩ := hx
  obtain ⟨j,e⟩ := h.single _ _ pos
  rw [e] at pos
  exact ⟨_,c,pos⟩

lemma window_total i : (h.total.val i).times ⊆ Set.Icc (h.lo i) (h.roof i) := by
  intro x hx
  obtain ⟨j,g⟩ := h.of_total i hx
  exact h.window j i g

lemma short_total : Seam.Short u h.total.val.val := by
  refine ⟨_,h.hlo.abs.add h.roof_lin.abs,fun i z hz => ?_⟩
  obtain ⟨l,r⟩ := h.window_total i (Seam.mem_times
    (lt_of_le_of_ne (h.total.property i z) hz.symm))
  exact abs_le.mpr ⟨by linarith [abs_nonneg (h.roof i),neg_le_abs (h.lo i)],
    by linarith [abs_nonneg (h.lo i),le_abs_self (h.roof i)]⟩

lemma envelope_total i : Envelope (h.total.val i) (h.tall i) (h.wide i) := by
  refine ⟨exp_thickness (fun z => ?_) (fun _ hx => (h.window_total i hx).2),
    h.tall_nn i, _, _, ?_, le_rfl, h.window_total i⟩
  · rcases le_or_gt (h.total.val i z) 0 with n|n
    · exact n.trans (exp_nonneg _)
    · obtain ⟨j,e⟩ := h.single _ _ n
      exact e.le.trans (h.height ..)
  · exact sub_nonneg.mp (by change 0 ≤ h.wide i; linarith [h.wide_ge i])

end Pattern

/-! ## Account -/

open LegTwist

variable {C : Context} {W : WX C} {ι : Type}

namespace Lane

def pay (x : W.I) : Money W.b.u →+ Cut W.T :=
  (pinHom x).toAddMonoidHom.comp Money.cutHom


variable (m : Lane W) (h : Pattern W.b.u ι)

/-- One ticket or one exponential motor. -/
abbrev rate := pay m.x h.purse + pay m.y h.tip

lemma exists_ticket j :
    ∃ t z, m.Ticket h.a h.b (h.p j) t z (m.rate h).val := by
  by_cases e : j = h.last
  · subst j
    exact ⟨true,h.tip.cut,h.ha,h.hb,h.short _,h.forward _,h.pays_tip,
      (show pay m.y h.tip ≤ m.rate h from le_add_self)⟩
  · exact ⟨false,h.purse.cut,h.ha,h.hb,h.short _,h.forward _,h.pays_purse e,
      (show pay m.x h.purse ≤ m.rate h from le_self_add)⟩

variable [Fintype ι]

/-- Separating fee, archimedean part. -/
abbrev toll := pay m.x (Fintype.card ι • h.purse)

/-- Full separating fee. -/
abbrev bill := pay m.x (Fintype.card ι • h.guardFee)

lemma bill_eq : m.bill h = m.toll h + pay m.x (Fintype.card ι • h.tail) := by
  rw [bill, Pattern.guardFee, smul_add, map_add]

private lemma price_pays i :
    (h.note i + h.note i) + Fintype.card ι * h.note i ≤ h.price i := by
  let n : ℝ := Fintype.card ι
  calc
    _ = (10020 * (n+2)) * h.D i * (h.N i+1) := by unfold n Pattern.note; ring
    _ ≤ (100000 * (n+1)) * h.D i * (h.N i+1) := by
      gcongr ?_ * _ * _
      · linarith [h.nn i]
      · exact h.D_nn i
      · linarith [show 0 ≤ n by unfold n; positivity]


lemma payment (z ζ : Cut W.P)
    (hx : ∀ i, h.price i • Pole.H ≤ z.val i)
    (hy : ∀ i, h.ε • Pole.H ≤ ζ.val i) :
    m.rate h + m.rate h + m.toll h ≤ pinCut m.x z + pinCut m.y ζ := by
  have x : h.purse.cut + h.purse.cut + Fintype.card ι • h.purse.cut ≤ z := by
    intro i
    let ev : Cut W.P →+ Pole := ⟨⟨(fun z => z.val i),rfl⟩,fun _ _ => rfl⟩
    change ev (h.purse.cut + h.purse.cut + Fintype.card ι • h.purse.cut) ≤ _
    rw [map_add,map_add,map_nsmul,show ev h.purse.cut = _ from h.purse_cut i,
      ← add_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, ← add_smul]
    exact le_trans (smul_le_smul_of_nonneg_right (price_pays h i) Pole.H_nonneg) (hx i)
  have y : h.tip.cut + h.tip.cut ≤ ζ := by
    intro i
    change h.tip.cut.val i + h.tip.cut.val i ≤ _
    rw [h.tip_cut,← add_smul,add_halves]
    exact hy i
  have x' := OrderHomClass.mono (pinHom m.x) x
  have y' := OrderHomClass.mono (pinHom m.y) y
  rw [map_add,map_add,map_nsmul] at x'
  rw [map_add] at y'
  rw [rate,toll,map_nsmul,add_add_add_comm,add_right_comm]
  exact add_le_add x' y'

end Lane
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
