module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Edge
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay

/-!
# Starting costs

Full torsion grids, and absolute height bounds on peaks and test levels.
* At launch, take centers sufficiently negative to make the height tiny.
* Before advancing, the levels of the old flags become cheap for
  sufficiently large M.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Real

variable {E : Curve} {g : ℕ}

/-! ## Grid notes -/

namespace Stage
variable (s : Stage E g)

abbrev tor := E.grid (2 ^ s.k)

def Tor (c : Cluster E g) : Prop := ∀ i, c.P i ∈ s.tor

lemma tor_rational : s.tor ≤ s.rational :=
  E.grid_le_packetField _

lemma tor_card (i : Fin g) : Nat.card s.tor = cnt g s.n i.succ := by
  rw [tor,E.nat_card_grid,cnt_succ,cntPos_eq]

def torEquiv (i : Fin g) : Fin (cnt g s.n i.succ) ≃ s.tor :=
  (Finite.equivFinOfCardEq (s.tor_card i)).symm

lemma seed_out : E.seed ∉ s.tor :=
  fun h => E.seed_not_tors (E.grid_le_tors (by positivity) h)

lemma Basic.seed {s : Stage E g} (h : s.Basic) : E.seed ∈ s.rational :=
  E.seed_packetField (Nat.mul_pos (Nat.succ_pos _) h.pos)

lemma height_tor {P} (h : P ∈ s.tor) : E.height P = 0 :=
  E.height_tors (E.grid_le_tors (by positivity) h)

end Stage

namespace Play
variable {s : Play E g}

lemma pool_mem_small {deck a} (h : s.Ready) (ha : a ∈ s.pool deck) :
    ∃ c ∈ deck, ∃ b : Fin s.n, ∃ r ∈ Set.Icc (0:ℝ) 1,
      r ∈ Set.Ioc (binL s.n b) (binU s.n b) ∧ s.small c r = a := by
  obtain ⟨c,hc,b,t,rfl⟩ := mem_pool.mp ha
  exact ⟨c,hc,b,_,Set.Ioo_subset_Icc_self (h.off_unit b t),off_mem h.three b t,rfl⟩

namespace Ready
variable (h : s.Ready)
include h

lemma slack_pos : 0 < slack s.n := by pmoney h only

/-- Initial price estimate at torsion. -/
lemma pool_tor {deck} (tor : ∀ c ∈ deck, s.Tor c)
    {x : ℝ} (base : ∀ c ∈ deck, c.x ≤ x)
    (a) (ha : a ∈ s.pool deck) :
    s.A.h a ≤ ↑(s.m * (exp x * s.W) * (1 + slack s.n) : ℝ) := by
  obtain ⟨c,hc,b,r,hr,_,rfl⟩ := pool_mem_small h ha
  have lc : s.Legal c := fun i => s.tor_rational (tor c hc i)
  have cost : s.principal c = s.W := by
    simp [principal, s.height_tor (tor c hc _)]
  have vp := h.slack_pos.le
  apply (h.height lc h.Wbox.1 (cost.le.trans (le_mul_of_one_le_right h.Wp.le
    (le_add_of_nonneg_right (by positivity)))) hr.2).trans
  rw [WithTop.coe_le_coe]
  have := h.Wp
  have := h.mp
  gcongr
  exact base c hc

variable [AngleAPI.{1,0}]

/-! ## Cheap old flags -/

open OAI.NumberTheory.HeckeWeil.M.Gauss

lemma eventually_cheap {f} (hf : s.A.h f ≠ ⊤) :
    ∀ᶠ M in atTop, s.Cheap M f := by
  have lim : Tendsto (fun M => s.q ^ 3 * M * s.Λ) atTop atTop :=
    (tendsto_id.const_mul_atTop (pow_pos h.qp 3)).atTop_mul_const h.Λp
  rcases (size_nonneg f).eq_or_lt with eq|pos
  · have e : s.G f = 0 := by
      apply (canonicalEquiv s.B.X).injective
      change canonical _ = canonical _
      rw [← canonLift_canonical,size_eq_zero.mp eq.symm,canonical_zero,
        h.link.gauss.zero,canonical_zero]
    refine (lim.eventually (eventually_ge_atTop 0)).mono fun M hM t => ?_
    rw [e,cut_zero]
    split <;> simpa [s.B.ht_top,s.B.ht_bot] using WithTop.coe_nonneg.mpr hM
  obtain ⟨c,hc⟩ : ∃ c : ℝ, s.A.h f ≤ ↑c := by
    cases eq : s.A.h f
    · contradiction
    · exact ⟨_,le_rfl⟩
  refine (lim.eventually (eventually_ge_atTop (1 / size f * |c|))).mono fun M hM t => ?_
  have a := lift_bound h pos hc (t / size f)
  rw [div_mul_cancel₀ _ pos.ne'] at a
  refine a.trans (WithTop.coe_le_coe.mpr (le_trans ?_ hM))
  have d : dens (t / size f) ≤ 1 := by rw [dens_eq]; money only
  money only [d,dens_pos (t / size f),pos]

lemma sim_cheap {f : Sim E g} (valid : f.Valid s.W s.k) :
    ∀ᶠ M in atTop, s.Cheap M (s.S.sim f) :=
  h.eventually_cheap (ne_top_of_le_ne_top WithTop.coe_ne_top (h.prices.sim_height _ valid))

lemma pool_cheap {todo deck} (u : s.Usable todo deck) :
    ∀ᶠ M in atTop, ∀ a ∈ s.pool deck, s.Cheap M a := by
  rw [eventually_all_finset]
  intro a ha
  obtain ⟨_,hc,_,rfl⟩ := u.isSmall ha
  exact h.sim_cheap (h.valid hc _)

/-! ## Peak height -/

omit h in
private lemma join_bill {ι : Type*} (f : ι → s.B.L) {p : ℝ}
    (I : Finset ι) (le : ∀ i ∈ I, s.B.ht (f i) ≤ ↑p) :
    s.B.ht (I.sup f) ≤ ↑(I.card * p : ℝ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [s.B.ht_bot]
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm,WithTop.coe_add,Finset.sup_insert]
    exact (s.B.ht_sup_le ..).trans (add_le_add
      (le _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => le _ (Finset.mem_insert_of_mem hj))))

lemma tiny [Bins] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atBot, ∀ {todo deck}, s.Usable todo deck →
      (∀ c ∈ deck, s.Tor c) → (∀ c ∈ deck, c.x ≤ x) →
      s.B.ht (s.peak deck 0) ≤ ↑(ε * s.weight todo : ℝ) := by
  refine (tendsto_exp_atBot.eventually (ge_mem_nhds
    (div_pos he (pow_pos h.Tp 10)))).mono ?_
  intro x hx todo deck u tor base
  replace hx : exp x ≤ ε / T g s.n ^ 10 := hx
  have w : Window s.n 0 := by pmoney h only
  refine (join_bill (s.hit 0) (p := s.q * exp x * T g s.n ^ 5) _ ?_).trans
    (WithTop.coe_le_coe.mpr ?_)
  · intro a ha
    have small := u.isSmall ha
    have pos := mul_pos (exp_pos x) h.Wp
    obtain ⟨light,cost⟩ := h.hit_bill small pos (h.pool_tor tor base _ ha) w
    rw [h.bill_eq pos light, WithTop.coe_le_coe]
    pmoney h only [cost,h.hit_le small w]
  · pmoney h only [h.volume_bound u,h.wp todo,hx]

end Ready
end Play

namespace Stage
variable (s : Stage E g)

lemma finite_ready : {j | (s.play j).Ready}.Finite := by
  refine (Set.Finite.pi' (fun _ : Axis g => Set.finite_Iic s.n)).subset ?_
  intro j hj i
  change (s.play j).Ready at hj
  exact_mod_cast (hj.scale i).trans (Real.log_le_self hj.np.le)

theorem start [AngleAPI.{1,0}] [Bins] (ε : (Axis g → ℕ) → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ x, ∀ j, (s.play j).Ready →
      ∀ {todo deck}, (s.play j).Usable todo deck →
      (∀ c ∈ deck, s.Tor c) → (∀ c ∈ deck, c.x ≤ x) →
      s.B.ht ((s.play j).peak deck 0) ≤ ↑(ε j * (s.play j).weight todo : ℝ) :=
  ((eventually_all_finite s.finite_ready).mpr
    (fun _ hj => Play.Ready.tiny hj (hε _))).exists

end Stage
end OAI.NumberTheory.BSD.RADCOM.Find
