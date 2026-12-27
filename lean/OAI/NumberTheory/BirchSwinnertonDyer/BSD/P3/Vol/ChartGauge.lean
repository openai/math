module

import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFrac
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeRestrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PCompact
public import Mathlib.Analysis.SpecialFunctions.Log.Base


noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits
open Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol

open Probe Probe.RAb SharedCat Adic

variable {P : Probe.{u}} {U X : P.RAb} {p : ℕ}

structure Steps (p : ℕ) (U X : P.RAb) where
  hp : 1 < p
  pc : PCompact p U
  i : U ⟶ X
  mono : Mono i
  L : ℤ → X.Part
  group (b : ℤ) : (L b).IsGroup
  grows (b : ℤ) : L b ≤ L (b+1)
  small (n : ℕ) : L (-n) = Part.image ⊤ (p^n • i)
  exhaust : (⨆ b, L b) = ⊤
  step (b : ℤ) : h (L (b+1)) (L b) ≤ (Red p U).entropy

namespace Steps
variable (S : Steps p U X)

variable {V : P.C}

include S
private lemma hp1 : (1 : ℝ) < p := by exact_mod_cast S.hp
private lemma pos : (0 : ℝ) < p := zero_lt_one.trans S.hp1

private lemma mem (y : U V) (n : ℕ) :
    S.L (-n) (S.i y) ↔ Adic.mk (p^n) U y = 0 := by
  have := S.mono
  let m := p^n • 𝟙 U
  have e : Part.image ⊤ m = Part.preimage ⊥ (Adic.mk (p^n) U) :=
    (exact_iff_part _).mp (ShortComplex.exact_cokernel m)
  have r : m ≫ S.i = p^n • S.i := by rw [show m = _ • _ from rfl, Preadditive.nsmul_comp, id_comp]
  change (Part.preimage (S.L _) S.i) y ↔ _
  rw [S.small, ← r, Part.image_comp, Part.preimage_image_of_mono, e]
  rfl

private lemma lift (x : X V) (h : S.L 0 x) : ∃ y, S.i y = x := by
  have := S.mono
  have e : S.L 0 = Part.image ⊤ S.i := by simpa using S.small 0
  rw [e, Part.image_apply_of_mono] at h
  exact ⟨_, h.choose_spec.2⟩

private def ball (t : ℝ) : X.Part := if 0 < t then S.L ⌊Real.logb p t⌋ else ⊥

private lemma ball_pow (b : ℤ) : S.ball ((p : ℝ) ^ b) = S.L b := by
  rw [ball, _root_.ite_eq_left (zpow_pos S.pos b), ← Real.rpow_intCast,
    Real.logb_rpow S.pos S.hp1.ne', Int.floor_intCast]

private lemma ball_group (t) : (S.ball t).IsGroup := by
  unfold ball; split
  · exact S.group _
  · exact .bot

private lemma ball_mono : Monotone S.ball := by
  intro s t hst
  unfold ball
  split
  next hs =>
    rw [_root_.ite_eq_left (hs.trans_le hst)]
    exact monotone_int_of_le_succ S.grows (Int.floor_mono (Real.logb_le_logb_of_le S.hp1 hs hst))
  · exact bot_le

private lemma sep (x : X V) (hx : ∀ b, S.L b x) : x = 0 := by
  obtain ⟨y, rfl⟩ := S.lift x (hx 0)
  suffices y = 0 by rw [this, S.i.app_zero]
  have := S.pc.complete.isIso
  apply injective (Adic.ι p U)
  refine limit_ext (F := Adic.tower p U) ?_
  intro n
  change (Adic.ι p U ≫ Hat.π p U n.unop) y = (Adic.ι p U ≫ Hat.π p U n.unop) 0
  rw [Hat.ι_π, (Adic.mk _ U).app_zero]
  exact (S.mem y _).mp (hx _)

private def balls : Balls X where
  ball := S.ball
  ball_nonpos h := _root_.ite_eq_right (not_lt.mpr h)
  neg_ball t := (S.ball_group t).neg_eq
  add_ball hr hs :=
    (add_le_add (S.ball_mono (le_add_of_nonneg_right hs)) (S.ball_mono (le_add_of_nonneg_left hr))).trans
      (S.ball_group _).add_self.le
  sep := by
    apply bot_unique
    intro V x hx
    simp only [Part.iInf_apply] at hx
    exact S.sep x (fun b => S.ball_pow b ▸ hx _ (zpow_pos S.pos b))
  exhaust := by
    apply top_unique
    rw [← S.exhaust]
    exact iSup_le fun b => by rw [← S.ball_pow]; exact le_iSup ..

/-- Stabilized residues give a limit. -/
private lemma converge (y : ℕ → U V) (hy : ∀ n : ℕ, ∀ᶠ k in atTop, S.L (-n) (S.i (y (k+1) - y k))) :
    ∃ z, ∀ n : ℕ, ∀ᶠ k in atTop, S.L (-n) (S.i (z - y k)) := by
  simp only [↓S.mem, PreAb.Hom.app_sub, sub_eq_zero] at hy ⊢
  have e (n : ℕ) : ∃ t, ∀ᶠ k in atTop, Adic.mk (p^n) U (y k) = t := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hy n)
    refine ⟨Adic.mk _ U (y N), eventually_atTop.mpr ⟨N, fun k hk => ?_⟩⟩
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (hN k hk).trans ih
  choose t ht using e
  have := S.pc.complete.isIso
  obtain ⟨l, hl⟩ := limit_exists (F := Adic.tower p U) (V := V) (fun j => t j.unop) (by
    intro j j' a
    change Red.restrict (pow_dvd_pow p (leOfHom a.unop)) U (t j.unop) = t j'.unop
    obtain ⟨k, e₁, e₂⟩ := ((ht j.unop).and (ht j'.unop)).exists
    rw [← e₁, ← e₂, ← RAb.comp_apply, Red.mk_restrict])
  obtain ⟨z, hz⟩ := surjective (Adic.ι p U) l
  refine ⟨z, fun n => ?_⟩
  have ez : Adic.mk (p^n) U z = t n := by
    rw [← Hat.ι_π, RAb.comp_apply]
    dsimp only at hz
    rw [hz]
    exact hl (Opposite.op n)
  exact (ht n).mono (fun k e => ez.trans e.symm)

private lemma complete : S.balls.Complete := by
  intro V x r hr hs hx
  have hstep (b : ℤ) : ∀ᶠ k in atTop, S.L b (x (k+1) - x k) := by
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds (zpow_pos S.pos b))] with k hk
    rw [← S.ball_pow]
    exact S.ball_mono hk.le (hx k)
  -- After subtracting a constant we're eventually inside U.
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep 0)
  let y k := Classical.epsilon fun y => S.i y = x k - x N
  have hy k (hk : N ≤ k) : S.i (y k) = x k - x N := by
    apply Classical.epsilon_spec (p := fun y => S.i y = x k - x N)
    apply S.lift
    induction k, hk using Nat.le_induction with
    | base => rw [sub_self]; exact (S.L _).zero
    | succ k hk ih =>
      simpa only [sub_add_sub_cancel] using (S.group _).add (hN k hk) ih
  obtain ⟨z, hz⟩ := S.converge y (fun n => by
    filter_upwards [eventually_ge_atTop N, hstep (-n)] with k hk hk'
    simpa [hy k hk, hy _ (hk.trans (Nat.le_succ _))] using hk')
  have hl : S.balls.HasLim x (S.i z + x N) := by
    intro t ht
    let b := ⌊Real.logb p t⌋
    filter_upwards [eventually_ge_atTop N, hz (-b).toNat] with k hk hk'
    change S.ball t _
    rw [S.i.app_sub, hy _ hk, sub_sub_eq_add_sub] at hk'
    rw [ball, _root_.ite_eq_left ht]
    exact monotone_int_of_le_succ S.grows (by omega) hk'
  exact ⟨_, hl.bounds hr hs hx⟩

private lemma cost (b c : ℤ) :
    h (S.L c) (S.L b) ≤ ENNReal.ofReal ((Red p U).entropy.toReal * ((c:ℝ) - b)) := by
  induction c using Int.inductionOn' (b := b) with
  | zero => rw [h_self]; exact bot_le
  | pred k hk _ =>
    refine (h_mono (monotone_int_of_le_succ S.grows (show k-1 ≤ b by omega)) le_rfl).trans ?_
    rw [h_self]; exact bot_le
  | succ k hk ih =>
    apply (h_triangle _ (S.L k) _).trans
    apply (add_le_add (S.step k) ih).trans
    have dh : 0 ≤ (k:ℝ) - b := sub_nonneg.mpr (by exact_mod_cast hk)
    push_cast
    rw [show (k:ℝ)+1-b = 1+((k:ℝ)-b) by ring, mul_add, mul_one,
      ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg dh),
      ENNReal.ofReal_toReal S.pc.red]

open Asymptotics in
private lemma gauge :
    ∃ B : Gauge X, B.IsLC ∧ ∀ t > 0, B.ball t = S.L ⌊Real.logb p t⌋ := by
  refine ⟨⟨S.balls, S.complete⟩, ?_, fun _ ht => _root_.ite_eq_left ht⟩
  intro s hs ε hε
  let b := ⌊Real.logb p s⌋
  let e := (Red p U).entropy.toReal
  have h : (fun t => e * (Real.logb p t - b)) =o[atTop] id :=
    .const_mul_left (Real.isLittleO_logb_id_atTop.sub
      (isLittleO_const_left.mpr (.inr (tendsto_atTop_mono (fun t => le_abs_self _) tendsto_id)))) e
  filter_upwards [h.def hε, eventually_gt_atTop 0] with t ht pos
  change Probe.h (S.ball t) (S.ball s) ≤ _
  rw [ball, ball, _root_.ite_eq_left pos, _root_.ite_eq_left hs]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos pos] at ht
  exact (S.cost ..).trans (ENNReal.ofReal_le_ofReal
    (le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (Int.floor_le _) le_rfl) ENNReal.toReal_nonneg)
      ((le_abs_self _).trans ht)))

end Steps

private lemma steps_gauge (hp : 1 < p) (pc : PCompact p U)
    (i : U ⟶ X) [Mono i] (k : ℤ → (U ⟶ X))
    (small : ∀ n : ℕ, k (-n) = p^n • i)
    (step : ∀ b, k b = k (b+1) ∨ k b = p • k (b+1))
    (exhaust : (⨆ b, Part.image ⊤ (k b)) = ⊤) :
    ∃ B : Gauge X, B.IsLC ∧ ∀ t > 0, B.ball t = Part.image ⊤ (k ⌊Real.logb p t⌋) := by
  refine Steps.gauge (p := p) (U := U) {
    hp := hp
    pc := pc
    i := i
    mono := inferInstance
    L := fun b => Part.image ⊤ (k b)
    group := fun b => .image .top _
    grows := ?_
    small := fun n => by rw [small]
    exhaust := exhaust
    step := ?_ }
  · intro b
    rcases step b with e|e
    · rw [e]
    · rw [e, ← id_comp (k (b+1)), ← Preadditive.nsmul_comp, Part.image_comp, id_comp]
      exact Part.image_mono _ le_top
  · intro b
    rcases step b with e|e
    · rw [e, h_self]; exact bot_le
    · rw [e, ← id_comp (k (b+1)), ← Preadditive.nsmul_comp, id_comp, Part.image_comp,
        ← h_top_image_nsmul]
      exact h_image_le ..

/-- The gauge for a p-compact object. -/
public lemma PCompact.exists_gauge (pc : PCompact p U) (hp : 1 < p) :
    ∃ B : Gauge U, B.IsLC ∧ ∀ t > 0, B.ball t =
      Part.image ⊤ (p^(-⌊Real.logb p t⌋).toNat • 𝟙 U) := by
  apply steps_gauge hp pc (𝟙 U) (fun b => p^(-b).toNat • 𝟙 U)
  · simp
  · intro b
    by_cases h : 0 ≤ b
    · left; rw [show (-b).toNat = (-(b+1)).toNat by omega]
    · right; rw [show (-b).toNat = (-(b+1)).toNat + 1 by omega, pow_succ', mul_smul]
  · apply top_unique
    refine le_iSup_of_le 0 ?_
    simpa only [neg_zero, Int.toNat_zero, pow_zero, one_smul] using
      (Part.image_top (𝟙 U)).ge

/-- Gauge given by a p-adic chart. The scalar action here just
expresses multiplication by powers of p. -/
public lemma PChart.exists_gauge {i : U ⟶ X} (hi : PChart p i)
    {K : Type} [Field K] [CharZero K] (σ : Scalars K X) (hp : 1 < p) :
    ∃ B : Gauge X, B.IsLC ∧ ∀ t > 0,
      B.ball t = Part.image ⊤ (i ≫ σ (p^(-⌊Real.logb p t⌋))) := by
  have := hi.mono
  have nz : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply steps_gauge hp hi.pc i (fun b => i ≫ σ (p^(-b)))
  · intro n
    rw [neg_neg, zpow_natCast, ← Nat.cast_pow, Scalars.natCast, Preadditive.comp_nsmul, comp_id]
  · intro b
    right
    rw [show -b = 1 + -(b+1) by omega, zpow_add₀ nz, zpow_one, σ.mul, σ.natCast,
      Preadditive.comp_nsmul, comp_id, Preadditive.comp_nsmul]
  · apply top_unique
    calc
      ⊤ = Part.image (⨆ n, Part.image ⊤ (Frac.ι_n (some p) U n)) hi.hull.iso.hom := by
        rw [exhaust_frac, Part.image_top]
      _ ≤ _ := by
        rw [Part.image_iSup]
        refine iSup_le fun n => le_iSup_of_le (n : ℤ) ?_
        rw [← Part.image_comp]
        refine le_of_eq (congrArg (Part.image ⊤) ?_)
        let f := Frac.ι_n (some p) U n ≫ hi.hull.iso.hom
        have e : f ≫ σ ((p:K)^n) = i := by
          rw [← Nat.cast_pow, σ.natCast, Preadditive.comp_nsmul, comp_id]
          unfold f
          rw [← Preadditive.nsmul_comp, ← Frac.block_some p 0, Frac.ι_n_zero, Frac.Hull.ι_iso]
        change f = _
        calc
          f = f ≫ σ ((p:K)^n) ≫ σ ((p:K)^(-(n:ℤ))) := by
            rw [← σ.mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ nz), σ.one, comp_id]
          _ = _ := by rw [← assoc, e]

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
