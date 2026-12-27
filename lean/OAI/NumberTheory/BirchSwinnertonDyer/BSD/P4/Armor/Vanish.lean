module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Cure.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Cancel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cross-prime vanishing

An arithmetic version of the slogan "small integral sections vanish."

* `Tight`: discreteness; get this by the display test and the layering
  of grains into coordinates.
* `lose`: a tight-target integral map with small scaled archimedean cost
  annihilates bounded integral sections locally (same loss budget).
* `lower`: in reductions with slack, we can even cancel factors of 2.
* `vanish`: Suppose the coherent reductions of a putative cell at p=2
  have tame integral approximants up to powers of 2, the same approximants
  also reading as zero at p=3. Then the cell is zero.

In this last argument keep reduction level n fixed; test the reduced cell
on a local bounded integral section. As m→∞, divide the approximant
by $3^{m+M}$. Tameness and the bound on the power of 2 make this integral
map tiny (archimedean cost); thus the cost for restricting the test
output at level n to zero can be made arbitrarily small. Now apply
site separation.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open CategoryTheory Limits
open BSDSpec Laurent Ports

variable {P : Plaza} {L : Alphabet P} {B : Board L ℝ}

def Tight (X : Grain B) : Prop :=
  ∀ {U} (x : Sec L X.disc U),
    B.ball X.arch (1/2) (readout L X.incl x) → x = 0

open Spec.Cure

variable {X Y : P.Δ} {U : L.S.T}

private lemma restrict_zero {V} (a : V ⟶ U) : res L a (X := X) 0 = 0 :=
  map_zero (re a)

private lemma local_zero {x : Sec L X U} (s : Sieve U) (hs : s ∈ L.S.J U)
    (h : ∀ V (a : V ⟶ U), s a → res L a x = 0) : x = 0 :=
  (L.F.obj X).isSeparated U _ hs x 0 (fun V a ha => (h V a ha).trans (restrict_zero a).symm)

private lemma cancel_zero (f : X ⟶ Y) [Mono f] {x : Sec L X U}
    (h : readout L f x = 0) : x = 0 := by
  have := L.lim
  let D := sheafToPresheaf L.S.J AddCommGrpCat.{0}
  apply AddCommGrpCat.injective_of_mono ((D.map (L.F.map f)).app _)
  exact h.trans (map_zero (rd f)).symm

private lemma tight_displayed {Ω : Grain B} {sig} (s : Ω.Interprets sig) :
    Tight Ω := by
  intro U x hx
  obtain ⟨j, hj⟩ := s.2
  have := hj.mono
  apply cancel_zero j
  obtain ⟨t, ht, H⟩ := (hj.ball (1/2) (by norm_num) x).mp hx
  apply local_zero t ht
  intro V a ha
  obtain ⟨z, -, small, hz⟩ := H V a ha
  have ez : z = 0 := by
    ext u
    obtain ⟨h₁, h₂⟩ := small u
    have : z u < 1 := by
      exact_mod_cast (show (z u : ℝ) < 1 by linarith)
    exact le_antisymm (show z u ≤ 0 by omega) (show 0 ≤ z u by exact_mod_cast h₁)
  exact hz.symm.trans (ez ▸ map_zero _)

lemma tight {ι : Type} {X : ι → Grain B} {Ω} {d}
    (h : Grain.Layered X Ω d) {sig} (s : Ω.Interprets sig) (i : ι) :
    Tight (X i) := by
  intro U x hx
  apply cancel_zero (X i).incl
  apply (B.gauge _).nonpos _ (le_refl 0)
  obtain ⟨J, _, a, _, _, _, ha⟩ := h
  apply ((ha i).2 ..).mpr
  intro j
  have small := ((ha i).2 ..).mp hx j
  rw [← read_comp, ← (a i j).square, read_comp] at small ⊢
  rw [tight_displayed s _ small, show readout L Ω.incl (U := U) 0 = 0 from map_zero (rd _)]
  exact (B.gauge _).zero ..

private lemma silent_zero {V} (a : V ⟶ U) (ha : L.S.silent a) (x : Sec L X U) :
    res L a x = 0 := by
  obtain ⟨b, rfl⟩ := L.S.lift_exists (𝟙 U) a (by rwa [Category.comp_id])
  rw [← res_res]
  have := L.reduced X _ (L.S.quiet_unitFiber U)
  rw [show res L (L.S.ι (𝟙 U)) x = 0 from @Subsingleton.elim _ this _ _]
  exact restrict_zero b

open scoped ENNReal

private lemma cost_zero (x : Sec L X U)
    (h : ∀ V (a : V ⟶ U) (ε : ℝ≥0∞), 0 < ε →
      ∃ W, ∃ b : W ⟶ V, L.S.loss b < ε ∧ res L b (res L a x) = 0) :
    x = 0 := by
  let s : Sieve U := ⟨fun _ a => res L a x = 0, by
    intro V W a ha b
    rw [← res_res, ha, restrict_zero]⟩
  apply local_zero s _ (fun _ _ ha => ha)
  refine (L.S.cover s).mpr ⟨fun _ a ha => silent_zero a ha x, fun V a => ?_⟩
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
  obtain ⟨W, b, lt, hb⟩ := h V a ε hε
  rw [res_res] at hb
  exact iInf_le_of_le W (iInf_le_of_le b (iInf_le_of_le hb lt.le))

open Filter Real

private lemma eventually_poly (h : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (2 + (|lg n| + h))^k ≤ a * (1 + n) := by
  let c := Real.exp (2+h)
  have hc : 0 < c := exp_pos _
  have ht : Tendsto (fun n : ℕ => c * (1+n)) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hc
  filter_upwards [ht.eventually ((isLittleO_log_rpow_rpow_atTop k zero_lt_one).def
    (div_pos ha hc))] with n hn
  rw [Real.rpow_natCast] at hn
  have eq : 2 + (|lg n| + h) = Real.log (c * (1+n)) := by
    rw [lg, abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity), abs_of_nonneg (log_nonneg (by simp)),
      log_mul hc.ne' (by positivity), show Real.log c = 2+h from log_exp _]
    ring
  rw [eq]
  rw [rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < c * (1+n) by positivity), ← mul_assoc, div_mul_cancel₀ _ hc.ne'] at hn
  exact (le_abs_self _).trans hn

private lemma eventually_small (h : ℝ) (k M : ℕ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ d ≤ n+M,
      (R * 2^d * (3^(n+M))⁻¹) * Real.exp ((2 + (|lg n| + h))^k) ≤ 1/2 := by
  let a := (log 3 - log 2)/2
  have ha : 0 < a := half_pos (sub_pos.mpr (log_lt_log (by norm_num) (by norm_num)))
  have ht : Tendsto (fun n : ℕ => a * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  filter_upwards [eventually_poly h k ha, ht.eventually
    (eventually_ge_atTop (a + log R - log (1/2)))] with n hn hn' d hd
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_inv, log_pow, log_pow, log_exp]
  have h₂ : d * log 2 ≤ ((n+M : ℕ) : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (log_nonneg (by norm_num))
  have h₃ := mul_nonneg (Nat.cast_nonneg M) ha.le
  dsimp [a] at hn hn' h₃
  push_cast at h₂ ⊢
  linarith

private lemma lose {S T : Grain B} (tw : Tight T)
    (g : S.Map T) (f : S.arch ⟶ T.arch)
    {b : ℝ} (hb : 0 ≤ b) (hg : g.arch = b • f)
    {t : ℝ} {ε : ℝ≥0∞} (hc : B.cost f t < ε)
    {R : ℝ} (hR : 0 < R) (hs : (R * b) * Real.exp t ≤ 1/2)
    (z : Sec L S.disc U) (hz : B.ball S.arch R (readout L S.incl z)) :
    ∃ V, ∃ a : V ⟶ U, L.S.loss a < ε ∧ readout L g.disc (res L a z) = 0 := by
  let i := R⁻¹ • 𝟙 S.arch
  let j := (R * b) • 𝟙 T.arch
  have fac : g.arch = i ≫ f ≫ j := by
    dsimp [i, j]
    rw [hg, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id,
      smul_smul, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
  let y := readout L (B.draw.map i) (readout L S.incl z)
  have hy : B.ball S.arch 1 y := by
    dsimp [y, i]
    rw [B.draw_scalar]
    simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_cancel₀ hR.ne']
      using (B.gauge _).scale R⁻¹ hz
  rw [B.cost_eq] at hc
  let x := readout L (B.draw.map f) y
  have c : L.S.cost (fun a => B.ball T.arch (Real.exp t) (res L a x)) < ε := by
    refine lt_of_le_of_lt (le_iSup_of_le U (le_iSup_of_le y (le_iSup_of_le hy ?_))) hc
    exact le_rfl
  simp only [TestSite.cost, iInf_lt_iff, exists_prop] at c
  obtain ⟨V, a, hx, ha⟩ := c
  refine ⟨V, a, ha, tw _ ?_⟩
  rw [← res_read, ← res_read, ← read_comp, g.square, fac,
    Functor.map_comp, Functor.map_comp, read_comp, read_comp, read_comp, res_read]
  dsimp only [j]
  rw [B.draw_scalar]
  exact mono _ ((B.gauge _).scale (R*b) hx) (by
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hR.le hb)])

open Preadditive

private lemma lower {S T : Grain B} (p : Nat.Primes)
    (x : ∀ n, S.red p n ⟶ T.red p n) {n m e a : ℕ} (h : n ≤ m)
    (hc : x m ≫ T.cut p h = S.cut p h ≫ x n)
    (he : e ≤ m - n) (g : S.Map T)
    (hm : a • g.red p m = (p : ℕ)^e • x m)
    (z : Sec L S.disc U) (hz : readout L g.disc z = 0) :
    readout L (S.reduce p n ≫ x n) z = 0 := by
  obtain ⟨t, _, ht⟩ := exists_cut_mono T p h
  apply cancel_zero t
  rw [← read_comp, ← S.reduce_cut p h, Category.assoc (S.reduce ..) (S.cut ..), ← hc,
    Category.assoc, Category.assoc, ht, comp_nsmul (x m), Category.comp_id,
    show (p : ℕ)^(m-n) = (p : ℕ)^(m-n-e) * (p : ℕ)^e by rw [← pow_add, Nat.sub_add_cancel he],
    mul_smul, ← hm, ← mul_smul, comp_nsmul, ← g.natural, ← comp_nsmul, read_comp, hz]
  exact map_zero (rd _)

private lemma ext_bounded_zero {S : Grain B} (f : S.disc ⟶ Y)
    (h : ∀ {V} (z : Sec L S.disc V) (R : ℝ), 0 < R →
      B.ball S.arch R (readout L S.incl z) → readout L f z = 0) :
    f = 0 := by
  apply read_ext (L := L)
  intro V x
  rw [show readout L (Y := Y) 0 x = 0 by
    have := L.full
    unfold readout
    rw [L.F.map_zero]
    rfl]
  obtain ⟨s, hs, hx⟩ := (B.gauge _).exhaust (readout L S.incl x)
  apply local_zero s hs
  intro W a ha
  rw [res_read]
  obtain ⟨r, hr⟩ := hx W a ha
  rw [res_read] at hr
  exact h _ _ (lt_of_lt_of_le zero_lt_one (le_max_left ..)) (mono _ hr (le_max_right ..))

local notation "p2" => (⟨2, by decide⟩ : Nat.Primes)
local notation "p3" => (⟨3, by decide⟩ : Nat.Primes)

lemma vanish {U W : Grain B} (tw : Tight W)
    (x : ∀ n, U.red p2 n ⟶ W.red p2 n)
    (hc : ∀ {m n} (h : m ≤ n), x n ≫ W.cut p2 h = U.cut p2 h ≫ x m)
    (M : ℕ) (e : ℕ → ℕ) (F : ℕ → U.Map W)
    (he : ∀ n, 2 * e n ≤ n + M)
    (ht : B.Weigh (fun n : ℕ => lg n) (fun _ => 0)
      (fun n => ((2 : ℝ) ^ (e n))⁻¹ • (F n).arch))
    (h2 : ∀ n, (F n).red p2 (n+M) = ((2 : ℕ) ^ (e n)) • x (n+M))
    (h3 : ∀ n, (F n).red p3 (n+M) = 0)
    (n : ℕ) : x n = 0 := by
  rw [← cancel_epi (U.reduce p2 n), comp_zero]
  apply ext_bounded_zero
  intro V z R hR hz
  apply cost_zero
  intro T a ε hε
  obtain ⟨k, hk⟩ := ht
  have exp_small := ENNReal.tendsto_ofReal tendsto_exp_neg_atTop_nhds_zero
  rw [ENNReal.ofReal_zero] at exp_small
  obtain ⟨h, hh, hlo⟩ := ((eventually_ge_atTop 1).and
    (exp_small.eventually (gt_mem_nhds hε))).exists
  obtain ⟨m, hm, hsm⟩ := ((eventually_ge_atTop (2*n)).and (eventually_small h k M hR)).exists
  have he' := he m
  specialize hk m h hh
  rw [zero_add] at hk
  obtain ⟨g, ga, gr⟩ := divisible _ p3 _ (h3 m)
  let c := (2 : ℝ)^(e m) * (3^(m+M))⁻¹
  have ga' : g.arch = c • (((2 : ℝ)^(e m))⁻¹ • (F m).arch) := by
    rw [ga, smul_smul]
    change ((↑(3 : ℕ) : ℝ)^(m+M))⁻¹ • _ = _
    have : c * ((2 : ℝ)^(e m))⁻¹ = (3^(m+M))⁻¹ := by dsimp [c]; field_simp
    rw [this, Nat.cast_ofNat]
  have hza := (B.gauge _).restrict a hz
  rw [res_read] at hza
  have hs := hsm (e m) (by omega)
  rw [mul_assoc R] at hs
  obtain ⟨T', b, lt, hb⟩ := lose tw g _ (show 0 ≤ c from by dsimp [c]; positivity)
    ga' (hk.trans_lt hlo) hR hs _ hza
  refine ⟨_, b, lt, ?_⟩
  rw [res_read a, res_read b]
  exact lower _ x (show n ≤ m+M by omega) (hc _) (show e m ≤ _ by omega) g
    ((gr _ _).trans (h2 m)) _ hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor
