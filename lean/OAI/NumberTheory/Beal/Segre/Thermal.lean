module

public import OAI.NumberTheory.Beal.Segre.Laws
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.Degree.DegreeBound
import OAI.NumberTheory.Beal.Segre.Comparison
import OAI.NumberTheory.Beal.Segre.Period
import OAI.NumberTheory.Beal.Segre.Twin
import OAI.NumberTheory.Beal.Segre.Labels
import OAI.NumberTheory.Beal.Cone.Geometry

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter Real

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (g : Angle) (n : ℕ) (D E : Band) {t : ℝ}
variable (F : Type) [Field F] [Finite F]

local instance {p : Nat.Primes} {R : Type} [CommRing R] [Finite R] :
    Finite (Modp p R) :=
  Finite.of_surjective (modp p) Ideal.Quotient.mk_surjective

private abbrev low := ∀ r, 0 < r → r * (D.up 0 t r - 0) ≤ κ * log v.resPrime.val

/-- Under the energy bound it suffices to pull the mask back
from the stage rings modulo p. -/
private lemma window_le (ht : 0 ≤ t) (hl : low (v := v) (κ := κ) (t := t) D) :
    window Z g D t ≤
      (Probe.mask g.wide 0 (up t)).pull 0 (fun _ => (modp v.resPrime).toAddMonoidHom) := by
  rw [window, view, up_zero, Probe.mask, Probe.pull_focus _ _ _ g.wide_le]
  refine Probe.focus_mono g.wide_le ?_
  change Z.win g.wide .id 0 (D.up 0 t) ≤ _
  rw [← view_full]
  refine Probe.le_iff.mpr fun W x hx => ?_
  obtain ⟨h₀,h₁⟩ := World.has_pull.mp hx
  obtain ⟨ht₀,ha₀⟩ := World.has_tap.mp h₀
  obtain ⟨ht₁,ha₁⟩ := World.has_tap.mp h₁
  let f (j : Z.ι) := Function.invFun (modp (R := Z.R j) v.resPrime)
  have hy := World.has_tap.mpr ⟨ht₁.map f, ha₁.map f⟩
  have hw := (D.window_up 0 t).toRadial
  refine has_view_congr hw Z.val_p hl (hy.mono (view_le_tap hw ?_)) ht₀ (up_zero.symm ▸ ha₀) ?_
  · intro r _
    by_cases hr : r ∈ D
    · rw [D.up_of_mem _ _ hr, max_eq_right ht]
    · rw [D.up_of_notMem _ _ hr]; exact ht
  · refine .of_forall fun j ω => modp_eq_zero.mp ?_
    rw [map_sub]
    exact sub_eq_zero.mpr (Function.invFun_eq (Set.mem_range_self _)).symm

private lemma descend (ht : 0 ≤ t) (hl : low (v := v) (κ := κ) (t := t) D)
    (label : ∀ j, F → Z.R j)
    (hlabel : ∀ᶠ j in Z.U, ∃ φ : F →+* Modp v.resPrime (Z.R j),
      ∀ x, modp v.resPrime (label j x) = φ x)
    (W : World Z.series) (y : Vector W n (fun _ => F)) (k : ℕ)
    (hy : W.Assigns (envs g n (fun _ => F)) y)
    (h : W.Has (Probe.mask g.wide 0 (up t) : Probe Z.series g.all (fun _ => F))
      (prodCoeff W y k)) :
    W.Has (window Z g D t) (prodCoeff W (labelAll W label y) k) := by
  refine World.Has.mono ?_ (window_le Z g D ht hl)
  refine World.has_pull.mpr ⟨World.has_tap.mpr ?_, ?_⟩
  · let f (j : Z.ι) (x : Bool × Fin n → F) := coeff (label j ∘ x) k
    exact ⟨hy.typed (f := f) (.of_forall fun _ => typed _), hy.zero.map f⟩
  · let f (j : Z.ι) : F →+ Modp v.resPrime (Z.R j) :=
      Classical.epsilon fun f =>
        ∀ x : Bool × Fin n → F,
          f (coeff x k) = modp v.resPrime (coeff (label j ∘ x) k)
    refine (h.mask_map g.wide_le f).congr ?_
    filter_upwards [hlabel] with j hj
    obtain ⟨φ,hφ⟩ := hj
    have he : ∃ a : F →+ Modp v.resPrime (Z.R j),
        ∀ x : Bool × Fin n → F,
          a (coeff x k) = modp v.resPrime (coeff (label j ∘ x) k) := by
      refine ⟨φ.toAddMonoidHom, fun x => ?_⟩
      change φ _ = _
      simp only [map_coeff, Function.comp_apply, hφ]
    exact funext fun ω => Classical.epsilon_spec he (y j ω)

private lemma match_cap (ht : 0 ≤ t) (hlen : E.len = log (Nat.card F)) (I : Sector) :
    (Z.win I .id 0 (E.up 0 t)).defect (Probe.tap 0) =
      (Probe.tap (up t) : Probe Z.series I (fun _ => F)).defect (Probe.tap 0) := by
  rw [Probe.defect_of_ge (tap_le_win_zero (E.window_up ..).toRadial),
    Probe.defect_of_ge (Probe.tap_mono (by simpa using fun _ _ => ht)),
    Probe.len_tap_zero, Probe.len_tap_zero, sub_zero, sub_zero, Probe.len_tap, Asymptotic.mk_const,
    ← Probe.cap_zero, ← up_zero, win_cap_up, max_eq_right ht, sub_zero, hlen,
    Sector.dot_up, mul_right_comm]

private abbrev wide (t : ℝ) : Probe Z.series g.all (fun _ => F) :=
  Probe.mask g.wide 0 (up t)

private lemma transfer [CharP F v.resPrime.val] (ht : 0 ≤ t)
    (hl : low (v := v) (κ := κ) (t := t) D)
    (hc : Covers (Nat.card F) E) (hlen : E.len = log (Nat.card F))
    (he : ∀ b : Bool, EnergyLe (g.side b) (g.side (!b)) g.wide
      (E.up 0 (3*t)) (fun _ => 0) (D.up 0 t)) :
    (outputs g n (window Z g D t)).cost ≤
      (outputs g n (wide Z g F t)).cost := by
  have hq : ∃ n : ℕ, 0 < n ∧ Nat.card F = v.resPrime.val ^ n := by
    let := Fintype.ofFinite F
    obtain ⟨n,-,hn⟩ := FiniteField.card F v.resPrime.val
    rw [Nat.card_eq_fintype_card]
    exact ⟨n,n.pos,hn⟩
  choose l hla hlb using fun i => labels (Z.lab i) F
  refine Twin.compare (A := fun _ => Z.win _ .id 0 (E.up 0 (3*t)))
    (B := fun _ => Probe.tap (up (3*t))) (label := fun j x => Z.red j (l j.1 x))
    ⟨fun _ => (match_cap Z E F (by positivity) hlen _).le,?_,?_,?_⟩
  · intro W b y hy h
    exact World.has_tap.mpr
      ⟨hy.typed, at_of_win E.isBand hq hc l (.of_forall hla) h⟩
  · intro W b x y hx hy
    refine has_view_mul (c := ⟨_,_,g.wide_le⟩) (E.window_up ..).toRadial (.const _)
      (D.window_up ..).toRadial (g.side_le b) (g.side_le _) (he b) hx ?_
    rw [win_const, up_zero]; exact hy
  · exact fun W y k => descend Z g n D F ht hl _
      (Z.eventually_iff.mpr (.of_forall hlb)) W y k

omit [Z.WindowLaws] in
private lemma loss (ht : 0 ≤ t) :
    (outputs g n (wide Z g F t)).cost ≤ (taps Z.series g n F t).cost +
      Asymptotic.const Z.U (2*n*(g.η*g.ω * t * log (Nat.card F))) := by
  have hq : 0 ≤ log (Nat.card F) := log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  let P := wide Z g F t
  let Q : Probe Z.series g.all (fun _ => F) := Probe.mask g.mid 0 (up t)
  have hle : Q ≤ P := by
    unfold Q P wide Probe.mask
    rw [← Probe.focus_focus _ _ g.mid_le_wide g.wide_le]
    exact Probe.focus_mono g.wide_le
      (Probe.mask_le_tap g.mid_le_wide (by simpa using fun _ _ => ht))
  have len (I : Sector) (hI : I ≤ g.all) :
      (Probe.mask I 0 (up t) : Probe Z.series g.all (fun _ => F)).len =
        Asymptotic.const Z.U (I.mass * t * log (Nat.card F)) := by
    rw [← Probe.cap_zero, Probe.mask, Probe.cap_focus _ _ hI, Probe.cap_zero,
      Probe.len_tap, Asymptotic.mk_const, Sector.dot_up]
  have hd : P.defect Q ≤ Asymptotic.const Z.U (g.η*g.ω * t * log (Nat.card F)) := by
    rw [Probe.defect_of_ge hle]
    unfold P Q wide
    rw [len _ g.wide_le, len _ g.mid_le, g.mass_mid, ← map_sub, Asymptotic.const_le,
      ← sub_mul, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [g.mass_wide_le]) ht) hq
  refine (outputs_cost_le P Q).trans (add_le_add le_rfl ?_)
  refine (nsmul_le_nsmul_left (P.defect_nonneg Q) (Nat.sub_le _ _)).trans ?_
  refine (nsmul_le_nsmul_right hd _).trans ?_
  rw [← map_nsmul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

public lemma thermal [Bose] [SegreTheory] [CharP F v.resPrime.val]
    (hk : 0 < κ) (ht : 0 ≤ t) :
    Asymptotic.const Z.U (t * g.ω * log (Nat.card F) *
        (2*n * (1 - 10*g.η) - √(2*(n:ℝ)))) ≤
      (taps Z.series g n F t).cost := by
  have hq : (2:ℝ) ≤ Nat.card F := by exact_mod_cast (Nat.succ_le_of_lt Finite.one_lt_card)
  have hp : 0 < κ * log v.resPrime.val :=
    mul_pos hk (log_pos (by exact_mod_cast v.resPrime.prop.one_lt))
  obtain ⟨D,E,hc,hlen,hD,hl,he⟩ := periods g hq hp ht
  have h := ((compare Z g n D t ht).trans
    (transfer Z g n D E F ht hl hc hlen he)).trans (loss Z g n F ht)
  refine le_of_add_le_add_right (le_trans ?_ h)
  rw [← map_add, Asymptotic.const_le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD ht) g.omega_pos.le)
    (mainTerm_nonneg n))
  have hlog : 0 ≤ log (Nat.card F) := log_nonneg (one_le_two.trans hq)
  have hpos : 0 ≤ (6*n + 6*√(2*(n:ℝ))) * g.η * (t * g.ω * log (Nat.card F)) := by
    have := g.pos
    have := g.omega_pos
    positivity
  unfold mainTerm
  linear_combination hpos

end OAI.NumberTheory.Beal.Segre
