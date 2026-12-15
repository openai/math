module

public import OAI.NumberTheory.Beal.JetBounds.Sweep
public import OAI.NumberTheory.Beal.JetBounds.Lowering

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

-- Kept abstract to help kernel replay performance.
private theorem Coeff.star_merge {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
    {I : Sector} (C : Coeff u R X) {m x y z : BProbe L I X} {a : R}
    (hm : m = x ⊔ y) (hx : C.star a x = ⊥) (hy : C.star a y = z) :
    C.star a m ≤ z := by apply le_of_eq; rw [hm, C.star_sup, hx, hy, bot_sup_eq]

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

structure Taper (T : Frame L.series P b) (a : Angle) (D : Band) (H : ℝ) (N : ℕ) : Prop where
  ready : Ready T
  C : Chart b κ D H
  low : H * D.hi ≤ κ * Real.log v.resPrime.val
  dvd : v.resPrime.val ^ 2 ∣ N
  good : v.abv (discr K) = 1

namespace Taper

variable {a : Angle} {D : Band} {H : ℝ} {N : ℕ}
variable (S : Taper T a D H N)
variable (τ : Gal(K/ℚ)) {t u : ℝ}

abbrev Fits (H t u : ℝ) := 0 ≤ u ∧ u ≤ t ∧ t ≤ H

def layer (j : ℕ) (t : ℝ) :=
  T.jet a.mid (0,emb v τ) j (S.C.rect D t)

/-- Request height t in the first jet, u in both. -/
def mixed (t u : ℝ) : BProbe L.series a.mid T.X :=
  S.layer τ 1 t ⊔ S.layer τ 2 u

theorem stable (t u : ℝ) : (S.mixed τ t u).Stable :=
  (T.stable_jet _ _ _ _).sup (T.stable_jet _ _ _ _)

theorem mixed_le (fit : Fits H t u) : S.mixed τ t u ≤ S.layer τ 2 H :=
  sup_le
    ((T.one_le_two ..).trans (T.jet_mono _ _ _
      (S.C.mono le_rfl (fit.1.trans fit.2.1) fit.2.2)))
    (T.jet_mono _ _ _ (S.C.mono le_rfl fit.1 (fit.2.1.trans fit.2.2)))

theorem ceiling (fit : Fits H t u) : (S.mixed τ t u).Ceil t :=
  (T.ceil_jet _ _ _ (S.C.wants (fit.1.trans fit.2.1)).1).sup
    (T.ceil_jet _ _ _ ((S.C.wants fit.1).1.mono fit.2.1))

theorem full_low : (S.C.rect D H).Low (threshold v.resPrime 0) := by
  have hf := S.C.flat le_rfl S.C.height le_rfl
  refine (hf.onBand.low hf.ceil).mono ?_
  rw [Chart.rel, Band.hi_scale, threshold_zero, mul_assoc, inv_mul_le_iff₀ S.C.pos, mul_comm]
  exact S.low

theorem wrap (fit : Fits H t u) :
    T.C.star v.resPrime.val (S.mixed τ t u) ≤ S.layer τ 1 u := by
  rw [T.star_p _ S.full_low ((S.mixed_le τ fit).trans (T.jet_le ..))]
  refine (T.C.star_anti (S.stable τ _ _) (P.eta_dvd_xi (0,emb v τ))).trans ?_
  exact T.C.star_merge rfl (T.kill_one _ (s := (0,_)) (Nat.zero_le _) _) (T.cancel ..)

theorem killed (fit : Fits H t u) :
    T.C.star ((v.resPrime.val : P.R)^2) (S.mixed τ t u) = ⊥ := by
  rw [sq, Coeff.star_mul]
  refine T.C.kill_down (S.wrap τ fit) ?_
  have h : S.layer τ 1 u ≤ S.layer τ 2 H :=
    (T.one_le_two ..).trans (le_sup_right.trans (S.mixed_le τ fit))
  rw [T.star_p _ S.full_low (h.trans (T.jet_le ..))]
  exact T.C.kill_dvd (T.kill_one _ (s := (0,_)) (Nat.zero_le _) _) (P.eta_dvd_xi (0,emb v τ))

theorem unit (c : 𝓞 K) (hc : v.abv (τ⁻¹ (c:K)) = 1) (t u : ℝ) :
    T.C.star (P.of c) (S.mixed τ t u) = S.mixed τ t u := by
  have he : ‖P.ev (0,emb v τ) (P.of c)‖ = 1 := by
    rw [P.ev_of]
    exact (emb_norm v τ _).trans hc
  rw [mixed, layer, layer, Coeff.star_sup, T.jet_unit _ _ _ he, T.jet_unit _ _ _ he]
  all_goals first | exact Nat.zero_le _ | decide

/-! ## Lowering precision -/

theorem two_dvd (v : FinPlace K) (b : Budget v.resPrime) :
    v.resPrime.val ^ 2 ∣ v.resPrime.val ^ b.n :=
  pow_dvd_pow _ (le_trans (by decide) b.big)

def lowProbe (t u : ℝ) : BProbe L.series a.mid (fun _ => ModO K (v.resPrime.val^2)) :=
  Classical.epsilon fun Q =>
    Q.pull (down (two_dvd v b)) = (S.mixed τ t u).pull T.lit ∧ Q.Ceil t

theorem low_spec (fit : Fits H t u) :
    (S.lowProbe τ t u).pull (down (two_dvd v b)) = (S.mixed τ t u).pull T.lit ∧
      (S.lowProbe τ t u).Ceil t :=
  Classical.epsilon_spec <| Frame.lower (two_dvd v b) (S.ceiling τ fit) (fit.1.trans fit.2.1)
    (by rw [Nat.cast_pow]; exact S.killed τ fit)

variable [NeZero N]

def probe (t u : ℝ) := (S.lowProbe τ t u).pull (down S.dvd)

theorem ceil_probe (fit : Fits H t u) : (S.probe τ t u).Ceil t :=
  (S.low_spec τ fit).2.pull (fit.1.trans fit.2.1) _

theorem stable_probe (fit : Fits H t u) (c : 𝓞 K) :
    (S.probe τ t u).pull (mulBy c) ≤ S.probe τ t u := by
  rw [probe, down_mulBy]
  apply pull_mono
  rw [← pull_le_iff _ (surj_down (two_dvd v b)), ← down_mulBy, (S.low_spec τ fit).1,
    Frame.lit_mulBy]
  exact pull_mono _ (T.C.star_le (S.stable τ _ _) _)

theorem unit_probe (fit : Fits H t u) (c : 𝓞 K) (hc : v.abv (τ⁻¹ (c:K)) = 1) :
    (S.probe τ t u).pull (mulBy c) = S.probe τ t u := by
  rw [probe, down_mulBy, pull_inj _ (surj_down S.dvd),
    ← pull_inj _ (surj_down (two_dvd v b)), ← down_mulBy,
    (S.low_spec τ fit).1, Frame.lit_mulBy, S.unit τ c hc]

theorem supply_probe (fit : Fits H t u) (ht : W.Typed a.all x) (hf : W.At 0 x)
    (hx : W.Supplies a.cut (S.mixed τ t u) (T.push W x)) :
    W.Supplies a.cut (S.probe τ t u) (fun i w => modO N (x i w)) := by
  have hi : W.Supplies a.cut ((S.lowProbe τ t u).pull (down (two_dvd v b)))
      (fun i w => modO _ (x i w)) := by
    rw [(S.low_spec τ fit).1]
    exact Frame.supply_lit ht hf hx
  have lo := hi.image
  refine World.supplies_pull.mpr ?_
  rw [World.supplies_bot]
  simp only [down_modO] at lo ⊢
  exact ⟨World.has_tap.mpr ⟨ht.map _, hf.map _⟩, lo⟩

/-! ## Gate supply -/

theorem supply [Profiles] {l r : ℝ} (c : 𝓞 K)
    (hx : L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x))
    (hy : L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 r) (τ⁻¹ • y))
    (fit : Fits H t u) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (gate : (t ≤ (1-a.η)/2 * (l+r) ∧ u ≤ (1-a.η)/2 * min l r) ∨
      ((v.resPrime.val : 𝓞 K) ∣ c ∧ u ≤ (1-a.η)/2 * (l+r))) :
    W.Supplies a.cut (S.probe τ t u) (fun i w => modO N ((c • (x*y)) i w)) := by
  refine S.supply_probe τ fit ?_ ?_ ?_
  · exact (((Ready.typed hx).mono a.left_le).mul
      ((Ready.typed hy).mono a.right_le)).map (fun _ z => c*z)
  · exact ((Ready.floor hx).mul (Ready.floor hy)).map (fun _ z => c*z)
  have hw (s : ℝ) (hs : 0 ≤ s) :
      (S.C.rect D s).Wants (freq v κ 0) D s := by rw [freq_zero]; exact S.C.wants hs
  rcases gate with gate | gate
  · refine Frame.supply_smul (S.stable τ t u) ?_ c
    exact World.supplies_sup.mpr
      ⟨S.ready.mul_one (Nat.zero_le _) hx hy hl hr (hw t (fit.1.trans fit.2.1)) gate.1,
       S.ready.mul_two (Nat.zero_le _) hx hy hl hr (hw u fit.1) gate.2⟩
  · refine Frame.supply_star ((S.ready.mul_one (Nat.zero_le _) hx hy hl hr
      (hw u fit.1) gate.2).mono ?_)
    exact (T.C.star_anti (S.stable τ t u) (by
      simpa using map_dvd P.of gate.1)).trans (S.wrap τ fit)

/-! ## Joint capacities -/

variable {s : Finset Gal(K/ℚ)} {d : ℝ}

omit [NeZero N] in
theorem cap_cool (fit : Fits H t u) (hd : 0 ≤ d) :
    ((S.mixed τ t u).cool d).cap = D.len * (max (t-d) 0 + max (u-d) 0) := by
  rw [mixed, cool_sup, layer, layer, T.jet_cool _ _ _ _ hd, T.jet_cool _ _ _ _ hd,
    T.cap_mixed _ (s := (0,_)) (Nat.zero_le _),
    S.C.area_cool le_rfl (fit.1.trans fit.2.1) fit.2.2 hd,
    S.C.area_cool le_rfl fit.1 (fit.2.1.trans fit.2.2) hd, mul_add]
  exact Strip.cool_mono (S.C.mono le_rfl fit.1 fit.2.1) hd

theorem cap_joint (t u : Gal(K/ℚ) → ℝ) (fit : ∀ τ ∈ s, Fits H (t τ) (u τ))
    (hd : 0 ≤ d) :
    ((s.sup (fun τ => S.probe τ (t τ) (u τ))).cool d).cap =
      D.len * ∑ τ ∈ s, (max (t τ - d) 0 + max (u τ - d) 0) := by
  have he : (s.sup fun τ => S.lowProbe τ (t τ) (u τ)).pull (down (two_dvd v b)) =
      (s.sup fun τ => S.mixed τ (t τ) (u τ)).pull T.lit := by
    rw [pull_finset_sup, pull_finset_sup]
    exact Finset.sup_congr rfl fun τ h => (S.low_spec τ (fit τ h)).1
  unfold probe
  rw [← pull_finset_sup, cool_pull, cap_pull _ _ (surj_down S.dvd),
    ← cap_pull _ _ (surj_down (two_dvd v b)),
    ← cool_pull, he, cool_pull, cool_finset_sup, T.cap_lit S.C.full,
    T.additive_slots ((discr_norm v).trans S.good) (Nat.zero_le _) (by decide : 1 ≤ 2)
      le_rfl (emb v) (fun _ => S.C.rect D H),
    Finset.mul_sum]
  · exact Finset.sum_congr rfl fun τ h => S.cap_cool τ (fit τ h) hd
  · exact fun τ h => (cool_le ..).trans (S.mixed_le τ (fit τ h))
  · exact fun _ _ _ _ h eq => False.elim (h (emb_inj v eq))
  · exact Finset.sup_le fun τ h => (cool_le ..).trans
      ((S.mixed_le τ (fit τ h)).trans (T.jet_le ..))

def pack [Profiles] (S : Taper T a D H N) : L.TaperPack a D H N where
  jet τ t u := (S.probe τ t u).raw
  floor _ _ _ _ _ _ := floor _
  ceil τ _ _ hu h ht := S.ceil_probe τ ⟨hu, h, ht⟩
  stable τ _ _ c hu h ht := by
    obtain ⟨c, rfl⟩ := modO_surjective c
    exact S.stable_probe τ ⟨hu, h, ht⟩ c
  unit τ _ _ c hc hu h ht := congrArg raw (S.unit_probe τ ⟨hu, h, ht⟩ c hc)
  supply τ _ _ _ _ c _ _ hx hy hu h ht hl hr gate :=
    S.supply τ c hx hy ⟨hu, h, ht⟩ hl hr gate
  joint hne t u _ fit hd := by
    rw [← raw_finset_sup hne, defect_up _ hd, S.cap_joint t u fit hd, scale_apply,
      Angle.mass_mid, mul_assoc]

end Taper

theorem taper [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    (a : Angle) (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
    (H : ℝ) (pos : 0 < H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
    (N : ℕ) [NeZero N] (dvd : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack a D H N) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, room, _, _⟩ := available av L hk (need κ D H) 0 0
  exact ⟨Taper.pack (T := T) ⟨h, ⟨hk, simple, pos.le, room⟩, low, dvd, hu⟩⟩

end OAI.NumberTheory.Beal.Jets
