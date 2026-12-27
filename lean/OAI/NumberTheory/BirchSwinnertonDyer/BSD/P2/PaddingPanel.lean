module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Padder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Upper

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

namespace Padder

variable {a b C : ℝ} (W : Padder a b C)

lemma atLevel {F : Level} {p : Seam} (hp : p.AtLevel F) (T E h) :
    (W.run p T E h).AtLevel F :=
  Profile.factors_signal_iff.mp (fun _ _ he => W.fiber p T E h (hp.factors_signal he))

lemma decayNorm_bound (F : Level) : ∃ k : ℕ, ∀ j : ℕ, ∃ M > 0,
    ∀ (p : Seam), p.AtLevel F → ∀ T E h,
      (W.run p T E h).decayNorm b j ≤
        M * exp ((a + |b|) * |T|) * p.decayNorm a (j+k) := by
  obtain ⟨k, hk⟩ := W.bound F
  refine ⟨k, fun j => ?_⟩
  obtain ⟨M, hM, hbk⟩ := hk j
  refine ⟨M, hM, fun p hp T E h => ?_⟩
  let z : TimeAxis := ⟨-T, 1⟩
  have hu := ((W.decay p T E h).U z).norm_U z⁻¹ j
  rw [Profile.U_U, mul_inv_cancel, Profile.U_one] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (hbk p hp T E h) (exp_nonneg _)).trans ?_)
  rw [TimeType.inv_t, neg_neg, add_mul, exp_add]
  exact le_of_eq (by ring)

lemma mass_bound (hb : 1 / 2 < b) (F : Level) :
    ∃ k : ℕ, ∃ M > 0, ∀ (p : Seam), p.AtLevel F → ∀ T E h,
      (W.run p T E h).mu ≤ M * exp (a * |T| - T / 2) * p.decayNorm a k ∧
      (W.run p T E h).nu ≤ M * exp (a * |T| + T / 2) * p.decayNorm a k := by
  obtain ⟨k, hk⟩ := W.bound F
  obtain ⟨M, hM, hb0⟩ := hk 0
  have hc : 0 < 2 / (b - 1 / 2) := div_pos (by norm_num) (sub_pos.mpr hb)
  refine ⟨0 + k, _, mul_pos hc hM, fun p hp T E h => ?_⟩
  have hd := (W.decay p T E h).U ⟨-T,1⟩
  constructor
  · apply le_of_mul_le_mul_left _ (exp_pos (- -T / 2))
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hb0 p hp T E h) hc.le).trans ?_)
    · simpa using (le_abs_self _).trans (hd.abs_mu_le hb)
    · exact le_of_eq (by rw [neg_neg, exp_sub]; field_simp)
  · apply le_of_mul_le_mul_left _ (exp_pos (-T / 2))
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hb0 p hp T E h) hc.le).trans ?_)
    · simpa using (le_abs_self _).trans (hd.abs_nu_le hb)
    · exact le_of_eq (by rw [neg_div, exp_neg, exp_add]; field_simp)

variable {I : Type} {u : I → ℝ} {p : I → Seam} {T : I → ℝ}

lemma ctrlDecay (hp : Seam.CtrlDecay u p a) (hl : ∃ F, ∀ i, (p i).AtLevel F)
    (hT : Lin u T) (E : I → Set ℝ) (h : ∀ i, P1.Room (E i) (T i) C) :
    Seam.CtrlDecay u (fun i => W.run (p i) (T i) (E i) (h i)) b where
  decay i := W.decay ..
  norm j := by
    obtain ⟨F, hF⟩ := hl
    obtain ⟨k, hk⟩ := W.decayNorm_bound F
    obtain ⟨M, _, hM⟩ := hk j
    exact Seam.expLin_norm_of_le (((ExpLin.const u M).mul
      (hT.abs.const_mul (a + |b|)).exp).mul (hp.norm (j+k)))
      (fun i => hM _ (hF i) _ _ _)

lemma controlled (hb : 1 / 2 < b) (hp : Seam.CtrlDecay u p a)
    (hl : ∃ F, ∀ i, (p i).AtLevel F) (hT : Lin u T)
    (E : I → Set ℝ) (h : ∀ i, P1.Room (E i) (T i) C) :
    Controlled u (fun i => W.run (p i) (T i) (E i) (h i)) := by
  refine ⟨?_, _, hb, W.ctrlDecay hp hl hT E h⟩
  obtain ⟨F,hF⟩ := hl
  exact ⟨F, fun i => W.atLevel (hF i) _ _ _⟩

end Padder

namespace Seam

open P1.Room

def panelPadder : Padder (1 / 4) 2 (bankConst 3) :=
  (nonempty_padder (by norm_num) (by norm_num) (by norm_num) (bankConst_ge 3)).some

/--
Effective replacement with the same packet, near the half-line based at time `T`.
* If `u = true`, support time is **upper** bounded by T-1.
  If `u = false`, support time is lower bounded by T+1.
* Support avoids the interval of radius |T|/2 about zero.
* Distinct panels `i` at the same `T` have support separated by ≥1 in time.

For large positive T, μ mass is small; for T very negative, ν mass is small.
-/
def panel (p : Seam) (T : ℝ) (i : Fin 3) (u : Bool) : Seam :=
  panelPadder.run p T _ (room_bank T i u)

variable (p : Seam) (T : ℝ) (i : Fin 3) (u : Bool)

lemma panel_nonneg : 0 ≤ p.panel T i u := panelPadder.nonneg _ _ _ _

lemma panel_nulls : p.panel T i u - p ∈ nulls Seam := panelPadder.packet ..

lemma panel_decay : (p.panel T i u).HasDecay 2 := panelPadder.decay ..

lemma panel_zero_of_nulls (hp : p ∈ nulls Seam) : p.panel T i u = 0 :=
  panelPadder.of_null _ _ _ _ hp

@[simp] lemma zero_panel : panel 0 T i u = 0 :=
  panel_zero_of_nulls _ _ _ _ (nulls Seam).zero_mem

variable {p}

/-- Preserves any level. -/
lemma panel_atLevel {F : Level} (hp : p.AtLevel F) (T i u) : (p.panel T i u).AtLevel F :=
  panelPadder.atLevel hp ..

variable {T i u} {z : TimeAxis}

lemma panel_support (h : p.panel T i u z ≠ 0) : z.t ∈ bank T i u :=
  panelPadder.support _ _ _ _ _ h

lemma panel_above (h : p.panel T i false z ≠ 0) : T + 1 ≤ z.t :=
  (bank_near (panel_support h)).1

lemma panel_below (h : p.panel T i true z ≠ 0) : z.t ≤ T - 1 :=
  (bank_near (panel_support h)).1

lemma panel_far (h : p.panel T i u z ≠ 0) : |T| / 2 + 1 ≤ |z.t| :=
  (bank_near (panel_support h)).2

lemma panel_sep {q : Seam} {j : Fin 3} {v : Bool} {w : TimeAxis} (hne : i ≠ j)
    (hp : p.panel T i u z ≠ 0) (hq : q.panel T j v w ≠ 0) : 1 ≤ |z.t - w.t| :=
  bank_sep hne (panel_support hp) (panel_support hq)

lemma panel_apart {q : Seam} {j : Fin 3} {v : Bool} (hne : i ≠ j) :
    apart (p.panel T i u) (q.panel T j v) := by
  intro z
  by_contra! h
  have := panel_sep hne h.1 h.2
  norm_num at this

lemma panel_mass (F : Level) :
    ∃ k : ℕ, ∃ M > 0, ∀ (p : Seam), p.AtLevel F → ∀ T i u,
      (p.panel T i u).mu ≤ M * exp (|T|/4 - T/2) * p.decayNorm (1/4) k ∧
      (p.panel T i u).nu ≤ M * exp (|T|/4 + T/2) * p.decayNorm (1/4) k := by
  obtain ⟨k, _, h, b⟩ := panelPadder.mass_bound (by norm_num) F
  refine ⟨k, _, h, fun p hp T i u => ?_⟩
  rw [show |T|/4 = 1/4 * |T| by ring]
  exact b p hp T _ (room_bank T i u)

lemma panel_norm_bound (F : Level) : ∃ k : ℕ, ∀ j : ℕ, ∃ M > 0,
    ∀ (p : Seam), p.AtLevel F → ∀ T i u,
      (p.panel T i u).decayNorm 2 j ≤
        M * exp (9/4 * |T|) * p.decayNorm (1/4) (j+k) := by
  obtain ⟨k, h⟩ := panelPadder.decayNorm_bound F
  refine ⟨k, fun j => ?_⟩
  obtain ⟨M, hM, b⟩ := h j
  refine ⟨M, hM, fun p hp T i u => ?_⟩
  rw [show (9:ℝ)/4 = 1/4 + |2| by norm_num]
  exact b p hp T _ (room_bank T i u)

end Seam

variable {I : Type} {u : I → ℝ} {p q : I → Seam} {T : I → ℝ}

namespace Seam

/-- A weaker form of controlledness using decay only at rate 1/4. -/
structure WeakCtrl (u : I → ℝ) (p : I → Seam) : Prop where
  level : ∃ F, ∀ i, (p i).AtLevel F
  decay : CtrlDecay u p (1/4)

namespace WeakCtrl

lemma neg (hp : WeakCtrl u p) : WeakCtrl u (fun i => -p i) :=
  ⟨hp.level.imp fun _ h i => (h i).neg, hp.decay.neg⟩

lemma add (hp : WeakCtrl u p) (hq : WeakCtrl u q) :
    WeakCtrl u (fun i => p i + q i) := by
  obtain ⟨F,hF⟩ := hp.level
  obtain ⟨K,hK⟩ := hq.level
  exact ⟨⟨F ⊔ K, fun i => ((hF i).mono le_sup_left).add ((hK i).mono le_sup_right)⟩,
    hp.decay.add hq.decay⟩

lemma sub (hp : WeakCtrl u p) (hq : WeakCtrl u q) :
    WeakCtrl u (fun i => p i - q i) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

lemma smul (hp : WeakCtrl u p) {c : I → ℝ} (hc : ExpLin u c) :
    WeakCtrl u (fun i => c i • p i) :=
  ⟨hp.level.imp fun _ h i => (h i).smul _, hp.decay.smul hc⟩

lemma transpose (hp : WeakCtrl u p) :
    WeakCtrl u (fun i => (p i).transpose) :=
  ⟨hp.level.imp fun _ h i => (h i).transpose, hp.decay.transpose⟩

lemma rev (hp : WeakCtrl u p) : WeakCtrl u (fun i => rev (p i)) := hp.transpose

lemma panel (hp : WeakCtrl u p) (hT : Lin u T) (j : I → Fin 3) (v : I → Bool) :
    Controlled u (fun i => (p i).panel (T i) (j i) (v i)) :=
  panelPadder.controlled (by norm_num) hp.decay hp.level hT _
    (fun i => P1.Room.room_bank (T i) (j i) (v i))

end WeakCtrl
end Seam

namespace Controlled

lemma weakCtrl (hp : Controlled u p) : Seam.WeakCtrl u p :=
  ⟨hp.seam_level, hp.seam_decay_of_le (by norm_num)⟩

end Controlled
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
