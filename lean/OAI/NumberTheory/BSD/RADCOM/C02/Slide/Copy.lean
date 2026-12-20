module
public import OAI.NumberTheory.BSD.RADCOM.C02.Slide.Setup
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxCopy
import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Content

/-!
# Copies at cone tariff

Axis profile outside cone, branch profile in window.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits NumberField MeasureTheory
open OAI.NumberTheory.RankCircuits.Momentum
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.BSD.RADCOM.CT.Slide
open Fan Dusk Rostrum

variable (a : Slide) (K : Type) [Field K] [NumberField K]

def factor :=
  OAI.NumberTheory.HeckeWeil.absDeg K * Real.log (2 * a.wide : ℕ) - a.m * a.band.ell

/-- Tariff I(G). -/
def tariff : Base →ₗ[ℝ] ℝ where
  toFun v := a.ap.content a.tilt v * a.factor K
  map_add' _ _ := by rw [Ap.content_add, add_mul]
  map_smul' _ _ := by rw [Ap.content_smul, mul_assoc]; rfl

lemma tariff_core : a.tariff K core = a.quota K := rfl

/-- Admissible displacement direction. -/
def Ahead (v : Base) : Prop := ∀ q ∈ a.cone, 0 ≤ ⟪v,q⟫

variable {a} in
lemma Ahead.smul {v} (h : a.Ahead v) {s : ℝ} (hs : 0 < s) : a.Ahead (s • v) := by
  intro q hq; rw [real_inner_smul_left]; exact mul_nonneg hs.le (h q hq)

variable (p : Nat.Primes)

/-- Region for axes depth. -/
def outskirts := a.shell p \ a.cone

lemma outskirts_licit (v) : Licit (arrow (a.outskirts p) v) :=
  Licit.of_int ((integrable_indicator_iff ((a.isShell p).meas.diff a.cone_meas)).mpr
    (((a.isShell p).inner_int v).mono_set Set.sdiff_subset))

private lemma residual (c m : ℝ) {v : Base} (h : a.Ahead v) {q} (hq : q ∈ a.shell p) :
    c * (⟪v,q⟫ - (arrow (a.outskirts p) v q)⁺)⁺ +
      m * (⟪v,q⟫ - (max (arrow (a.outskirts p) v q) (arrow a.window v q))⁺)⁺ =
    (c+m) * arrow a.cone v q - m * arrow a.window v q := by
  unfold arrow
  by_cases hc : q ∈ a.cone
  · have ho : q ∉ a.outskirts p := fun ho => ho.2 hc
    have h0 := h q hc
    rw [Set.indicator_of_mem hc, Set.indicator_of_notMem ho, posPart_zero, sub_zero,
        posPart_eq_self.mpr h0]
    by_cases hw : q ∈ a.window
    · rw [Set.indicator_of_mem hw, max_eq_right h0, posPart_eq_self.mpr h0,
        sub_self, posPart_zero]; ring
    · rw [Set.indicator_of_notMem hw, max_self, posPart_zero, sub_zero,
        posPart_eq_self.mpr h0]; ring
  · have ho : q ∈ a.outskirts p := ⟨hq,hc⟩
    have hw : q ∉ a.window := fun hw => hc hw.1
    rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hw, Set.indicator_of_mem ho]
    rw [posPart_eq_zero.mpr (sub_nonpos.mpr (le_posPart _)),
      posPart_eq_zero.mpr (sub_nonpos.mpr ((le_max_left ..).trans (le_posPart _)))]
    ring

private lemma cone_integral (v : Base) :
    (∫ q in a.shell p, arrow a.cone v q ∂Λ Base) =
      Real.log p.val * a.ap.content a.tilt v := by
  have e := (a.ap.wedge_shell_inner a.tilt a.lo_pos (a.lo_hi.trans (a.hi_le p))
    (S := a.shell p) rfl v).2
  rw [mul_div_cancel_right₀ _ a.lo_pos.ne'] at e
  rw [arrow, setIntegral_indicator a.cone_meas, Set.inter_comm]
  exact e

private lemma window_integral (v : Base) :
    (∫ q in a.shell p, arrow a.window v q ∂Λ Base) =
      a.band.ell * a.ap.content a.tilt v := by
  rw [arrow, setIntegral_indicator a.window_meas,
    Set.inter_eq_self_of_subset_right (a.window_sub p), ← log_ratio]
  exact (a.ap.wedge_band_inner a.tilt a.lo_pos a.lo_hi (B := a.zone) rfl v).2

lemma bill_eq {v : Base} (h : a.Ahead v) :
    bill p K (2*a.wide) a.m (a.shell p) v (arrow (a.outskirts p) v) (arrow a.window v)
      = a.tariff K v := by
  have i : ∀ {s : Set Base}, MeasurableSet s → IntegrableOn (arrow s v) (a.shell p) (Λ Base) :=
    fun hs => Integrable.indicator ((a.isShell p).inner_int v) hs
  let c := gamma p K (2*a.wide) a.m
  calc
    _ = ∫ q in a.shell p, (c + a.m) * arrow a.cone v q -
        a.m * arrow a.window v q ∂Λ Base :=
      setIntegral_congr_fun (a.isShell p).meas (fun _ hq => a.residual p c a.m h hq)
    _ = _ := by
      rw [integral_sub ((i a.cone_meas).const_mul _) ((i a.window_meas).const_mul _),
        integral_const_mul, integral_const_mul, cone_integral, window_integral]
      change _ = a.ap.content a.tilt v * (Module.finrank ℚ K * Real.log (2*a.wide : ℕ) -
        a.m * a.band.ell)
      unfold c
      rw [gamma, sub_add_cancel, ← mul_assoc, div_mul_cancel₀ _ (W.log_pos p).ne']
      ring

/-! ### Free demands, at fixed purse -/

variable {a K p} {S : Scene} {α : Type}

def Has (V : Haze S p α) (t : Ledger S p α) : Prop := Free (haze t) V

namespace Has
variable {V : Haze S p α} {t u : Ledger S p α}

lemma add (h : Has V t) (k : Has V u) : Has V (t+u) := by
  rw [Has, map_add]
  exact Free.add h k

lemma mono (h : Has V t) (hu : u ≤ t) : Has V u :=
  Free.weaken h (haze_mono hu)

lemma more (h : Has V t) (W) : Has (V + W) t :=
  Free.more h W

lemma last (V : Haze S p α) (t) [Token t] : Has (V + haze t) t := by
  rw [add_comm]; exact (free_refl (haze t)).more V

lemma left (h : Has V (t+u)) [Token u] : Has V t :=
  h.mono (le_add_of_nonneg_right (token_nn _))

lemma right (h : Has V (t+u)) [Token t] : Has V u :=
  h.mono (le_add_of_nonneg_left (token_nn _))

end Has

/-- Stamp at base site w. -/
abbrev post (D : Deck) (p : Nat.Primes) (w : Base) (x : α → 𝓞 K) :=
  stamp D.S p (D.a.site w) x

/-- Ready for copy by v. -/
structure Stock (a : Slide) (D : Deck) (σ : K →+* Cp p) (V : Haze D.S p α) (w : Base)
    (x : α → 𝓞 K) (v : Base) : Prop where
  ax (k : ℕ) : Has V (axes D.frm p w x k (arrow (a.outskirts p) v))
  br : Has V (branch D.frm σ w x a.m (arrow a.window v))

variable {D : Deck} {σ : K →+* Cp p} {V : Haze D.S p α} {w v : Base} {x y : α → 𝓞 K}
variable {state : Clock → Ledger D.S p α}

lemma Stock.more (h : a.Stock D σ V w x v) (W) : a.Stock D σ (V+W) w x v :=
  ⟨fun k => (h.ax k).more W, h.br.more W⟩

lemma stock_paid (hy : Paid D σ a.m a.cone a.zone state y) (v) :
    a.Stock D σ (blur state) 0 y v where
  ax k := by
    refine haze_free (hy.axes k (a.outskirts_licit p v) (.of_forall fun q hq => ?_))
    have h : q ∈ a.outskirts p := by
      by_contra hn
      rw [arrow, Set.indicator_of_notMem hn] at hq
      exact lt_irrefl _ hq
    exact h.2
  br := by
    refine haze_free (hy.branch (a.window_licit v) (.of_forall fun q hq _ => ?_))
    have h : q ∈ a.window := by
      by_contra hn
      rw [arrow, Set.indicator_of_notMem hn] at hq
      exact lt_irrefl _ hq
    exact h.2

lemma Has.purchase {t u : Ledger S p α} {V : Haze S p α}
    (h : Has V t) {c : ℝ} (le : u ≤ t + cash c) :
    V + haze u ≤ V + cash c := by
  have g := haze_mono le
  rw [map_add, haze_cash] at g
  exact (add_le_add le_rfl g).trans (by
    rw [← add_assoc]
    exact add_le_add (show V + haze t ≤ V from h) le_rfl)

namespace Stock

variable [Finite α] [Nonempty α] [IsGalois ℚ K]

section
variable [DigitAPI] [BranchAPI]

lemma add (h : a.Stock D σ V w x v) (k : a.Stock D σ V w y v) :
    a.Stock D σ V w (x+y) v where
  ax n := ((h.ax n).add (k.ax n)).mono
    (axes_add D.frm p w x y n (a.outskirts_licit p v))
  br := (h.br.add k.br).mono ((branchLaw D.frm σ).add w x y a.m (a.window_licit v))

lemma transfer (h : a.Stock D σ V 0 x (v+w)) (hx : Has V (post D p w x)) :
    a.Stock D σ V w x v := by
  have r (U : Set Base) :
      ∀ᵐ q ∂Λ Base, arrow U v q ≤ ((arrow U (v+w) q)⁺ - ⟪w-0,q⟫)⁺ := by
    refine .of_forall fun q => ?_
    by_cases hu : q ∈ U
    · rw [arrow, arrow, Set.indicator_of_mem hu, Set.indicator_of_mem hu, sub_zero,
        inner_add_left]
      exact (le_sub_iff_add_le.mpr (le_posPart _)).trans (le_posPart _)
    · rw [arrow, Set.indicator_of_notMem hu]; exact posPart_nonneg _
  exact ⟨fun k => ((h.ax k).add hx).mono (axes_move D.frm p 0 w x k
      (a.outskirts_licit p _) (a.outskirts_licit p _) (r _)),
    (h.br.add hx).mono ((branchLaw D.frm σ).move 0 w x a.m
      (a.window_licit _) (a.window_licit _) (r _))⟩

end

/-- From stock one can acquire a fresh copy, keeping the whole purse. -/
lemma copy [BoxCopyAPI] (h : a.Stock D σ V w x v)
    (ha : a.Valid) (dvd : p.val ^ a.m ∣ a.side) (hv : a.Ahead v)
    (hx : Fits (2 * a.wide) x) (w') (ew : w' - w = v) :
    V + haze (post D p w' x) ≤ V + cash (a.tariff K v) := by
  apply cash_close
  intro b hb
  have hd : p.val ^ a.m ∣ 2 * a.wide :=
    dvd_mul_of_dvd_right (dvd.trans ha.dvd) _
  obtain ⟨k, hk⟩ := boxCopy D.frm σ hd (a.isShell p) w w'
    (a.outskirts_licit p v) (a.window_licit v) (sub_pos.mpr hb)
  apply ((h.ax k).add h.br).purchase
  have g := hk x hx
  rw [ew, a.bill_eq K p hv, add_sub_cancel] at g
  exact g
end Stock
end OAI.NumberTheory.BSD.RADCOM.CT.Slide
