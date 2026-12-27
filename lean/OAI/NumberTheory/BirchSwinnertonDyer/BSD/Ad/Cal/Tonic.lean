module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Rectangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.TailControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature

/-!
# Calibrating a geometric field

Here we work at one tile. We instantiate the external marker and use
recentering to supply the remaining analytic conditions of calibration
from geometric data on the sky.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open H.Row _root_.Filter Filter Topology World Door Sample Common.TruncPath Info

variable {L : Latch} {p : Tip L.U} {a : Arc p.base L.one}
    (b : Batch L p a) (T : Tile)

/-! ## External marker -/

abbrev Wires := b.I × Fin 2

abbrev Lo := Labels (fun _ : Wires b => T.B.lower 0)
abbrev Hi := Labels (fun _ : Wires b => T.B.upper 0)

lemma extSplit : Labels.Split (fun _ : Wires b => T.B)
    (fun _ => T.B.lower 0) (fun _ => T.B.upper 0) := fun _ => T.B.split 0

def extKey : T.mail b.I ≃ Lo b T × Hi b T := (extSplit b T).equiv

lemma hi_lo : (T.B.upper 0).lo = 0 := by
  rw [Tile.B,Band.upper_lo,band_lo,band_hi]
  omega

lemma hi_div (z : Hi b T) :
    ∃ x : T.mail b.I, Labels.extract (fun _ => T.B) (fun _ => T.B.upper 0) z =
      (2^(T.l*T.m) : ℕ) • x := by
  refine ⟨fun i => (z i).val, ?_⟩
  funext i
  change T.B.encode ((T.B.upper 0).decode (z i)) =
    (2^(T.l*T.m) : ℕ) • ((z i).val : T.B.Label)
  rw [nsmul_eq_mul,← Nat.cast_mul,← Int.cast_natCast,←Band.encode_mul]
  congr 1
  rw [Band.decode,hi_lo,zpow_zero,mul_one]
  rw [show T.B.lo = -↑(T.l*T.m) from rfl,zpow_neg,zpow_natCast]
  push_cast; field_simp

lemma high_moves (f : T.mail b.I →+ T.mail b.I)
    (h : ∀ x, (2^(T.l*T.m) : ℕ) • x ∈ f.range) (z : Hi b T) :
    ∃ y, ∀ x, (extKey b T (x + f y)).2 = (extKey b T x).2 + z := by
  obtain ⟨w,e⟩ := hi_div b T z
  obtain ⟨y,hy⟩ := h w
  exact ⟨y, fun x => by rw [hy,←e]; exact (extSplit b T).add_high x z⟩

/-- Squared marker size. -/
def shin := bits (Hi b T) / 4

lemma shin_nonneg : 0 ≤ shin b T := by
  unfold shin
  have := bits_nonneg (Hi b T)
  positivity

/-- Density bound depends only on batch and band limits. -/
def density (l h : ℕ) : ℝ := 1 + Nat.card b.I * 2 * (l + (h:ℝ))

lemma one_le_density (l h : ℕ) : 1 ≤ density b l h :=
  le_add_of_nonneg_right (by positivity)

abbrev threshold : ℝ := density b T.l T.h * T.r

lemma threshold_ge : T.r ≤ threshold b T :=
  le_mul_of_one_le_left T.r_pos.le (one_le_density ..)

lemma threshold_pos : 0 < threshold b T := T.r_pos.trans_le (threshold_ge ..)

lemma bits_le : bits (T.mail b.I) ≤ threshold b T :=
  T.log_mail_card_le.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) T.r_pos.le)

lemma shin_le : shin b T ≤ threshold b T := by
  unfold shin
  refine (div_le_self (bits_nonneg _) (by norm_num)).trans (le_trans ?_ (bits_le ..))
  rw [bits_congr (extKey b T),bits_prod]
  exact le_add_of_nonneg_left (bits_nonneg _)

variable (ω : Draw spine)

def flare (s : ℝ) : Note b T ω :=
  (T.world ω).focus (extKey b T) (s / 2)

lemma marker : Marker (flare b T ω) (shin b T) where
  zero := by simp [flare]
  law hs ht := by
    rw [flare,flare,dist_focus _ _ (by positivity) (by positivity),shin]
    ring

lemma controlled_flare {s : ℝ} (hs : 0 ≤ s) :
    (flare b T ω s).Controlled 0 (gaussCo * shin b T * s^2) := by
  unfold shin
  exact (controlled_focus _ _ (by positivity)).mono (by exact (by ring : _ = _).le)

variable {b T ω}

lemma controlled_mount (j : ℕ) {x : Bundle b T ω} {K : ℝ} (h : x.Controlled 0 K) :
    (mount j x).Controlled 0 K := by
  rw [←mount_zero (b:=b) (T:=T) (ω:=ω) j]
  exact h.air.ten_left _

lemma controlled_seat (j : ℕ) {x : Note b T ω} {K : ℝ} (h : x.Controlled 0 K) :
    (seat j 0 x).Controlled 0 K :=
  controlled_mount j (by rw [←Flight.ten_zero_zero (X:=T.mail b.I)]; exact h.ten_left _)

lemma flare_swap {j : ℕ} {σ C : ℝ} {A : DeskGate b T ω j}
    (h : LoopGate b T j σ C A.mat) (h₀ : A.Modest 0) :
    2 * dist (flare b T ω 1) 0 ^ 2 ≤
      dist ((seat j 0 (flare b T ω 1)).act A) (seat j 0 (flare b T ω 1)) ^ 2 :=
  (marker ..).swap h h₀ (fun _ hs => controlled_seat _ (controlled_flare _ _ _ hs))
    (fun f hf _ hs => focus_shear _ (by positivity) _ f (high_moves _ _ f hf))

/-! ## Geometric input -/

variable (b T ω)

abbrev Pitch := (T.world ω).Sky (T.mail b.I)

def halo : Pitch b T ω :=
  (extKey b T).symm ◂ₛ ((T.world ω).beacon _ 0 ⊗ₛ (T.world ω).beacon _ (1/2))

def cold : Pitch b T ω := (T.world ω).beacon _ 0

variable {b T ω}

def Pair.loop (P : Pair b T) (i : P.S ⊕ P.S) : b.J → Loop p.base :=
  Pi.mulSingle P.s (Sum.elim id id i).out

lemma Pair.turn_eq (P : Pair b T) (i : P.S ⊕ P.S) :
    P.turn i = deck b T (P.loop i) := rfl

def Pair.place (P : Pair b T) (u v : Position b) (i : P.S ⊕ P.S) : Position b :=
  P.loop i • Sum.elim (fun _ => u) (fun _ => v) i

/-- Conditions on a field, in D units. Independent of mode and probe. -/
structure Tonic (σ C ε : ℝ) (y : Position b → Pitch b T ω) : Prop where
  caps (z) : (y z).Caps 0 (1/2)
  moves (γ) (z) : y (γ • z) = deck b T γ ◂ₛ y z
  fee (P : Pair b T) {u v} : P.σ ≤ σ → P.Joins u v →
    W.j P.config (fun i => y (P.place u v i)) ≤ Nat.card P.S * (ε * T.r / T.k)
  size : dist (y (aux b)) (cold b T ω) ^ 2 ≤ shin b T + ε * T.r
  surrogate : ∃ x : Pitch b T ω, x.Caps 0 (1/2) ∧ dist x (halo b T ω) ≤ ε*T.w ∧
    ∀ f, Nib b C f →
      dist (writeShear T f ◂ₛ (y (aux b) ⊗ₛ x)) (y (aux b) ⊗ₛ x) ≤ ε*T.w

variable {σ C ε t : ℝ} {y : Position b → Pitch b T ω}

def tailBudget (D t : ℝ) := D + 2 * (4 * (gaussCo * (t^2*D)) + gaussCo * D)

lemma tailBudget_lower {D : ℝ} (h : 0 ≤ D) (t : ℝ) : D ≤ tailBudget D t :=
  le_add_of_nonneg_right (by have := gaussCo_nonneg; positivity)

lemma cold_caps (b : Batch L p a) (T : Tile) (ω : Draw spine) (ht : 0 ≤ t) :
    (cold b T ω).Caps 0 t := Sky.caps_beacon le_rfl ht

lemma cold_recenter (b : Batch L p a) (T : Tile) (ω : Draw spine) (ht : 0 ≤ t) :
    (cold b T ω).recenter t = 0 :=
  (Sky.recenter_beacon _ _ le_rfl ht).trans (breeze_zero ..)

lemma budget_controlled {x : Pitch b T ω} (h : x.Caps 0 t) (j : ℕ) :
    (seat j (x.recenter t) (flare b T ω 1)).Controlled 0
      (tailBudget (density b T.l T.h) t * T.r) := by
  have hc := (Sky.controlled_recenter h).ten (controlled_flare b T ω zero_le_one)
  rw [Flight.ten_zero_zero,one_pow,mul_one] at hc
  apply controlled_mount
  refine hc.mono ?_
  calc
    _ ≤ 2 * (4 * (gaussCo * (t^2*threshold b T)) + gaussCo * threshold b T) := by
      have := gaussCo_nonneg
      gcongr
      · exact bits_le ..
      · exact shin_le ..
    _ ≤ _ := by
      unfold threshold tailBudget
      linarith only [show 0 ≤ density b T.l T.h * T.r from (threshold_pos ..).le]

def slack (δ : ℝ) (j : ℕ) := δ * eta j / 8

variable {δ : ℝ} {j : ℕ}

lemma slack_pos (hd : 0 < δ) (j : ℕ) : 0 < slack δ j :=
  div_pos (mul_pos hd (eta_pos _)) (by norm_num)

lemma slack_eta (hd : 0 < δ) (j : ℕ) : slack δ j ≤ δ * eta j :=
  div_le_self (mul_pos hd (eta_pos _)).le (by norm_num)

lemma slack_le (hd : 0 < δ) (j : ℕ) : slack δ j ≤ δ / 8 :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_right hd.le (eta_le_one _)) (by norm_num)

lemma slack_le_self (hd : 0 < δ) (j : ℕ) : slack δ j ≤ δ :=
  (slack_le hd j).trans (by linarith)

def Focal (b : Batch L p a) (T : Tile) (t δ : ℝ) : Prop :=
  8*t*Nat.card (Wires b) ≤ δ/4 * T.w

lemma focal_eventually {s : ℕ → Tile} {u : Filter ℕ}
    (h : Tendsto (fun n => (s n).m) u atTop) (b : Batch L p a) (t : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in u, Focal b (s n) t δ :=
  ((Real.tendsto_sqrt_atTop.comp (Tile.tendsto_r h)).const_mul_atTop
    (by positivity : 0 < δ/4)).eventually_ge_atTop _

namespace Tonic

lemma caps_wide (h : Tonic σ C ε y) (ht : 1 ≤ t) (z : Position b) :
    (y z).Caps 0 t := (h.caps z).weaken le_rfl (by linarith)

lemma fit (h : Tonic σ C (slack δ j) y) (ht : 1 ≤ t) (hd : 0 < δ)
    (focal : Focal b T t δ) :
    Fit j σ C true δ (fun z => (y z).recenter t ⊗ₛ flare b T ω 1) := by
  have hm (γ) (z) :
      (y (γ • z)).recenter t ⊗ₛ flare b T ω 1 =
        solo (deck b T γ) ◂ₛ ((y z).recenter t ⊗ₛ flare b T ω 1) := by
    rw [h.moves,solo_ten]
    congr 1
    exact Sky.recenter_perm (stamp _ _ _) (h.caps_wide ht z)
  refine ⟨hm,?_,?_⟩
  · intro P u v hs huv
    let B z := (y z).recenter t ⊗ₛ flare b T ω 1
    have e : P.lr (B u) (B v) = fun i =>
        (y (P.place u v i)).recenter t ⊗ₛ flare b T ω 1 := by
      funext i
      rw [Pair.place,hm,Pair.lr,Pair.turn_eq]
      cases i <;> rfl
    rw [e,Flight.j_ten P.config _ (fun _ => flare b T ω 1),W.j_const,add_zero]
    refine le_trans (Sky.j_recenter _ (fun _ => h.caps_wide ht _))
      ((h.fee P hs huv).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (slack_eta hd j) T.r_pos.le)
      T.k_pos'.le
  · intro _ f hf
    obtain ⟨x,hx,h₁,h₂⟩ := h.surrogate
    let c := y (aux b)
    have hc : c.Caps 0 t := h.caps_wide ht _
    have hs : (1:ℝ)/2 ≤ t := by linarith
    replace hx := hx.weaken le_rfl hs
    have hdist : dist (x.recenter t) (flare b T ω 1) ≤ slack δ j * T.w + δ/4 * T.w :=
      le_trans (Sky.recenter_step (extSplit b T) (by norm_num) hs hx) (add_le_add h₁ focal)
    let e := shearAdd (send T.B.width (f.map (Int.castRingHom ℤ_[2])))
    let X := c.recenter t ⊗ₛ x.recenter t
    let Y := c.recenter t ⊗ₛ flare b T ω 1
    have fix : dist (e.toEquiv ◂ₛ X) X ≤ slack δ j * T.w := by
      unfold X
      rw [←Sky.recenter_ten hc hx, ←Sky.recenter_perm e (hc.ten hx)]
      exact (Sky.dist_recenter ((hc.ten hx).perm e) (hc.ten hx)).trans_le (h₂ f hf)
    refine (dist_triangle4 (e.toEquiv ◂ₛ Y) (e.toEquiv ◂ₛ X) X Y).trans ?_
    have close : dist X Y ≤ slack δ j * T.w + δ/4 * T.w := by
      rwa [Flight.dist_ten_left]
    rw [Flight.dist_perm,dist_comm Y]
    linarith only [fix,close,mul_le_mul_of_nonneg_right (slack_le hd j) T.w_pos.le,
      mul_pos hd T.w_pos]

lemma ready (h : Tonic σ C (slack δ j) y) (ht : 1 ≤ t)
    (hj : eta j ≤ δ) (focal : Focal b T t δ)
    {u v : Position b} (near : dist (y u) (y v) ≤ δ * T.w) :
    Ready (tailBudget (density b T.l T.h) t) j σ C δ (fun z => (y z).recenter t) u
      ((y v).recenter t) (flare b T ω 1) where
  eta_le := hj
  size := (marker ..).size.trans_le ((shin_le ..).trans (mul_le_mul_of_nonneg_right
    (tailBudget_lower (zero_le_one.trans (one_le_density ..)) _) T.r_pos.le))
  aux_size := by
    have ht0 := zero_le_one.trans ht
    rw [(marker ..).size, ←cold_recenter b T ω ht0,
      Sky.dist_recenter (h.caps_wide ht _) (cold_caps _ _ _ ht0)]
    exact h.size.trans (by
      gcongr
      · exact T.r_pos.le
      · exact slack_le_self ((eta_pos j).trans_le hj) j)
  short := (Sky.dist_recenter (h.caps_wide ht _) (h.caps_wide ht _)).trans_le near
  fit := h.fit ht ((eta_pos j).trans_le hj) focal
  mark := by
    simpa only [cold_recenter _ _ _ (zero_le_one.trans ht)] using
      budget_controlled (cold_caps b T ω (zero_le_one.trans ht)) j
  start := budget_controlled (h.caps_wide ht _) j
  stop := budget_controlled (h.caps_wide ht _) j
  swap _ := flare_swap

end Tonic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
