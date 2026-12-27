module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Zoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.PlateauNu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Guide

/-! Tapered approximation at unit scales; supports, mass, sticker price transfer, and propagation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open SharedCat P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

open Haul

structure Band where
  l : ℝ
  r : ℝ
  pos : 0 < l
  wide : l + 0.1 ≤ r
  cap : r ≤ 1.2

structure Taper where
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ 0.001

namespace Band
variable (F : Band) (τ : Taper)

lemma lt : F.l < F.r := by linarith [F.wide]
lemma rpos : 0 < F.r := F.pos.trans F.lt

def rim : ℝ := F.r / (1 + τ.ε)
lemma dock : F.r - 2 * τ.ε ≤ F.rim τ ∧ F.rim τ ≤ F.r := by
  have hτ := τ.pos
  rw [rim, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · nlinarith [F.cap]
  · exact le_mul_of_one_le_right F.rpos.le (by linarith)

def a : ℝ := F.l + τ.ε
def b : ℝ := F.l + 2 * τ.ε
def c : ℝ := F.rim τ - 2 * τ.ε
def d : ℝ := F.rim τ - τ.ε
lemma la : F.l < F.a τ := lt_add_of_pos_right _ τ.pos
lemma ab : F.a τ < F.b τ := by unfold a b; linarith [τ.pos]
lemma bc : F.b τ < F.c τ := by unfold b c; linarith [(F.dock τ).1, F.wide, τ.small]
lemma cd : F.c τ < F.d τ := by unfold c d; linarith [τ.pos]
lemma dr : F.d τ < F.r := (sub_lt_self _ τ.pos).trans_le (F.dock τ).2
lemma ad : F.a τ < F.d τ := (F.ab τ).trans ((F.bc τ).trans (F.cd τ))
lemma apos : 0 < F.a τ := F.pos.trans (F.la τ)
lemma bpos : 0 < F.b τ := (F.apos τ).trans (F.ab τ)
lemma cpos : 0 < F.c τ := (F.bpos τ).trans (F.bc τ)
lemma dpos : 0 < F.d τ := (F.apos τ).trans (F.ad τ)

def spread : Seam :=
  Seam.plateau (log (F.a τ)) (log (F.b τ)) (log (F.c τ)) (log (F.d τ))

lemma spread_nonneg : 0 ≤ F.spread τ := Seam.plateau_nonneg _ _ _ _
lemma spread_le (s) : F.spread τ s ≤ 1 := Seam.plateau_le_one ..

lemma spread_x :
    F.r - F.l - 6 * τ.ε ≤ mass (rev (F.spread τ)) ∧
      mass (rev (F.spread τ)) ≤ F.r - F.l := by
  rw [spread, Seam.mass_rev]
  constructor
  · apply le_trans _ (Seam.le_plateau_nu (log_lt_log (F.apos τ) (F.ab τ))
      (log_lt_log (F.cpos τ) (F.cd τ)))
    rw [exp_log (F.cpos τ), exp_log (F.bpos τ)]
    unfold c b
    linarith [(F.dock τ).1]
  · apply le_trans (Seam.plateau_nu_le (log_le_log (F.apos τ) (F.ad τ).le) ..)
    rw [exp_log (F.dpos τ), exp_log (F.apos τ)]
    exact sub_le_sub (F.dr τ).le (F.la τ).le

lemma thin (z x z' : ℝ) (h : z' ≤ z + log (1 + τ.ε)) :
    Leg.Thin (zoom z x (F.spread τ)) z z' (x + log F.l) (x + log F.r) := by
  rintro y ⟨l,r⟩ s hs
  obtain ⟨lo,hi⟩ := Seam.plateau_support (zoom_pos.mp hs).ne'
  dsimp at lo hi
  constructor
  · rw [zoom_apply]
    exact (mul_le_of_le_one_right (exp_pos _).le (F.spread_le τ _)).trans
      (exp_le_exp.mpr l)
  constructor
  · linarith [log_lt_log F.pos (F.la τ)]
  · have hd := log_lt_log (F.dpos τ)
      (show F.d τ < F.rim τ from sub_lt_self _ τ.pos)
    have hε := τ.pos
    rw [rim, log_div F.rpos.ne' (by positivity)] at hd
    linarith

private lemma log_gap {x y : ℝ} (hx : 0 < x) (hy : y ≤ 2) (h : τ.ε ≤ y - x) :
    τ.ε/2 ≤ log y - log x := by
  have e := τ.pos
  have hy' : 0 < y := by linarith
  have w := log_le_sub_one_of_pos (div_pos hx hy')
  rw [log_div hx.ne' hy'.ne'] at w
  have h : x/y ≤ 1 - τ.ε/2 := by rw [div_le_iff₀ hy']; nlinarith
  linarith

lemma heart {s} (h : F.spread τ s ≠ 0) :
    log F.l + τ.ε/2 < s.t ∧ s.t < log F.r - τ.ε/2 := by
  obtain ⟨l,r⟩ := Seam.plateau_support h
  constructor
  · have wd := (F.ad τ).trans (F.dr τ)
    linarith [log_gap (y := F.a τ) τ F.pos (by linarith [F.cap]) (by simp [a])]
  · linarith [log_gap (y := F.r) τ (F.dpos τ) (by linarith [F.cap])
      (by unfold d; linarith [(F.dock τ).2])]

variable {α : Type} {u : α → ℝ}

lemma controlled {τ : α → Taper} (h : ExpLin u fun i => (τ i).ε⁻¹) :
    Controlled u fun i => F.spread (τ i) := by
  have ends {g : α → ℝ} (lo : ∀ i, F.l < g i) (hi : ∀ i, g i < F.r) :
      Lin u fun i => log (g i) := by
    apply (Lin.const _ (max (-(log F.l)) (log F.r))).of_le'
    intro i
    exact abs_le'.mpr
      ⟨le_max_of_le_right (log_lt_log (F.pos.trans (lo i)) (hi i)).le,
       le_max_of_le_left (neg_le_neg (log_lt_log F.pos (lo i)).le)⟩
  have gap {x y : α → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, y i < F.r)
      (d : ∀ i, (τ i).ε ≤ y i - x i) :
      ExpLin u fun i => (log (y i) - log (x i))⁻¹ := by
    apply ((ExpLin.const _ 2).mul h).of_le'
    intro i
    have p := half_pos (τ i).pos
    have g := log_gap (τ i) (hx i) (show y i ≤ 2 by linarith [hy i, F.cap]) (d i)
    rw [abs_of_pos (inv_pos.mpr (p.trans_le g)), ← div_eq_mul_inv, ← inv_div]
    exact inv_anti₀ p g
  apply Seam.controlled_plateau (ends (fun i => F.la _) (fun i => (F.ad _).trans (F.dr _)))
    (ends (fun i => (F.la _).trans (F.ad _)) (fun i => F.dr _))
  · exact gap (fun i => F.apos _) (fun i => (F.bc _).trans ((F.cd _).trans (F.dr _)))
      (fun i => by unfold b a; linarith)
  · exact gap (fun i => F.cpos _) (fun i => F.dr _) (fun i => by unfold d c; linarith)

end Band

variable {α : Type} {u z x : α → ℝ}

/-- Uniform compact majorant, before zooming. -/
structure Glaze (p : α → Seam) : Prop where
  nonneg i : 0 ≤ p i
  major : ∃ q : Seam, 0 ≤ q ∧ q.Compact ∧ ∀ i, p i ≤ q

namespace Glaze
variable {p q : α → Seam}

lemma zero : Glaze (fun _ : α => 0) :=
  ⟨fun _ => le_rfl, 0, le_rfl, .zero, fun _ => le_rfl⟩

lemma add (h : Glaze p) (k : Glaze q) : Glaze (fun i => p i + q i) where
  nonneg i := add_nonneg (h.nonneg i) (k.nonneg i)
  major := by
    obtain ⟨_, hp, cp, p⟩ := h.major
    obtain ⟨_, hq, cq, q⟩ := k.major
    exact ⟨_, add_nonneg hp hq, cp.add cq, fun _ => add_le_add (p _) (q _)⟩

lemma spread (F : Band) (τ : α → Taper) : Glaze (fun i => F.spread (τ i)) := by
  refine ⟨fun _ => F.spread_nonneg _, Seam.plateau (log F.l - 1) (log F.l)
    (log F.r) (log F.r + 1), Seam.plateau_nonneg _ _ _ _, Seam.plateau_compact _ _ _ _, ?_⟩
  intro i s
  by_cases h : F.spread (τ i) s = 0
  · exact h.le.trans (Seam.plateau_nonneg _ _ _ _ _)
  obtain ⟨l,r⟩ := F.heart _ h
  have e := (τ i).pos
  rw [Seam.plateau_one (by linarith) (by linarith) (by constructor <;> linarith)]
  exact F.spread_le _ _

lemma short (h : Glaze p) (u : α → ℝ) : Seam.Short u p := by
  obtain ⟨q, -, ⟨C, hc⟩, g⟩ := h.major
  exact ⟨_, Lin.const u C, fun i s ne => hc _ (lt_of_lt_of_le
    (lt_of_le_of_ne (h.nonneg i s) (Ne.symm ne)) (g i s)).ne'⟩

lemma mass_le (h : Glaze p) {z : α → ℝ} {D : ℝ} (hz : ∀ i, exp (z i) ≤ D)
    (x : α → ℝ) : ∃ C, ∀ i, mass (zoom (z i) (x i) (p i)) ≤ C := by
  obtain ⟨q, hq, -, g⟩ := h.major
  refine ⟨D * mass q, fun i => ?_⟩
  rw [mass_zoom]
  exact mul_le_mul (hz i) (mass.monotone' (g i))
    (map_nonneg _ (h.nonneg _)) ((exp_pos _).le.trans (hz i))

/-- Propagation from x-pin of duration r at unit scale. -/
lemma guard (h : Glaze p) {D : ℝ} (hD : 0 ≤ D) (hz : ∀ i, exp (z i) ≤ D)
    (x : α → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ s, 0 ≤ s ∧ ∀ i, Short.Guard (rev (zoom (z i) (x i) (p i))) (r * exp (x i)) s := by
  obtain ⟨q, hq, cq, g⟩ := h.major
  obtain ⟨T, C, k⟩ := Lid.of_compact (map_nonneg rev hq) cq.transpose
  have := k.pos
  refine ⟨exp T * D * (r + 2*C), by positivity, fun i => ?_⟩
  have gd := k.zoom_guard (x i) (z i) (.infinite ratInf)
    (mul_nonneg hr (exp_pos (x i)).le)
  simp at gd
  rw [show exp (T+(z i - x i)) * (r * exp (x i) + 2 * (exp (x i) * C)) =
      exp T * exp (z i) * (r+2*C) by
        rw [exp_add, exp_sub]
        field_simp] at gd
  rw [← zoom_rev]
  have hs : exp T * exp (z i) * (r+2*C) ≤ exp T * D * (r+2*C) := by
    gcongr; exact hz _
  refine Short.Guard.mono (gd.weaken ((Rx.ofSeam_le_ofSeam ..).mpr ?_) le_rfl) hs
  exact (zoom ..).monotone' (rev.monotone' (g i))

end Glaze

variable {n : α → ℝ}

def roast (hn : Lin u n) (hz : Lin u z) (hx : Lin u x) :
    Ctrl n Seam →+o Ctrl u Seam where
  toFun p := ⟨fun i => zoom (z i) (x i) (p i),
    ((p.controlled.mono hn).seam_right (hx.sub hz)).seam_smul hz.exp⟩
  map_zero' := Ctrl.ext (funext fun _ => map_zero _)
  map_add' _ _ := Ctrl.ext (funext fun _ => map_add ..)
  monotone' _ _ h i := (zoom ..).monotone' (h i)

lemma roast_short (hn : Lin u n) (hz : Lin u z) (hx : Lin u x) {p : Ctrl n Seam}
    (h : Glaze p) : edge (roast hn hz hx p) :=
  ((h.short u).right (hx.sub hz)).smul _

lemma roast_allowance (hn : Lin u n) (hz : Lin u z) (hx : Lin u x)
    {D : ℝ} (cap : ∀ i, exp (z i) ≤ D)
    {p : Ctrl n Seam} {a b : Ctrl n ℝ} {ρ : ℝ}
    (h : Allowance p a b) (ha : Lin n a) (hb : ∀ i, b i ≤ ρ) :
    ∃ c d, Allowance (roast hn hz hx p) c d ∧ Lin n c ∧ ∀ i, d i ≤ ρ * exp (x i) := by
  rcases h with ⟨t,g,l,r⟩
  refine ⟨_, _, ⟨_, g.map _ (fun _ hp i => zoom_null _ _ (hp i))
    (fun _ _ hp i => zoom_apart _ _ (hp i)), rfl, rfl⟩, ?_, ?_⟩ <;> rw [SwitchPair.map_total]
  · apply (ha.abs.const_mul D).of_le'
    intro i
    rw [← l]
    change |mass (zoom _ _ _)| ≤ _
    rw [mass_zoom, abs_mul, abs_exp]
    exact mul_le_mul_of_nonneg_right (cap i) (abs_nonneg _)
  · intro i
    change mass (rev (zoom _ _ _)) ≤ _
    rw [← zoom_rev, mass_zoom, mul_comm ρ]
    rw [← r] at hb
    exact mul_le_mul_of_nonneg_left (hb i) (exp_pos _).le

namespace Band

/-- Unit z-scale price for seam contact. -/
def tariff (w : ℝ) (τ : Taper) := 2 * (w + log (1 + 2 * w / τ.ε))
lemma tariff_nonneg {w : ℝ} (hw : 0 ≤ w) (τ : Taper) : 0 ≤ tariff w τ := by
  have := τ.pos
  unfold tariff
  exact mul_nonneg (by norm_num) (add_nonneg hw (log_nonneg (by bound)))

lemma tariff_lin {w : ℝ} (hw : 0 ≤ w) {τ : α → Taper}
    (h : ExpLin u fun i => (τ i).ε⁻¹) : Lin u fun i => tariff w (τ i) := by
  unfold tariff
  apply Lin.const_mul
  apply (Lin.const _ _).add
  refine ((ExpLin.const _ (2*w)).mul h).ell.congr ?_
  intro i
  have := (τ i).pos
  rw [ell, abs_of_nonneg (by positivity), div_eq_mul_inv]

def flip (F : Band) (τ : Taper) (z x : ℝ) : Seam :=
  rev (zoom z x (F.spread τ))

private lemma flipped (F : Band) (τ : Taper) (z x : ℝ) (s : TimeAxis) :
    s.R * F.flip τ z x s ≤ exp z ∧ (0 < F.flip τ z x s →
      z-x-log F.r + τ.ε/2 < s.t ∧ s.t < z-x-log F.l - τ.ε/2) := by
  have e : F.flip τ z x s = s.R⁻¹ * zoom z x (F.spread τ) s⁻¹ :=
    Profile.transpose_apply _ _
  rw [e]
  constructor
  · rw [mul_inv_cancel_left₀ (TimeType.R_ne_zero _), zoom_apply]
    exact mul_le_of_le_one_right (exp_pos _).le (F.spread_le τ _)
  rw [mul_pos_iff_of_pos_left (inv_pos.mpr (TimeType.R_pos _)), zoom_pos]
  intro h
  obtain ⟨l,r⟩ := F.heart τ h.ne'
  dsimp at l r
  constructor <;> linarith

/-- Local stamp: no finite charges at diameter below log 2. -/
private lemma bill {p q : Seam} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {a b Y δ : ℝ} (loc : ∀ s, 0 < (p+q) s → s.t ∈ Set.Icc a b)
    (ab : a ≤ b) (dia : b-a < log 2)
    (d : 0 < δ) (gap : ∀ s t, 0 < p s → 0 < q t → δ ≤ s.t - t.t)
    (hY : 0 ≤ Y) (cap : ∀ s : TimeAxis, s.R * (p+q) s ≤ Y) :
    apart p q ∧ costEdges p q ((Y * (b - a + log (1 + 2 * (b - a) / δ))) • Pole.H) := by
  constructor
  · intro s
    rcases (show 0 ≤ p s from hp s).eq_or_lt with h|h
    · exact Or.inl h.symm
    rcases (show 0 ≤ q s from hq s).eq_or_lt with k|k
    · exact Or.inr k.symm
    simpa using d.trans_le (gap s s h k)
  have p₀ := sub_nonneg.mpr ab
  rw [Seam.costEdges_pole]
  obtain ⟨K,k⟩ := p.level
  obtain ⟨L,l⟩ := q.level
  refine ⟨K ⊔ L, smul_nonneg ?_ Pole.H_nonneg, Pole.isPin_H.smul _,
    ⟨k.mono le_sup_left, .zero _, .zero _⟩, ⟨l.mono le_sup_right, .zero _, .zero _⟩,
    (Pole.atLevel_H _).smul _, ?_⟩
  · exact mul_nonneg hY (add_nonneg p₀ (log_nonneg (by bound)))
  rintro (v|v)
  · refine le_trans (le_of_eq (cost_fin_zero ?_)) bot_le
    intro s t x y same
    obtain ⟨_,s₁⟩ := loc (Level.liftTime _ s)
      (add_pos_of_pos_of_nonneg x (hq _))
    obtain ⟨t₀,_⟩ := loc (Level.liftTime _ t) (add_pos_of_nonneg_of_pos (hp _) y)
    obtain ⟨k,e,_⟩ := same
    change -s.t + t.t = _ at e
    change s.t ≤ b at s₁
    change a ≤ t.t at t₀
    have g : δ ≤ s.t - t.t := gap (Level.liftTime _ s) (Level.liftTime _ t) x y
    have w : log 2 ≤ Guard.period v :=
      log_le_log (by norm_num) (by exact_mod_cast v.p.2.two_le)
    have w' := lt_of_le_of_lt p₀ (dia.trans_le w)
    have u : (k : ℝ) < 0 := (mul_lt_mul_iff_left₀ w').mp (by linarith)
    have u' : -1 < (k : ℝ) := (mul_lt_mul_iff_left₀ w').mp (by linarith)
    norm_cast at u u'
    omega
  · rw [Pole.down_smul]
    rw [Pole.H, Pole.down_atBase, _root_.ite_eq_left (by simp [Place.below]; exact Subsingleton.elim ..), mul_one]
    exact cost_arch_gap ab d hp hq hY loc cap
      (fun s t x y _ => (gap _ _ x y).trans (le_abs_self _))

lemma contact {F G : Band} (h : log F.r ≤ log G.l)
    (dia : log G.r - log F.l < log 2) (τ : Taper) (z x : ℝ) :
    apart (F.flip τ z x) (G.flip τ z x) ∧
      costEdges (F.flip τ z x) (G.flip τ z x)
        ((exp z * tariff (log G.r - log F.l) τ) • Pole.H) := by
  have hl := log_lt_log F.pos F.lt
  have hr := log_lt_log G.pos G.lt
  have nn (B : Band) : 0 ≤ B.flip τ z x :=
    map_nonneg _ (map_nonneg _ (B.spread_nonneg τ))
  rw [tariff, show log G.r - log F.l = (z-x-log F.l) - (z-x-log G.r) by ring,
    ← mul_assoc]
  refine bill (nn F) (nn G) ?_ (by linarith) (by linarith) τ.pos ?_ (by positivity) ?_
  · intro s hs
    change 0 < F.flip τ z x s + G.flip τ z x s at hs
    have := τ.pos
    rcases lt_or_ge 0 (F.flip τ z x s) with p|p
    · have ⟨l,r⟩ := (F.flipped ..).2 p
      constructor <;> linarith
    · have q : 0 < G.flip τ z x s := by linarith
      have ⟨l,r⟩ := (G.flipped ..).2 q
      constructor <;> linarith
  · intro s t p q
    linarith [((F.flipped ..).2 p).1, ((G.flipped ..).2 q).2]
  · intro s
    change s.R * (F.flip τ z x s + G.flip τ z x s) ≤ _
    rw [mul_add, mul_two]
    exact add_le_add (F.flipped ..).1 (G.flipped ..).1

end Band
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
