module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Shift

/-!
# Vertical-axis bridge

Second booking: cross the shared input with the vertical pole.
All positive return-orders quoted on auxiliary inputs.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter Pump

section

variable {μ : Mission} {k : ℕ} {z : Step μ k} {s : ℝ}

lemma route_inner (h : Real.exp (-pitch μ z) ≤ s) :
    route s z = 1 :=
  min_eq_left (show 1 ≤ s * Real.exp (pitch μ z) from
    (div_le_iff₀ (Real.exp_pos _)).mp (by rwa [one_div,← Real.exp_neg]))

lemma route_outer (h : s ≤ Real.exp (-pitch μ z)) :
    route s z = s * Real.exp (pitch μ z) :=
  min_eq_right ((le_div_iff₀ (Real.exp_pos _)).mp (by rwa [one_div,← Real.exp_neg]))

variable (b : Arc μ k)

lemma foot_inner (h : Real.exp (-pitch μ z) ≤ s) :
    b.foot s z = b.depth (pitch μ z) := by
  rw [Arc.foot,route_inner h,one_mul]

lemma foot_outer (h : s ≤ Real.exp (-pitch μ z)) (i : b.falls = true) :
    b.foot s z = s * b.a := by
  rw [Arc.foot,route_outer h,mul_assoc,← b.same (pitch μ z),Arc.density,i]
  rfl

lemma Arc.stop (m : z ∈ b.zone) :
    Real.exp (-pitch μ z) ≤ 2 * Real.exp (-b.x) :=
  exp_near (by rw [neg_sub_neg,abs_sub_comm]; exact (b.r.diff m.1).trans b.r.small)

lemma Arc.stop' (m : z ∈ b.zone) :
    Real.exp (-b.x) / 2 ≤ Real.exp (-pitch μ z) := by
  rw [div_le_iff₀' (by norm_num)]
  exact exp_near (by rw [neg_sub_neg]; exact (b.r.diff m.1).trans b.r.small)

lemma budget {a : Pole μ k} {σ : Scale} {j} (p : 1 ≤ b.T) (t : a.band.Hot σ j) :
    σ 10000 ≤ b.T * a.T :=
  (t.large.trans_eq a.cost).trans (le_mul_of_one_le_left a.T_pos.le p)

end

namespace Vault

variable (μ : Mission) (y : Peak)

abbrev X := Peak.far.center μ
abbrev Y := (vault μ y).center μ

abbrev slope (k) := 2 * Real.exp (X μ k)

lemma slope_pos (k) : 0 < slope μ k := by unfold slope; positivity

abbrev front := (input μ).run
abbrev pole := (vault μ y).pole μ true two
abbrev rear (n) := (extra μ y n).run

variable {k : ℕ}

lemma front_inner {z} (m : z ∈ (front μ k).zone) :
    Real.exp (-pitch μ z) ≤ slope μ k := by
  have h := (front μ k).stop m
  change _ ≤ _ * Real.exp (- - X μ k) at h
  rwa [neg_neg] at h

lemma rear_center (n) :
    (rear μ y n k).x = -(X μ k + n*Y μ y k) :=
  congrArg Neg.neg (Peak.extend_center Peak.far μ (Peak.far.joint y) n k)

lemma rear_outer {n : ℕ} (p : 1 ≤ n) :
    ∀ᶠ k in home.f, ∀ z ∈ (rear μ y n k).zone, slope μ k ≤ Real.exp (-pitch μ z) := by
  filter_upwards [(vault μ y).pk.high μ, base_pos] with k e a
  intro z m
  refine le_trans ?_ ((rear μ y n k).stop' m)
  rw [rear_center,neg_neg,Real.exp_add,le_div_iff₀' (by norm_num)]
  have hy : 3 ≤ Y μ y k := le_trans (by unfold beyond; linarith) e
  have nh : 3 ≤ n * Y μ y k :=
    hy.trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast p))
  have h : 4 ≤ Real.exp (n * Y μ y k) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  unfold slope
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (X μ k)).le]

abbrev belts {μ : Mission} (K : Keyboard μ) (y : Peak) :
    Belts ((input μ).hoop K).band (vertical K y).band :=
  fun k => tower (front μ k) (pole μ y k) (slope μ k) false

abbrev farFoot (k) := slope μ k * (4 * small k)
def price := Real.sqrt (16 / breadth μ (narrow μ))

lemma relay {z} (m : z ∈ (front μ k).zone) :
    (front μ k).foot (slope μ k) z + (pole μ y k).foot (slope μ k) ≤ farFoot μ k := by
  rw [foot_inner _ (front_inner μ m)]
  change grain ordinary k * Real.exp (-pitch μ z) + slope μ k * (2*small k) ≤
    slope μ k * (4*small k)
  rw [grain_one]
  linarith [mul_le_mul_of_nonneg_left (front_inner μ m) (small_pos k).le,
    mul_pos (slope_pos μ k) (small_pos k)]

lemma fee :
    (farFoot μ k)^2 = (price μ)^2 * ((front μ k).T * (pole μ y k).b) * slope μ k := by
  have p := breadth_pos μ (narrow μ)
  rw [price,Real.sq_sqrt (by positivity),(horizon μ).ridge_T μ false ordinary,grain_one]
  change ((2 * Real.exp (X μ k)) * (4 * small k))^2 =
    _ * ((small k * (Real.exp (X μ k) * breadth μ (narrow μ))) * (2 * small k)) *
      (2 * Real.exp (X μ k))
  field_simp
  ring

end Vault

namespace Vault

variable {μ : Mission} (K : Keyboard μ) (y : Peak)

lemma bridges (t : Mark) : Bridges t.t (belts K y) := by
  refine ⟨?_, .of_forall fun _ => rfl⟩
  unfold Valid
  filter_upwards [(horizon μ).flares_at μ false ordinary t,
    (vault μ y).pole_hot μ true two (criteria t).2] with k f g
  refine tower_valid _ f.frame (slope_pos μ k) rfl ?_ (budget _ ?_ g)
  · intro z m
    change slope μ k / slope μ k * (route (slope μ k) z / 1) = 1
    rw [div_self (slope_pos μ k).ne', one_mul, div_one, route_inner (front_inner μ m)]
  · exact (by norm_num : (1:ℝ) ≤ 2).trans ((big f.hot).trans_eq f.frame.T)

lemma lit : (input μ).Lit K (belts K y) :=
  .of_forall fun _ => tower_caught

lemma shared : (vault μ y).Shared K (belts K y) := fun _ => rfl

def footing : Footing ((input μ).hoop K) (vertical K y) where
  receives := (vault μ y).vertical_receives K two
  w := belts K y
  bridges := bridges K y
  f := (vault μ y).chime μ
  notes := (shared K y).notes
  g := (input μ).voice
  seen := (input μ).seen K _ (lit K y)

variable {n : ℕ}

lemma passage (h : n ≤ maximum μ) :
    Passage K (belts K y) (input μ) (extra μ y n) (vault μ y) (-n) where
  lit := lit K y
  shared := shared K y
  revisit := by
    filter_upwards [(vault μ y).site μ] with k s
    refine tower_revisit (o := rear μ y n k) (fun x m p hp => ?_)
    rw [Arc.win,rear_center]
    push_cast
    exact Width.minus (broad_fits μ h) m (s.inside hp)
  bias := by
    change -(↑(Peak.far.bias + n * (Peak.far.joint y).bias : ℕ) : ℤ) =
      (Peak.far.joint y).bias * -(n : ℤ) + -(Peak.far.bias : ℤ)
    push_cast
    ring

lemma third (p : 1 ≤ n) (h : n ≤ maximum μ) :
    ∀ᶠ k in home.f, (belts K y k).Third (rear μ y n k).band (rear μ y n k).find (price μ) := by
  filter_upwards [(horizon μ).outer μ false ordinary, (echo y n).outer μ false four,
    (passage K y h).revisit, rear_outer μ y p] with k f g d u
  exact tower_third
    (tower_enough _ f.frame (slope_pos μ k) (Real.sqrt_nonneg _)
      (fun _ m => relay μ y m) (fee μ y).le)
    g.frame d (fun _ m => foot_outer _ (u _ m) rfl)

abbrev returned (n) :=
  Returns n ((footing K y).f) ((footing K y).g)

def higher (p : 1 ≤ n) (h : n ≤ maximum μ) :
    Playbill (footing K y).w ((extra μ y n).hoop K) (returned K y n) where
  c := (extra μ y n).find K
  quotes := Quotes.third _ (third K y p h)
  seen := (passage K y h).returns

def lower : Playbill (footing K y).w ((input μ).hoop K) (returned K y 0) where
  c := nearSide _
  quotes := Quotes.left _
  seen := by
    have e : returned K y 0 = (footing K y).g := by
      funext k i
      simp [returned,Returns]
    rw [e]
    exact (footing K y).seen

end Vault

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
