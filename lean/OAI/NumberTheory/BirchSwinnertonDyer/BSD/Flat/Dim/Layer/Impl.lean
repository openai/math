module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Play
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Planner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Material.Protocol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Stock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.RadixAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Step.MotifAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble.Size

/-!
## Layer theorem

Choose parameters and motifs, instantiate short tape device, and
combine with the radix surround. The allowance B is chosen *after*
motif frame and structural constants, but *before* motif accuracies
and micro templates.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
noncomputable section
open Motif Filter
open Fintype (card)

/-- Short tape lemma, plugging in all toolkit materials. -/
theorem short (s : Kit) : Nonempty (Short s.toBase) := by
  obtain ⟨m⟩ := Kit.haveMaterial s
  obtain ⟨p⟩ := Kit.havePlanner s
  obtain ⟨b,c,h⟩ := m.pathResults
  let f : s.Factory := ⟨m,p⟩
  exact f.make h (f.lower b c)

/-- A surround replicated across parents. -/
theorem surround (c : Config) (p z C : ℕ) (hC : C ≤ c.B)
    (x : TagTape c.g c.v × (Fin z → TagTape c.g' p) → ℚ)
    (easy : Easy (C * 2^c.g * c.v) x)
    (rad : ∀ a : TagTape c.g c.v, a.wt = ∑ t, x (a,t) * ∏ i, (t i).wt) :
    ∃ X : c.Parent × (Fin c.s × Fin z → TagTape c.g' p) → ℚ,
      Easy (c.B*c.w) X ∧
      ∀ a : c.Parent, ∏ j, (a j).wt = ∑ t, X (a,t) * ∏ i, (t i).wt := by
  refine ⟨fun a ↦ ∏ j, x (a.1 j, fun i ↦ a.2 (j,i)), ?_, ?_⟩
  · have h := Easy.pi (fun _ : Fin c.s ↦ easy)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
    refine (h.mono ?_).pull (u:=fun a j ↦ (a.1 j, fun i ↦ a.2 (j,i)))
      (v:=fun b ↦ (fun j ↦ (b j).1, fun i ↦ (b i.1).2 i.2))
      (.pi fun j ↦ (Wired.id.fst.app j).pair (.pi fun i ↦ Wired.id.snd.app (j,i)))
      (.pair (.pi fun j ↦ (Wired.id.app j).fst) (.pi fun i ↦ (Wired.id.app i.1).snd.app i.2))
      (fun _ ↦ rfl)
    rw [Config.w,Config.R,mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_right _ hC
  · intro a
    simp_rw [rad,Fintype.prod_sum,Finset.prod_mul_distrib]
    symm
    refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ (fun t ↦ ?_)
    rw [Fintype.prod_prod_type]
    rfl

/-- Slots factor. -/
def ratio (t K r : ℕ) := 4*r*(K*t)*256

def calls (t g g' : ℕ) := 256*t * (2^g / 2^g')

/-- Assemble, using short lemma. -/
theorem assemble (c : Config) (t K r C : ℕ)
    (ratio_eq : c.C₀ = ratio t K r)
    (tp : 1 ≤ t) (Kp : 1 ≤ K) (hub : K*t ≤ c.B)
    (cb : C ≤ c.B)
    (k_le : c.k ≤ c.B) (m_le : c.M ≤ c.B)
    (big : 2^20 ≤ c.B) (bn : c.B ≤ c.n)
    (ge : c.g = t*c.g') (gp : c.n^2 ≤ c.g')
    (width : c.B^400 ≤ c.F)
    (sp : 0 < c.s)
    (box_width : c.n*c.w < 2^((2^c.n)^2))
    (sub : Short (c.base r (K*c.v)))
    (x : TagTape c.g c.v × (Fin (calls t c.g c.g') → TagTape c.g' (K*c.v)) → ℚ)
    (easy : Easy (C * 2^c.g * c.v) x)
    (rad : ∀ a : TagTape c.g c.v, a.wt = ∑ y, x (a,y) * ∏ i, (y i).wt) :
    Nonempty (Device c) := by
  obtain ⟨X,e,k⟩ := surround c _ _ C cb x easy rad
  let U := Fin c.s × Fin (calls t c.g c.g')
  have v : c.v = t*c.v' := by rw [Config.v,ge,Config.v',mul_assoc]
  have height : c.g' ≤ c.g := ge.symm ▸ Nat.le_mul_of_pos_left _ tp
  have size : card U * c.R' = 256*c.w := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,calls,
      Config.R',Config.w,Config.R,v]
    have d : 2^c.g / 2^c.g' * 2^c.g' = 2^c.g :=
      Nat.div_mul_cancel (pow_dvd_pow 2 height)
    rw [mul_assoc,mul_assoc, ← mul_assoc (_ / _) _ _,d]
    ring
  have q : (2^c.n)^2 ≤ 2^c.g' := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by trop)
  exact Box.device {
    r := r
    p := K*c.v
    sub := sub
    U := U
    X := X
    easy := e
    surround := k
    size_eq := size
    cat_eq := by
      calc
        _ = 4*r*(K*t)*(card U * c.R') := by
          simp only [Base.cats,Base.N,Config.R']
          rw [v]
          ring
        _ = _ := by rw [size,ratio_eq,ratio]; ring
    k_le := k_le
    M_le := m_le
    big := big
    n_ge := bn
    width := by trop (unfold := [Config.v'])
    width_le := by rw [v]; exact (Nat.le_mul_of_pos_left _ tp).trans (Nat.le_mul_of_pos_left _ Kp)
    width_cap := by rw [v, ← mul_assoc]; exact Nat.mul_le_mul_right _ hub
    w_pos := by
      trop (unfold := [Config.w,Config.R,Config.v]) [show 1 ≤ 2^c.g from Nat.one_le_two_pow]
    q := (2^c.n)^2
    q_pos := Nat.one_le_pow _ _ Nat.one_le_two_pow
    q_width := box_width
    q_cost := Nat.mul_le_mul q (by trop (unfold := [Config.v']))
  }

open Cataly.Assemble

/-- The width multiplier can absorb any fixed dyadic divisor. -/
theorem eventual_hpow {a : ℚ} (a_pos : 0 < a) (a_lt : a < 1) (m : ℕ) :
    ∀ᶠ n in large, m ≤ hpow n a ∧ hpow n a ≤ 2^n ∧ Dy (hpow n a) := by
  obtain ⟨N,h⟩ := exists_nat_gt ((m:ℚ)/a)
  filter_upwards [large_le_atTop (eventually_ge_atTop N)] with n hn
  have low : m ≤ ⌊a*n⌋₊ := Nat.le_floor <|
    (div_le_iff₀' a_pos).mp (h.le.trans (Nat.cast_le.mpr hn))
  have high : ⌊a*n⌋₊ ≤ n := calc
    _ ≤ ⌊(1:ℚ)*n⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right a_lt.le (Nat.cast_nonneg _))
    _ = _ := by simp
  have eq : hpow n a = 2^⌊a*n⌋₊ := by simp [hpow,powS,logS_def]
  rw [eq]
  exact ⟨low.trans Nat.lt_two_pow_self.le,
    Nat.pow_le_pow_right (by decide) high,_,rfl⟩

structure Covers (k t K C : ℕ) (f : Frame k) (B : ℕ) : Prop where
  big : 2^20 ≤ B
  k_le : k ≤ B
  H_le : K*t ≤ B
  L_le : f.L ≤ B
  M_le : f.M ≤ B
  r_le : f.r ≤ B
  D_le : f.D ≤ B
  C_le : f.C ≤ B
  level_le : card (Level k) ≤ B
  profile_le : card f.Profile ≤ B
  match_le : matchConst ≤ B
  rad : C ≤ B

theorem covers (k t K C) (f : Frame k) :
    ∀ᶠ B in atTop, Covers k t K C f B := by
  filter_upwards [eventually_ge_atTop (2^20), eventually_ge_atTop k, eventually_ge_atTop (K*t),
    eventually_ge_atTop f.L, eventually_ge_atTop f.M, eventually_ge_atTop f.r,
    eventually_ge_atTop f.D, eventually_ge_atTop f.C, eventually_ge_atTop (card (Level k)),
    eventually_ge_atTop (card f.Profile), eventually_ge_atTop matchConst, eventually_ge_atTop C]
  exact fun _ ↦ Covers.mk

/-- Radix result from some threshold. -/
def Rad (t K C g₀ : ℕ) : Prop :=
  ∀ g', g₀ ≤ g' → Dy g' → ∀ g v, g = t*g' → g ≤ v →
    ∃ x : TagTape g v × (Fin (calls t g g') → TagTape g' (K*v)) → ℚ,
      Easy (C*2^g*v) x ∧
      ∀ p : TagTape g v, p.wt = ∑ y, x (p,y) * ∏ i, (y i).wt

structure Templates {k : ℕ} (f : Frame k) (B : ℕ) where
  R₁ : ℕ
  R₂ : ℕ
  rate₁ : Expansion.rate (B^8) (B^1010) (B^200) ≤ R₁
  rate₂ : Expansion.rate (B^8) (2 * late B R₁) (B^200) ≤ R₂
  u : ℕ
  dy : Dy u
  tile : f.Tile u
  path (c) : f.Path c u
  tile_ok : f.GoodTile (B^200) R₁ tile
  path_ok (c) : f.GoodPath (B^200) R₂ (path c)

theorem templates {k : ℕ} {f : Frame k} {θ B} (h : f.Ready θ) (pos : 1 ≤ B) :
    Nonempty (Templates f B) := by
  obtain ⟨r,h⟩ := eventually_atTop.mp (h.templates (B^200) (pow_pos pos _))
  let r₁ := Expansion.rate (B^8) (B^1010) (B^200)
  let r₂ := Expansion.rate (B^8) (2 * late B (max r₁ r)) (B^200)
  obtain ⟨u,q⟩ := eventually_atTop.mp <|
    (h (max r₁ r) (le_max_right ..)).and (h (max r₂ r) (le_max_right ..))
  obtain ⟨⟨⟨tile,kt⟩,_⟩,_,kp⟩ := q (2^u) Nat.lt_two_pow_self.le
  choose path kp using kp
  exact ⟨⟨max r₁ r,max r₂ r,le_max_left ..,le_max_left ..,2^u,⟨_,rfl⟩,tile,path,kt,kp⟩⟩

def Templates.threshold {k B} {f : Frame k} (m : Templates f B) :=
  2^(B^1000 * (f.D*m.u + m.R₁ + m.R₂ + 1)^100)

set_option exponentiation.threshold 1100 in
theorem available {k t K C g₀ B n F}
    {f : Frame k} (cov : Covers k t K C f B)
    (kp : 1 ≤ k) (tp : 1 ≤ t) (Kp : 1 ≤ K)
    (rad : Rad t K C g₀)
    (h : f.Ready (1/((K*t : ℕ) : ℝ)))
    (m : Templates f B)
    (fixed : m.threshold ≤ n)
    (nb : B ≤ n)
    (ng : g₀ ≤ n)
    (fw : B^400 ≤ F)
    (cap : F ≤ 2^n)
    (dv : f.D*m.u ∣ F) :
    Available k (ratio t K f.r) f.M B n F t := by
  intro g g' s c ge upper lower dy sp box
  have bp : 1 ≤ B := (by decide : 1 ≤ 2^20).trans cov.big
  have np := bp.trans nb
  have fp : 1 ≤ F := (Nat.one_le_pow _ _ bp).trans fw
  have tn := (Nat.le_mul_of_pos_left t Kp).trans (cov.H_le.trans nb)
  have height : n^2 ≤ g' := by
    refine le_of_mul_le_mul_left ?_ np
    calc
      n * n^2 = n^3 := by ring
      _ ≤ t*g' := ge ▸ lower.le
      _ ≤ n*g' := Nat.mul_le_mul_right _ tn
  have ng' : n ≤ g' := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans height
  have height' : g' ≤ 2^n :=
    (Nat.le_mul_of_pos_left _ tp).trans (ge ▸ upper)
  have ld : f.L ∣ 2^g' :=
    Dy.dvd f.L_pow ⟨_,rfl⟩
      (le_trans (cov.L_le.trans (nb.trans ng')) Nat.lt_two_pow_self.le)
  have wl : B^400 * g' ≤ g' * F := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ fw
  have wu : g' * F ≤ 2^(3*n) := by
    refine (Nat.mul_le_mul height' cap).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pe : K*(g*F) = K*t*(g'*F) := by rw [ge]; ring
  let kit : Kit := {
    toBase := c.base f.r (K*c.v)
    H := K*t
    F := f
    u := m.u
    R₁ := m.R₁
    R₂ := m.R₂
    tile := m.tile
    path := m.path
    radius := rfl
    copies_eq := rfl
    tile_ok := m.tile_ok
    path_ok := m.path_ok
    combined := h.combined
    rate₁ := m.rate₁
    rate₂ := m.rate₂
    big := cov.big
    kpos := kp
    Hpos := Nat.mul_pos Kp tp
    upos := m.dy.pos
    k_le := cov.k_le
    H_le := cov.H_le
    L_le := cov.L_le
    M_le := cov.M_le
    r_le := cov.r_le
    D_le := cov.D_le
    C_le := cov.C_le
    level_le := cov.level_le
    profile_le := cov.profile_le
    match_le := cov.match_le
    fixed := fixed
    p_eq := pe
    length_div := ld
    micro_div := dv.trans (dvd_mul_of_dvd_right (dvd_mul_left F g) K)
    width_lb := wl
    width_ub := wu
    height := height
  }
  obtain ⟨sub⟩ := short kit
  obtain ⟨x,e,r⟩ := rad g' (ng.trans ng') (dy_iff.mpr dy) g (g*F) ge
    (Nat.le_mul_of_pos_right _ fp)
  exact assemble c t K f.r C rfl tp Kp cov.H_le cov.rad cov.k_le cov.M_le
    cov.big nb ge height fw sp box sub x e r

public theorem proveClaim
    {k : ℕ} (step : Step k)
    {a : ℚ} (ha : 0 < a) (ha' : a < 1) {t : ℕ} (ht : 2^20 ≤ t) (tp : t.isPowerOfTwo) :
    Claim k a t := by
  have dt := dy_iff.mpr tp
  -- Radix constants.
  obtain ⟨K,C,dK,_,hr⟩ := eventually_radix t dt ht
  obtain ⟨g₀,rad⟩ := eventually_atTop.mp hr
  change Dy K at dK
  have hk : (0 : ℝ) < ↑(K*t : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos dK.pos dt.pos)
  -- Motif frame.
  obtain ⟨f,h⟩ := step.motif (one_div_pos.mpr hk)
  have dr : Dy (ratio t K f.r) :=
    ((Dy.mul (show Dy 4 from ⟨2,rfl⟩) f.r_pow).mul (dK.mul dt)).mul (show Dy 256 from ⟨8,rfl⟩)
  refine ⟨_,f.M,dy_iff.mp dr,f.m_pos.trans f.m_lt,?_⟩
  -- B high, then motif templates.
  filter_upwards [covers k t K C f] with B cov
  obtain ⟨m⟩ := templates h (le_trans (by decide) cov.big)
  -- n large. All templates and constants now fixed.
  filter_upwards [eventual_hpow ha ha' (B^400), eventual_hpow ha ha' (f.D*m.u),
    large_le_atTop (eventually_ge_atTop m.threshold),
    large_le_atTop (eventually_ge_atTop B),
    large_le_atTop (eventually_ge_atTop g₀)]
    with n width size fixed nb ng
  exact available cov step.pos dt.pos dK.pos rad h m fixed nb ng width.1 width.2.1
    ((Dy.mul f.D_pow m.dy).dvd size.2.2 size.1)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
