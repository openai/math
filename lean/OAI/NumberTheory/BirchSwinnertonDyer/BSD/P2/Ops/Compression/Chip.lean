module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Cash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Scene

/-!
# Chips, corrections and elementary rows

* Products of chips and original letters determined up to one
  correcting factor by cleared product.
* Single chips at sizes considered here can be bought as basic.
* Support bounds for arbitrary (even very large) powers.
* First rows: monomial and scalar.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

open Classical

namespace Scale

variable (s : Scale)

def coin (q : ℕ) : ℚ≥0 := q / (s.D : ℚ≥0)

lemma coin_pos {q} (h : 0 < q) : 0 < s.coin q := by
  have := s.Dpos; unfold coin; positivity

lemma coin_mul (q r : ℕ) : s.coin (q*r) = q * s.coin r := by
  unfold coin; rw [Nat.cast_mul,mul_div_assoc]

lemma cast_coin (q) : (s.coin q : ℝ) = q / (s.D : ℝ) := by simp [coin]

lemma big2 : (s.t:ℝ)^2 + 2*s.t + 1 ≤ (s.t:ℝ)^6 := by
  calc
    _ ≤ (s.t:ℝ)^3 := by
      nlinarith only [s.big',show (s.t:ℝ) ≤ (s.t:ℝ)^2 from le_self_pow₀ s.t1 (by decide),
        mul_le_mul_of_nonneg_right s.big' (sq_nonneg (s.t:ℝ))]
    _ ≤ _ := pow_le_pow_right₀ s.t1 (by decide)

lemma wall_big : (s.t:ℝ)^2+1 ≤ s.wall := by
  unfold wall
  have hn : (1:ℝ) ≤ s.n := by exact_mod_cast s.npos
  nlinarith only [hn,one_le_pow₀ s.t1 (n:=2),pow_le_pow_right₀ s.t1 (show 2 ≤ 3 by decide)]

lemma wall_le : s.wall / s.D ≤ 1 / s.N := by
  rw [div_le_div_iff₀ s.D0 s.N0,one_mul]
  unfold wall
  norm_cast
  calc
    _ ≤ s.n*s.n*s.n^3*s.n := by
      gcongr
      · exact s.thick.trans s.lo
      · exact s.fits.trans s.lo
      · exact s.lo
    _ = s.n^6 := by ring
    _ ≤ _ := Nat.le_of_dvd s.Dpos s.large

end Scale

variable {s : Scale} {I K : Type} [Fintype K] {P : K → Pencil}
  {R : Type*} [CommRing R] [Algebra ℚ R] (v : Hall s I P R)

open Twist

def Hall.chip (x : Sec P) : R :=
  if h : ∃ σ : TSec P, σ.s = x then v.d.T h.choose (s.coin 1) else 0

def Hall.Print (t : Twist P) (y : R) : Prop :=
  ∃ t', t.Clears t' ∧ t'.mult v.d.T = y

def Correction {v : Hall s I P R} (b : v.Ledger) (x y : R) : Prop :=
  ∃ z, x = y * z ∧ Covers b 0 0 1 z

namespace Hall

lemma chip_def (σ : TSec P) : v.chip σ.s = v.d.T σ (s.coin 1) := by
  have h : ∃ τ : TSec P, τ.s = σ.s := ⟨_,rfl⟩
  rw [chip,_root_.dite_eq_left h,TSec.ext h.choose_spec]

@[simp] lemma chip_zero : v.chip 0 = 0 := by
  unfold chip; rw [_root_.dite_eq_right]
  rintro ⟨σ,h⟩; exact σ.ne h

lemma box_eq (σ : TSec P) (q : ℕ) :
    onAxis v.i (σ.box (s.coin q)) = v.cost (q*σ.height) (q • σ.width) := by
  unfold TSec.box TSec.widths cost
  simp [s.cast_coin,div_mul_eq_mul_div]

lemma printed (σ r) : v.Print (twist σ r) (v.d.T σ r) :=
  ⟨_,Clears.refl _,by simp⟩

namespace Print

variable {v} {t u : Twist P} {x y : R} {σ τ : TSec P} {r : ℚ≥0}

lemma via (hx : v.Print t x) (e : u.Clears t) : v.Print u x :=
  let ⟨_,h,r⟩ := hx; ⟨_,e.trans h,r⟩

lemma add (hx : v.Print t x) (hy : v.Print u y) : v.Print (t+u) (x*y) :=
  let ⟨_,h,p⟩ := hx; let ⟨_,g,q⟩ := hy
  ⟨_,h.add g,by simp [p,q]⟩

lemma pow (hx : v.Print t x) (q : ℕ) : v.Print (q • t) (x^q) :=
  let ⟨_,h,p⟩ := hx; ⟨_,h.nsmul q,by simp [p]⟩

lemma mul (hx : v.Print (twist σ r) x) (hy : v.Print (twist τ r) y) :
    v.Print (twist (σ*τ) r) (x*y) :=
  (hx.add hy).via (Clears.twist_mul ..)

lemma raise (hx : v.Print (twist σ r) x) (q : ℕ) :
    v.Print (twist (σ^q) r) (x^q) :=
  (hx.pow q).via (Clears.twist_pow ..)

lemma repeat_pow (hx : v.Print (twist σ (s.coin 1)) x) (q : ℕ) :
    v.Print (twist σ (s.coin q)) (x^q) := by
  have := (hx.pow q).via (Clears.twist_nmul ..)
  rwa [← s.coin_mul,mul_one] at this

lemma correct (hx : v.Print t x) (hy : v.Print t y) :
    ∃ z, v.f.Has z (window s.N v.C) ∧ x = y * z := by
  obtain ⟨_,h,rfl⟩ := hx; obtain ⟨_,g,rfl⟩ := hy
  exact v.d.correct (h.symm.trans g)

lemma adjust {p : v.Ledger → Prop} (hx : v.Print t x) (hy : v.Print t y) :
    Plan 1 p fun b => Correction b x y :=
  let ⟨_,h,e⟩ := hx.correct hy
  (Plan.tiny (v.tiny h)).map fun _ _ c => ⟨_,e,c⟩

end Print

lemma coin_print (σ : TSec P) : v.Print (twist σ (s.coin 1)) (v.chip σ.s) := by
  rw [v.chip_def]; exact v.printed _ _

lemma chip_print (σ : TSec P) (q) : v.Print (twist σ (s.coin q)) (v.chip σ.s ^ q) :=
  (v.coin_print σ).repeat_pow q

lemma chip_root (σ : TSec P) (m q : ℕ) :
    v.Print (twist σ (s.coin (q*m))) (v.chip (σ.s^m) ^ q) := by
  rw [mul_comm,s.coin_mul]
  exact (v.chip_print (σ^m) q).via ((Clears.twist_nmul ..).trans (Clears.twist_pow ..).symm)

variable {x : Sec P} {h : ℝ} {w : K → ℕ}

lemma chip_has (hx : Safe x h w) (q : ℕ) :
    v.f.Has (v.chip x ^ q)
      (v.cost (q*h) (q • w) + window s.N (v.C + v.C)) := by
  rcases hx with ⟨rfl,_⟩|⟨σ,rfl,hh,rfl⟩
  · cases q with
    | zero => simpa using v.f.one.mono (window_nonneg (N:=s.N) (m:=v.C + v.C))
    | succ q => rw [chip_zero,zero_pow (by omega)]; apply v.f.zero
  obtain ⟨z,hz,e⟩ := (v.chip_print σ q).correct (v.printed _ _)
  rw [e]; apply ((v.d.has _ _).mul hz).mono
  rw [v.box_eq,add_assoc,window_add]
  exact add_le_add (v.cost_mono (by gcongr) le_rfl) le_rfl

lemma chip_halo :
    Box.ball (d:=Coord I K) ((s.t:ℝ)^2/s.N) + window s.N (v.C + v.C) ≤ window s.N (s.t^6) := by
  rw [window,window,Box.ball_add (by positivity) (by positivity),← add_div]
  apply Box.ball_mono (by positivity); push_cast
  gcongr
  linarith [s.big2,(Nat.cast_le (α:=ℝ)).mpr v.le]

lemma chip_tiny (hx : Safe x h w) (hh : h ≤ s.wall) (hw : ∀ k, (w k : ℝ) ≤ s.wall) :
    v.Tiny (v.chip x) := by
  have hp := v.chip_has hx 1
  rw [pow_one,Nat.cast_one,one_mul,one_smul] at hp
  apply hp.mono
  refine (add_le_add ?_ le_rfl).trans v.chip_halo
  have m {a} (ha : a ≤ s.wall) : a / s.D ≤ (s.t:ℝ)^2 / s.N := by
    apply (div_le_div_of_nonneg_right ha s.D0.le).trans
    exact s.wall_le.trans (div_le_div_of_nonneg_right (one_le_pow₀ s.t1) s.N0.le)
  exact charge_le v.i (by positivity) (m hh) (fun k => m (hw k))

end Hall

variable {v} {b : v.Ledger} {p : v.Ledger → Prop}
  {h h' F F' : ℝ} {w : K → ℕ}

lemma Correction.bid {x y} (c : Correction b x y) (hy : Bid b h w F y) :
    Bid b h w (F+1) x := by
  obtain ⟨_,rfl,h⟩ := c
  simpa using hy.mul h.bid

lemma Correction.covers {x y} (c : Correction b x y) (hy : Covers b h w F y) :
    Covers b h w (F+1) x := by
  obtain ⟨_,rfl,h⟩ := c
  simpa using hy.mul h

def Rated (b : v.Ledger) (x : Sec P) (h : ℝ) (w : K → ℕ) (F : ℝ) : Prop :=
  Bid b h w (F/s.D) (v.chip x)

variable {x : Sec P}

namespace Rated

lemma zero (hh : 0 ≤ h) (hf : 0 ≤ F) : Rated b 0 h w F := by
  rw [Rated, v.chip_zero]
  exact .zero hh (by positivity)

lemma mono (hx : Rated b x h w F) (hh : h ≤ h') (hf : F ≤ F') :
    Rated b x h' w F' :=
  Bid.mono hx hh le_rfl (div_le_div_of_nonneg_right hf s.D0.le)

lemma pow (hx : Rated b x h w F) (q : ℕ) :
    Bid b (q*h) (q • w) (q*F / s.D) (v.chip x ^ q) := by
  rw [mul_div_assoc]
  exact Bid.pow hx q

lemma cover (hx : Rated b x h w F) (q : ℕ) {e : ℝ} (hs : Safe x (h+e) w)
    (he : q * e / s.D ≤ (s.t:ℝ)^2 / s.N)
    (hc : q * F ≤ (s.t:ℝ)^6 * s.D) :
    Covers b (q*h) (q • w) ((s.t:ℝ)^6) (v.chip x ^ q) := by
  refine ⟨(hx.pow q).mono le_rfl le_rfl ((div_le_iff₀ s.D0).mpr hc),?_⟩
  apply (v.chip_has hs q).mono
  have ne : 0 ≤ (s.t:ℝ)^2 / s.N := by positivity
  have ch : v.cost (q*(h+e)) (q • w) ≤ v.cost (q*h) (q • w) + Box.ball ((s.t:ℝ)^2/s.N) :=
    gap_le _ ne (by rw [mul_add,add_div]; exact add_le_add le_rfl he)
      (fun _ => le_add_of_nonneg_right ne)
  apply (add_le_add ch le_rfl).trans
  rw [add_assoc]
  refine add_le_add le_rfl (v.chip_halo.trans ?_)
  have : window (d:=Coord I K) s.N (s.t^6) = s.padding 1 := by simp [window,Scale.padding]
  rw [this]; exact Scale.padding_mono zero_le_one (one_le_pow₀ s.t1)

lemma clean (hx : Rated b x h w F) (hs : Safe x h w) (q : ℕ)
    (hc : q * F ≤ (s.t:ℝ)^6 * s.D) :
    Covers b (q*h) (q • w) ((s.t:ℝ)^6) (v.chip x ^ q) :=
  hx.cover q (e:=0) (by simpa) (by rw [mul_zero,zero_div]; positivity) hc

end Rated

lemma Scale.cancel (s : Scale) (f : ℝ) : s.D * f / s.D = f := by
  rw [mul_comm,mul_div_cancel_right₀ _ s.D0.ne']

namespace Plan

variable {m q : ℕ}

lemma mint_rate (hq : q ≤ s.D) (hh : 0 ≤ h) (hf : 0 ≤ F)
    (fee : q * F / s.D ≤ (s.t:ℝ)^9)
    (tiny : v.Tiny (v.chip x))
    (reb : Plan m p fun b => Bid b (q*h) (q • w) (q*F/s.D-1) (v.chip x ^ q)) :
    Plan (m+1) p fun b => Rated b x h w F := by
  rw [mul_div_assoc] at fee
  exact mint q ⟨hh,div_nonneg hf s.D0.le,hq,fee⟩ tiny (by simpa [mul_div_assoc] using reb)

lemma mint_full (hh : 0 ≤ h) (hf : 0 ≤ F) (fee : F ≤ (s.t:ℝ)^9)
    (tiny : v.Tiny (v.chip x))
    (reb : Plan m p fun b => Bid b (s.D*h) (s.D • w) (F-1) (v.chip x ^ s.D)) :
    Plan (m+1) p fun b => Rated b x h w F :=
  mint_rate le_rfl hh hf (by rwa [s.cancel]) tiny (by simpa [s.cancel] using reb)

private lemma coupon_rate (σ : TSec P) (hh : σ.height ≤ s.wall)
    (hw : ∀ k, (σ.width k : ℝ) ≤ s.wall)
    (hq : q ≤ s.D) (hf : 0 ≤ F) (fee : q*F/s.D = 3)
    (y : Fin m → R) (eq : v.d.T σ (s.coin q) = ∑ j, y j)
    (hy : ∀ j, Coupon v.f s.N v.C (y j) (onAxis v.i (σ.box (s.coin q)))) :
    Plan (m+2) p fun b => Rated b σ.s σ.height σ.width F := by
  have hn : 0 ≤ q * σ.height := mul_nonneg (Nat.cast_nonneg _) σ.height_nonneg
  refine mint_rate hq σ.height_nonneg hf ?_ (v.chip_tiny (.ts _ le_rfl) hh hw) ?_
  · rw [fee]; exact le_trans (by linarith [s.big']) (le_self_pow₀ s.t1 (by decide))
  simp_rw [v.box_eq] at hy
  have plan := many (p:=p) fun j => coupon hn (hy j)
  rw [mul_one] at plan
  refine (plan.pair ((v.chip_print σ q).adjust (v.printed ..))).map ?_
  rintro b _ ⟨bids,c⟩
  rw [fee,show (3:ℝ)-1=1+1 by norm_num]
  apply c.bid
  rw [eq]
  exact Finset.sum_induction _ _ (fun _ _ => Bid.add) (.zero hn zero_le_one) (fun j _ => bids j)

lemma monomial (x y : K → ℕ) (hw : ∀ k, ((TSec.monomial P x y).width k : ℝ) ≤ s.wall) :
    Plan 3 p fun b => Rated b (TSec.monomial P x y).s 0 (TSec.monomial P x y).width 3 := by
  have hh : (TSec.monomial P x y).height ≤ s.wall := by
    rw [TSec.height_monomial]; exact le_trans (by positivity) s.wall_big
  simpa using coupon_rate (p:=p) _ hh hw le_rfl (by norm_num) (s.cancel 3)
    (fun _ : Fin 1 => v.d.T (TSec.monomial P x y) (s.coin s.D)) (by simp)
    (fun _ => ⟨v.d.has _ _,v.d.mono x y _⟩)

private lemma scalar_base {a : Qbar} (ha : IsIntegral ℤ a) (hne : a ≠ 0)
    (hq : q ≤ s.D) (hf : 0 ≤ F) (fee : q*F/s.D = 3)
    (hh : (TSec.scalar P ha hne).height ≤ s.wall)
    {k : ℕ} (hk : 0 < k)
    (cap : s.N * (s.coin q : ℝ) * (TSec.scalar P ha hne).height ≤ k * (s.t:ℝ)^3) :
    Plan (k*s.t^5) p fun b => Rated b (TSec.scalar P ha hne).s (TSec.scalar P ha hne).height 0 F := by
  obtain ⟨m,y,hm,e,hy⟩ := v.d.scalar ha hne (s.coin q)
  have hw (i : K) : ((TSec.scalar P ha hne).width i : ℝ) ≤ s.wall := by
    simpa using (show 0 ≤ s.wall from le_trans (by positivity) s.wall_big)
  have plan := coupon_rate (p:=p) _ hh hw hq hf fee y e hy
  simp only [TSec.width_scalar] at plan
  apply plan.mono
  have h₁ : (1:ℝ) ≤ k * (s.t:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (one_le_pow₀ s.t1)
  have hm' : m ≤ 2 * k * s.t^4 := by
    have : (m:ℝ) ≤ 2 * k * (s.t:ℝ)^4 := calc
      _ ≤ _ := hm
      _ ≤ s.t * (k * (s.t:ℝ)^3 + k * (s.t:ℝ)^3) :=
        mul_le_mul_of_nonneg (Nat.cast_le.mpr v.le) (add_le_add h₁ cap) (by positivity) (by positivity)
      _ = _ := by ring
    exact_mod_cast this
  calc
    _ ≤ 2 * k * s.t^4 + 2 := Nat.add_le_add_right hm' _
    _ ≤ 4 * (k * s.t^4) := by
      linarith [show 0 < k * s.t^4 by have := s.tpos; positivity]
    _ ≤ s.t * (k * s.t^4) := by gcongr; exact le_trans (by decide) s.big
    _ = _ := by ring

lemma scalar_full {a : Qbar} (ha : IsIntegral ℤ a) (hne : a ≠ 0)
    (hh : (TSec.scalar P ha hne).height ≤ (s.t:ℝ)^2) :
    Plan (s.N*s.t^5) p fun b => Rated b (TSec.scalar P ha hne).s (TSec.scalar P ha hne).height 0 3 := by
  refine scalar_base ha hne le_rfl (by norm_num) (s.cancel _) (hh.trans ?_) s.Npos ?_
  · exact (le_add_of_nonneg_right zero_le_one).trans s.wall_big
  rw [s.cast_coin,div_self s.D0.ne',mul_one]
  exact mul_le_mul_of_nonneg_left (hh.trans (pow_le_pow_right₀ s.t1 (by decide))) s.N0.le

lemma scalar_row {g : ℕ} (hg : 0 < g)
    {j} {J : Node s.n} (hs : Slot s J j) (hh : Real.log g ≤ s.margin j) :
    Plan (mass j*s.t^5) p fun b => Rated b (g : Sec P) (Real.log g) 0 (3*s.n) := by
  rw [← intSec_s hg]
  have l := (intSec_height (pens:=P) hg).trans hh
  unfold intSec at l
  refine (scalar_base _ _ s.row_le (by positivity) (F:=3*s.n) ?_
    (l.trans hs.margin_le) (mass_pos j) ?_).map fun _ _ h => h.mono (intSec_height hg) le_rfl
  · rw [div_eq_iff s.D0.ne',← s.row_mul']; ring
  apply le_trans _ l
  refine mul_le_of_le_one_left (TSec.height_nonneg _) ?_
  rw [s.cast_coin,← mul_div_assoc,div_le_one s.D0, mul_comm]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.lo) (by positivity)).trans_eq s.row_mul'

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
