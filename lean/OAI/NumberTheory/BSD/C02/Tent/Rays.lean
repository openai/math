module
public import OAI.NumberTheory.BSD.C02.Tent.Expansion
public import OAI.NumberTheory.BSD.C02.LA.BellEnergy
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C02.Model.Active

/-!
# Energy of staff and box rays

These are the c- and X-rays. For both the mirror kernel is simple.
Also provides the general passage to `Note.Energy` for later use.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Momentum Scene Plane
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology Classical

variable {K : NF} {s : Scale} {p : Nat.Primes} {H h k : ℝ}

theorem log_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

/-! ## Staff

Two staff tensors price as four records. Their roof (supremum of
linear forms) is a max of two terms, yielding the mirror identity.
The profile is simply `r⁺` and the multiplicity is the log-base-p
register size. -/
namespace Staff

variable (p)

theorem profile : Profile p 1 p.val (fun _ r => r⁺) where
  pos := zero_lt_one
  ab := by exact_mod_cast p.property.one_lt.le
  sub := by rw [mul_one]
  cont := by intro; fun_prop
  le _ _ := le_rfl
  off _ _ hr h := (hr.2.not_ge (by rwa [mul_one])).elim
  tend r hr := by rw [posPart_eq_self.mpr ((zero_lt_one.trans hr.1).le)]; exact tendsto_const_nhds

def load (A : Slot) : ℝ := Real.log (Nat.card A) / Real.log p.val

theorem load_nonneg (A : Slot) : 0 ≤ load p A :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.card_pos (α:=A))) (log_pos p).le

theorem width (A : Slot) :
    load p A * Real.log p.val = Real.log (Nat.card A) :=
  div_mul_cancel₀ _ (log_pos p).ne'

theorem tendsto (U : HeckeWeil.Ent.Reg s.ent) :
    Tendsto (fun n => load p (letter U n) / ((n:ℝ)*s.M n)) divF
      (𝓝 (U.rate / Real.log p.val)) :=
  (U.tendsto_rate.div_const _).congr fun n => by
    unfold load
    change _⁻¹ * Real.log (Nat.card (letter U n)) / _ = _
    ring

variable (n d : ℕ+)

abbrev foot (h : ℝ) := vert (n * h / d)

theorem up (hh : 0 ≤ h) (q : Plane) :
    ⟪foot n d h, q⟫⁺ = n*h*(freq d q)⁺ := by
  rw [foot, inner_vert, posPart_def, posPart_def,
    mul_max_of_nonneg _ _ (by positivity : 0 ≤ n*h), mul_zero]
  congr 1
  unfold freq; ring

def b (A : Slot) (h r : ℝ) := load p A * (n*h*r⁺)

theorem stipend_b (A : Slot) (hh : 0 ≤ h) :
    stipend p 1 d (b p n A h) =
      -(Real.log (Nat.card A) * (n*h/d)) / 2 := by
  simp only [stipend, b, ←up n d hh]
  rw [integral_const_mul, (shellAt_shell zero_lt_one).integral_inner_posPart,
    foot, LinearIsometry.norm_map, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ←mul_assoc, width]

private def sites (H h k : ℝ) : Finset Plane :=
  {wall H, foot n d h + wall H, 0, foot n d k}

private theorem ne_sites : (sites n d H h k).Nonempty :=
  ⟨wall H, by simp [sites]⟩

private abbrev roof (H h k : ℝ) (q : Plane) :=
  (sites n d H h k).sup' (ne_sites ..) (fun x => ⟪x, q⟫)

private theorem roof_eq (hh : 0 ≤ h) (hk : 0 ≤ k) (q : Plane) :
    roof n d H h k q =
      max (-(H*q.snd) + n*h*(freq d q)⁺) (n*k*(freq d q)⁺) := by
  unfold roof sites
  rw [Finset.sup'_insert (by simp), Finset.sup'_insert (by simp),
    Finset.sup'_insert (by simp), Finset.sup'_singleton,
    inner_add_left, inner_wall, inner_zero_left, ← up n d hh, ← up n d hk,
    posPart_def, posPart_def]
  cash only []

private theorem cart (A : Slot) :
    (hold p (wall H) id + hold p (foot n d h + wall H) id) +
    (hold p 0 id + hold p (foot n d k + 0) id) =
    ∑ x ∈ sites n d H h k, (hold p x id : Cart p A) := by
  refine eq_of_forall_ge_iff fun _ => ?_
  simp [sites, and_assoc]

variable [Timbre] [RunFacts] [Chime.API] [CourierAPI]

theorem charge (A : Slot) (hH : 0 < H) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    Charged (p := p) 1 n d H (simpleG n (load p A) (h-k) (·⁺))
      (fun _ => Silk.staff _ A (n*h/d))
      (fun _ => Silk.staff _ A (n*k/d)) := by
  have c (w : ℝ) : Continuous (b p n A w) := by unfold b; fun_prop
  have sh := shellAt_shell (p := p) (d := d) zero_lt_one
  refine charge_center zero_lt_one hH (width p A) (c h) (c k)
    (by rw [stipend_b _ _ _ _ hh]; exact caption_staff ..)
    (by rw [stipend_b _ _ _ _ hk]; exact caption_staff ..)
    (F := fun q => load p A * roof n d H h k q)
    ((sh.integrableOn_sup' (ne_sites ..)).const_mul _) ?_ ?_
  · intro M
    rw [cart, CourierAPI.cost_records _ (ne_sites ..) Function.injective_id,
      integral_const_mul, sh.integral_sup' (ne_sites ..), ←mul_assoc, width, mul_comm]
  · intro r u z _ hu e
    have snd (y) : (xy ((d:ℝ)*r) y).snd = (y : ℝ) := rfl
    rw [roof_eq _ _ hh hk, roof_eq _ _ hh hk, snd, snd, mul_neg, neg_neg, freq_xy, freq_xy]
    unfold b simpleG
    rw [← mirror_max _ h k (f := (·⁺)) (posPart_nonneg _) hu e]
    ring

end Staff

/-! ## X

For a single coordinate: the price is accounted for by `Mail`,
with the branch contribution mirroring as in the staff case, and
with the bare-record contribution absorbed in baseline (the low
and high roofs in the mail calculus). Over all coordinates this
gives the simple kernel, with profile ψ and multiplicity the branch
order times coordinate count. -/
namespace Box
open Bud

variable (T : Target K s)

theorem ratio : b T / a T = Real.exp T.B.band.ell := by
  rw [Band.exp_ell, b, a]; simp [div_eq_mul_inv, mul_comm]

theorem a_pos : 0 < a T := inv_pos.mpr T.B.band.upper_pos

theorem ab : a T < b T := (one_lt_div (a_pos T)).mp (by
  rw [ratio]; exact Real.one_lt_exp_iff.mpr T.B.band.ell_pos)

theorem bp : b T < p.val * a T := by
  rw [←div_lt_iff₀ (a_pos T), ratio]
  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast p.property.pos)).mp (band_ell_lt_log ..)

theorem profile (p : Nat.Primes) : Profile p (a T) (b T) (ψ T) where
  pos := a_pos T
  ab := (ab T).le
  sub := (bp T).le
  cont _ := continuous_flare
  le n r := by
    rcases (flare_nonneg (a T) (b T) n r).eq_or_lt with h|h
    · exact h.ge.trans (posPart_nonneg _)
    exact (flare_le ((a_pos T).trans (flare_pos_mem h).1).le).trans (le_posPart _)
  off _ _ _ h := flare_eq_zero fun g => g.2.not_ge h
  tend _ := tendsto_flare (a_pos T)

def load (n : ℕ+) : ℝ := Nat.card (T.X n) * order T n

theorem load_nonneg (n : ℕ+) : 0 ≤ load T n := by unfold load; positivity

def factor := T.X.mult * T.B.h

theorem mass : factor T * Real.log (b T / a T) = T.mass := by
  rw [ratio, Real.log_exp, factor, mul_assoc]; rfl

theorem tendsto_order :
    Tendsto (fun n => order T n / (n:ℝ)) divF (𝓝 T.B.h) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ+ => T.B.h + 1/n) divF _ by
      simpa using (tendsto_real.const_div_atTop 1).const_add T.B.h) ?_ ?_
  · intro n
    exact (le_div_iff₀' (by positivity)).mpr (Nat.le_ceil _)
  · intro n
    have h : 0 ≤ n * T.B.h := mul_nonneg (by positivity) T.B.pos.le
    refine (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one h).le (by positivity)).trans ?_
    exact le_of_eq (by field_simp)

theorem tendsto :
    Tendsto (fun n => load T n / ((n:ℝ) * s.M n)) divF (𝓝 (factor T)) := by
  refine (T.X.tendsto_mult.mul (tendsto_order T)).congr fun n => ?_
  rw [load, Nat.card_eq_fintype_card]; ring

variable (n d : ℕ+)

theorem ψ_nonneg (r) : 0 ≤ ψ T n r := flare_nonneg ..

theorem ψ_zero {q : Plane} (hq : q ∉ shellAt p (a T) d) : ψ T n (freq d q) = 0 := by
  apply flare_eq_zero
  intro h
  apply hq
  change |freq d q| ∈ band _ _
  rw [abs_of_pos ((a_pos T).trans h.1)]
  exact ⟨h.1, h.2.trans (bp T)⟩

theorem integral_ψ :
    (∫ q, ψ T n (freq d q) ∂Λ Plane) = (∫ r, ψ T n r ∂rayLaw) / d := by
  have m : Measurable (freq d) := by unfold freq; fun_prop
  have c : Continuous (ψ T n) := continuous_flare
  have hd : 0 < (d:ℝ)⁻¹ := by positivity
  have eq : freq d = ((d:ℝ)⁻¹ * ·) ∘ (fun q => q.fst) :=
    funext fun _ => by simp [freq, div_eq_mul_inv, mul_comm]
  rw [← integral_map m.aemeasurable c.aestronglyMeasurable, eq,
    ←Measure.map_map (by fun_prop) (by fun_prop), lambda_map_fst, rayLaw_map_mul hd.ne',
    abs_of_pos hd, integral_smul_measure, ENNReal.toReal_ofReal hd.le, smul_eq_mul]
  ring

def cent (h r : ℝ) := order T n * (n * h * ψ T n r)

theorem cont (h : ℝ) : Continuous (cent T n h) := by unfold cent ψ; fun_prop

theorem stipend_cent (h : ℝ) :
    stipend p (a T) d (cent T n h) = bonus T n d h := by
  unfold stipend cent
  rw [integral_const_mul, integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => ψ_zero T n d),
    integral_ψ, bonus]
  ring

def mark (h : ℝ) (x : Plane) : Mail :=
  .mark x (fun q => n*h*ψ T n (freq d q))

theorem on_mark (h : ℝ) (x : Plane) :
    (mark T n d h x).On (shellAt p (a T) d) := by
  rw [mark, Mail.on_mark]
  exact ⟨fun _ hq => by rw [ψ_zero T n d hq, mul_zero],
    ((((flare_isTent ..).comp_div (by positivity)).integrable_fst).const_mul _).pos_part⟩

private def pair (H h k : ℝ) := (mark T n d h (wall H)).join (mark T n d k 0)

private theorem low (q : Plane) :
    (pair T n d H h k).low q = max (-(H*q.snd)) 0 := by
  simp only [pair, mark, Mail.low, inner_wall, inner_zero_left]

private theorem high (q : Plane) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    (pair T n d H h k).high q =
      max (-(H*q.snd) + n*h*ψ T n (freq d q)) (n*k*ψ T n (freq d q)) := by
  have := ψ_nonneg T n (freq d q)
  simp only [pair, mark, Mail.high, inner_wall, inner_zero_left, zero_add]
  rw [posPart_eq_self.mpr (by positivity), posPart_eq_self.mpr (by positivity)]

private def fee (γ H h k : ℝ) (q : Plane) :=
  γ * (pair T n d H h k).low q + order T n * (pair T n d H h k).high q

private theorem mirror (hh : 0 ≤ h) (hk : 0 ≤ k) (γ : ℝ) {r u z : ℝ}
    (hu : 0 ≤ u) (e : H*z = n * |r| * u) :
    fee T n d γ H h k (xy (d*r) z) + fee T n d γ H h k (xy (d*r) (-z))
      - cent T n h r - cent T n k r - (γ + order T n)*(H*z)
    = simpleG n (order T n) (h-k) (ψ T n) r u := by
  have snd (y) : (xy ((d:ℝ)*r) y).snd = (y : ℝ) := rfl
  have hz : 0 ≤ H*z := by rw [e]; positivity
  unfold fee cent simpleG
  rw [low, low, high _ _ _ _ hh hk, high _ _ _ _ hh hk, snd, snd, freq_xy, freq_xy,
    mul_neg, neg_neg, max_eq_right (neg_nonpos.mpr hz), max_eq_left hz,
    ←mirror_max _ _ _ (ψ_nonneg T n r) hu e]
  ring

variable (N : Modulus)

def γ (p : Nat.Primes) := boxWeight p T.F.deg (N.val n) (order T n)

theorem width (p : Nat.Primes) :
    (γ T n N p + order T n) * Real.log p.val = Real.log (Nat.card (row T N n)) := by
  have c : Nat.card T.F.Ix = T.F.deg := (Nat.card_eq_fintype_card).trans T.F.card_ix
  rw [γ, boxWeight, sub_add_cancel, div_mul_cancel₀ _ (log_pos p).ne',
    (full T N n).card, c, Nat.cast_pow, Real.log_pow]

private theorem pair_cart (v : K.Pl) :
    (pair T n d H h k).cart (color T v) (sym T N n) (order T n) =
      Bud.cart T N v n d h ident (wall H) + Bud.cart T N v n d k ident 0 := by
  simp only [pair, mark, Mail.cart]
  rfl

variable [Timbre] [RunFacts] [Charge] [Chime.API] [CourierAPI] {T} {N}
variable {v : K.Pl} {bud : Bud T} (hb : bud.Displays (fun C => C.run)) (hr : Room T N v)
include hb hr

theorem charge_chip (hH : 0 < H) (hh : 0 ≤ h) (hk : 0 ≤ k) (ih : h ≤ n) (ik : k ≤ n) :
    Charged (a T) n d H (simpleG n (order T n) (h-k) (ψ T n))
      ((bud.chip N v).dilate h n d) ((bud.chip N v).dilate k n d) := by
  have on : (pair T n d H h k).On (shellAt v.1 (a T) d) :=
    (on_mark ..).join (on_mark ..)
  have sh := shellAt_shell (p := v.1) (d := d) (a_pos T)
  refine charge_center (a_pos T) hH (width T n N v.1) (cont T n h) (cont T n k)
    (by rw [stipend_cent]; exact caption_chip _ _ _ _ hb hh ih _)
    (by rw [stipend_cent]; exact caption_chip _ _ _ _ hb hk ik _)
    (F := fee T n d (γ T n N v.1) H h k)
    (on.integrableOn_bill sh ..)
    ?_ (fun _ _ _ _ hu e => mirror T n d hh hk _ hu e)
  intro M
  rw [← pair_cart]
  exact CourierAPI.cost_mail sh M (color T v) (N.pos n) (hr n) (full T N n) on

theorem charge (hH : 0 < H) (hh : 0 ≤ h) (hk : 0 ≤ k) (ih : h ≤ n) (ik : k ≤ n) :
    Charged (a T) n d H (simpleG n (load T n) (h-k) (ψ T n))
      ((bud.X N v).dilate h n d) ((bud.X N v).dilate k n d) := by
  have eq y : (bud.X N v).dilate y n d = _ := funext (fun _ => X_dilate ..)
  have g : simpleG n (load T n) (h-k) (ψ T n) =
      fun r u => Nat.card (T.X n) * simpleG n (order T n) (h-k) (ψ T n) r u :=
    funext (fun _ => funext fun _ => mul_assoc ..)
  rw [eq, eq, g]
  exact ((charge_chip n d hb hr hH hh hk ih ik).repeat (T.X n)).reindex _

end Box

/-! ## Energy criterion -/

variable {A : Row ℕ+} {a B : ℝ}

/-- From single-copy sales with good mirror kernel to Energy.
This packages all the uniformity required in the radial scale d
and separation H; see `LA/Energy`. -/
theorem energy [Chime.API] [Rot.InvariantPF] (v : K.Pl) {x y : Note v.1 A}
    {G : ℕ+ → ℝ → ℝ → ℝ}
    (ha : 0 < a)
    (good : ∀ᶠ n in divF, Good v.1 a B (G n))
    (charge : ∀ᶠ n in divF, ∀ d H, 0 < H →
      Charged a n d H (G n) (x n d) (y n d))
    {j : ℝ → ℝ} (hj : Continuous j)
    (limit : ∀ u, 0 ≤ u →
      Tendsto (fun n => J v.1 a (G n) u / ((n:ℝ)^2 * s.M n)) divF (𝓝 (j u))) :
    Note.Energy s x y (2 * ∫ u in Ioi 0, j u) := by
  refine ⟨_, tendsto_bill ha good hj limit, 3*B, ?_⟩
  filter_upwards [good, charge] with n g c
  refine ⟨g.bill_nonneg, fun d H hH => ?_⟩
  obtain ⟨_, m, h⟩ := c d H hH
  exact ⟨_, fun _ e => h.expands (v := v) e, mirror_bound ha g hH m⟩

private theorem ray {x : Note p A} {M : ℝ} (hx : x.Fits)
    (collapse : ∀ n d,
      Silk.bell p (x.dilate 0 n d) = Silk.bell p (Note.origin p A n d))
    (energy : ∀ h k, 0 ≤ h → 0 ≤ k →
      Note.Energy s (x.dilate h) (x.dilate k) ((h-k)^2 * M)) :
    Note.Ray s x M := by
  have ho := Note.fits_origin p A
  have hz := hx.dilate 0
  have c := Eventually.of_forall (f := divF) collapse
  refine ⟨fun h hh => ?_, fun h k hh hk => energy h k hh.le hk.le⟩
  have f := hx.dilate h
  refine ⟨f, by simpa using energy h h hh.le hh.le, ?_, ?_⟩
  · simpa using (energy h 0 hh.le le_rfl).congr_bell f hz f ho
      (.of_forall fun _ _ => rfl) c
  · simpa using (energy 0 h le_rfl hh.le).congr_bell hz f ho f c
      (.of_forall fun _ _ => rfl)

variable [Chime.API] [Rot.InvariantPF]

private theorem simple_energy (v : K.Pl) {x y : Note v.1 A}
    {L : ℕ+ → ℝ} {l b M : ℝ} {f : ℕ+ → ℝ → ℝ}
    (g : Profile v.1 a b f)
    (nn : ∀ n, 0 ≤ L n)
    (lim : Tendsto (fun n => L n / ((n:ℝ)*s.M n)) divF (𝓝 l))
    (mass : l * Real.log (b/a) = M)
    (charge : ∀ᶠ n in divF, ∀ d H, 0 < H →
      Charged a n d H (simpleG n (L n) h (f n)) (x n d) (y n d)) :
    Note.Energy s x y (h^2 * M) := by
  rw [←mass, ←integral_tent]
  exact energy v g.pos (.of_forall fun n => g.good (nn n) h) charge
    (by fun_prop) (fun _ hu => g.tendsto lim h hu)

variable [Timbre] [RunFacts] [CourierAPI]

theorem staff_ray (v : K.Pl) (s : Scale) (U : HeckeWeil.Ent.Reg s.ent) :
    Note.Ray s (Note.staff v.1 (letter U) 1) U.rate := by
  apply ray (Note.fits_staff ..)
  · rw [Note.dilate_staff, zero_mul]
    exact fun _ _ => (Note.bell_staff_zero ..).symm
  intro h k hh hk
  rw [Note.dilate_staff, Note.dilate_staff, mul_one, mul_one]
  exact simple_energy v (Staff.profile _) (fun n => Staff.load_nonneg ..)
    (Staff.tendsto _ U) (by rw [div_one, div_mul_cancel₀ _ (log_pos _).ne'])
    (.of_forall fun _ _ _ hH => Staff.charge _ _ _ _ hH hh hk)

theorem X_ray [Charge] {T : Target K s} {b : Bud T}
    (hb : b.Displays (fun C => C.run)) {N : Modulus} {v : K.Pl}
    (hr : Bud.Room T N v) :
    Note.Ray s (b.X N v) T.mass := by
  apply ray (Bud.fits_X ..) (fun _ _ => Box.collapse _ _ _ _ hb)
  intro h k hh hk
  refine simple_energy v (Box.profile T _) (Box.load_nonneg T)
    (Box.tendsto T) (Box.mass T) ?_
  filter_upwards [tendsto_real.eventually (eventually_ge_atTop h),
    tendsto_real.eventually (eventually_ge_atTop k)] with n ih ik d H hH
  exact Box.charge n d hb hr hH hh hk ih ik

end OAI.NumberTheory.BSD.C02.Tent
