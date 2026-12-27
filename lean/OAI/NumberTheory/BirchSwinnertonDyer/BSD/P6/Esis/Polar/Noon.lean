module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Fuse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Peaks.Ridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Sheet

/-!
# Removing the cut

Integrate compact test differentials, via sector partition of unity.
Let the collar escape. Only the dbar-base component of the high pairing
survives against dK. Use the window FE there at s=t+2. Use the window
itself in the critical case at s=1.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate


open Plate Sector Set
open Complex (I)
open scoped Real

variable {t D : ℕ} {z : ℂ} {K : Label D → ℂ → ℂ}

namespace Peaks

variable (p : Peaks K)

include p in
lemma run (M) (hz : 0 < z.im) (v) :
    fderiv ℝ (K M) z v = v * deriv (K M) z := by
  rw [((p.hol M _ hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

lemma stylus_stable (M) (hz : z ∈ wide) :
    ∀ᶠ n in atTop, ∀ v, p.stylus n M z v = v * deriv (K M) z := by
  filter_upwards [p.firm_stable M ((show (1 : ℝ) / 2 < 3 / 4 by norm_num).trans hz.2)] with n hn v
  rw [stylus,hn.fderiv_eq]
  exact p.run M (pos hz) v

variable [NeZero D]

def swell (p : Peaks K) (t) : Surf (t+1) K where
  q M := deriv (K M)
  diff M z hz := (p.smooth M hz).differentiableAt (by simp)
  run M z hz v := by rw [p.run M hz]; simp [prism]
  rapid M := p.hasty M _
  cov γ M z hz := by
    obtain ⟨c,-,h⟩ := p.shift γ M
    have e : K (tag γ M) ∘ mz ↑γ =ᶠ[𝓝 z] (fun z => K M z + c) :=
      (open_sky.eventually_mem hz).mono h
    rw [e.fderiv_eq,fderiv_add_const]

def crest (p : Peaks K) : Surf 0 (star K) where
  q M z := conj (deriv (K M) z)
  diff M z hz := Complex.conjCLE.differentiableAt.comp z ((p.smooth M hz).differentiableAt (by simp))
  run M z hz v := by
    change fderiv ℝ (Complex.conjCLE ∘ K M) z v = _
    rw [(Complex.conjCLE.hasFDerivAt.comp z ((p.smooth M hz).differentiableAt (by simp)).hasFDerivAt).fderiv]
    change conj (fderiv ℝ (K M) z v) = _
    rw [p.run M hz,map_mul]; rfl
  rapid M := (p.hasty M _).conj

  cov γ M z hz := by
    obtain ⟨c,-,h⟩ := p.shift γ M
    have e : star K (tag γ M) ∘ mz ↑γ =ᶠ[𝓝 z] (fun z => star K M z + conj c) := by
      filter_upwards [open_sky.eventually_mem hz] with y hy
      change conj _ = conj (K M y) + _
      rw [h y hy,map_add]
    rw [e.fderiv_eq,fderiv_add_const]

lemma hasty_stylus (M v) : Hasty univ (fun n z => p.stylus n M z v) := p.hasty_firm M v

end Peaks

lemma Puffy.bar {α : Type*} {S : Set α} {f : α → ℂ → ℂ}
    (h : Puffy S f) : Puffy S (fun a z => conj (f a z)) :=
  ⟨_,h.choose_spec.conj⟩

lemma Hasty.sub {α : Type*} {S : Set α} {f g : α → ℂ → ℂ}
    (h : Hasty S f) (k : Hasty S g) : Hasty S (fun a z => f a z - g a z) :=
  (h.add (k.mul_left (Puffy.const (-1)))).congr (by simp [sub_eq_add_neg])

variable [NeZero D] {X : Type} [TopologicalSpace X] {B : Scene X} {β : B.Form}
  {c d : Tile D → ℚ} {α : Type*}

/-! ## Critical -/

lemma puffy_sheaf (hc : c 0 = 0) (M) (S : Set α) :
    Puffy S (fun _ => sheaf c M) :=
  puffy_wrap_one _ (fringe_zero hc _ M) (fringe_sum hc M) S

lemma hasty_bloom (p : Peaks K) (hc : c 0 = 0) (hd : d 0 = 0) (w M) :
    Hasty univ (fun n z => bloom c d w M z (p.stylus n M z)) := by
  have a := p.hasty_stylus M I
  have b := p.hasty_stylus M 1
  exact (((a.sub (b.mul_left (.const I))).add (a.conj.sub
    (b.conj.mul_left (.const I)))).mul_left (.const _)).mul_left
      ((((Puffy.const _).mul Puffy.inv_im).mul (puffy_sheaf hc M _)).mul (puffy_sheaf hd M _))

lemma sheaf_window (hc : c 0 = 0) (M) (hz : z ∈ wide) :
    window (-1) (fringe 0 c M) 1 z = lensSingle (-1) 1 * sheaf c M z :=
  (wrap_window _ (pos hz) (fringe_sum hc M) (by simp)).symm

lemma bloom_stable (p : Peaks K) (hc : c 0 = 0) (hd : d 0 = 0)
    (w M) (hz : z ∈ wide) :
    ∀ᶠ n in atTop, bloom c d w M z (p.stylus n M z) =
      (π / 2) * stripe p.crest c d w 1 M z := by
  have e : lensSingle (-1) 1 * lensSingle (-1) 1 = 1 / (π:ℂ)^2 :=
    (lensG_pair 0 1).trans lensG_center
  have e' : (π : ℂ) / 2 * (lensSingle (-1) 1 * lensSingle (-1) 1) = (2 * π : ℂ)⁻¹ := by
    rw [e]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  filter_upwards [p.stylus_stable M hz] with n hn
  rw [bloom,hn,hn,one_mul,map_mul,Complex.conj_I,stripe,jiblet,pow_zero,
    show port 0 = -1 from rfl,show stern 0 = -1 from rfl,
    sheaf_window hc M hz, sheaf_window hd M hz,
    show p.crest.q M z = conj (deriv (K M) z) from rfl]
  rw [div_eq_mul_inv (w M),mul_inv, ← e']
  generalize conj (deriv (K M) z) = k
  field_simp [Complex.I_ne_zero]
  ring

lemma Cold.integral {b : Book D 0 B} {θ : B.Form} {w} (k : Cold b θ c d w)
    (hD : 4 ≤ D) (hc : c 0 = 0) (hd : d 0 = 0) (h : Matches b K β) :
    B.integral (θ * β) = (π / 2) * ribbon h.toPeaks.crest c d w 1 := by
  let p := h.toPeaks
  let F (n) (M) (z) := bloom c d w M z (p.stylus n M z)
  have e (n) : B.integral (θ * β) = paint (F n) := by
    obtain ⟨φ,q⟩ := p.passage n b
    have m := k.clear hc hd
    rw [h.cutover q m.good m.closed, b.cut hD _ (fun x =>
      (m.good x).mul (good_rePart (q.smooth x))) ?_ (F n) (k.leaf hc hd q)]
    · simp only [Nat.zero_mul,Nat.zero_div,pow_zero,one_mul,paint]
    · refine q.compact.of_isClosed_subset (B.isClosed_supp _) ((B.supp_mul_right ..).trans
        (B.supp_subset (B.isClosed_supp _) fun x hx => ?_))
      simp [rePart_def,Stage.bar_apply,B.eq_zero_of_notMem_supp hx]
  rw [ribbon, ← paint_mul]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr e)
    (paint_tendsto (ℓ := atTop) (H := F) (hasty_bloom p hc hd w) univ_mem fun M _ hz =>
      tendsto_const_nhds.congr' ((bloom_stable p hc hd w M hz).mono fun _ => Eq.symm))

/-! ## High -/

variable (t)

lemma puffy_scroll (hc : c 0 = 0) (M j) (S : Set α) :
    Puffy S (fun _ z => scroll t c M z j) :=
  puffy_wrap_dual j (fringe_zero hc (t+1) M) (by simp; positivity) S

lemma puffy_chalk (hc : c 0 = 0) (hd : d 0 = 0) (M) (S : Set α) :
    Puffy S (fun _ => chalk t c d M) :=
  (((Puffy.const _).mul Puffy.inv_im).mul (puffy_scroll t hc M _ S)).mul (puffy_scroll t hd M _ S)

lemma hasty_dapple (p : Peaks K) (hc : c 0 = 0) (hd : d 0 = 0) (M) :
    Hasty univ (fun n z => dapple t c d M z (p.stylus n M z)) := by
  have a := p.hasty_stylus M I
  have b := (p.hasty_stylus M 1).mul_left (.const I)
  exact ((a.sub b).mul_left (puffy_chalk t hd hc M _).bar).add
    ((a.add b).mul_left ((Puffy.const _).mul (puffy_chalk t hc hd M _)))

def brine (D t : ℕ) : ℂ := (-1)^(t+1) * 2^(t+1) / (t+1) * factor D t ^ 2

def lull (D t : ℕ) : ℂ :=
  brine D t * ((-1)^t * ((D ^ t : ℂ)⁻¹)^2 / lensG (t+1) (t+2))

lemma lull_rear (Λ : ℂ → ℂ) :
    lull D t * (-4 * lensP (t+1) (-t) * Λ (-t)) = (-1)^t * rear Λ t / (2*π) := by
  rw [lull, brine, lensP_high,lensG_high,rear,factor,Nat.factorial_succ]
  push_cast
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht : (t:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero t)
  have hf : (t.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  rw [div_pow ((D:ℂ)^t * _) _ 2,
    pow_right_comm (2 * (π:ℂ) * Complex.I) (t+2) 2,
    mul_pow (2 * (π:ℂ)) Complex.I 2, Complex.I_sq, mul_pow _ (-1:ℂ),
    pow_right_comm (2 * (π:ℂ)) 2 (t+2)]
  field_simp
  ring

lemma scroll_window (hc : c 0 = 0) (M j) (hz : z ∈ wide) :
    scroll t c M z j = lensSign j * ((D : ℂ)^t)⁻¹ / lensSingle j (t+2) *
      window j (fringe (t+1) c M) (-t) z := by
  have hs : 0 < (t+2 : ℂ).re := by simp; positivity
  rw [div_mul_eq_mul_div,eq_div_iff (lensSingle_ne_zero _ hs), mul_comm]
  have e := window_poisson j (pos hz) (fringe_zero hc (t+1) M) hs
  rw [show (2-(t+2) : ℂ) = -t by ring,Complex.cpow_neg,Complex.cpow_natCast] at e
  exact e

lemma dapple_stable (p : Peaks K) (hc : c 0 = 0) (hd : d 0 = 0)
    (a : ℂ) (M) (hz : z ∈ wide) :
    ∀ᶠ n in atTop, a * dapple t c d M z (p.stylus n M z) =
      lull D t * stripe (p.swell t) c d (fun _ => a) (-t) M z := by
  filter_upwards [p.stylus_stable M hz] with n hn
  rw [dapple,hn,hn,one_mul,sub_self,mul_zero,zero_add,chalk,
    show (t+2 : ℤ) = port (t+1) by simp [port]; omega,
    show (-t : ℤ) = stern (t+1) by simp [stern],
    scroll_window t hc M _ hz,scroll_window t hd M _ hz,
    bobbin,show -2 * I = 2 * -I by ring,mul_pow 2 (-I),
    stripe,jiblet, show (p.swell t).q M z = deriv (K M) z from rfl,
    lull, brine, ← lensG_pair, ← lensSign_pair t]
  simp only [div_eq_mul_inv,mul_inv]
  ring

variable {t}

lemma Vault.integral {b : Book D t B} {Ad : Submodule ℚ B.Form} {r s : Rime b Ad}
    (hr : Vault r c) (hs : Vault s d) (hD : 4 ≤ D) (h : Matches b K β) (a : ℚ) :
    a • B.integral (pair r s * β) =
      ((-1)^(t*(t+1)/2) * (lull D t *
        ribbon (h.toPeaks.swell t) c d (fun _ => a) (-t))).re := by
  let p := h.toPeaks
  let F (n) (M) (z) := dapple t c d M z (p.stylus n M z)
  have e (n) : a • B.integral (pair r s * β) =
      ((-1)^(t*(t+1)/2) * paint (fun M z => a * F n M z)).re := by
    obtain ⟨φ,q⟩ := p.passage n b
    have cr := hr.1.clear
    have cs := hs.1.clear
    have j : B.integral (tilt r s * φ) = (-1)^(t*(t+1)/2) * paint (F n) :=
      b.cut hD _ (fun x => (good_tilt cr cs x).mul (q.smooth x))
        (q.compact.of_isClosed_subset (B.isClosed_supp _) (B.supp_mul_right ..)) _ (hr.leaf hs q)
    rw [tilt_cut h q cr cs,j, paint_mul, mul_left_comm _ (a : ℂ)]
    simp [Rat.smul_def,Complex.mul_re]
  rw [ribbon, ← paint_mul]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr e)
    (((Complex.continuous_ofReal.comp Complex.continuous_re).tendsto _).comp
     ((paint_tendsto (ℓ := atTop) (H := fun n M z => a * F n M z)
      (fun M => (hasty_dapple t p hr.1.zero hs.1.zero M).mul_left (.const _))
      univ_mem fun M _ hz => tendsto_const_nhds.congr'
        ((dapple_stable t p hr.1.zero hs.1.zero a M hz).mono fun _ => Eq.symm)).const_mul _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
