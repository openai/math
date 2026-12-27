module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Profile.ProfileCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Fricke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.CoeffAPI
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Euler comparison: implementation

Besides the transfer theorems established for weak modularity we need
an argument for local exponent two, a good auxiliary prime, and a way
to transport arbitrary complex symbols (with integral Hecke spectrum
away from bad places) to the spectral setting.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace EulerImpl

open Auto Common Profile Filter Topology

/-!
## From second local exponent to ramified inertia trace

Shift to principal level one, i.e. to the center of the path of length two.
Both upper-unipotent and lower-unipotent averages vanish. On a packet
with unipotent inertia the unoriented path picture forces all conjugate
averages to vanish as well; this is the super sector, which however
doesn't allow unipotent inertia.
-/

namespace Second

open Auto.GL2 hiding smul_zero

variable {q : Nat.Primes}

/-! ### Shift -/

private def d (q : Nat.Primes) : GL2 ℚ_[q] :=
  diag (uniformizer q) 1

private theorem d_fricke (q : Nat.Primes) :
    d q * frickeLocal q 2 = weylLocal q * scalar (uniformizer q) := by
  rw [frickeLocal_eq, weylLocal, d, ← mul_assoc, diag_mul,
    mul_assoc, ← diag_self, diag_mul, swap_diag, pow_two, one_mul, mul_one, one_mul]

variable {V : Type*} [AddCommGroup V] [DistribMulAction G V] {x : V}

private theorem central_conj {M : Type*} [Group M] {z : M}
    (hz : ∀ g, Commute z g) (g h : M) :
    (g*z)⁻¹ * (h * (g*z)) = g⁻¹ * h * g := by
  rw [mul_inv_rev, ← mul_assoc h, mul_assoc, ← mul_assoc g⁻¹, ← (hz _).eq,
      inv_mul_cancel_left, mul_assoc]

private theorem shift (hx : FixedAt q (LocalLevel.borel q 2) x)
    (k : GL2 ℤ_[q]) (h : reduceK q k 0 1 = 0) (h' : reduceK q k 1 0 = 0) :
    hereK q k • diagL q • x = diagL q • x := by
  change here q (includeK q k) • here q (d q) • x = here q (d q) • x
  symm
  rw [← mul_smul, ← map_mul]
  apply hx.smul_eq
  rw [mem_borel_image]
  constructor
  · have hz : d q = swap * weylLocal q := by
      rw [weylLocal, ← mul_assoc, swap_mul_swap, one_mul]; rfl
    have hh : swap⁻¹ * k * swap ∈ (iw q).sub := by
      simp [mem_iw, mul_apply, h]
    simpa only [hz, map_mul, map_inv, includeK_swap, mul_inv_rev, mul_assoc] using
      (mem_iw_iff_conj _).mp hh
  · rw [← mul_assoc, ← mul_inv_rev, mul_assoc, mul_assoc, d_fricke,
        central_conj (scalar_commute _), ← mem_iw_iff_conj, mem_iw]
    exact h'

/-- Properties at the midpoint of the length-two path. -/
private structure Centered (q : Nat.Primes) (v : V) : Prop where
  fixed : FixedAt q (LocalLevel.ball q 1) v
  diag (a : (ZMod q)ˣ) : hereF q (GL2.diag a 1) • v = v
  cut : usum q v = 0
  reverse : usum q (hereF q swap • v) = 0

private theorem centered (hx : FixedAt q (LocalLevel.borel q 2) x) (hc : Central x)
    (hu : up q x = 0) {σ : ℤ} (he : fricke q 2 • x = σ • x) :
    Centered q (diagL q • x) := by
  have h : FixedAt q (LocalLevel.ball q 1) (diagL q • x) := by
    intro k hk
    rw [LocalLevel.mem_ball_one] at hk
    exact shift hx k (by rw [hk]; rfl) (by rw [hk]; rfl)
  have cut : usum q (diagL q • x) = 0 := by
    simpa only [usum_apply, up_apply, mul_smul, h.unip_eq] using hu
  have rev : hereF q swap • diagL q • x = diagL q • fricke q 2 • x := by
    rw [h.hereF_eq reduceK_swap, ← mul_smul, ← mul_smul]
    change weyl q • x = (here q (d q) * here q (frickeLocal q 2)) • x
    rw [← map_mul, d_fricke, map_mul, here_weylLocal, mul_smul,
        hc (here q _) (here_scalar_mem_center _)]
  refine ⟨h, fun a => shift hx _ ?_ ?_, cut, ?_⟩
  · simp
  · simp
  · rw [rev, he, smul_comm, map_zsmul, cut, smul_zero]

/-! ### Double cosets -/

private theorem zero_double_coset {W : Type*} [AddCommGroup W]
    (torsion : ∀ y : W, (q.val - 1) • y = 0 → y = 0)
    (f : GL2 (ZMod q) → W)
    (left : ∀ b ∈ GL2.borel (ZMod q), ∀ g, f (b*g) = f g)
    (right : ∀ a g, f (g * diag a 1) = f g)
    (start : f 1 = 0)
    (finish : f swap = 0)
    (total : ∑ i, f (swap * upper i) = 0)
    (g : GL2 (ZMod q)) :
    f g = 0 := by
  -- All intermediate values agree.
  let c := f (swap * upper 1)
  have values (i : ZMod q) : f (swap * upper i) = c - (if i=0 then c else 0) := by
    split
    · subst i; simp [finish]
    rename_i h
    let a : (ZMod q)ˣ := Units.mk0 i h
    have eq := diag_upper a 1 1
    rw [mul_one, inv_one, Units.val_one, mul_one] at eq
    change _ = upper i * _ at eq
    rw [← right a, mul_assoc, ← eq, ← mul_assoc, swap_diag, mul_assoc, left, sub_zero]
    rfl
  have c0 : c = 0 := by
    simp [values, Finset.sum_sub_distrib] at total
    apply torsion
    rwa [sub_nsmul c q.prop.one_lt.le, one_nsmul, ← sub_eq_add_neg]
  by_cases h : g 1 0 = 0
  · exact (mul_one g ▸ left _ h 1).trans start
  let i := g 1 1 / g 1 0
  have hb : g * (swap * upper i)⁻¹ ∈ GL2.borel (ZMod q) := by
    simp [GL2.mem_borel, mul_apply, i, mul_div_cancel₀ _ h]
  rw [← inv_mul_cancel_right g (swap * upper i), left _ hb, values, c0]
  simp

/-! ### Trace test -/

variable {p : Nat.Primes} {t : Packet p} {ρ : GRep Gℚ (Cp p)}

private theorem trace_centered {v : Spectral t} (hv : Centered q v)
    (hq : q ≠ p) (hr : Regular ρ) (hn : v ≠ 0) (hw : Wave ρ v)
    {τ : Gq q} (ht : IsTameGen τ) :
    ρ.tr (loc q τ) ≠ 2 := by
  intro he
  suffices hs : Super q v from hw.nonsplit hr hn hq ht hs (z := 1)
    (by rw [he]; simp [one_add_one_eq_two]) (one_pow _)
  refine ⟨hv.fixed, zero_double_coset ?_ _ ?_ ?_ ?_ hv.reverse ?_⟩
  · intro y
    rw [← Nat.cast_smul_eq_nsmul (Cp p), smul_eq_zero]
    exact fun h => h.resolve_left (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt q.prop.one_lt))
  · intro b hb g
    have h := hv.fixed.hereF_translate g
    have w : Wave ρ (usum q (hereF q g • v)) := by
      rw [usum_apply]
      exact Wave.sum _ (fun _ => (hw.translate _).translate _)
    rw [hv.fixed.hereF_mul, h.usum_borel hb]
    exact (fixedAt_iw_iff_hereF.mp (w.iw_of_trace hq ht h.usum he)).2 b hb
  · intro a g; rw [hv.fixed.hereF_mul, hv.diag]
  · rw [hv.fixed.hereF_one, hv.cut]
  · simp only [hv.fixed.hereF_mul, ← map_sum, ← Finset.smul_sum,
        ← usum_apply, hv.cut, smul_zero, map_zero]

theorem ramified {v : Spectral t}
    (hq : q ≠ p) (hr : Regular ρ) (hn : v ≠ 0) (hw : Wave ρ v)
    (hx : FixedAt q (LocalLevel.borel q 2) v)
    (hu : up q v = 0) {σ : ℤ} (he : fricke q 2 • v = σ • v) :
    ∃ i ∈ Iq q, ρ.tr (loc q i) ≠ 2 := by
  obtain ⟨τ, ht⟩ := exists_isTameGen q
  exact ⟨τ, ht.mem, trace_centered (centered hx v.central hu he) hq hr
    (by rw [Ne, ← smul_zero (diagL q), smul_left_cancel_iff]; exact hn) (hw.translate _) ht⟩

end Second

/-! ## An auxiliary prime -/

private theorem prime_factor {n : ℕ} (hn : n % 4 = 3) :
    ∃ p : Nat.Primes, p.val ∣ n ∧ p.val % 4 = 3 := by
  induction n using Nat.recOnMul with
  | zero | one => cases hn
  | prime p hp => exact ⟨⟨p, hp⟩, dvd_rfl, hn⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at hn
    have fin : ∀ i j : Fin 4, (i.val * j.val) % 4 = 3 → i.val = 3 ∨ j.val = 3 := by decide
    rcases fin ⟨a%4, by omega⟩ ⟨b%4, by omega⟩ hn with h|h
    · exact (ha h).imp fun _ => And.imp_left (dvd_mul_of_dvd_left · _)
    · exact (hb h).imp fun _ => And.imp_left (dvd_mul_of_dvd_right · _)

/-- For d negative, force -d to be a square mod p, for an arbitrarily
large p ≡ 3 mod 4. -/
private theorem nonsquare {d : ℤ} (hd : d < 0) (B : ℕ) :
    ∃ p : Nat.Primes, B < p.val ∧ ¬ IsSquare (d : ZMod p) := by
  let b := B.factorial
  let m := (-d).toNat
  let n := 4 * (m * b^2) - 1
  have en : n + 1 = 4 * (m * b^2) :=
    Nat.sub_add_cancel (Nat.mul_pos (by decide)
      (Nat.mul_pos (by omega) (pow_pos (Nat.factorial_pos _) _)))
  obtain ⟨p, hp, h3⟩ := prime_factor (show n % 4 = 3 by omega)
  have hz := (ZMod.natCast_eq_zero_iff n p).mpr hp
  have hm : (m : ZMod p) = -(d : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -d), Int.cast_neg]
  have eq := congrArg (Nat.cast (R := ZMod p)) en
  push_cast at eq
  rw [hz, zero_add, hm] at eq
  refine ⟨p, ?_, ?_⟩
  · by_contra! h
    rw [(ZMod.natCast_eq_zero_iff b p).mpr (Nat.dvd_factorial p.prop.pos h)] at eq
    simp at eq
  · rintro ⟨x, hx⟩
    have hs : IsSquare (-1 : ZMod p) := by
      refine ⟨2 * x * b, ?_⟩
      rw [hx] at eq
      linear_combination -eq
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card] at hs
    exact hs h3

variable {p q : Nat.Primes} {E : EC ℚ} {ρ : GRep Gℚ ℤ_[p]}

private theorem comm_trace {k : Type*} [Field k] [TopologicalSpace k]
    (r : GRep Gℚ k) (hc : r qbarConj = signMat _)
    {x : Gℚ} (hx : r x 0 1 * r x 1 0 ≠ 0) (h2 : (2 : k) ≠ 0)
    (g : Gℚ) (hg : g * (qbarConj * x) = x * qbarConj) :
    r.tr g ≠ (r g).det + 1 := by
  intro he
  have zero : (r g - 1).det = 0 := by
    simp [GRep.tr, Matrix.trace_fin_two, Matrix.det_fin_two] at he ⊢
    linear_combination -he
  have ne : (r (x*qbarConj) - r (qbarConj*x)).det ≠ 0 := by
    have nz := mul_ne_zero (pow_ne_zero 2 h2) hx
    convert nz using 1
    simp only [map_mul, hc, Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp [signMat]
    ring
  rw [← hg, map_mul, ← sub_one_mul, Matrix.det_mul, zero, zero_mul] at ne
  exact ne rfl

private theorem packet_aux (hf : Framed E p ρ) (hc : ρ qbarConj = signMat _)
    (hp : 2 < p.val) (h2 : (2 : ZMod p) ≠ 0)
    (x : Gℚ) (hx : ρ.extend (ZMod p) x 0 1 * ρ.extend (ZMod p) x 1 0 ≠ 0) :
    ∃ t : Packet p, ∀ ℓ, t ℓ = E.ap ℓ := by
  refine ⟨⟨E.ap, p.prop.odd_of_ne_two hp.ne', ?_⟩, fun _ => rfl⟩
  intro N hN
  have : NeZero N := ⟨hN⟩
  let r := ρ.extend (ZMod p)
  have hc' : r qbarConj = signMat _ := by
    unfold r; rw [GRep.extend_apply, hc, signMat_map]
  let g := x*qbarConj*(qbarConj*x)⁻¹
  have cyc_one : cycMod ℚ N g = 1 := by
    unfold g
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm (cycMod ℚ N x), mul_inv_cancel]
  have ev : ∀ᶠ h in 𝓝 g, r.tr h ≠ (r h).det + 1 :=
    (isOpen_ne_fun r.continuous_tr (r.continuous.matrix_det.add continuous_const)).mem_nhds
      (comm_trace r hc' hx h2 g (inv_mul_cancel_right ..))
  apply ((frequent_frob_mod N ev).and_eventually
    ((eventually_cofinite_ne p).and E.degree_eventually)).mono
  rintro ℓ ⟨⟨h, u, hu⟩, hp', hd⟩
  rw [cyc_one, Units.val_one] at h
  have cy : r.Cyclo p := hf.cyclo.extend _
  rw [r.tr_conj, cy, map_mul, map_inv, map_mul, mul_comm (cyc ℚ p u), mul_inv_cancel_right,
    ← cy, cy.Frob hp'] at hu
  unfold r at hu
  rw [GRep.extend_tr, hf.tr_of_two hp' hd, map_intCast] at hu
  exact ⟨by rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_one], hu⟩

private theorem nonsym {k : Type*} [Field k] (A : Mat k)
    (h : ¬ IsSquare (A.trace ^ 2 - 4 * A.det)) : A 0 1 * A 1 0 ≠ 0 := by
  intro hz
  refine h ⟨A 0 0 - A 1 1, ?_⟩
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, hz]
  ring

/-- A prime with irreducibility witness furnished simply by a good
Frobenius (and conjugation). -/
private theorem auxiliary (E : EC ℚ) (q : Nat.Primes) :
    ∃ (p : Nat.Primes) (ρ : GRep Gℚ ℤ_[p]) (t : Packet p),
      q ≠ p ∧ Framed E p ρ ∧ Regular (ρ.extend (Cp p)) ∧ ∀ ℓ, t ℓ = E.ap ℓ := by
  obtain ⟨ℓ, hℓ⟩ := E.degree_eventually.exists
  obtain ⟨p, hp, hd⟩ := nonsquare (sub_neg.mpr (E.ap_sq_lt ℓ)) (2 + q.val + ℓ.val)
  have hq : q ≠ p := by rintro rfl; omega
  have hl : ℓ ≠ p := by rintro rfl; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨ρ, hf, hc⟩ := exists_framed E p
  specialize hc (by omega)
  let r := ρ.extend (ZMod p)
  have hx : r (Frob ℓ) 0 1 * r (Frob ℓ) 1 0 ≠ 0 := by
    refine nonsym _ ?_
    unfold r
    rw [← GRep.tr, GRep.extend_tr, hf.tr_of_two hl hℓ, map_intCast,
        GRep.extend_det, hf.cyclo.Frob hl, map_natCast]
    simpa using hd
  obtain ⟨t, ht⟩ := packet_aux hf hc (by omega) h2 (Frob ℓ) hx
  refine ⟨p, ρ, t, hq, hf, ⟨?_, hf.cyclo.extend _, ?_, ⟨Frob ℓ, ?_⟩, ⟨Frob ℓ, ?_⟩⟩, ht⟩
  · rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rwa [← red_eq_zero, map_ofNat]
  · rw [GRep.extend_apply, hc, signMat_map]
  · exact (Reduces.zcp _).ne_zero (left_ne_zero_of_mul hx)
  · exact (Reduces.zcp _).ne_zero (right_ne_zero_of_mul hx)

/-! ## Spectral transfer -/

variable {t : Packet p} {y : Raw ℂ} {x : Spectral t}

private theorem locally (x : H t) {f : Gℚ → ℤ_[p]} (hf : Continuous f) (g : Gℚ) :
    ∀ᶠ h in 𝓝 g, f g • x = f h • x := by
  obtain ⟨n, hn⟩ := x.primary
  let f' := fun g => algebraMap ℤ_[p] (Mini p n) (f g)
  have hc : Continuous f' := (continuous_algebraMap ..).comp hf
  have ev : ∀ᶠ h in 𝓝 g, f' g = f' h :=
    (hc.tendsto g).eventually (mem_nhds_discrete.mpr rfl)
  exact ev.mono fun _ e => Mini.Act.of_map hn _ _ e

private theorem torsion_eigen (x : H t)
    (he : ∀ᶠ ℓ in cofinite, hecke ℓ x = ρ.tr (Frob ℓ) • x) (g : Gℚ) :
    g • x + (cyc ℚ p g).val • (g⁻¹ • x) = ρ.tr g • x := by
  have hi : ∀ᶠ h in 𝓝 g, h⁻¹ • x = g⁻¹ • x :=
    (continuous_inv.tendsto g).eventually (x.gal_lc.eventually_eq _)
  have e := frequent_frob (((locally x ρ.continuous_tr g).and
    (locally (g⁻¹ • x) (Units.continuous_val.comp (cyc_continuous ℚ p)) g)).and
      ((x.gal_lc.eventually_eq g).and hi))
  obtain ⟨ℓ, ⟨u, ⟨h₁, h₂⟩, h₃, h₄⟩, he, hf, hp⟩ :=
    (e.and_eventually (he.and (x.smooth.eventually.and (eventually_cofinite_ne p)))).exists
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, ← h₃, ← h₄, ρ.tr_conj, map_mul, map_inv, map_mul, mul_comm (cyc ℚ p u),
      mul_inv_cancel_right, cyc_Frob hp, Nat.cast_smul_eq_nsmul, ← he]
  simp only [mul_inv_rev, inv_inv, mul_smul]
  rw [smul_comm ℓ.val u, ← smul_add, H.es hp (hf.smul _), hecke_smul, smul_inv_smul]

private theorem map_up (g : ℂ →+ PMod p) (q : Nat.Primes) (y : Raw ℂ) :
    Raw.map g (up q y) = up q (Raw.map g y) := by
  simp [up_apply, Raw.map_translate]

private theorem map_hecke (g : ℂ →+ PMod p) (q : Nat.Primes) (y : Raw ℂ) :
    Raw.map g (hecke q y) = hecke q (Raw.map g y) := by
  simp [hecke_apply, map_up, Raw.map_translate]

private theorem map_trK (g : ℂ →+ PMod p) (q : Nat.Primes) (y : Raw ℂ) :
    Raw.map g (trK q y) = trK q (Raw.map g y) := by
  simp [trK_apply, Raw.map_translate]

/-- Shadows of the analytic symbol. -/
private def Shadow (y : Raw ℂ) (x : Spectral t) : Prop :=
  ∀ u, ∃ g : ℂ →+ PMod p, (x u).raw = Raw.map g y

private theorem Shadow.fixed (hs : Shadow y x)
    {L} (h : FixedAt q L y) : FixedAt q L x := by
  intro k hk
  refine Spectral.ext fun u => H.ext ?_
  obtain ⟨g, hg⟩ := hs u
  rw [Spectral.translate_apply, H.raw_translate, hg, ← Raw.map_translate, h k hk]

private theorem Shadow.action (hs : Shadow y x)
    {w : G} {a : ℤ} (h : w • y = a • y) : w • x = a • x := by
  refine Spectral.ext fun u => H.ext ?_
  obtain ⟨g, hg⟩ := hs u
  simp only [Spectral.translate_apply, H.raw_translate, Spectral.int_smul_apply,
    map_zsmul, hg, ← Raw.map_translate, h]

private theorem Shadow.new (hs : Shadow y x) (h : NewAt q y) : NewAt q x := by
  refine ⟨hs.fixed h.fixed, ?_, ?_⟩
  · refine Spectral.ext fun u => H.ext ?_
    obtain ⟨g, hg⟩ := hs u
    simp only [Spectral.trK_apply, Spectral.zero_apply, H.raw_trK, hg,
      ← map_trK, h.tr, map_zero]
  · refine Spectral.ext fun u => H.ext ?_
    obtain ⟨g, hg⟩ := hs u
    simp only [Spectral.trK_apply, Spectral.translate_apply, Spectral.zero_apply,
      H.raw_trK, H.raw_translate, hg, ← Raw.map_translate, ← map_trK, h.trW, map_zero]

private theorem Shadow.cut (hs : Shadow y x) (h : up q y = 0) : up q x = 0 := by
  refine Spectral.ext fun u => H.ext ?_
  obtain ⟨g, hg⟩ := hs u
  simp only [Spectral.up_apply, Spectral.zero_apply, H.raw_up, hg, ← map_up, h, map_zero]

variable (hn : y ≠ 0) (hc : Central y)
    (he : ∀ᶠ ℓ in cofinite, hecke ℓ y = E.ap ℓ • y)

include he in
private theorem shadow_wave (hf : Framed E p ρ) (hs : Shadow y x) :
    Wave (ρ.extend (Cp p)) x := by
  intro σ
  rw [GRep.extend_tr, algebraMap_smul, algebraMap_smul]
  refine Spectral.ext fun u => torsion_eigen (x u) ?_ σ
  obtain ⟨g, hg⟩ := hs u
  filter_upwards [he, E.degree_eventually, eventually_cofinite_ne p] with ℓ he hd hp
  apply H.ext
  rw [hf.tr_of_two hp hd, Int.cast_smul_eq_zsmul, H.raw_hecke, map_zsmul, hg,
      ← map_hecke, he, map_zsmul]

private theorem detect (p : Nat.Primes) (hn : y ≠ 0) :
    ∃ g : ℂ →+ PMod p, Raw.map g y ≠ 0 := by
  by_contra! h
  apply hn
  refine Raw.ext fun k a b => ?_
  change y k a b = 0
  by_contra hne
  let i := zmultiplesHom ℂ (y k a b)
  have hi : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    intro z
    change z • y k a b = 0 → _
    simp [hne]
  obtain ⟨g, hg⟩ := PMod.extend i hi (zmultiplesHom (PMod p) (PMod.gen 1))
  have eq : (PMod.gen 1 : PMod p) = 0 := by
    calc
      _ = Raw.map g y k a b := by simpa [i] using (hg 1).symm
      _ = 0 := by rw [h]; rfl
  exact p.prop.ne_one (by rw [← pow_one p.val, ← PMod.addOrderOf_gen, eq, addOrderOf_zero])

include hc he

/-- All additive reductions are seen via shadows, by divisibility. -/
private theorem lift (ht : ∀ ℓ, t ℓ = E.ap ℓ) (g : ℂ →+ PMod p) :
    ∃ x : Spectral t, Shadow y x ∧ ∃ u, (x u).raw = Raw.map g y := by
  let f : (ℂ →+ PMod p) →+ H t :=
    { toFun w := H.mk (Raw.map w y)
        (fun z hz => by rw [← Raw.map_translate, hc z hz]) (by
          filter_upwards [he] with ℓ he
          exact ⟨1, by rw [pow_one, Packet.diff_apply, ht, ← map_hecke, he, map_zsmul, sub_self]⟩)
      map_zero' := H.ext (Raw.ext fun _ _ _ => rfl)
      map_add' _ _ := H.ext (Raw.ext fun _ _ _ => rfl) }
  obtain ⟨K, hK⟩ := y.smooth
  have fx : ∀ a ∈ f.range, Fixed K a := by
    rintro _ ⟨w, rfl⟩ k hk
    exact H.ext (show _ • Raw.map w y = _ from
      (Raw.map_translate w k y).symm.trans (congrArg _ (hK k hk)))
  have hd : ∀ a ∈ f.range, ∃ b ∈ f.range, p.val • b = a := by
    rintro _ ⟨w, rfl⟩
    let v : ℂ →+ PMod p :=
      { toFun z := w (z / p.val)
        map_zero' := by simp
        map_add' _ _ := by rw [add_div, map_add] }
    refine ⟨_, ⟨v, rfl⟩, ?_⟩
    suffices e : p.val • v = w by rw [← map_nsmul, e]
    ext z
    change p.val • w (z / p.val) = _
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast p.prop.ne_zero)]
  obtain ⟨x, hx, u, hu⟩ := Spectral.hits f.range K fx H.primary hd _ ⟨g, rfl⟩
  refine ⟨x, fun v => ?_, u, by rw [hu]; rfl⟩
  obtain ⟨w, hw⟩ := Spectral.mem_onGroup.mp hx v
  exact ⟨w, by rw [← hw]; rfl⟩

include hn

private theorem shadow (ht : ∀ ℓ, t ℓ = E.ap ℓ) (hf : Framed E p ρ) :
    ∃ x : Spectral t, x ≠ 0 ∧ Shadow y x ∧ Wave (ρ.extend (Cp p)) x := by
  obtain ⟨g, hg⟩ := detect p hn
  obtain ⟨x, hs, u, hu⟩ := lift hc he ht g
  refine ⟨x, fun hz => hg ?_, hs, shadow_wave he hf hs⟩
  rw [← hu, hz, Spectral.zero_apply, map_zero]

/-! ## Euler comparison -/

omit hn hc he in
private theorem injective (p : Nat.Primes) :
    Function.Injective (algebraMap ℤ_[p] (Cp p)) :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_zcp p)).injective

theorem spherical (hq : FixedAt q ⊤ y) :
    E.degree q = 2 ∧ hecke q y = E.ap q • y := by
  obtain ⟨p, ρ, t, hp, hf, hr, ht⟩ := auxiliary E q
  have hd : E.degree q = 2 := by
    obtain ⟨x, hx, hs, hw⟩ := shadow hn hc he ht hf
    have ur := hw.spherical hr hx hp (hs.fixed hq)
    refine (hf.degree_two hp).mpr (fun i hi => ?_)
    change ρ (loc q i) = 1
    rw [← map_one ρ]
    apply Matrix.map_injective (injective p)
    change ρ.extend (Cp p) (loc q i) = ρ.extend (Cp p) 1
    rw [map_one]
    exact ur i hi
  refine ⟨hd, ?_⟩
  by_contra ne
  obtain ⟨g, hg⟩ := detect p (sub_ne_zero.mpr ne)
  obtain ⟨x, hs, u, hu⟩ := lift hc he ht g
  have eq := (shadow_wave he hf hs).hecke hp (hs.fixed hq)
  rw [GRep.extend_tr, hf.tr_of_two hp hd, map_intCast, Int.cast_smul_eq_zsmul] at eq
  apply hg
  rw [map_sub, map_hecke, map_zsmul, ← hu, ← H.raw_hecke, ← Spectral.hecke_apply,
    eq, Spectral.int_smul_apply, map_zsmul, sub_self]

theorem iw_new (hq : NewAt q y)
    {σ : ℤ} (hσ : σ ^ 2 = 1) (hw : weyl q • y = σ • y) :
    E.degree q = 1 ∧ E.ap q = -σ := by
  obtain ⟨p, ρ, t, hp, hf, hr, ht⟩ := auxiliary E q
  obtain ⟨x, hx, hs, hwave⟩ := shadow hn hc he ht hf
  have hn' := hs.new hq
  have pos : 0 < E.degree q := by
    refine (hf.degree_pos hp).mpr (fun i hi => ?_)
    apply injective p
    change algebraMap _ _ (ρ.tr (loc q i)) = _
    rw [map_ofNat, ← GRep.extend_tr]
    exact hwave.iw_trace hr hx hp hn'.fixed hi
  have eq : ρ.tr (Frob q) = ((-σ : ℤ) : ℤ_[p]) * (q.val + 1) := by
    apply injective p
    rw [← GRep.extend_tr, map_mul, map_intCast, map_add, map_natCast, map_one]
    exact hwave.iw_new hr hx hp hn' (by rwa [neg_sq]) (by rw [neg_neg]; exact hs.action hw)
  have hd : E.degree q = 1 := by
    by_contra h
    rw [hf.tr_of_two hp (by have := E.degree_le q; omega)] at eq
    have eq' : E.ap q = -σ * (q.val + 1) := by exact_mod_cast eq
    have lt := E.ap_sq_lt q
    rw [eq', mul_pow, neg_sq, hσ] at lt
    nlinarith [sq_nonneg ((q.val : ℤ) - 1)]
  rw [hf.tr_of_one hp hd, mul_comm] at eq
  exact ⟨hd, Int.cast_injective (mul_right_cancel₀ (by
    exact_mod_cast Nat.succ_ne_zero q.val) eq)⟩

theorem second (hq : FixedAt q (LocalLevel.borel q 2) y)
    (hu : up q y = 0) {σ : ℤ} (hw : fricke q 2 • y = σ • y) :
    E.degree q = 0 := by
  obtain ⟨p, ρ, t, hp, hf, hr, ht⟩ := auxiliary E q
  obtain ⟨x, hx, hs, hwave⟩ := shadow hn hc he ht hf
  obtain ⟨i, hi, hne⟩ := Second.ramified hp hr hx hwave (hs.fixed hq)
    (hs.cut hu) (hs.action hw)
  by_contra h
  have tr : ρ.tr (loc q i) = 2 :=
    (hf.degree_pos hp).mp (Nat.pos_of_ne_zero h) i hi
  exact hne (by rw [GRep.extend_tr, tr, map_ofNat])

end EulerImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
