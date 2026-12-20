module
public import OAI.NumberTheory.BSD.RADCOM.C02.Panorama.Issue
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Content
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Supply

/-!
# Finite fan rates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau

open OAI.NumberTheory.RankCircuits DeskTheory Spectrum Sharp Real NumberField Fan
open Filter Topology
open scoped RealInnerProductSpace

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {D : Deck} {A : Setup K D.S} {μ : Means D.S K} {P : Prizes D K μ}
variable {α β : Type} {σ : F →+* K} {b : OAI.NumberTheory.RankCircuits.Band} {m : ℕ}

open Dusk

local notation "d" => OAI.NumberTheory.HeckeWeil.absDeg F

def band (a : Ap) (B : Box) : OAI.NumberTheory.RankCircuits.Band where
  a := a.lo * B.nuHi⁻¹
  b := a.hi * B.nuLo⁻¹
  pos := mul_pos a.lo_pos (by positivity)
  lt := by
    exact mul_lt_mul_of_pos_of_nonneg' a.lo_lt_hi
      ((inv_lt_inv₀ B.nuHi_pos B.nuLo_pos).mpr B.nuLo_lt_nuHi).le
      (by positivity) a.hi_pos.le

lemma band_ell (a : Ap) (B : Box) : (band a B).ell = B.ell + log a.hi - log a.lo := by
  rw [OAI.NumberTheory.RankCircuits.Band.ell, Real.log_div (band a B).pos'.ne' (band a B).pos.ne']
  dsimp only [band]
  rw [Real.log_mul a.hi_pos.ne' (by positivity), Real.log_mul a.lo_pos.ne' (by positivity)]
  rw [Real.log_inv,Real.log_inv,Band.nuHi,Band.nuLo,Real.log_exp,Real.log_exp,Band.ell]
  ring

lemma band_wider (a : Ap) (B : Box) : B.ell ≤ (band a B).ell := by
  rw [band_ell]
  linarith [Real.log_le_log a.lo_pos a.lo_lt_hi.le]

def fee (g : Grid) : ℝ := log (2*(4*g.n:ℝ)^4)

lemma pad_log (g : Grid) {M : ℕ} (h : 0 < M) :
    log (↑(2 * pad g M)) = fee g + log M := by
  unfold pad
  push_cast
  rw [← mul_assoc, Real.log_mul (by have := g.pos; positivity) (by positivity)]
  rfl

def overhead (F : Type) [Field F] [NumberField F] (C t s : ℝ)
    (b : OAI.NumberTheory.RankCircuits.Band) (m : ℕ) : ℝ :=
  t + m * (2*rdLog F + C * log (2/b.ell)) + C * s^6 / b.ell

def loss (F : Type) [Field F] [NumberField F] (s : ℝ) (b : OAI.NumberTheory.RankCircuits.Band) (m : ℕ) : ℝ :=
  m*b.ell + OAI.NumberTheory.HeckeWeil.absDeg F*m*exp (-s)

lemma axial [IsGalois ℚ F] [IsTotallyComplex F] [Laws A] {C : ℝ} (hs : Supply A C)
    (σ : F →+* K) :
    ∃ t, ∀ (b : OAI.NumberTheory.RankCircuits.Band), b.b ≤ 2 * b.a → ∀ (m M : ℕ), 0 < M →
    ∀ s : ℝ, 1 ≤ s →
    ∃ y : Batch A F, Centered y M ∧ y.Tagged σ b m ∧
      d * log M - loss F s b m ≤ y.e ∧
      y.h ≤ m*b.mu*(log M + overhead F C t s b m) := by
  obtain ⟨w₀,hs⟩ := hs σ
  let t := max w₀ (log (OAI.NumberTheory.HeckeWeil.Tile.cd F))
  refine ⟨t, ?_⟩
  intro b hb m M hM s hs'
  have : NeZero M := ⟨hM.ne'⟩
  let X := OAI.NumberTheory.HeckeWeil.Tile.Box F M
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · obtain ⟨x,he,hh⟩ := Grading.fresh (P := A) X
    let y : Batch A F :=
      ⟨X,x,Unit,fun a _ => OAI.NumberTheory.HeckeWeil.Tile.read a, fun _ _ h => read_inj (congrFun h ())⟩
    refine ⟨y, fun a _ => ⟨a,rfl⟩, fun _ => powerTag_zero _ _ _ _, ?_, ?_⟩
    · rw [log_box] at he
      simp [loss, Batch.e, y, he, Batch.N]
    · simp [Batch.h,y,hh]
  · let U := (Finset.univ : Finset X).map ⟨OAI.NumberTheory.HeckeWeil.Tile.read,read_inj⟩
    have hu : (U : Set (𝓞 F)) = centered F M := by simp [U, centered, X]
    have hn : U.Nonempty := by rw [← Finset.coe_nonempty,hu]; exact Set.range_nonempty _
    have hw : w₀ ≤ log M + t := (le_max_left ..).trans (le_add_of_nonneg_left
      (Real.log_nonneg (by exact_mod_cast hM)))
    obtain ⟨y,ht,hc,he,hh⟩ := hs b hb m hm _ hw U hn
      (by
        intro a ha
        obtain ⟨x,rfl⟩ := hu.subset ha
        apply (OAI.NumberTheory.HeckeWeil.Tile.norm_arch_le ..).mp
        apply (OAI.NumberTheory.HeckeWeil.Tile.arch_read_le x).trans
        rw [exp_add, exp_log (by positivity), mul_comm (OAI.NumberTheory.HeckeWeil.Tile.cd F)]
        exact mul_le_mul (half_le_self (by positivity))
          ((Real.log_le_iff_le_exp (OAI.NumberTheory.HeckeWeil.Tile.cd_pos F)).mp (le_max_right ..))
          (OAI.NumberTheory.HeckeWeil.Tile.cd_pos F).le (by positivity))
      s hs'
    rw [show U.card = Nat.card X by simp [U,X,OAI.NumberTheory.HeckeWeil.Tile.Box,Nat.card_eq_fintype_card], log_box, sub_sub] at he
    refine ⟨y, fun a i => hu.subset (hc a i), ht, he, ?_⟩
    simpa only [overhead, ← add_assoc] using hh

variable {a : Ap} {g : Grid} {G : ℝ}

private lemma gap_mark (r : Arrangement a g) (hg : g.Fits G a)
    (e : Fin r.J → ℝ) (q : ℝ)
    (hc : ∀ j, e j ≤ Fan.weight (r.walls j)*q) :
    (∀ i, ∑ j ∈ r.marks i, e j ≤ a.mass (g.tilt i)*q) ∧
    (∑ i, (a.mass (g.tilt i)*q - ∑ j ∈ r.marks i, e j)) / g.n ≤
      G*a.v * (q - ∑ j, e j) := by
  constructor
  · intro i
    rw [← r.subtotal, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hc j
  have := r.sum_marks_le hg _ (fun j => sub_nonneg.mpr (hc j))
  rw [div_le_iff₀' (by exact_mod_cast g.pos), ← mul_assoc]
  simpa only [Finset.sum_sub_distrib, ← Finset.sum_mul, r.subtotal, r.total, one_mul] using this

private lemma height_mark [Density] (r : Arrangement a g) (hG : 1 ≤ G) (hg : g.Fits G a)
    (e h : Fin r.J → ℝ) {u z H E : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hc : ∀ j, e j ≤ Fan.weight (r.walls j)*(d*z))
    (hl : ∀ j, 0 ≤ h j - u/d * e j)
    (he : d*z - E ≤ ∑ j, e j)
    (hh : ∑ j, h j ≤ u*(z + H) + 1) :
    (∑ i, ∑ j ∈ r.marks i, h j) / g.n ≤
      G*a.v * (1 + u*(H + E/d)) + a.hi*((1+3*a.eps)*a.v/2)*u*z := by
  have hd := OAI.NumberTheory.HeckeWeil.absDeg_pos F
  have hs : 0 ≤ u/d := by positivity
  have hX : ∑ j, (h j - u/d * e j) ≤ 1 + u*(H + E/d) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    apply (sub_le_sub hh (mul_le_mul_of_nonneg_left he hs)).trans
    apply le_of_eq; field_simp; ring
  have hw (i) : ∑ j ∈ r.marks i, h j ≤ ∑ j ∈ r.marks i, (h j - u/d * e j) +
      a.hi*((1+3*a.eps)*a.v/2)*u*z := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_add, le_sub_self_iff, sub_nonpos]
    refine (mul_le_mul_of_nonneg_left ((gap_mark r hg e _ hc).1 i) hs).trans ?_
    rw [show u/d * (a.mass (g.tilt i)*(d*z)) = a.mass (g.tilt i)*u*z by field_simp]
    gcongr
    exact a.mass_le (g.slanted i)
  rw [div_le_iff₀' (by exact_mod_cast g.pos)]
  apply (Finset.sum_le_sum (fun i _ => hw i)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add (g.n:ℝ), ← mul_assoc _ (G*a.v)]
  have := a.v_pos
  exact add_le_add_left ((r.sum_marks_le hg _ hl).trans
    (mul_le_mul_of_nonneg_left hX (by positivity))) _

variable [Density] [IsGalois ℚ F] [Laws A] [Harvest A]
variable [PrismAPI] [WAPI] [DigitAPI] [BranchAPI] [BoxCopyAPI]

lemma finite_terms (o : Office A P) (hG : 1 ≤ G) (hg : g.Fits G a)
    {B : Box} (bw : b = band a B) (hb : b.b ≤ 2*b.a)
    {n M : ℕ} (hM : 0 < M) (hdvd : ∃ p : Nat.Primes, p.val^m ∣ M)
    {E H C w δ : ℝ}
    {y : Batch A F} (hy : Centered y M) (ht : y.Tagged σ b m)
    (he : d*log M - E ≤ y.e - d*fee g)
    (hh : y.h ≤ m*b.mu*(log M + H))
    (gap : G*(E + d*fee g - m*B.ell) ≤ n * δ)
    (height : 2*G*(1+m*b.mu*(H+E/d)) + (1+3*a.eps) * (a.hi*(m*b.mu)*log M)
      ≤ (n:ℝ)^2*(ceiling F C B a.eps w + δ)) :
    ∃ offers, Terms P C δ σ B w n m M a g offers := by
  have dv := a.v_pos
  have dd := OAI.NumberTheory.HeckeWeil.absDeg_pos F
  have : NeZero M := ⟨hM.ne'⟩
  let r := arrange a g
  have hd : Pairwise fun j k => Disjoint (Fan.chamber (r.walls j)) (Fan.chamber (r.walls k)) :=
    fun _ _ h => chamber_disjoint (r.separated h)
  obtain ⟨Z,hZ,ze,zh⟩ := split_fan o r.not_zero hd r.total hy ht
  have ze' : d*log M - E ≤ ∑ j, (Z j).e := by
    refine he.trans (le_trans ?_ ze)
    rw [Fintype.card_fin]
    refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ dd.le) _
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show r.J + 1 ≤ 2*(4*g.n)^4 by linarith [r.J_le,r.J_pos])
  have capZ (j) : (Z j).e ≤ cap F m M b (r.walls j) := by
    obtain ⟨p,hp⟩ := hdvd
    rw [Batch.e, div_le_iff₀' (Z j).N_pos]
    exact chamber_cap o (Z j).inj (hZ j).quiet (hZ j).tag
      (fun i => fits_of_centered fun c => (hZ j).center c i) hb p hp
  have coarse (j) : (Z j).e ≤ Fan.weight (r.walls j)*(d*log M) :=
    (capZ j).trans (mul_le_mul_of_nonneg_left (sub_le_self _
      (mul_nonneg (by positivity) b.ell_pos.le)) (weight_nonneg _))
  let q := d*log (↑(2 * pad g M)) - m * B.ell
  have precise (j) : (Z j).e ≤ Fan.weight (r.walls j)*q := by
    refine (capZ j).trans (mul_le_mul_of_nonneg_left ?_ (weight_nonneg _))
    have gw : B.ell ≤ b.ell := by rw [bw]; exact band_wider ..
    unfold q
    gcongr
    have := pad_ge g M
    omega
  have hle : Fintype.card (Fin r.J) * M ≤ pad g M := by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right M r.J_le
  have hB (i) : ∀ q ∈ a.wedge (g.tilt i), q ∈ slab B.band (g.tilt i) → q.fst ∈ b := by
    rw [bw]
    exact fun _ h h' => a.fst_band (g.slanted i) h ⟨h'.1.le,h'.2.le⟩
  choose t ha te th using fun i => issue o r.not_zero hd (convex_wedge ..) (hB i)
    (s := r.marks i) (fun _ hj _ hq => (r.align hq i).mp hj) hZ (pad_pos _ hM) hle
  obtain ⟨zq, zg⟩ := gap_mark r hg (fun j => (Z j).e) q precise
  refine ⟨t,ha, (fun i => (te i).le.trans (zq i)), ?_, ?_⟩
  · simp_rw [te]
    have zq' : q - ∑ j, (Z j).e ≤ E + d*fee g - m*B.ell := by
      refine (sub_le_sub_left ze' q).trans ?_
      unfold q
      rw [pad_log g hM]
      exact le_of_eq (by ring)
    refine zg.trans ((mul_le_mul_of_nonneg_left zq' (by positivity)).trans ?_)
    rw [mul_comm G, mul_assoc, mul_comm (n:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left gap dv.le
  · refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => th i))
      (by positivity)).trans ?_
    have w := height_mark r hG hg (fun j => (Z j).e) (fun j => (Z j).h)
      (mul_nonneg (Nat.cast_nonneg m) b.mu_pos.le)
      (Real.log_nonneg (by exact_mod_cast hM)) coarse (fun j => (hZ j).tag.harvest)
      ze' (zh.trans (add_le_add_left hh 1))
    refine w.trans ?_
    convert mul_le_mul_of_nonneg_left height (show 0 ≤ a.v/2 by positivity) using 1 <;> ring

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau
