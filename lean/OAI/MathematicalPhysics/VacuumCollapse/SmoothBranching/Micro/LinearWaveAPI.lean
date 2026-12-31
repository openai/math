module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroLinearUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Evolve

/-!
# Wave evolution API

See Book V.A5.

Qualitative and quantitative linear theory in the Fourier model.
See also PhysicalAPI for locality and physical realization.

Use `[WaveWPAPI] [WaveGenAPI]` for WP on subintervals
(`wave_wpOn_uniform`, `WC.WaveReg.wave_pair`, `wave_base`).
Most generator estimates, and `para_low_base`, require only
`[WaveGenAPI]`. No dependency of generator estimates on
diagonalization (`ParaFrameAPI`); that is required to prove WP.

The price transfer to high levels `true_high` assumes prices for
the para wave. No high-frequency analysis beyond diagonalization here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix FilterAll

open Set Ultra He
open scoped Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section

/-! ## Time gluing -/

variable {I : Type}

section
variable {S T : Set ℝ} {a b c C D : ℝ}
variable {x : Arr I} {y z f : Traj I} {G : ℝ → Op I I}
variable {q : ℝ → Gauge (Arr I)}

theorem PathDerivOn.of_closed (h : PathDerivOn S y z) (hs : IsClosed S) (i t) :
    HasDerivWithinAt (fun u => y u i) (z t i) S t := by
  by_cases ht : t ∈ S
  · exact h i t ht
  rw [← hs.closure_eq, mem_closure_iff_nhdsWithin_neBot, Filter.not_neBot] at ht
  rw [hasDerivWithinAt_iff_isLittleO, ht]
  exact Asymptotics.isLittleO_bot ..

theorem PathDerivOn.union (h : PathDerivOn S y z) (g : PathDerivOn T y z)
    (hs : IsClosed S) (ht : IsClosed T) : PathDerivOn (S ∪ T) y z :=
  fun i t _ => (h.of_closed hs i t).union (g.of_closed ht i t)

theorem pg_union (h : (pg S q).mem y) (g : (pg T q).mem y)
    (hq : PathGood (S ∪ T) q) (hs : IsClosed S) (ht : IsClosed T) :
    (pg (S ∪ T) q).mem y :=
  let ⟨r, hr⟩ := h
  let ⟨u, hu⟩ := g
  ⟨max r u, hr.nonneg.trans (le_max_left ..),
    hr.cont.union_of_isClosed hu.cont hs ht,
    fun t ht => ht.elim
      (fun hs => (hq.valid t ht).mono (hr.bound t hs) (le_max_left ..))
      (fun hg => (hq.valid t ht).mono (hu.bound t hg) (le_max_right ..))⟩

theorem TrajSol.append {L : TrajOp I I}
    (hy : TrajSol q a b L x f y) (hz : TrajSol q b c L (y b) f y)
    (hq : PathGood (Icc a c) q) (hab : a ≤ b) (hbc : b ≤ c) :
    TrajSol q a c L x f y where
  mem := by
    rw [← Icc_union_Icc_eq_Icc hab hbc] at hq ⊢
    exact pg_union hy.mem hz.mem hq isClosed_Icc isClosed_Icc
  init := hy.init
  deriv := by
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact hy.deriv.union hz.deriv isClosed_Icc isClosed_Icc

theorem TrajSol.glue
    (hy : TrajSol q a b (instant G) x f y)
    (hz : TrajSol q b c (instant G) (y b) f z)
    (hq : PathGood (Icc a c) q) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ w, TrajSol q a c (instant G) x f w ∧
      EqOn y w (Icc a b) ∧ EqOn z w (Icc b c) := by
  let w := fun t => if t ≤ b then y t else z t
  have hw : EqOn y w (Icc a b) := fun _ ht => (ite_eq_left ht.2).symm
  have hw' : EqOn z w (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|hlt
    · simpa [w] using hz.init
    · exact (ite_eq_right hlt.not_ge).symm
  refine ⟨w, (hy.congr_instant hab (fun _ _ => rfl) hw).append ?_ hq hab hbc, hw, hw'⟩
  rw [← hw (right_mem_Icc.mpr hab)]
  exact hz.congr_instant hbc (fun _ _ => rfl) hw'

theorem WP.append (h : WP q a b (instant G) C)
    (g : WP q b c (instant G) D)
    (hc : 1 ≤ C) (hd : 1 ≤ D) (hq : PathGood (Icc a c) q) :
    WP q a c (instant G) (D*C) where
  le := h.le.trans g.le
  good := hq
  nonneg := mul_nonneg g.nonneg h.nonneg
  ex hx hf := by
    obtain ⟨_, hy⟩ := h.ex hx (pg_mono hf (Icc_subset_Icc_right g.le))
    obtain ⟨_, hz⟩ := g.ex (pg_eval hy.mem h.right) (pg_mono hf (Icc_subset_Icc_left h.le))
    obtain ⟨_, hw, -⟩ := hy.glue hz hq h.le g.le
    exact ⟨_, hw⟩
  est := by
    intro x f y r t d hy hf hx ht hcont hfd
    have su : Icc a b ⊆ Icc a c := Icc_subset_Icc_right g.le
    have sb : Icc b c ⊆ Icc a c := Icc_subset_Icc_left h.le
    rw [← hy.init] at hx
    rcases le_total t b with ht'|ht'
    · exact (h.mono (le_mul_of_one_le_left h.nonneg hd)).est
        (hy.restrict su) (pg_mono hf su) hx ⟨ht.1, ht'⟩ hcont hfd
    have su' : Icc a b ⊆ Icc a t := Icc_subset_Icc_right ht'
    have sb' : Icc b t ⊆ Icc a t := Icc_subset_Icc_left h.le
    have hb := h.est (hy.restrict su) (pg_mono hf su) hx h.right
      (hcont.mono su') (fun _ hu => hfd _ (su' hu))
    refine (hq.valid t ht).mono
      (g.est (hy.restrict sb) (pg_mono hf sb) hb ⟨ht', ht.2⟩
        (hcont.mono sb') (fun _ hu => hfd _ (sb' hu))) ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono su').intervalIntegrable_of_Icc h.le)
      ((hcont.mono sb').intervalIntegrable_of_Icc ht'),
      mul_assoc, ← add_assoc r]
    apply mul_le_mul_of_nonneg_left _ g.nonneg
    rw [mul_add _ (r + _)]
    exact add_le_add le_rfl (le_mul_of_one_le_left
      (intervalIntegral.integral_nonneg ht' (fun _ hu =>
        (g.valid ⟨hu.1, hu.2.trans ht.2⟩).nonneg (hfd _ (sb' hu)))) hc)

theorem PathGood.comp {u : ℝ → ℝ} (h : PathGood T q)
    (hu : MapsTo u S T) : PathGood S (fun t => q (u t)) where
  valid _ ht := h.valid _ (hu ht)
  smul _ ht := h.smul _ (hu ht)
  closed _ ht := h.closed _ (hu ht)
  coord i := let ⟨_, hi⟩ := h.coord i; ⟨_, fun _ ht => hi _ (hu ht)⟩

theorem PathBall.comp {u : ℝ → ℝ} (h : PathBall T q y C)
    (hc : ContinuousOn u S) (hu : MapsTo u S T) :
    PathBall S (fun t => q (u t)) (fun t => y (u t)) C :=
  ⟨h.nonneg, h.cont.comp hc hu, fun _ ht => h.bound _ (hu ht)⟩

theorem pg_comp {u : ℝ → ℝ} (h : (pg T q).mem y)
    (hc : ContinuousOn u S) (hu : MapsTo u S T) :
    (pg S (fun t => q (u t))).mem (fun t => y (u t)) :=
  let ⟨_, h⟩ := h; ⟨_, h.comp hc hu⟩

theorem PathDerivOn.comp {u u' : ℝ → ℝ} (h : PathDerivOn T y z)
    (hd : ∀ t ∈ S, HasDerivWithinAt u (u' t) S t)
    (hu : MapsTo u S T) :
    PathDerivOn S (fun t => y (u t)) (fun t => u' t • z (u t)) :=
  fun i _ ht => (h i _ (hu ht)).scomp _ (hd _ ht) hu

/-! ## Periodic prices -/

theorem Icc_maps_add (a b c : ℝ) :
    MapsTo (· + c) (Icc a b) (Icc (a+c) (b+c)) :=
  fun _ ht => ⟨add_le_add_left ht.1 c, add_le_add_left ht.2 c⟩

theorem TrajSol.shift
    (h : TrajSol q (a+c) (b+c) (instant G) x f y) :
    TrajSol (fun t => q (t+c)) a b (instant (fun t => G (t+c))) x
      (fun t => f (t+c)) (fun t => y (t+c)) where
  mem := pg_comp h.mem (continuousOn_id.add continuousOn_const) (Icc_maps_add ..)
  init := h.init
  deriv := (h.deriv.comp (u' := fun _ => 1)
    (fun _ _ => (hasDerivWithinAt_id _ _).add_const _) (Icc_maps_add ..)).congr_deriv
      (fun _ _ => one_smul _ _)

theorem WP.shift (h : WP q (a+c) (b+c) (instant G) C) :
    WP (fun t => q (t+c)) a b (instant (fun t => G (t+c))) C := by
  have hc {S : Set ℝ} : ContinuousOn (· + -c) S := continuousOn_id.add continuousOn_const
  have hm (t) : MapsTo (· + -c) (Icc (a+c) (t+c)) (Icc a t) := by
    simpa using Icc_maps_add (a+c) (t+c) (-c)
  have hf' {f} (hf : (pg (Icc a b) (fun t => q (t+c))).mem f) :
      (pg (Icc (a+c) (b+c)) q).mem (fun t => f (t + -c)) := by
    simpa using pg_comp hf hc (hm b)
  refine ⟨le_of_add_le_add_right h.le, h.good.comp (Icc_maps_add ..), h.nonneg, ?_, ?_⟩
  · intro x f hx hf
    obtain ⟨y, hy⟩ := h.ex hx (hf' hf)
    exact ⟨fun t => y (t+c), by simpa using hy.shift⟩
  · intro x f y r t d hy hf hx ht hd hfd
    have hy' : TrajSol q (a+c) (b+c) (instant G) x
        (fun u => f (u + -c)) (fun u => y (u + -c)) := by
      rw [← add_neg_cancel_right a c, ← add_neg_cancel_right b c] at hy
      simpa using hy.shift
    have he := h.est hy' (hf' hf) hx (Icc_maps_add _ _ c ht)
      (hd.comp hc (hm t)) (fun _ hu => by simpa using hfd _ (hm t hu))
    simpa only [Function.comp_apply, intervalIntegral.integral_comp_add_right,
      add_neg_cancel_right] using he

variable {q : Gauge (Arr I)}

/-- Adjacent intervals. -/
theorem WPOn.append
    (h : WPOn (fun _ => q) (Icc a b) (instant G) C)
    (g : WPOn (fun _ => q) (Icc b c) (instant G) D)
    (hc : 1 ≤ C) (hd : 1 ≤ D) :
    WPOn (fun _ => q) (Icc a c) (instant G) (D*C) := by
  refine ⟨mul_nonneg g.nonneg h.nonneg, ?_⟩
  intro u v huv hs
  have hu := (hs (left_mem_Icc.mpr huv)).1
  have hv := (hs (right_mem_Icc.mpr huv)).2
  rcases le_total v b with hv'|hv'
  · exact (h.wp huv (Icc_subset_Icc hu hv')).mono (le_mul_of_one_le_left h.nonneg hd)
  rcases le_total b u with hu'|hu'
  · exact (g.wp huv (Icc_subset_Icc hu' hv)).mono (le_mul_of_one_le_right g.nonneg hc)
  have hab := hu.trans hu'
  exact (h.wp hu' (Icc_subset_Icc_left hu)).append (g.wp hv' (Icc_subset_Icc_right hv)) hc hd
    ((h.wp hab .rfl).good.comp (u := fun _ => a) (fun _ _ => left_mem_Icc.mpr hab))

theorem WPOn.by_period (h : WPOn (fun _ => q) S (instant G) C)
    (hg : Function.Periodic G c) (ht : MapsTo (· + c) T S) :
    WPOn (fun _ => q) T (instant G) C := by
  refine ⟨h.nonneg, ?_⟩
  intro a b hab hs
  have hs' : Icc (a+c) (b+c) ⊆ S := by
    intro t ht'
    rw [← sub_add_cancel t c]
    exact ht (hs ⟨le_sub_iff_add_le.mpr ht'.1, sub_le_iff_le_add.mpr ht'.2⟩)
  have he : (fun t => G (t+c)) = G := funext hg
  simpa only [he] using (h.wp (add_le_add_left hab c) hs').shift

theorem WPOn.periodic {P : ℝ} (h : WPOn (fun _ => q) (Icc 0 P) (instant G) C)
    (hp : 0 < P) (hg : Function.Periodic G P) (hc : 1 ≤ C)
    {n : ℕ} (hlen : b-a ≤ n * P) :
    WPOn (fun _ => q) (Icc a b) (instant G) (C ^ (n+1)) := by
  have hw (m : ℕ) : WPOn (fun _ => q) (Icc 0 (m * P + P)) (instant G) (C ^ (m+1)) := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [pow_succ]
      refine h.append (ih.by_period hg.neg ?_) hc (one_le_pow₀ hc)
      intro t ht
      rw [Nat.cast_succ, add_mul, one_mul] at ht
      exact ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add.mpr ht.2⟩
  obtain ⟨z, hz⟩ := (existsUnique_add_zsmul_mem_Ico hp a 0).exists
  rw [zero_add] at hz
  refine (hw n).by_period (hg.zsmul z) ?_
  intro t ht
  constructor
  · exact hz.1.trans (add_le_add_left ht.1 _)
  · linarith only [ht.2, hz.2, hlen]

end

/-- Price on one period gives price on arbitrary intervals up to
a standard multiple of that length. -/
theorem UWPOn.periodic {B : Budget} {J : Hy Type}
    {q : [UIdx] → Gauge (Arr J)} {G : [UIdx] → ℝ → Op J J} {a b P : Hy ℝ}
    (h : UWPOn B (fun _ => q) (Icc 0 P) (instant G))
    (hp : Ev (0 < P)) (hg : Ev (Function.Periodic G P))
    (hlen : b-a ≲ P) :
    UWPOn B (fun _ => q) (Icc a b) (instant G) := by
  obtain ⟨r, _, hr⟩ := hlen
  obtain ⟨n, hn⟩ := exists_nat_gt r
  obtain ⟨C, hc, hw⟩ := h
  refine ⟨_, Budget.PowClosed.const (n+1) (hc.max .rfl), ?_⟩
  filter_upwards [hp, hg, hw, hr] with _ hp hg hw hr
  rw [abs_of_pos hp] at hr
  exact (hw.mono (le_max_left ..)).periodic hp hg (le_max_right ..)
    ((le_abs_self _).trans (hr.trans (mul_le_mul_of_nonneg_right hn.le hp.le)))

/-! ## Backwards -/

def reverseGen (G : ℝ → Op I I) (t : ℝ) : Op I I :=
  -(G (-t))

def reverseSrc (f : Traj I) : Traj I :=
  fun t => -f (-t)

theorem maps_neg_Icc (a b : ℝ) : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
  fun _ ht => ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩

section
variable {G : ℝ → Op I I} {f y : Traj I} {q : Gauge (Arr I)}
variable {a b C r : ℝ} {x : Arr I}

theorem TrajSol.reverse
    (h : TrajSol (fun _ => q) a b (instant G) x f y) :
    TrajSol (fun _ => q) (-b) (-a) (instant (reverseGen G))
      (y b) (reverseSrc f) (fun t => y (-t)) where
  mem := pg_comp h.mem continuous_neg.continuousOn (maps_neg_Icc ..)
  init := congrArg y (neg_neg b)
  deriv := (h.deriv.comp (u := Neg.neg) (u' := fun _ => -1)
    (fun _ _ => (hasDerivWithinAt_id _ _).neg) (maps_neg_Icc ..)).congr_deriv (by
      intro t _
      simp only [Pi.add_apply, instant_apply, neg_smul, one_smul,
        reverseGen, reverseSrc, LinearMap.neg_apply, neg_add])

theorem WP.ex_back
    (h : WP (fun _ => q) (-b) (-a) (instant (reverseGen G)) C)
    (hx : q.mem x) (hf : (pg (Icc a b) (fun _ => q)).mem f) :
    ∃ y, TrajSol (fun _ => q) a b (instant G) (y a) f y ∧ y b = x := by
  have hf' : (pg (Icc (-b) (-a)) (fun _ => q)).mem (reverseSrc f) :=
    h.pgValid.neg_mem (pg_comp hf continuous_neg.continuousOn (maps_neg_Icc ..))
  obtain ⟨y, hy⟩ := h.ex hx hf'
  refine ⟨fun t => y (-t), ?_, hy.init⟩
  have hg : reverseGen (reverseGen G) = G := by funext; simp [reverseGen]
  have hf : reverseSrc (reverseSrc f) = f := by funext; simp [reverseSrc]
  simpa only [neg_neg, hg, hf] using hy.reverse

/-- WP in both time directions on a slab. -/
structure BiWP (q : Gauge (Arr I)) (a b : ℝ) (G : ℝ → Op I I) (C : ℝ) : Prop where
  forward : WPOn (fun _ => q) (Icc a b) (instant G) C
  backward : WPOn (fun _ => q) (Icc (-b) (-a)) (instant (reverseGen G)) C

namespace BiWP

variable (h : BiWP q a b G C) {t : ℝ} (ht : t ∈ Icc a b)
include h

theorem mono {D} (hle : C ≤ D) : BiWP q a b G D :=
  ⟨h.forward.mono hle, h.backward.mono hle⟩

include ht

theorem wp₁ : WP (fun _ => q) (-t) (-a) (instant (reverseGen G)) C :=
  h.backward.wp (neg_le_neg ht.1) (Icc_subset_Icc_left (neg_le_neg ht.2))

theorem wp₂ : WP (fun _ => q) t b (instant G) C :=
  h.forward.wp ht.2 (Icc_subset_Icc_left ht.1)

theorem ex (hx : q.mem x) (hf : (pg (Icc a b) (fun _ => q)).mem f) :
    ∃ y, TrajSol (fun _ => q) a b (instant G) (y a) f y ∧ y t = x := by
  obtain ⟨y, hy, hyx⟩ := (h.wp₁ ht).ex_back hx (pg_mono hf (Icc_subset_Icc_right ht.2))
  subst x
  obtain ⟨_, hz⟩ := (h.wp₂ ht).ex hx (pg_mono hf (Icc_subset_Icc_left ht.1))
  obtain ⟨w, hw, he, -⟩ := hy.glue hz (h.forward.wp (ht.1.trans ht.2) .rfl).good ht.1 ht.2
  exact ⟨w, .of_deriv hw.mem hw.deriv, (he (right_mem_Icc.mpr ht.1)).symm⟩

theorem unique {z x'}
    (hy : TrajSol (fun _ => q) a b (instant G) x f y)
    (hz : TrajSol (fun _ => q) a b (instant G) x' f z)
    (he : y t = z t) : EqOn y z (Icc a b) := by
  -- Use backward uniqueness to identify left initial values.
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hz' := (hz.restrict hs).reverse
  rw [← he] at hz'
  have he := (h.wp₁ ht).unique (hy.restrict hs).reverse hz' (h.wp₁ ht).right
  simp only [neg_neg, hy.init, hz.init] at he
  subst x'
  exact (h.forward.wp (ht.1.trans ht.2) .rfl).unique hy hz

theorem bound {s}
    (hy : TrajSol (fun _ => q) a b (instant G) x f y)
    (hx : q (y t) r) (hf : PathBall (Icc a b) (fun _ => q) f s) :
    PathBall (Icc a b) (fun _ => q) y (C * (r + (b-a)*s)) := by
  have hq := (h.wp₂ ht).initValid
  have := hf.nonneg
  have := h.forward.nonneg
  refine ⟨mul_nonneg this (add_nonneg (hq.nonneg hx)
      (mul_nonneg (sub_nonneg.mpr (ht.1.trans ht.2)) hf.nonneg)),
    pg_cont hy.mem, fun u hu => ?_⟩
  rcases le_total u t with hle|hle
  · have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hf' := (hf.mono hs).comp continuous_neg.continuousOn (maps_neg_Icc ..)
    have hu := ((h.wp₁ ht).bound (hy.restrict hs).reverse hx
      ((h.wp₁ ht).pgValid.neg hf')).bound (-u) ⟨neg_le_neg hle, neg_le_neg hu.1⟩
    rw [neg_neg, neg_sub_neg] at hu
    exact hq.mono hu (by gcongr; exact ht.2)
  · have hs : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
    exact hq.mono (((h.wp₂ ht).bound (hy.restrict hs) hx (hf.mono hs)).bound u ⟨hle, hu.2⟩)
      (by gcongr; exact ht.1)

end BiWP
end

end

/-! ## Diagonalization input -/

/-- Both signs of a generator are needed for evolution in both directions. -/
def genSign {E : Type} [Neg E] (back : Bool) (A : E) : E :=
  if back then -A else A

/-- Frames for a full principal-part paraproduct.
Stated for hyperintervals (fixed stencil and fixed geometry bounds).
Only a qualitative choice of frame is needed; no stability of its choice.
Energies and costs at each level must have standard bounds. -/
class ParaFrameAPI : Prop where
  frame {n : ℕ} (hn : n ≤ 4) {I : Type} [Fintype I]
    (c : ParaCfg n) (hc : c.coarse) {a b : Hy ℝ} (hab : Ev (a ≤ b))
    {M : ℝ} {w w' : Hy (ℝ → WC n I)}
    (hw : Ev (WC.PathC1 (Icc a b) 50000 M w w'))
    (h0 : Ev (∀ t, (w t).principal = w t)) (back : Bool) :
    ∃ D D' E : Hy (ℝ → Op (WaveIdx n I) (WaveIdx n I)),
      Ev (IsFrame (Icc a b) D D' E) ∧
      ∀ s : ℝ, ∃ K : ℝ, Ev
        (FrameLevel (Icc a b) (waveWt s) (vsob s)
          (fun t => genSign back (WC.paraGen c c (w t))) D D' E K K)

/-! ## Hypotheses -/

variable {I : Type} {n : ℕ}

namespace WaveChoice

/-- At spatial coefficient regularity `r`, levels allowed for wave well-posedness. -/
def Allows (c : WaveChoice n) (r s : ℝ) : Prop :=
  c = .actual → -(r/2) ≤ s ∧ s ≤ r+1

theorem allows {c : WaveChoice n} {r s} (h : -(r/2) ≤ s) (h' : s ≤ r+1) :
    c.Allows r s := fun _ => ⟨h, h'⟩

theorem actual_allows {r s : ℝ} :
    (actual (n := n)).Allows r s ↔ -(r/2) ≤ s ∧ s ≤ r+1 :=
  ⟨fun h => h rfl, fun h _ => h⟩

theorem para_allows {c p : ParaCfg n} {r s : ℝ} : (para c p).Allows r s :=
  fun h => by cases h

theorem Allows.mono {c : WaveChoice n} {r r' s : ℝ} (h : c.Allows r s)
    (hr : r ≤ r') : c.Allows r' s := fun hc =>
  ⟨(neg_le_neg (by gcongr)).trans (h hc).1, (h hc).2.trans (by gcongr)⟩

theorem Allows.lower {c : WaveChoice n} {r s t : ℝ} (h : c.Allows r s)
    (ht : -(r/2) ≤ t) (hs : t ≤ s) : c.Allows r t :=
  fun hc => ⟨ht, hs.trans (h hc).2⟩

end WaveChoice

/-- Wave weights as a time-independent gauge. -/
abbrev waveQ (s : ℝ) : ℝ → Gauge (Arr (WaveIdx n I)) :=
  fixedQ (waveWt s)

namespace WC

variable [Fintype I]

/-- Quantitative coefficient assumptions in wave theory:
spatial regularity `r`, one time derivative of principal coefficients
(at fixed threshold regularity). -/
structure WaveReg (T : Set ℝ) (r M : ℝ) (w : ℝ → WC n I) : Prop
    extends PathReg T r M w where
  threshold : 50000 ≤ r
  principalReg : PrincipalReg T 50000 M w

variable {T T' : Set ℝ} {r s M N : ℝ} {w w' : ℝ → WC n I}

theorem PathC1.waveReg (h : PathC1 T r M w w') (hr : 50000 ≤ r) :
    WaveReg T r M w :=
  ⟨h.toPathReg, hr, h.principalReg.weaken hr le_rfl⟩

namespace WaveReg

variable (h : WaveReg T r M w)
include h

theorem restrict (ht : T' ⊆ T) : WaveReg T' r M w :=
  ⟨h.toPathReg.restrict ht, h.threshold, h.principalReg.restrict ht⟩

theorem lower (hs : 50000 ≤ s) (hr : s ≤ r) : WaveReg T s M w :=
  ⟨h.toPathReg.weaken hr le_rfl, hs, h.principalReg⟩

theorem mono (hm : M ≤ N) : WaveReg T r N w :=
  ⟨h.toPathReg.weaken le_rfl hm, h.threshold, h.principalReg.weaken le_rfl hm⟩

theorem principal : WaveReg T r M (fun t => (w t).principal) :=
  ⟨h.toPathReg.principal, h.threshold, h.principalReg.principal⟩

theorem noPot : WaveReg T r M (fun t => (w t).noPot) :=
  ⟨h.toPathReg.noPot, h.threshold, h.principalReg.noPot⟩

end WaveReg

end WC

namespace WaveChoice

/-- Margin for generator estimates around allowed levels. -/
def Guard (c : WaveChoice n) (r s : ℝ) : Prop :=
  c = .actual → -(r/2)-5 ≤ s ∧ s ≤ r+1

theorem para_guard {c p : ParaCfg n} {r s : ℝ} : (para c p).Guard r s :=
  fun h => by cases h

theorem Allows.guard_low {c : WaveChoice n} {r s t : ℝ} (h : c.Allows r s)
    (ht : s - 5 ≤ t) (hs : t ≤ s) : c.Guard r t :=
  fun hc => ⟨(sub_le_sub_right (h hc).1 5).trans ht, hs.trans (h hc).2⟩

theorem Allows.guard {c : WaveChoice n} {r s : ℝ} (h : c.Allows r s) : c.Guard r s :=
  h.guard_low (by linarith) le_rfl

theorem Allows.guard_sub {c : WaveChoice n} {r s : ℝ} (h : c.Allows r s) : c.Guard r (s-1) :=
  h.guard_low (by linarith) (by linarith)

def stencils : WaveChoice n → Option (Stencil n × Stencil n)
  | actual => none
  | para c p => some (c.stencil, p.stencil)

/-- Generator estimates are polynomial in these scales (stencils fixed). -/
def maxScale : WaveChoice n → ℝ
  | actual => 1
  | para c p => max c.scale p.scale

theorem one_le_maxScale (c : WaveChoice n) : 1 ≤ c.maxScale := by
  cases c with
  | actual => exact le_refl _
  | para c _ => exact c.one_le_scale.trans (le_max_left ..)

theorem maxScale_pos (c : WaveChoice n) : 0 < c.maxScale :=
  zero_lt_one.trans_le c.one_le_maxScale

end WaveChoice

/-- A damping profile, periodic positive period. -/
def DampOK (d : Damp) : Prop := ∃ P, 0 < P ∧ d.Good P

theorem DampOK.zero : DampOK 0 := ⟨1, zero_lt_one, Damp.zero_good _⟩

/-! ## Contracts -/

/-- Ordinary generator estimates used in wave theory. -/
class WaveGenAPI : Prop where
  /-- Maps `s` to `t=s-1`. Also maps `s` to `t=s` if only the lower order
  coefficients enter (useful when comparing waves, e.g. with their principal part). -/
  genVar_bd {n : ℕ} (hn : n ≤ 4) (I : Type) [Fintype I]
      (S : Option (Stencil n × Stencil n))
      {r : ℝ} (hr : 100 ≤ r) (s t : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {c : WaveChoice n}, c.stencils = S → c.Guard r s →
      ∀ {w : WC n I}, t = s-1 ∨ (t = s ∧ w.a = 0) →
      ∀ {M}, TorBall (sob r) w M →
      Bd (waveWt s) (waveWt t) (c.genVar w) (K * c.maxScale ^ |t-1| * M)
  /-- Versus the true generator: smoothing perturbation. -/
  compare {n : ℕ} (hn : n ≤ 4) (I : Type) [Fintype I]
      (S : Option (Stencil n × Stencil n))
      {r s : ℝ} (hr : 100 ≤ r) (hs : (WaveChoice.actual (n := n)).Guard r s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {c : WaveChoice n}, c.stencils = S → c.Good →
      ∀ {w : WC n I} {M}, TorBall (sob r) w M →
      Bd (waveWt (s-1)) (waveWt s) (w.trueGen - c.gen w)
        (K * c.maxScale ^ |s-1| * M)
  /-- Small perturbation in energy level of the genuine wave without potential,
  by sending scales large. Here one omits coarse term in the potential. -/
  compare_low {n : ℕ} (hn : n ≤ 4) (I : Type) [Fintype I]
      (S S' : Stencil n) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {c p : ParaCfg n}, c.stencil = S → p.stencil = S' →
        c.coarse → p.coarse = false →
      ∀ {w : WC n I} {M N}, TorBall (sob 100) w.noPot M → TorBall (sob 100) w N →
      Bd (waveWt 1) (waveWt 1) (w.noPot.trueGen - w.paraGen c p)
        (K * (M/c.scale + N/p.scale))
  entryCont {n : ℕ} (hn : n ≤ 4) {I : Type} [Fintype I] {T : Set ℝ}
      {r M : ℝ} (hr : 200 ≤ r) {w : ℝ → WC n I}
      (ht : ∀ t ∈ T, TorBall (sob r) (w t) M)
      (hc : ∀ x, ContinuousOn (fun t => w t x) T)
      (c : WaveChoice n) :
    EntryContinuousOn T (fun t => c.gen (w t))
  flip {n : ℕ} {I : Type} [Fintype I] {w : WC n I}
      (hw : w.IsReal) (c : WaveChoice n) (x) :
    vflipConj (c.gen w x) = c.gen w (vflipConj x)
  damp_bd (I : Type) [Fintype I] {d : Damp} (hd : DampOK d) (s : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {k : ℝ}, 0 ≤ k → ∀ t,
      Bd (waveWt s) (waveWt s) (d.gen (I := I) k t) K
  damp_cont (I : Type) [Fintype I] {d : Damp} (hd : DampOK d) (k : ℝ) (T) :
    EntryContinuousOn T (d.gen (I := I) k)
  damp_flip {I : Type} [Fintype I] {d : Damp} (hd : DampOK d) {k : ℝ} (hk : 0 ≤ k)
      (t) (x) :
    vflipConj (d.gen (I := I) k t x) = d.gen k t (vflipConj x)

/-- Evolution WP, uniformly on bounded intervals at fixed allowed levels
and parameters, and one level down (to facilitate Duhamel). -/
class WaveWPAPI : Prop where
  biWP {n : ℕ} (hn : n ≤ 4) (I : Type) [Fintype I]
      {c : WaveChoice n} (hc : c.Good) {r s : ℝ}
      (hs : c.Allows r s ∨ c.Allows r (s+1)) (M L : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b}, b-a ≤ L →
      ∀ {w : ℝ → WC n I}, WC.WaveReg (Icc a b) r M w →
      BiWP (wg (waveWt s)) a b (fun t => c.gen (w t)) C

/-! ## Compact weights and the real subspace -/

variable {s t r M : ℝ} {T : Set ℝ}

theorem compactWt_wave [Finite I] (h : t < s) :
    CompactWt (waveWt (n := n) (I := I) s) (waveWt t) := by
  rw [← show vsob s * waveWt (n := n) (I := I) 0 = waveWt s by rw [vsob_mul_waveWt, add_zero],
    ← show vsob t * waveWt (n := n) (I := I) 0 = waveWt t by rw [vsob_mul_waveWt, add_zero]]
  simp_rw [CompactWt, Wt.mul_apply, mul_div_mul_right _ _ (Wt.pos (waveWt 0) _).ne']
  exact compactWt_vsob h

theorem waveWt_even (s) (p : WaveIdx n I) :
    waveWt s (-p.1, p.2) = waveWt s p := sob_at_neg _ _

theorem waveWt_at_neg (s) (k) (b) (i : I) :
    waveWt (n := n) s (-k, b, i) = waveWt s (k, b, i) := waveWt_even s (k, b, i)

theorem Ball.wave_flip {x : Arr (WaveIdx n I)} (h : Ball (waveWt s) x r) :
    Ball (waveWt s) (vflipConj x) r :=
  h.vflip_of_even (waveWt_even s)

theorem vflipConj_smul (c : ℂ) (x : FSeq n I) :
    vflipConj (c • x) = conj c • vflipConj x := by
  ext1; simp [vflipConj_apply]

theorem vflipConj_bpr {J : Type} (i : I) (x : FSeq n (I × J)) :
    vflipConj (bpr i x) = bpr i (vflipConj x) := rfl

theorem vflipConj_binj {J : Type} (i : I) (x : FSeq n J) :
    vflipConj (binj i x) = binj i (vflipConj x) := by
  classical
  ext1 p
  by_cases h : p.2.1 = i <;> simp [vflipConj_apply, binj_apply, h]

theorem vflipConj_joinWave (x y : FSeq n I) :
    vflipConj (joinWave x y) = joinWave (vflipConj x) (vflipConj y) := by
  simp only [joinWave, map_add, vflipConj_binj]

theorem continuous_vflip : Continuous (vflipConj : FSeq n I → FSeq n I) := by
  apply continuous_pi
  intro p
  exact Complex.continuous_conj.comp (continuous_apply _)

theorem TestSet.real_fin {w : Wt (Λ n × I)}
    (hw : ∀ p, w (-p.1, p.2) = w p) :
    TestSet w (fun x => FinSupp x ∧ vflipConj x = x) where
  smul c h := ⟨h.1.rsmul c, by rw [map_smul, h.2]⟩
  span {x r} hf hx := by
    let y := vflipConj x
    have hy := hx.vflip_of_even hw
    refine ⟨(2 : ℂ)⁻¹ • (x+y), (-Complex.I * 2⁻¹) • (x-y),
      ⟨(hf.add hf.vflip).smul _, ?_⟩, ⟨(hf.sub hf.vflip).smul _, ?_⟩, ?_, ?_, ?_⟩
    · simp [vflipConj_smul, y, add_comm, map_ofNat]
    · rw [vflipConj_smul, map_sub, vflipConj_vflipConj]
      simp only [y, map_mul, map_neg, map_inv₀, map_ofNat, Complex.conj_I, neg_neg]
      rw [neg_mul, neg_smul, ← smul_neg, neg_sub]
    · exact ((hx.add hy).smul _).mono (by simp; linarith)
    · exact ((hx.sub hy).smul _).mono (by simp; linarith)
    · rw [smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
        ← smul_add, add_add_sub_cancel .., ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

section

variable {w : Wt (Λ n × I)} {y y' f : Traj (Λ n × I)}

theorem PathDerivOn.vflip (h : PathDerivOn T y y') :
    PathDerivOn T (fun t => vflipConj (y t)) (fun t => vflipConj (y' t)) :=
  fun p t ht => Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt _
    (h (-p.1, p.2) t ht)

theorem PathBall.vflip (h : PathBall T (fixedQ w) y r)
    (hw : ∀ p, w (-p.1, p.2) = w p) :
    PathBall T (fixedQ w) (fun t => vflipConj (y t)) r :=
  ⟨h.nonneg, continuous_vflip.comp_continuousOn h.cont,
    fun _ ht => Ball.vflip_of_even (h.bound _ ht) hw⟩

theorem WP.real {G : ℝ → FOp n I I} {a b C : ℝ} {x}
    (h : WP (fixedQ w) a b (instant G) C)
    (hy : TrajSol (fixedQ w) a b (instant G) x f y)
    (hw : ∀ p, w (-p.1, p.2) = w p)
    (hg : ∀ t ∈ Icc a b, ∀ z, vflipConj (G t z) = G t (vflipConj z))
    (hx : vflipConj x = x)
    (hf : ∀ t ∈ Icc a b, vflipConj (f t) = f t) :
    EqOn (fun t => vflipConj (y t)) y (Icc a b) := by
  refine h.unique ⟨?_, by rw [hy.init, hx], hy.deriv.vflip.congr (fun _ _ => rfl) ?_⟩ hy
  · obtain ⟨_, hm⟩ := hy.mem
    exact ⟨_, hm.vflip hw⟩
  · intro t ht
    simp only [Pi.add_apply, instant_apply, map_add, hg t ht, hf t ht]

end

/-! ## Using generator estimates -/

theorem BdOn.retarded {J : Type} {a b N : ℝ} {w : Wt I} {v : Wt J} {A : ℝ → Op I J}
    (h : BdOn (Icc a b) w v A N) (hab : a ≤ b)
    (hc : ∀ y, (wpg (Icc a b) w).mem y → ContinuousOn (instant A y) (Icc a b)) :
    RetardedBd (fixedQ w) (fixedQ v) a b (instant A) N :=
  .of_instant (h _ (left_mem_Icc.mpr hab)).nonneg (fun _ ht _ _ => (h _ ht).ap) hc

/-- Bounded perturbation on interval of length ≤ L. -/
theorem WP.perturb_instant {a b C L N : ℝ} {w : Wt I} {A : ℝ → Op I I} {B : TrajOp I I}
    (h : WP (fixedQ w) a b B C)
    (ha : BdOn (Icc a b) w w A N)
    (hc : ∀ y, (wpg (Icc a b) w).mem y → ContinuousOn (instant A y) (Icc a b))
    (hlen : b-a ≤ L) :
    WP (fixedQ w) a b (B + instant A)
      (Real.exp ((2*C*N+1)*L) * (2*C)) := by
  have hb := ha.retarded h.le hc
  refine (h.perturb hb).mono ?_
  have := h.nonneg; have := hb.nonneg
  gcongr

theorem WaveChoice.gen_eq [Fintype I] (c : WaveChoice n) (w : WC n I) :
    c.gen w = binj false ∘ₗ bpr true + c.genVar w := WC.gen_eq ..

section
variable [WaveGenAPI]

theorem WaveGenAPI.gen_bd (hn : n ≤ 4) (I : Type) [Fintype I]
    (S : Option (Stencil n × Stencil n))
    {r : ℝ} (hr : 100 ≤ r) (s : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {c : WaveChoice n}, c.stencils = S → c.Guard r s →
      ∀ {w : WC n I} {M}, TorBall (sob r) w M →
      Bd (waveWt s) (waveWt (s-1)) (c.gen w)
        (1 + K * c.maxScale ^ |s-2| * M) := by
  obtain ⟨K, hk, hh⟩ := WaveGenAPI.genVar_bd hn I S hr s (s-1)
  refine ⟨K, hk, fun {c} hc hs {w M} hw => ?_⟩
  rw [c.gen_eq, show s-2 = s-1-1 by ring]
  refine Bd.add ?_ (hh hc hs (.inl rfl) hw)
  exact ((bd_wave_binj_false _).comp (bd_wave_bpr_true s)).mono (one_mul _).le

variable [Fintype I]

theorem DampOK.maps {d : Damp} (hd : DampOK d) {k} (hk : 0 ≤ k) (s) :
    MapsOn T (waveWt s) (waveWt s) (d.gen (I := I) k) := by
  obtain ⟨_, _, h⟩ := WaveGenAPI.damp_bd I hd s
  exact ⟨_, fun _ _ => h hk _⟩

theorem DampOK.path_cont {d : Damp} (hd : DampOK d) {k} (hk : 0 ≤ k)
    {y : Traj (WaveIdx 3 I)} (hy : (wpg T (waveWt s)).mem y) :
    ContinuousOn (instant (d.gen k) y) T :=
  (WaveGenAPI.damp_cont I hd k T).cont (hd.maps hk (s-1)) (compactWt_wave (by linarith)) hy

theorem generator_flip {d : Damp} (hd : DampOK d) {k} (hk : 0 ≤ k)
    {w : ℝ → WC 3 I} (hw : (w t).IsReal) (c) (x) :
    vflipConj (generator c d k w t x) = generator c d k w t (vflipConj x) := by
  simp only [generator, LinearMap.add_apply, map_add,
    WaveGenAPI.flip hw, WaveGenAPI.damp_flip hd hk]

theorem WC.PathReg.gen_maps {w : ℝ → WC n I} (h : PathReg T r M w)
    (hn : n ≤ 4) (hr : 100 ≤ r) {c : WaveChoice n} (hs : c.Guard r s) :
    MapsOn T (waveWt s) (waveWt (s-1)) (fun t => c.gen (w t)) :=
  let ⟨_, _, g⟩ := WaveGenAPI.gen_bd hn I c.stencils hr s
  ⟨_, fun t ht => g rfl hs (h.tor t ht)⟩

namespace WC.WaveReg

section
variable {w : ℝ → WC n I} (h : WaveReg T r M w) (hn : n ≤ 4)
include h hn

theorem gen_cont (c : WaveChoice n) :
    EntryContinuousOn T (fun t => c.gen (w t)) :=
  WaveGenAPI.entryCont hn ((by norm_num : (200:ℝ) ≤ _).trans h.threshold) h.tor h.cont c

variable {c : WaveChoice n}

theorem gen_maps' (hs : c.Guard r s) :
    MapsOn T (waveWt s) (waveWt (s-1)) (fun t => c.gen (w t)) :=
  h.toPathReg.gen_maps hn ((by norm_num : (100:ℝ) ≤ _).trans h.threshold) hs

theorem gen_maps (hs : c.Allows r s) :
    MapsOn T (waveWt s) (waveWt (s-1)) (fun t => c.gen (w t)) :=
  h.gen_maps' hn hs.guard

theorem gen_path_cont (hs : c.Allows r s)
    {y} (hy : (wpg T (waveWt s)).mem y) :
    ContinuousOn (instant (fun t => c.gen (w t)) y) T :=
  (h.gen_cont hn c).cont (h.gen_maps' hn hs.guard_sub)
    (compactWt_wave (by linarith)) hy

end

variable {w : ℝ → WC 3 I} (h : WaveReg T r M w)
variable {d : Damp} (hd : DampOK d) {k : ℝ}
include h hd

theorem wave_cont (c : WaveChoice 3) (k) :
    EntryContinuousOn T (generator c d k w) :=
  (h.gen_cont (by decide) c).add (WaveGenAPI.damp_cont I hd k T)

variable (hk : 0 ≤ k) {c : WaveChoice 3}
include hk

theorem wave_maps' (hs : c.Guard r s) :
    MapsOn T (waveWt s) (waveWt (s-1)) (generator c d k w) :=
  (h.gen_maps' (by decide) hs).add
    ((hd.maps hk s).wmono le_rfl (waveWt_mono (by linarith)))

theorem wave_maps (hs : c.Allows r s) :
    MapsOn T (waveWt s) (waveWt (s-1)) (generator c d k w) :=
  h.wave_maps' hd hk hs.guard

theorem wave_path_cont (hs : c.Allows r s)
    {y} (hy : (wpg T (waveWt s)).mem y) :
    ContinuousOn (wave c d k w y) T :=
  (h.wave_cont hd c k).cont (h.wave_maps' hd hk hs.guard_sub)
    (compactWt_wave (by linarith)) hy

theorem wave_mem (hs : c.Allows r s)
    {y} (hy : (wpg T (waveWt s)).mem y) :
    (wpg T (waveWt (s-1))).mem (wave c d k w y) :=
  ((h.wave_maps hd hk hs).ap (wpg_fitsOn hy)).wpg_mem
    (h.wave_path_cont hd hk hs hy)

end WC.WaveReg

end

/-! ## Well-posedness -/

/-- Uniform price for the undamped wave; also one below the level range. -/
theorem gen_wpOn_uniform [WaveWPAPI] (hn : n ≤ 4) (I : Type) [Fintype I]
    {c : WaveChoice n} (hc : c.Good)
    (hs : c.Allows r s ∨ c.Allows r (s+1)) (M L : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b}, b-a ≤ L →
      ∀ {w : ℝ → WC n I}, WC.WaveReg (Icc a b) r M w →
      WPOn (waveQ s) (Icc a b) (instant (fun t => c.gen (w t))) C := by
  obtain ⟨_, pos, h⟩ := WaveWPAPI.biWP hn I hc hs M L
  exact ⟨_, pos, fun {_ _} hl {_} hw => (h hl hw).forward⟩

section
variable [WaveWPAPI] [WaveGenAPI]

/-- Uniform price, varying the damp frequency and the coefficients themselves.
Also holds a level down, allowing Duhamel upgrades. -/
theorem wave_wpOn_uniform (I : Type) [Fintype I] {c : WaveChoice 3} (hc : c.Good)
    {d : Damp} (hd : DampOK d)
    (hs : c.Allows r s ∨ c.Allows r (s+1)) (M L : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b}, b-a ≤ L → ∀ {k}, 0 ≤ k →
      ∀ {w : ℝ → WC 3 I}, WC.WaveReg (Icc a b) r M w →
      WPOn (waveQ s) (Icc a b) (wave c d k w) C := by
  obtain ⟨C, pos, hw⟩ := gen_wpOn_uniform (by decide) I hc hs M L
  obtain ⟨N, _, hb⟩ := WaveGenAPI.damp_bd I hd s
  have hpos : 0 < Real.exp ((2*C*N+1)*L) * (2*C) := by positivity
  refine ⟨_, hpos, fun {a b} hl {k} hk {w} hr => ⟨hpos.le, ?_⟩⟩
  intro a' b' hab hsub
  exact ((hw hl hr).wp hab hsub).perturb_instant
    (fun t _ => hb hk t) (fun _ => hd.path_cont hk)
    ((sub_le_sub (hsub (right_mem_Icc.mpr hab)).2 (hsub (left_mem_Icc.mpr hab)).1).trans hl)

namespace WC.WaveReg
variable [Fintype I] {a b : ℝ}

theorem gen_pair {w : ℝ → WC n I} (h : WaveReg (Icc a b) r M w)
    (hn : n ≤ 4) {c : WaveChoice n} (hc : c.Good) (hs : c.Allows r s) :
    PairWP (Icc a b) (waveWt s) (waveWt (s-1)) (fun t => c.gen (w t)) where
  le := waveWt_mono (by linarith)
  compact := compactWt_wave (by linarith)
  cont := h.gen_cont hn _
  maps := h.gen_maps hn hs
  high :=
    let ⟨_, _, hu⟩ := gen_wpOn_uniform hn I hc (.inl hs) M (b-a)
    ⟨_, hu le_rfl h⟩
  low :=
    let ⟨_, _, hu⟩ := gen_wpOn_uniform hn I hc (.inr (by rwa [sub_add_cancel])) M (b-a)
    ⟨_, hu le_rfl h⟩

theorem wave_pair {w : ℝ → WC 3 I} (h : WaveReg (Icc a b) r M w)
    {c : WaveChoice 3} (hc : c.Good) {d : Damp} (hd : DampOK d)
    {k : ℝ} (hk : 0 ≤ k) (hs : c.Allows r s) :
    PairWP (Icc a b) (waveWt s) (waveWt (s-1)) (generator c d k w) where
  le := waveWt_mono (by linarith)
  compact := compactWt_wave (by linarith)
  cont := h.wave_cont hd c k
  maps := h.wave_maps hd hk hs
  high :=
    let ⟨_, _, hu⟩ := wave_wpOn_uniform I hc hd (.inl hs) M (b-a)
    ⟨_, hu le_rfl hk h⟩
  low :=
    let ⟨_, _, hu⟩ := wave_wpOn_uniform I hc hd (.inr (by rwa [sub_add_cancel])) M (b-a)
    ⟨_, hu le_rfl hk h⟩

theorem wave_wp {w : ℝ → WC 3 I} (h : WaveReg (Icc a b) r M w)
    (hab : a ≤ b) {c : WaveChoice 3} (hc : c.Good) {d : Damp} (hd : DampOK d)
    {k : ℝ} (hk : 0 ≤ k) (hs : c.Allows r s) :
    ∃ C, WP (waveQ s) a b (wave c d k w) C :=
  let ⟨_, hu⟩ := (h.wave_pair hc hd hk hs).high
  ⟨_, hu.wp hab .rfl⟩

end WC.WaveReg
end

/-! ## Prices and very short tests -/

/-- A countable internal ladder of costs cofinal in a budget. -/
def CostLadder (B : Budget) : Prop :=
  ∃ C : Hy (ℕ → ℝ), Ev (Monotone C) ∧
    (∀ n : ℕ, Ev (1 ≤ C n) ∧ C n ≲[B] 1) ∧
    ∀ x : Hy ℝ, x ≲[B] 1 → ∃ n : ℕ, Ev (x ≤ C n)

theorem CostLadder.base : CostLadder Budget.base := by
  refine ⟨fun n => (n:ℝ)+1, .of_forall (fun h => add_le_add_left (Nat.cast_le.mpr h) _),
    fun _ => ⟨.of_forall (by simp), .const _⟩, fun x hx => ?_⟩
  obtain ⟨C, _, hc⟩ := Budget.bound_base.mp hx
  simp only [abs_one, mul_one] at hc
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact ⟨n, filter_all _ => (le_abs_self x).trans
    ((¡hc).trans (hn.le.trans (by simp)))⟩

section
variable {J : Hy Type} {q : [UIdx] → ℝ → Gauge (Arr J)} {a b : Hy ℝ}
variable {B : Budget} {S : Hy (Set ℝ)} {L : [UIdx] → TrajOp J J}

theorem uwpon_iff : UWPOn B q S L ↔
    ∃ C : Hy ℝ, C ≲[B] 1 ∧
      Ev (∀ u v, u ≤ v → Icc u v ⊆ S → WP q u v L C) := by
  constructor
  · rintro ⟨_, hc, h⟩
    exact ⟨_, hc, filter_all _ => fun _ _ => (¡h).wp⟩
  · rintro ⟨C, hc, h⟩
    exact ⟨|C|, hc.abs, filter_all _ =>
      ⟨abs_nonneg _, fun hab hs => ((¡h) _ _ hab hs).mono (le_abs_self C)⟩⟩

/-- If some cost works globally and prices stay in budget on
infinitesimal intervals, prices stay in budget globally. -/
theorem UWPOn.of_short
    (hl : CostLadder B) (hlen : b-a ≲ 1)
    (hex : Ev (∃ C, WPOn q (Icc a b) L C))
    (h : ∀ u v : Hy ℝ, Ev (u ≤ v) → Ev (Icc u v ⊆ Icc a b) → v-u ≺ 1 →
      UWP B q u v L) :
    UWPOn B q (Icc a b) L := by
  obtain ⟨C, hc, hb, hcof⟩ := hl
  let p : Hy (ℕ → ℝ × ℝ → Prop) := fun n x =>
    x.1 ≤ x.2 → Icc x.1 x.2 ⊆ Icc a b → (n+1:ℝ) * (x.2-x.1) ≤ 1 →
    WP q x.1 x.2 L (C n)
  have hm : Ev (∀ x, Monotone (fun n => p n x)) :=
    filter_all _ => fun x _ _ hle h1 h2 h3 h4 =>
      (h1 h2 h3 (le_trans (mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr hle) 1) (sub_nonneg.mpr h2)) h4)).mono ((¡hc) hle)
  have hp (x : Hy (ℝ × ℝ)) : ∃ n : ℕ, Ev (p n x) := by
    by_cases hx : Ev (x.1 ≤ x.2 ∧ Icc x.1 x.2 ⊆ Icc a b)
    swap
    · have hn := ev_not.mpr hx
      exact ⟨0, filter_all _ => fun h1 h2 => ((¡hn) ⟨h1, h2⟩).elim⟩
    by_cases ht : x.2-x.1 ≺ 1
    · obtain ⟨_, hD, hw⟩ := h _ _ (hx.mono And.left) (hx.mono And.right) ht
      obtain ⟨n, hn⟩ := hcof _ hD
      exact ⟨n, filter_all _ => fun _ _ _ => (¡hw).mono ¡hn⟩
    rw [StrictBound, not_not] at ht
    obtain ⟨r, hr, hx⟩ := ht
    obtain ⟨n, hn⟩ := exists_nat_gt r
    refine ⟨n, ?_⟩
    filter_upwards [hx] with _ hlo
    intro h1 _ h2
    rw [abs_one, abs_of_nonneg (sub_nonneg.mpr h1)] at hlo
    exact absurd h2 (not_le.mpr (hlo.trans_lt
      (mul_lt_mul_of_pos_right (hn.trans (lt_add_one _))
        (pos_of_mul_pos_right (zero_lt_one.trans_le hlo) hr.le))))
  obtain ⟨n, hn⟩ := uniformize p hm hp
  obtain ⟨r, _, hr⟩ := hlen
  have hn' : (0:ℝ) < n+1 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (r * (n+1))
  refine uwpon_iff.mpr ⟨C n ^ m, Budget.PowClosed.const m (hb n).2, ?_⟩
  filter_upwards [hex, hn, hr, (hb n).1] with _ hw hp hl hc
  intro u v huv hs
  refine (hw.choose_spec.wp huv hs).subdivide hc (inv_nonneg.mpr hn'.le)
    (fun u' v' huv' hs' hlen => hp (u', v') huv' (hs'.trans hs)
      ((le_inv_mul_iff₀ hn').mp (by simpa only [mul_one]))) ?_
  simp only [abs_one, mul_one] at hl
  exact (sub_le_sub (hs (right_mem_Icc.mpr huv)).2
    (hs (left_mem_Icc.mpr huv)).1).trans (((le_abs_self _).trans hl).trans
      ((le_mul_inv_iff₀ hn').mpr hm.le))

variable {hi lo : [UIdx] → Wt J} {G : [UIdx] → ℝ → Op J J}

theorem Amplifies.lt {x : [UIdx] → Arr J} {y : [UIdx] → Traj J}
    (h : Amplifies B hi S L a b x y) : Ev (a < b) := by
  by_contra hlt
  apply h.false_of_tiny (h.tiny.congr _)
  filter_upwards [ev_not.mpr hlt, h.test] with _ hn ht
  rw [← ht.le.antisymm (not_lt.mp hn), ht.sol.init]

theorem length_bound {u v : Hy ℝ} (hab : Ev (a ≤ b))
    (hs : Ev (Icc a b ⊆ Icc u v)) : b-a ≲ v-u :=
  Bound.of_le (hab.mono sub_nonneg.mpr) (filter_all _ =>
    sub_le_sub ((¡hs) (right_mem_Icc.mpr ¡hab)).2 ((¡hs) (left_mem_Icc.mpr ¡hab)).1)

theorem UWPOn.of_test_short
    (hl : CostLadder B) (hlen : b-a ≲ 1)
    (g : Ev (PairWP (Icc a b) hi lo G))
    {P : [UIdx] → Arr J → Prop} (hp : Ev (TestSet hi P))
    (h : ∀ (u v : Hy ℝ) (x : [UIdx] → Arr J) (y : [UIdx] → Traj J),
      Amplifies B hi (Icc a b) (instant G) u v x y → Ev (P x) → v-u ≺ 1 → False) :
    UWPOn B (fixedQ hi) (Icc a b) (instant G) := by
  apply of_short hl hlen (g.mono PairWP.high)
  intro u v huv hs hlen
  refine wp (of_test (filter_all _ => (¡g).restrict ¡hs) hp ?_) huv (.of_forall id)
  intro a' b' x y ha hx
  refine h a' b' x y ⟨?_, ha.tiny⟩ hx ((length_bound ha.le ha.sub).trans_strict hlen)
  filter_upwards [ha.test, hs] with _ ht hs
  exact {ht with sub := ht.sub.trans hs}

theorem UWPOn.congr (h : UWPOn B q S L) {L' : [UIdx] → TrajOp J J} (he : Ev (L = L')) :
    UWPOn B q S L' :=
  let ⟨_, hc, hw⟩ := h
  ⟨_, hc, filter_all _ => Eq.mp (congrArg (fun T => WPOn q S T _) ¡he) ¡hw⟩

theorem UWPOn.perturb_base
    (h : UWPOn Budget.base (fixedQ hi) (Icc a b) L)
    (hlen : b-a ≲ 1)
    (hc : Ev (∀ u v, Icc u v ⊆ Icc a b → ∀ y, (wpg (Icc u v) hi).mem y →
      ContinuousOn (instant G y) (Icc u v)))
    (hb : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → OBd Budget.base hi hi (G t) 1) :
    UWPOn Budget.base (fixedQ hi) (Icc a b) (L + instant G) := by
  obtain ⟨N, hN, _, hb⟩ := rbd_uniform hb
  apply UWPOn.mk
  intro u v huv hs
  have hm : N * (v-u) ≲ 1 := by
    simpa only [one_mul] using (Budget.bound_base.mp hN).mul ((length_bound huv hs).trans hlen)
  exact (h.wp huv hs).perturb_base
    (filter_all _ => ((¡hb).restrict ¡hs).retarded ¡huv ((¡hc) _ _ ¡hs)) hm

end

/-! ## Budgeted generator estimates -/

namespace WaveChoice

/-- Stencils fixed, scales within budget. -/
structure ScaleCosts (B : Budget) (c : Hy (WaveChoice n)) : Prop where
  fixed : ∃ S : Option (Stencil n × Stencil n), Ev (c.stencils = S)
  scale : c.maxScale ≲[B] 1

theorem ScaleCosts.std (B : Budget) (c : WaveChoice n) : ScaleCosts B c :=
  ⟨⟨_, .of_forall rfl⟩, .const _⟩

theorem ScaleCosts.para {B : Budget} {c p : Hy (ParaCfg n)} {S S' : Stencil n}
    (h : Ev (c.stencil = S)) (h' : Ev (p.stencil = S'))
    (hc : c.scale ≲[B] 1) (hp : p.scale ≲[B] 1) :
    ScaleCosts B (para c p) :=
  ⟨⟨some (S, S'), filter_all _ => congrArg some (Prod.ext ¡h ¡h')⟩, hc.max hp⟩

variable {B : Budget} {c : Hy (WaveChoice n)}

theorem ScaleCosts.rpow (h : ScaleCosts B c) (s : ℝ) : c.maxScale ^ s ≲[B] 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt s
  apply Budget.Bound.trans (.of_le (.of_forall (Real.rpow_nonneg c.maxScale_pos.le s)) ?_)
    (Budget.PowClosed.const m h.scale)
  exact .of_forall ((Real.rpow_le_rpow_of_exponent_le c.one_le_maxScale hm.le).trans_eq
    (Real.rpow_natCast ..))

variable [Fintype I] [WaveGenAPI] {R : Hy ℝ → Hy ℝ → Prop} {z : Hy ℝ}
variable {w : Hy (WC n I)}

theorem ScaleCosts.genVar [GRel R B]
    (h : ScaleCosts B c) (hn : n ≤ 4) (hr : 100 ≤ r)
    (hs : Ev (c.Guard r s)) (ht : Ev (t = s-1 ∨ (t = s ∧ w.a = 0)))
    (hw : GBound R (torGauge (sob r)) w z) :
    RBd R (waveWt s) (waveWt t) (c.genVar w) z := by
  obtain ⟨S, hst⟩ := h.fixed
  obtain ⟨K, _, hb⟩ := WaveGenAPI.genVar_bd hn I S hr s t
  obtain ⟨M, hw, hm⟩ := hw
  refine ⟨K * c.maxScale ^ |t-1| * M, filter_all _ => hb ¡hst ¡hs ¡ht ¡hw, ?_⟩
  simpa only [one_mul] using
    GRel.mul_right ((Budget.Bound.const K).mul_left (h.rpow |t-1|)) hm

theorem ScaleCosts.gen (h : ScaleCosts B c) (hn : n ≤ 4) (hr : 100 ≤ r)
    (hs : Ev (c.Guard r s)) (hw : w ≲g[B, torGauge (sob r)] 1) :
    OBd B (waveWt s) (waveWt (s-1)) (c.gen w) 1 :=
  let ⟨S, hst⟩ := h.fixed
  let ⟨_, _, hb⟩ := WaveGenAPI.gen_bd hn I S hr s
  let ⟨_, hw, hm⟩ := hw
  ⟨_, filter_all _ => hb ¡hst ¡hs ¡hw,
    .add .rfl (.mul_left (.mul_left (.const _) (h.rpow _)) hm)⟩

theorem ScaleCosts.compare [GRel R B] (h : ScaleCosts B c) (hn : n ≤ 4)
    (hc : Ev (c.Good)) (hr : 100 ≤ r) (hs : (actual (n := n)).Guard r s)
    (hw : GBound R (torGauge (sob r)) w z) :
    RBd R (waveWt (s-1)) (waveWt s) (w.trueGen - c.gen w) z := by
  obtain ⟨S, hst⟩ := h.fixed
  obtain ⟨K, _, hb⟩ := WaveGenAPI.compare hn I S hr hs
  obtain ⟨_, hw, hm⟩ := hw
  refine ⟨_, filter_all _ => hb ¡hst ¡hc ¡hw, ?_⟩
  simpa only [one_mul] using
    GRel.mul_right ((Budget.Bound.const K).mul_left (h.rpow |s-1|)) hm

end WaveChoice

/-! ## Prices on intervals -/

variable [Fintype I] {B : Budget}
variable {w : Hy (ℝ → WC 3 I)}
variable {a b k : Hy ℝ} {c : Hy (WaveChoice 3)}

section
variable [WaveGenAPI] {d : Damp}

theorem DampOK.obd (hd : DampOK d) (hk : Ev (0 ≤ k)) (s : ℝ) (t : Hy ℝ) :
    OBd B (waveWt s) (waveWt s) (d.gen (I := I) k t) 1 :=
  let ⟨_, _, h⟩ := WaveGenAPI.damp_bd I hd s
  ⟨_, filter_all _ => h ¡hk t, .const _⟩

theorem UWPOn.add_damp_base
    (h : UWPOn Budget.base (waveQ s) (Icc a b) (instant (fun t => c.gen (w t))))
    (hlen : b-a ≲ 1) (hd : DampOK d) (hk : Ev (0 ≤ k)) :
    UWPOn Budget.base (waveQ s) (Icc a b) (wave c d k w) :=
  h.perturb_base hlen
    (filter_all _ => fun _ _ _ _ => hd.path_cont ¡hk)
    (fun t _ => hd.obd hk s t)

theorem wave_base [WaveWPAPI]
    {c : WaveChoice 3} (hc : c.Good)
    (hd : DampOK d) (hk : Ev (0 ≤ k))
    (hlen : b-a ≲ 1)
    {M : Hy ℝ} (hm : M ≲ 1)
    (hw : Ev (WC.WaveReg (Icc a b) r M w))
    (hs : c.Allows r s) :
    UWPOn Budget.base (waveQ s) (Icc a b) (wave c d k w) := by
  obtain ⟨L, _, hl⟩ := hlen
  obtain ⟨K, _, hm⟩ := hm
  simp only [abs_one, mul_one] at hl hm
  obtain ⟨_, pos, h⟩ := wave_wpOn_uniform I hc hd (.inl hs) K L
  exact UWPOn.base_iff.mpr ⟨_, pos,
    filter_all _ => h ((le_abs_self _).trans ¡hl) ¡hk
      ((¡hw).mono ((le_abs_self _).trans ¡hm))⟩

end

variable [WaveGenAPI]

/-- Level 1 para price from base price of true (without potential).
It is enough to pay for the coefficient bounds by the scales of the two
configurations respectively. -/
theorem para_low_base {c p : Hy (ParaCfg 3)} (hc : Ev (c.coarse = true))
    (hp : Ev (p.coarse = false))
    {S S' : Stencil 3} (hst : Ev (c.stencil = S)) (hst' : Ev (p.stencil = S'))
    (hlen : b-a ≲ 1)
    {M : Hy ℝ}
    (hw : Ev (WC.WaveReg (Icc a b) r M w))
    (hc' : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) →
      (w t).noPot ≲g[torGauge (sob 100)] c.scale)
    (hp' : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) →
      w t ≲g[torGauge (sob 100)] p.scale)
    (h : UWPOn Budget.base (waveQ 1) (Icc a b) (instant (fun t => (w t).noPot.trueGen))) :
    UWPOn Budget.base (waveQ 1) (Icc a b) (instant (fun t => (w t).paraGen c p)) := by
  let P : Hy (ℝ → Op (WaveIdx 3 I) (WaveIdx 3 I)) :=
    fun t => (w t).paraGen c p - (w t).noPot.trueGen
  refine (h.perturb_base (G := P) hlen ?_ ?_).congr (.of_forall ?_)
  · filter_upwards [hw] with _ hw
    intro u v hs y hy
    have hw' := hw.restrict hs
    exact (hw'.gen_path_cont (c := .para c p) (by decide) WaveChoice.para_allows hy).sub
      (hw'.noPot.gen_path_cont (c := .actual) (by decide)
        (WaveChoice.allows (by linarith only [hw.threshold]) (by linarith only [hw.threshold])) hy)
  · have ratio (m : Hy ℝ) (q : Hy (ParaCfg 3))
        (hm : m ≲[Budget.base] q.scale) : m / q.scale ≲[Budget.base] 1 := by
      simp only [div_eq_mul_inv]
      exact (hm.mul (.refl q.scale⁻¹)).trans
        (.of_ev_eq (.of_forall (mul_inv_cancel₀ q.scale_pos.ne')))
    intro t ht
    obtain ⟨m, hm, mb⟩ := hc' t ht
    obtain ⟨n, hn, nb⟩ := hp' t ht
    obtain ⟨K, _, hh⟩ := WaveGenAPI.compare_low (by decide) I S S'
    refine ⟨K * (m / c.scale + n / p.scale), ?_,
      .mul_left (.const _) ((ratio m c mb).add (ratio n p nb))⟩
    filter_upwards [hm, hn, hst, hst', hc, hp] with _ hm hn hst hst' hc hp
    have hh := (hh hst hst' hc hp hm hn).neg
    rw [neg_sub] at hh
    exact hh
  · intro
    rw [← map_add]
    apply congrArg instant
    funext t
    exact add_sub_cancel _ _

/-- High prices for the genuine wave from low prices and para prices.
The difference of generators is regularizing by one step up to the top level.
No smallness of potential is needed here. -/
theorem true_high [WaveWPAPI]
    {d : Hy Damp} (hd : Ev (DampOK d)) (hk : Ev (0 ≤ k))
    (hc : Ev (c.Good)) (hscale : WaveChoice.ScaleCosts B c)
    {M : Hy ℝ} (hw : Ev (WC.WaveReg (Icc a b) r M w))
    (hb : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → w t ≲g[B, torGauge (sob r)] 1)
    (hlen : b-a ≲[B] 1)
    {s₀ s : ℝ} (hs₀ : -(r/2) ≤ s₀) (hs : s ≤ r+1) (hle : s₀ ≤ s)
    (hlow : UWPOn B (waveQ s₀) (Icc a b) (wave .actual d k w))
    (hpara : ∀ u : ℝ, s₀ < u → u ≤ s →
      UWPOn B (waveQ u) (Icc a b) (wave c d k w)) :
    UWPOn B (waveQ s) (Icc a b) (wave .actual d k w) := by
  have hr : 100 ≤ r := by
    have hr := ev_const.mp (hw.mono WC.WaveReg.threshold)
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s-s₀ ≤ n := ⟨_, Nat.le_ceil _⟩
  induction n generalizing s with
  | zero =>
    rw [show s = s₀ by simp only [Nat.cast_zero] at hn; linarith]
    exact hlow
  | succ n ih =>
    rcases hle.eq_or_lt with rfl|hle'
    · exact hlow
    let t := max s₀ (s-1)
    have hts : t ≤ s := max_le hle (by linarith)
    have ht : t-s₀ ≤ n := by
      rw [Nat.cast_succ] at hn
      rw [sub_le_iff_le_add]
      exact max_le (by simp) (by linarith)
    have hu := ih (hts.trans hs) (le_max_left ..) (fun u h g => hpara u h (g.trans hts)) ht
    have ha (c : WaveChoice 3) : c.Allows r s := WaveChoice.allows (hs₀.trans hle) hs
    apply UWPOn.ascend
      (filter_all _ => (¡hw).wave_pair (show WaveChoice.actual.Good from trivial) ¡hd ¡hk (ha _))
      (.of_forall (waveWt_mono hts)) hu (hpara s hle' le_rfl)
      (fun _ _ huv hs => (B.of_bound (length_bound huv hs)).trans hlen)
    · filter_upwards [hw, hd, hk] with _ hw hd hk
      intro u v h y hy
      exact ((hw.restrict h).wave_path_cont hd hk (ha .actual) hy).sub
        ((hw.restrict h).wave_path_cont hd hk (ha c) hy)
    · intro u huv
      obtain ⟨K, hK, hK'⟩ := hscale.compare (by decide) hc hr (ha .actual).guard (hb u huv)
      refine ⟨K, ?_, hK'⟩
      filter_upwards [hK] with _ hK
      simp only [generator, add_sub_add_right_eq_sub]
      exact Bd.wmono hK (waveWt_mono (le_max_right ..)) le_rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
