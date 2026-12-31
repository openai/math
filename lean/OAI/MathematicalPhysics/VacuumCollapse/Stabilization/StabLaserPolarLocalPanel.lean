module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Regular
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

/-!
# Inner columns: smoothing a logarithmic diagonal

We want to take inner-face Taylor columns of the *actual equation*, with no
truncations. This calls for some care with logs and with variations through phases:
we don't vary two formally commensurate b-series and hope to match the physical
variation.

Instead we use smooth lifts with extra coordinates. On a radial plane (b, τ) in those
coordinates, indexed by L, we have an ordinary smooth family; τ represents variation.
At L = log b, the family realizes the actual states **exactly**. The coordinates for
log powers always include a b (or a τ), so we see the diagonal through a smooth germ
at the origin. In particular, equality on the diagonal forces equality of *all*
columns at fixed L (an exercise with finite Taylor polynomials). We need only values
and variations; no uniform varying-phase bounds are required.

Here we give the general formalism, including for lifting fields from B profiles.
We also show how leading columns shift under moving-angle substitution.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

namespace Branching.Stab.Laser.Polar.Reef
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open Stabilization
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Stabilization.Branching.EAlg SmoothBranching.EAlg GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Stab.Laser.Columns

variable {E F X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An all-orders log expansion, via approximation by log-jets. -/
def Expands (f : ℝ → E) (c : ℕ → ℝ → E) : Prop :=
  ∀ n : ℕ, ∃ g G, LogJet g G ∧ Weak (n+1) (fun b => f b - g b) ∧
    (∀ L, coeffD n (fun b => G b L) = c n L)

namespace Expands

variable {f g : ℝ → E} {c d : ℕ → ℝ → E} {n : ℕ}

lemma logJet {G} (h : LogJet f G) : Expands f (fun n L => lcoeff n f L) :=
  fun n => ⟨_, _, h, by simp only [sub_self]; exact .zero,
    fun L => (h.lcoeff_eq n L).symm⟩

lemma of_shape {r z} {F : ℝ → V 4 → E} (h : BShape r F) (hz : slab r z) :
    Expands (fun b => F b (sh (b^4) z)) (fun n L => inside n F L z) :=
  let ⟨_, H⟩ := h.inner
  logJet (H z hz).jet

lemma congr (h : Expands f c) (e : f =ᶠ[𝓝[≠] 0] g) : Expands g c :=
  fun n =>
    let ⟨_, _, lj, err, cf⟩ := h n
    ⟨_, _, lj, err.congr (e.sub .rfl), cf⟩

lemma sub (h : Expands f c) (k : Expands g d) :
    Expands (fun b => f b - g b) (fun n L => c n L - d n L) := by
  intro n
  obtain ⟨_, _, lj, err, cf⟩ := h n
  obtain ⟨_, _, lj', err', cf'⟩ := k n
  refine ⟨_, _, lj.sub lj', (err.sub err').congr' (fun _ => sub_sub_sub_comm ..), fun L => ?_⟩
  rw [coeffD_sub (lj.smooth L) (lj'.smooth L), cf, cf']

lemma trace (h : Expands f c) (hw : Weak n f) : Trace n f (c n) := by
  obtain ⟨p, _, lj, err, cf⟩ := h n
  have w : Weak n p := (hw.sub (err.mono (by omega))).congr' fun _ => by abel
  rw [← funext cf]
  exact (lj.trace_of_weak w).of_sub err

lemma leading (h : Expands f c) : Trace 0 f (c 0) := by
  obtain ⟨_, _, lj, err, cf⟩ := h 0
  simpa only [← funext cf, coeffD_zero] using lj.leading.of_sub err

lemma coeff {S} (h : Expands f c) (hs : Trace n f S) (L : ℝ) : c n L = S L :=
  congrFun ((h.trace hs.weak).unique hs) L

lemma low (h : Expands f c) (hw : Weak (n+1) f) (L : ℝ) : c n L = 0 :=
  h.coeff (Trace.trace_zero_iff.mpr hw) L

lemma eq (h : Expands f c) (k : Expands f d) (n : ℕ) (L : ℝ) :
    c n L = d n L :=
  sub_eq_zero.mp ((h.sub k).low (by simp only [sub_self]; exact .zero) L)

end Expands

/-! ### Restriction to a polynomial pencil of planes -/

private lemma apply_poly {f : ℝ → E →L[ℝ] F} {g : ℝ → E} {m n : ℕ}
    (hf : P1 m f) (hg : P1 n g) : P1 (m+n) (fun L => f L (g L)) :=
  hf.bilinear hg (ContinuousLinearMap.coeLM ℝ)

private lemma sec_poly (n : ℕ) {k : ℕ} {v : ℝ → E}
    (f : E → F) (x : E) (hv : P1 k v) :
    P1 (n*k) (fun L => sec n f x (v L)) := by
  induction n generalizing E F with
  | zero => simp only [sec]; exact P1.zero
  | succ n ih =>
    simp only [sec, Nat.succ_mul]
    exact (P1.const _).add (apply_poly (ih _ _ (hv.prodMk .zero)) hv)

private lemma sec_expand [CompleteSpace F] {k : ℕ} {v : ℝ → E} {w : ℝ → X}
    (hv : P1 k v) (hw : P1 k w) {f : E → X →L[ℝ] F}
    (hf : ContDiffAt ℝ ∞ f 0) :
    Expands (fun b => f (b • v (Real.log b)) (w (Real.log b)))
      (fun n L => coeffD n (fun b => f (b • v L) (w L))) := by
  intro n
  let g (b L : ℝ) := sec (n+1) f 0 (b • v L) (w L)
  have lj : LogJet (fun b => g b (Real.log b)) g :=
    { eqn := .rfl
      poly := ⟨_, .of_forall fun b =>
        apply_poly (sec_poly _ _ _ (hv.const_smul b)) hw⟩
      smooth := fun L =>
        (apply_poly (sec_poly _ _ _ (P1.id.smul_const (v L)))
          (P1.const (d := 0) (w L))).contDiffAt }
  have approx (u : ℝ → ℝ) (a : Weak 0 (v ∘ u)) (z : Weak 0 (w ∘ u)) :
      Weak (n+1) (fun b => f (b • v (u b)) (w (u b)) - g b (u b)) := by
    have t := weak_sec (n+1) (x := fun _ => 0) hf (by simp; exact .zero) (Weak.id.smul a)
    simp only [zero_add] at t
    exact t.bilinear z (.id ℝ _)

  refine ⟨_, _, lj, approx _ hv.weak_log hw.weak_log, fun L => ?_⟩
  have hf' : ContDiffAt ℝ ∞ (fun b : ℝ => f (b • v L) (w L)) 0 :=
    ((by simpa : ContDiffAt ℝ ∞ f ((0:ℝ) • v L)).comp 0
      (contDiffAt_id.smul contDiffAt_const)).clm_apply contDiffAt_const
  symm
  rw [← sub_eq_zero, ← coeffD_sub hf' (lj.smooth L)]
  exact (LogJet.plain (hf'.sub (lj.smooth L))).weak_iff.mp
    (approx (fun _ => L) (.const _) (.const _)) _ (by omega) 0

/-- Value or first variation at zero. -/
def see (j : Bool) (f : ℝ → E) := if j then deriv f 0 else f 0

lemma expands_pencil [CompleteSpace F] {k : ℕ} {v w : ℝ → E}
    (hv : P1 k v) (hw : P1 k w) {f : E → F} (hf : ContDiffAt ℝ ∞ f 0) (j : Bool) :
    Expands (fun b => see j fun t => f (b • v (Real.log b) + t • w (Real.log b)))
      (fun n L => jetCol n (fun p => f (p.1 • v L + p.2 • w L)) j) := by
  cases j
  · simp only [jetCol_false, see, Bool.false_eq_true, ↓reduceIte, zero_smul, add_zero]
    simpa using sec_expand hv (P1.const (1:ℝ))
      ((ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip.contDiff.contDiffAt.comp 0 hf)
  · have hd : ∀ᶠ x in 𝓝 (0:E), ∀ y : E, deriv (fun t : ℝ => f (x+t • y)) 0 =
        fderiv ℝ f x y := by
      filter_upwards [(hf.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by decide)]
        with x hx y
      have H : HasDerivAt (fun t : ℝ => x+t • y) y 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
      exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 H (by simp)).deriv
    have e n L : jetCol n (fun p => f (p.1 • v L + p.2 • w L)) true =
        coeffD n (fun b => fderiv ℝ f (b • v L) (w L)) := by
      have t : Tendsto (fun b : ℝ => b • v L) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const (v L)
      exact coeffD_congr ((t.eventually hd).mono fun _ h => h _)
    simp only [e]
    exact (sec_expand hv hw (hf.fderiv_right (by simp))).congr
      (((Weak.id.smul hv.weak_log).tendsto.eventually hd).mono fun _ h => (h _).symm)

/-! ### Lift coordinates -/

abbrev Weights (k : ℕ) := Fin (k+1) → ℝ
abbrev Panel (k : ℕ) := ℝ × ℝ × Weights k × Weights k

def weights (k : ℕ) (L : ℝ) : Weights k := fun i => P1.pw k i L

def plane (k : ℕ) (L : ℝ) (p : ℝ × ℝ) : Panel k :=
  (p.1, p.2, p.1 • weights k L, p.2 • weights k L)

/-- Diagonal coordinates. -/
abbrev slash (k : ℕ) (b t : ℝ) := plane k (Real.log b) (b,t)

lemma weights_poly (k : ℕ) : P1 k (weights k) :=
  P1.pi fun i => P1.pw_poly (Nat.lt_succ_iff.mp i.isLt)

lemma plane_zero (k : ℕ) (L : ℝ) : plane k L 0 = 0 := by
  simp [plane]

lemma plane_cd (k : ℕ) (L : ℝ) : ContDiff ℝ ∞ (plane k L) :=
  contDiff_fst.prodMk (contDiff_snd.prodMk
    ((contDiff_fst.smul contDiff_const).prodMk (contDiff_snd.smul contDiff_const)))

lemma slash_weak (k : ℕ) : Weak 1 (fun b => slash k b 0) := by
  simp only [slash, plane, zero_smul]
  exact Weak.id.prodMk (.prodMk .zero ((Weak.id.smul (weights_poly k).weak_log).prodMk .zero))

lemma slash_cd (k : ℕ) (b : ℝ) : ContDiff ℝ ∞ (slash k b) :=
  (plane_cd k _).comp (contDiff_const.prodMk contDiff_id)

variable {k : ℕ}

lemma expands_panel [CompleteSpace E] {f : Panel k → E}
    (hf : ContDiffAt ℝ ∞ f 0) (j : Bool) :
    Expands (fun b => see j fun t => f (slash k b t))
      (fun n L => jetCol n (fun p => f (plane k L p)) j) := by
  have hv : P1 k (fun L => ((1,0,weights k L,0) : Panel k)) :=
    .prodMk (.const _) (.prodMk .zero ((weights_poly k).prodMk .zero))
  have hw : P1 k (fun L => ((0,1,0,weights k L) : Panel k)) :=
    .prodMk .zero (.prodMk (.const _) (.prodMk .zero (weights_poly k)))
  simpa [slash, plane] using expands_pencil hv hw hf j

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.ContDiffAt.laser_comp {f : X → E} {g : E → F} {x y}
    (hg : ContDiffAt ℝ ∞ g y) (hf : ContDiffAt ℝ ∞ f x) (e : f x = y) :
    ContDiffAt ℝ ∞ (fun z => g (f z)) x := by cases e; exact hg.comp x hf

lemma cd_panel {f : Panel k → E} (hf : ContDiffAt ℝ ∞ f 0) (L : ℝ) :
    ContDiffAt ℝ ∞ (fun p => f (plane k L p)) 0 :=
  hf.laser_comp (plane_cd k L).contDiffAt (plane_zero k L)

lemma cd_panel_more {x : X} {f : Panel k × X → E}
    (hf : ContDiffAt ℝ ∞ f (0,x)) (L : ℝ) :
    ContDiffAt ℝ ∞ (fun p => f (plane k L p.1, p.2)) (0,x) :=
  hf.laser_comp
    (((plane_cd k L).comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)
    (by simp [plane_zero])

/-! ### Lifting a pair of fields -/

variable {d : ℝ}

private lemma smooth_weights {f : ℝ → V 4 → E} (hf : BShape d f) :
    ∀ᶠ k in atTop, ∃ G : (ℝ × Weights k) × V 4 → E,
      (∀ z, slab d z → ContDiffAt ℝ ∞ G ((0,0),z)) ∧
      (∀ z, G ((0,0),z) = 0) ∧
      (∀ᶠ b in 𝓝[≠] (0:ℝ), ∀ z, diamond d (sh (b^4) z) → ∀ t : ℝ,
        G ((b, t • weights k (Real.log b)), z) = t • f b (sh (b^4) z)) := by
  obtain ⟨m, a, g, h⟩ := hf
  let r z := (kap 1 z)⁻¹
  have rp z : 0 < r z := inv_pos.mpr (kap_one_pos z)
  let R (x : ℝ × V 4) L := g ((x.1^4/r x.2, r x.2, sh (r x.2) x.2, x.1),
    4*L-Real.log (r x.2), Real.log (r x.2))
  have H z (hz : slab d z) L : ContDiffAt ℝ ∞ (fun x => R x L) (0,z) := by
    have rr : ContDiffAt ℝ ∞ (fun x : ℝ × V 4 => r x.2) (0,z) :=
      ((contDiffAt_kap (kap_one_pos z)).laser_comp
        ((contDiffAt_const (c := (1:ℝ))).prodMk contDiffAt_snd) (x := ((0:ℝ),z)) rfl).inv
        (kap_one_pos z).ne'
    exact (((h.inner_family (farDom_canon hz) (rp z)).smooth L).laser_comp
      (contDiffAt_fst.prodMk (rr.prodMk
        (contDiff_sh.contDiffAt.comp _ (rr.prodMk contDiffAt_snd)))) rfl : _)
  filter_upwards [eventually_ge_atTop m] with k hk
  refine ⟨fun q => ∑ i, q.1.2 i • R (q.1.1, q.2) i.val,
    fun z hz => ?_, by simp, ?_⟩
  · refine ContDiffAt.sum fun i _ => ContDiffAt.smul ?_
      ((H z hz i.val).laser_comp (contDiffAt_fst.fst.prodMk contDiffAt_snd) rfl)
    exact (contDiff_apply ℝ ℝ i).contDiffAt.comp _ contDiffAt_fst.snd
  filter_upwards [eventually_bOK h.pos] with b hb z hz t
  have hs := div_pos (pow_four_pos hb.1) (rp z)
  have he := div_mul_cancel₀ (b^4) (rp z).ne'
  have ann : ann (r z) (sh (r z) z) := by
    simpa only [one_div] using ann_normalize zero_le_one (kap_one_pos z)
  have hx : (b^4/r z, r z, sh (r z) z, b) ∈ bDom a d := by
    rw [mem_bDom, sh_sh, he]
    exact ⟨hs.le, (rp z).le, ann, hz, hb.pow_le, hb.2⟩
  have e := h.rep _ _ _ _ hx hs (rp z) he
  rw [sh_sh, he, Real.log_div (pow_four_pos hb.1).ne' (rp z).ne', Real.log_pow,
    Nat.cast_ofNat] at e
  have hp : P1 k (R (b,z)) := (h.inner_poly _ hx _).mono hk
  change f _ _ = R (b,z) _ at e
  rw [e, hp.interp, ← Fin.sum_univ_eq_sum_range]
  simp [weights, Finset.smul_sum, mul_smul]

lemma panel_pair {f g : ℝ → V 4 → E} (hf : BShape d f) (hg : BShape d g) :
    ∀ᶠ k in atTop, ∃ G : Panel k × V 4 → E,
      (∀ z, slab d z → ContDiffAt ℝ ∞ G (0,z)) ∧
      (∀ z, G (0,z) = 0) ∧
      (∀ᶠ b in 𝓝[≠] (0:ℝ), ∀ z, diamond d (sh (b^4) z) → ∀ t : ℝ,
        G (slash k b t, z) = b • f b (sh (b^4) z) + t • g b (sh (b^4) z)) := by
  filter_upwards [smooth_weights hf, smooth_weights hg]
    with k ⟨A, As, Az, Ae⟩ ⟨B, Bs, Bz, Be⟩
  refine ⟨fun q => A ((q.1.1, q.1.2.2.1), q.2) + B ((q.1.1, q.1.2.2.2), q.2),
    fun z hz => ?_, by simp [Az,Bz], ?_⟩
  · exact ((As z hz).laser_comp (f := fun q : Panel k × V 4 => ((q.1.1, q.1.2.2.1), q.2))
      (by fun_prop) rfl).add
      ((Bs z hz).laser_comp (f := fun q : Panel k × V 4 => ((q.1.1, q.1.2.2.2), q.2)) (by fun_prop) rfl)
  filter_upwards [Ae, Be] with b h h' z hz t
  exact congrArg₂ (· + ·) (h z hz b) (h' z hz t)

/-! ### Moving-angle substitution -/

lemma cd_part {f : X × E → F} {q : X × E} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (fun p => fderiv ℝ (fun y => f (p.1,y)) p.2) q :=
  ContDiffAt.fderiv (n := ∞)
    (hf.laser_comp (contDiffAt_fst.fst.prodMk contDiffAt_snd) rfl)
    contDiffAt_snd (by simp)

lemma moving {j : Bool} {n : ℕ} {f : (ℝ × ℝ) × ℝ → E} {c : ℝ × ℝ → ℝ}
    (hf : ∀ x, ContDiffAt ℝ ∞ f (0,x)) (hc : ContDiffAt ℝ ∞ c 0)
    (h : ∀ (i : Bool) m, i ≤ j → m + i.toNat < n + j.toNat → ∀ x, column f i m x = 0) :
    jetCol n (fun p => f (p,c p)) j = column f j n (c 0) := by
  induction e : n + j.toNat using Nat.strong_induction_on generalizing j n f c with
  | h rank ih =>
    let d p := c p - c 0
    let s (r : ℝ) p := c 0 + r * d p
    let u (p : (ℝ × ℝ) × ℝ) := f (p.1, s p.2 p.1)
    have hd : ContDiffAt ℝ ∞ d 0 := hc.sub contDiffAt_const
    have hu (r : ℝ) : ContDiffAt ℝ ∞ u (0,r) :=
      (hf _).comp (0,r) (contDiffAt_fst.prodMk (contDiffAt_const.add
        (contDiffAt_snd.mul (hd.comp (0,r) contDiffAt_fst))))
    suffices ∀ r, deriv (column u j n) r = 0 by
      simpa [u, column, s, d] using is_const_of_deriv_eq_zero
        (fun r => (column_cd (hu r)).differentiableAt (by simp)) this 1 0
    let g (p : (ℝ × ℝ) × ℝ) := deriv (fun x => f (p.1,x)) p.2
    have hg x : ContDiffAt ℝ ∞ g (0,x) := (cd_part (hf x)).clm_apply contDiffAt_const
    have hg0 (i : Bool) m (ij : i ≤ j) (l : m + i.toNat < rank) (x : ℝ) :
        column g i m x = 0 := by
      have hh : column f i m = fun _ => 0 := funext (h i m ij (e.symm ▸ l))
      have hh' := column_fderiv (j := i) (n := m) (hf x) 1
      rw [hh, fderiv_fun_const] at hh'
      exact hh'.symm
    intro r
    have hs : ContDiffAt ℝ ∞ (s r) 0 := contDiffAt_const.add (contDiffAt_const.mul hd)
    let y p := g (p, s r p)
    have hy : ContDiffAt ℝ ∞ y 0 := (hg _).laser_comp (contDiffAt_id.prodMk hs) rfl
    have low {i : Bool} {m} (ij : i ≤ j) (l : m + i.toNat < rank) :
        jetCol m y i = 0 :=
      (ih _ l hg hs (fun i m i' m' => hg0 i m (i'.trans ij) (m'.trans l)) rfl).trans
        (hg0 _ _ ij l _)
    rw [deriv, column_fderiv (hu r)]
    refine Eq.trans (b := jetCol n (fun p => d p • y p) j) (jetCol_congr ?_) ?_
    · filter_upwards [(continuousAt_id.prodMk hs.continuousAt).eventually
        (((hf (s r 0)).of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by decide))] with p hp
      have hp' : DifferentiableAt ℝ (fun x => f (p,x)) (s r p) :=
        (hp.differentiableAt (by simp)).comp _ ((differentiableAt_const p).prodMk differentiableAt_id)
      have hr : HasDerivAt (fun t => s t p) (d p) r := by
        simpa only [one_mul] using ((hasDerivAt_id' r).mul_const (d p)).const_add (c 0)
      exact (hp'.hasDerivAt.scomp r hr).deriv
    refine (jetCol_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hd hy).trans ?_
    refine Finset.sum_eq_zero fun ⟨a,b⟩ hab => ?_
    have ha : a + b = n := Finset.mem_antidiagonal.mp hab
    have shared : jetCol a d false • jetCol b y j = 0 := by
      by_cases h0 : a = 0
      · simp [h0, jetCol_zero, d]
      · rw [low le_rfl (by omega), smul_zero]
    cases j
    · exact shared
    · refine (add_eq_zero_iff_eq_neg.mpr ?_)
      change jetCol a d true • jetCol b y false = -(jetCol a d false • jetCol b y true)
      simp only [Bool.toNat_true] at e
      rw [shared, low (by decide) (by simp; omega), smul_zero, neg_zero]

/-!
## Inner panels for stories

A `Roll` contains the **full** physical fields at inner scale, including the
background. In particular amplitude includes b⁴, and phase offset is measured in
units of b⁴. The physical proxy is `U`; in its argument (z,T), z = (t,X) consists of
local time and inner space, whereas T is an independent fast-time coordinate.
-/

namespace Cove

lemma kapOneCd : ContDiff ℝ ∞ (kap 1) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (contDiffAt_kap (kap_one_pos z)).comp z (contDiffAt_const.prodMk contDiffAt_id)

/-- Axis value. -/
def frozen (c : Cove) (t : ℝ) : Ten ℝ := c.base (c.chart (tx t 0))

structure Roll (P : Type) where
  M : P × V 4 → Ten ℝ
  o : Half → P × V 4 → ℝ
  A : P × V 4 × ℝ → Ten ℝ

def Roll.χ {P} (r : Roll P) (q : P × V 4) : ℝ :=
  blend (ratio 1 q.2) (sp q.2) (fun h => r.o h q)

def Roll.U {P} (r : Roll P) (q : P × V 4 × ℝ) : Ten ℝ :=
  r.M (q.1,q.2.1) + r.A (q.1,q.2.1,q.2.2 + r.χ (q.1,q.2.1))

structure Free (c : Cove) (d : ℝ) (m : ℕ) (r : Roll X) : Prop where
  trig p z : Trig m (fun θ => r.A (p,z,θ))
  centered p z : circleMean (fun θ => r.A (p,z,θ)) = 0
  Mz z : r.M (0,z) = c.frozen (z 0)
  oz h z : r.o h (0,z) = c.slope h 0 1 z
  Az z θ : r.A (0,z,θ) = 0
  Ms {z} : slab d z → ContDiffAt ℝ ∞ r.M (0,z)
  os {z} : slab d z → ∀ h, ContDiffAt ℝ ∞ (r.o h) (0,z)
  As {z} : slab d z → ∀ θ, ContDiffAt ℝ ∞ r.A (0,z,θ)

variable {c : Cove} {m : ℕ}

namespace Free

variable {r : Roll X} (h : c.Free d m r)
include h

lemma χz z : r.χ (0,z) = innerPhase (sp z) := by
  rw [← blended_inner c z]
  simp [Roll.χ, h.oz, blended]

lemma Uz z T : r.U (0,z,T) = c.frozen (z 0) := by
  simp [Roll.U, h.Az, h.Mz]

lemma χs {z} (hz : slab d z) : ContDiffAt ℝ ∞ r.χ (0,z) :=
  cd_blend ((ratio_cd (kap_one_pos z)).laser_comp
      ((contDiffAt_const (c := (1:ℝ))).prodMk contDiffAt_snd) rfl)
    (contDiff_sp.contDiffAt.comp _ contDiffAt_snd)
    (ratio_eq zero_le_one (kap_one_pos _)) (h.os hz)

lemma Us {z} (hz : slab d z) (T : ℝ) : ContDiffAt ℝ ∞ r.U (0,z,T) := by
  have hqr : ContDiffAt ℝ ∞ (fun q => (q.1,q.2.1)) ((0:X),z,T) :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  exact ((h.Ms hz).laser_comp hqr rfl).add ((h.As hz _).laser_comp
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
      (contDiffAt_snd.snd.add ((h.χs hz).laser_comp hqr rfl)))) rfl)

end Free

def Roll.slice (r : Roll (Panel k)) (L : ℝ) : Roll (ℝ × ℝ) where
  M q := r.M (plane k L q.1, q.2)
  o h q := r.o h (plane k L q.1, q.2)
  A q := r.A (plane k L q.1, q.2)

lemma Free.slice {r : Roll (Panel k)} (h : c.Free d m r) (L : ℝ) :
    c.Free d m (r.slice L) where
  trig p := h.trig (plane k L p)
  centered p := h.centered (plane k L p)
  Mz z := by simp [Roll.slice, plane_zero, h.Mz]
  oz i z := by simp [Roll.slice, plane_zero, h.oz]
  Az z θ := by simp [Roll.slice, plane_zero, h.Az]
  Ms hz := cd_panel_more (h.Ms hz) L
  os hz i := cd_panel_more (h.os hz i) L
  As hz θ := cd_panel_more (h.As hz θ) L

/-- Agreement at a parameter. -/
structure Shows (c : Cove) {P} (r : Roll P) (p : P) (b : ℝ) (u : State) (z : V 4) :
    Prop where
  mean : r.M (p,z) = c.media u (c.chart (sh (b^4) z))
  phase h : b^4 * r.o h (p,z) = c.offset b u h (c.chart (sh (b^4) z))
  wave θ : r.A (p,z,θ) = b^4 • u.2.2 (sh (b^4) z, θ)

lemma Shows.full {P} {r : Roll P} {p b u z} (h : c.Shows r p b u z) (hb : b ≠ 0)
    (hl : c.toChart (c.chart (sh (b^4) z)) = sh (b^4) z) :
    c.phase b u (c.chart (sh (b^4) z)) = z 0 + b^4 * r.χ (p,z) := by
  simp only [Cove.phase, hl, sh_time, sp_sh,
    frac_sh (pow_four_pos hb) (mul_one (b^4)), ← h.phase, blend_smul (pow_four_pos hb)]
  simp only [Roll.χ, ratio, blend]
  ring

structure Lifted (c : Cove) (d : ℝ) (m : ℕ) (H D : Story) (r : Roll (Panel k)) :
    Prop extends Free c d m r where
  shows : ∀ᶠ b in 𝓝[≠] (0:ℝ), ∀ z, Polar.diamond d (sh (b^4) z) →
    ∀ t : ℝ, c.Shows r (slash k b t) b (H b + t • D b) z

/-! ### Wave centering by sampling -/

def net (a : Trig.Index m → E) (θ : ℝ) : E :=
  ∑ i, (Trig.wt i θ - circleMean (Trig.wt i)) • a i

lemma net_trig (a : Trig.Index m → E) : Trig m (net a) :=
  Trig.sum fun i _ => ((Trig.trig_wt i).sub (.const _)).smul_const _

lemma net_center [CompleteSpace E] (a : Trig.Index m → E) : circleMean (net a) = 0 := by
  unfold net
  rw [circleMean_sum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [circleMean_smul_const, circleMean_sub (Trig.trig_wt i).continuous continuous_const,
      circleMean_const, sub_self, zero_smul]
  · exact fun i _ => ((Trig.trig_wt i).continuous.sub continuous_const).smul continuous_const

lemma net_exact [CompleteSpace E] {f : ℝ → E} (hf : Trig m f) (hz : circleMean f = 0)
    (θ : ℝ) :
    net (fun i : Trig.Index m => f (Trig.node i)) θ = f θ := by
  rw [← funext hf.reconstruct, circleMean_sum (h := fun i θ => Trig.wt i θ • f (Trig.node i))
    (fun i _ => (Trig.trig_wt i).continuous.smul continuous_const)] at hz
  simp only [circleMean_smul_const] at hz
  simp only [net, sub_smul, Finset.sum_sub_distrib, hz, sub_zero, hf.reconstruct]

/-! ### Building lifts -/

/-- Radially normalized increments. -/
def gum (H : Story) (b : ℝ) := (H b).1
def pom (H : Story) (h : Half) (b : ℝ) (z : V 4) := (H b).2.1 h z / rho b z
def hem (H : Story) (θ b : ℝ) (z : V 4) := rho b z • (H b).2.2 (z,θ)

structure Molds (d : ℝ) (H : Story) : Prop where
  g : BShape d (gum H)
  p h : BShape d (pom H h)
  w θ : BShape d (hem H θ)

def Chatter (d : ℝ) (m : ℕ) (H : Story) : Prop :=
  ∀ᶠ b in 𝓝[≠] (0:ℝ), ∀ z, Polar.diamond d z →
    Trig m (fun θ => (H b).2.2 (z,θ)) ∧ circleMean (fun θ => (H b).2.2 (z,θ)) = 0

section
variable {H D : Story} (g : c.Shell d) (hH : Molds d (lower 1 H)) (hD : Molds d D)

include g hH hD

private lemma panels_M :
    ∀ᶠ k in atTop, ∃ M : Panel k × V 4 → Ten ℝ,
      (∀ z, slab d z → ContDiffAt ℝ ∞ M (0,z)) ∧
      (∀ z, M (0,z) = c.frozen (z 0)) ∧
      (∀ᶠ b in 𝓝[≠] (0:ℝ), ∀ z, Polar.diamond d (sh (b^4) z) → ∀ t : ℝ,
        M (slash k b t, z) = c.media (H b + t • D b) (c.chart (sh (b^4) z))) := by
  filter_upwards [panel_pair hH.g hD.g] with k ⟨f,fs,fz,fe⟩
  refine ⟨fun q => c.base (c.chart (sh (q.1.1 ^ 4) q.2)) + f q,
    fun z hz => ?_, fun z => ?_, ?_⟩
  · have hy : Polar.diamond d (sh (0^4) z) := by simpa only [zero_pow (by decide : 4 ≠ (0:ℕ)), diamond_sh_zero]
    exact ((g.core.base_cd (g.zone hy)).laser_comp ((g.core.chart_cd (g.dia hy)).laser_comp
      (contDiff_sh.contDiffAt.comp ((0:Panel k),z)
        ((contDiffAt_fst.fst.pow 4).prodMk contDiffAt_snd)) rfl) rfl).add (fs z hz)
  · simp [fz, frozen, sh]
  filter_upwards [fe, self_mem_nhdsWithin] with b hb hn z hz t
  change b ≠ 0 at hn
  rw [hb z hz, media, g.left hz]
  simp [gum, lower, smul_smul, hn, slash, plane]

private lemma panels_o (i : Half) :
    ∀ᶠ k in atTop, ∃ o : Panel k × V 4 → ℝ,
      (∀ z, slab d z → ContDiffAt ℝ ∞ o (0,z)) ∧
      (∀ z, o (0,z) = c.slope i 0 1 z) ∧
      (∀ᶠ b in 𝓝[≠] (0:ℝ), ∀ z, Polar.diamond d (sh (b^4) z) → ∀ t : ℝ,
        b^4 * o (slash k b t, z) =
          c.offset b (H b + t • D b) i (c.chart (sh (b^4) z))) := by
  filter_upwards [panel_pair (hH.p i) (hD.p i)] with k ⟨f,fs,fz,fe⟩
  refine ⟨fun q => c.slope i (q.1.1 ^ 4) 1 q.2 + kap 1 q.2 * f q, fun z hz => ?_,
    by simp [fz], ?_⟩
  · have hy : Polar.diamond d (sh (0^4) z) := by rw [zero_pow (by decide), diamond_sh_zero]; exact hz
    have hc := g.core.slope_cd (g.dia hy) i zero_le_one (kap_one_pos z)
    exact (hc.laser_comp ((contDiffAt_fst.fst.pow 4).prodMk
        ((contDiffAt_const (c := (1:ℝ))).prodMk contDiffAt_snd)) rfl).add
      ((kapOneCd.comp contDiff_snd).contDiffAt.mul (fs z hz))
  filter_upwards [fe, self_mem_nhdsWithin] with b hb hn z hz t
  change b ≠ 0 at hn
  have hp := pow_four_pos hn
  rw [hb z hz, g.core.offset_eq (g.dia hz) hp zero_lt_one (mul_one _), mul_add]
  refine congrArg₂ (· + ·) rfl ?_
  simp [pom, lower, rho_sh hp.le (mul_one _)]
  field_simp [(kap_one_pos z).ne']

omit g in
private lemma panels_A (θ : ℝ) :
    ∀ᶠ k in atTop, ∃ a : Panel k × V 4 → Ten ℝ,
      (∀ z, slab d z → ContDiffAt ℝ ∞ a (0,z)) ∧ (∀ z, a (0,z) = 0) ∧
      (∀ᶠ b in 𝓝[≠] (0:ℝ), ∀ z, Polar.diamond d (sh (b^4) z) → ∀ t : ℝ,
        a (slash k b t, z) = b^4 • (H b + t • D b).2.2 (sh (b^4) z, θ)) := by
  filter_upwards [panel_pair (hH.w θ) (hD.w θ)] with k ⟨f,fs,fz,fe⟩
  refine ⟨fun q => (kap 1 q.2)⁻¹ • f q,
    fun z hz => ((kapOneCd.comp contDiff_snd).contDiffAt.inv (x := ((0:Panel k),z))
      (kap_one_pos z).ne').smul (fs z hz),
    by simp [fz], ?_⟩
  filter_upwards [fe, self_mem_nhdsWithin] with b hb hn z hz t
  change b ≠ 0 at hn
  rw [hb z hz]
  simp [hem, lower, rho_sh (pow_four_pos hn).le (mul_one _), smul_add, smul_smul]
  refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_) <;>
    field_simp [(kap_one_pos z).ne']

lemma exists_lifted (cH : Chatter d m H) (cD : Chatter d m D) :
    ∃ k, ∃ r : Roll (Panel k), c.Lifted d m H D r := by
  obtain ⟨k, ⟨M, Ms, Mz, Me⟩, o, a⟩ := ((panels_M g hH hD).and
    ((eventually_all.mpr (panels_o g hH hD)).and
      (eventually_all.mpr fun i : Trig.Index m => panels_A hH hD (Trig.node i)))).exists
  choose o os oz oe using o
  choose a asm az ae using a
  let A (p : Panel k × V 4 × ℝ) := net (fun i => a i (p.1,p.2.1)) p.2.2
  refine ⟨k, ⟨M,o,A⟩, {
    trig := fun p z => net_trig (fun i => a i (p,z))
    centered := fun p z => net_center (fun i => a i (p,z))
    Mz := Mz
    oz := oz
    Az := ?_
    Ms := Ms _
    os := fun hz h => os h _ hz
    As := ?_
    shows := ?_ }⟩
  · simp [A, net, az]
  · intro z hz θ
    refine ContDiffAt.sum fun i _ => ContDiffAt.smul
      ((((Trig.trig_wt i).contDiff.comp contDiff_snd.snd).sub contDiff_const).contDiffAt)
      ((asm i z hz).laser_comp (contDiffAt_fst.prodMk contDiffAt_snd.fst) rfl)
  · filter_upwards [Me, eventually_all.mpr oe, eventually_all.mpr ae, cH, cD]
      with b m' o' a' hh hd z hz t
    refine ⟨m' z hz t, fun i => o' i z hz t, fun θ => ?_⟩
    change net (fun i => a i _) θ = _
    simp only [fun i => a' i z hz t]
    obtain ⟨h1,z1⟩ := hh _ hz
    obtain ⟨h2,z2⟩ := hd _ hz
    refine net_exact ((h1.add (h2.const_smul t)).const_smul (b^4)) ?_ θ
    rw [circleMean_smul, circleMean_add h1.continuous (h2.const_smul t).continuous,
      circleMean_smul, z1, z2, smul_zero, add_zero, smul_zero]

end

/-! ### Columns and the B profiles -/

abbrev lane {α : Type} (j : Bool) (x y : α) := if j then y else x

lemma see_affine (x y : E) (j : Bool) :
    see j (fun t => x + t • y) = lane j x y := by
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x).deriv
  cases j <;> simp only [see, lane, Bool.false_eq_true, ↓reduceIte, hd, one_smul,
    zero_smul, add_zero]

/-- Full mean fields on the two profiles. -/
def meal (c : Cove) (H D : Story) (j : Bool) (b : ℝ) (z : V 4) : Ten ℝ :=
  lane j (c.base (c.chart z) + gum H b z) (gum D b z)

def peel (c : Cove) (b : ℝ) (z : V 4) := (c.phase b 0 (c.chart z) - z 0) / rho b z
def weave (H : Story) (b : ℝ) (z : V 4) :=
  blend (frac b z) (sp z) (fun i => pom H i b z)

/-- Full phase offsets weighted by ρ⁻¹. -/
def silk (c : Cove) (H D : Story) (j : Bool) (b : ℝ) (z : V 4) :=
  lane j (c.peel b z + weave H b z) (weave D b z)

lemma weave_eq (H D : Story) (b t : ℝ) (z : V 4) (hl : c.toChart (c.chart z) = z) :
    (c.phase b (H b + t • D b) (c.chart z) - z 0) / rho b z =
      c.peel b z + weave H b z + t * weave D b z := by
  rw [split_phase]
  simp [peel, weave, pom, bend, hl, blend]
  ring

end Cove

lemma Expands.const_smul {f : ℝ → E} {c}
    (h : Expands f c) (r : ℝ) :
    Expands (fun b => r • f b) (fun n L => r • c n L) := by
  intro n
  obtain ⟨g,G,lj,w,h⟩ := h n
  exact ⟨_, fun b L => r • G b L, {
    eqn := EventuallyEq.rfl.smul lj.eqn
    poly := lj.poly.imp fun _ a => a.mono fun _ b => b.const_smul r
    smooth := fun L => (lj.smooth L).const_smul r },
    (w.const_smul r).congr' (fun _ => smul_sub ..),
    fun L => by rw [coeffD_const_smul, h]⟩

namespace Cove.Lifted

variable {c : Cove} {m : ℕ} {H D : Story} {r : Roll (Panel k)}
  (h : c.Lifted d m H D r) (g : c.Shell d) {z : V 4} (hz : slab d z)
include h hz

lemma ev :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), b ≠ 0 ∧ Polar.diamond d (sh (b^4) z) ∧
      (∀ t : ℝ, c.Shows r (slash k b t) b (H b + t • D b) z) := by
  filter_upwards [self_mem_nhdsWithin, hz.eventually_inner.filter_mono nhdsWithin_le_nhds, h.shows]
    with b hb a hs using ⟨hb,a,hs z a⟩

lemma expand_A (j : Bool) (θ : ℝ) :
    Expands (fun b => b^4 • ((lane j H D) b).2.2 (sh (b^4) z,θ))
      (fun n L => column (r.slice L).A j n (z,θ)) := by
  refine (expands_panel ((h.As hz θ).laser_comp (contDiffAt_id.prodMk contDiffAt_const) rfl) j).congr ?_
  filter_upwards [h.ev hz] with b ⟨_,_,hs⟩
  change see j (fun t => r.A (slash k b t, z, θ)) = _
  simp only [fun t => (hs t).wave θ, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
    smul_add]
  rw [show (fun (t : ℝ) => b^4 • (H b).2.2 (sh (b^4) z,θ) +
        b^4 • t • (D b).2.2 (sh (b^4) z,θ)) =
      (fun t => b^4 • (H b).2.2 (sh (b^4) z,θ) + t • b^4 • (D b).2.2 (sh (b^4) z,θ))
    from funext fun t => congrArg _ (smul_comm _ _ _), see_affine]
  cases j <;> rfl

include g

lemma expand_M (j : Bool) :
    Expands (fun b => c.meal H D j b (sh (b^4) z))
      (fun n L => column (r.slice L).M j n z) := by
  refine (expands_panel ((h.Ms hz).laser_comp (contDiffAt_id.prodMk contDiffAt_const) rfl) j).congr ?_
  filter_upwards [h.ev hz] with b ⟨_,a,hs⟩
  change see j (fun t => r.M (slash k b t, z)) = _
  simp only [fun t => (hs t).mean, media, g.left a, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
    Pi.smul_apply, ← add_assoc]
  exact see_affine ..

lemma expand_χ (j : Bool) :
    Expands (fun b => kap 1 z * c.silk H D j b (sh (b^4) z))
      (fun n L => column (r.slice L).χ j n z) := by
  refine (expands_panel ((h.toFree.χs hz).laser_comp (contDiffAt_id.prodMk contDiffAt_const) rfl) j).congr ?_
  filter_upwards [h.ev hz] with b ⟨hb,a,hs⟩
  let w := sh (b^4) z
  have e (t : ℝ) : r.χ (slash k b t, z) =
      kap 1 z * (c.peel b w + weave H b w) + t • (kap 1 z * weave D b w) := by
    rw [smul_eq_mul, mul_left_comm t, ← mul_add, ← weave_eq _ _ _ _ _ (g.left a)]
    rw [(hs t).full hb (g.left a), sh_time, rho_sh (pow_four_pos hb).le (mul_one _),
      add_sub_cancel_left]
    field_simp [(kap_one_pos z).ne']
  change see j (fun t => r.χ (slash k b t, z)) = _
  rw [funext e, see_affine]
  cases j <;> rfl

lemma expand_o (i : Half) :
    Expands (fun b => (D b).2.1 i (sh (b^4) z) / b^4)
      (fun n L => column ((r.slice L).o i) true n z) := by
  refine (expands_panel ((h.os hz i).laser_comp (contDiffAt_id.prodMk contDiffAt_const) rfl)
    true).congr ?_
  filter_upwards [h.ev hz] with b ⟨hb,a,hs⟩
  have e (t : ℝ) : r.o i (slash k b t,z) =
      c.offset b (H b) i (c.chart (sh (b^4) z)) / b^4 +
      t • ((D b).2.1 i (sh (b^4) z) / b^4) := by
    rw [smul_eq_mul, ← mul_div_assoc, ← add_div, eq_div_iff (pow_ne_zero _ hb),
      mul_comm, (hs t).phase]
    simp [offset, g.left a, add_assoc]
  change see true (fun t => r.o i (slash k b t,z)) = _
  rw [funext e, see_affine]
  rfl

lemma col_χ (j : Bool) (hs : BShape d (c.silk H D j)) (n : ℕ) (L : ℝ) :
    column (r.slice L).χ j n z = kap 1 z * inside n (c.silk H D j) L z :=
  (h.expand_χ g hz j).eq ((Expands.of_shape hs hz).const_smul _) n L

lemma col_M (j : Bool) (hs : BShape d (c.meal H D j)) (n : ℕ) (L : ℝ) :
    column (r.slice L).M j n z = inside n (c.meal H D j) L z :=
  (h.expand_M g hz j).eq (Expands.of_shape hs hz) n L

omit g

lemma col_A (j : Bool) (θ : ℝ) (hs : BShape d (hem (lane j H D) θ)) (n : ℕ) (L : ℝ) :
    column (r.slice L).A j n (z,θ) = (kap 1 z)⁻¹ • inside n (hem (lane j H D) θ) L z := by
  refine (h.expand_A hz j θ).eq (((Expands.of_shape hs hz).const_smul _).congr ?_) n L
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [hem, smul_smul, rho_sh (pow_four_pos hb).le (mul_one _), mul_comm (b^4),
    inv_mul_cancel_left₀ (kap_one_pos z).ne']

end Cove.Lifted

namespace Pier
open scoped SmoothBranching.Ultra.JGrow

open Cove (Molds Chatter gum pom hem Roll exists_lifted weave)
variable {c : Pier}

lemma Reg.molds {H : Hy Story} (h : c.Reg d H) : Ev (Molds d H) := by
  have g : Ev (BShape d (gum H)) := h.mean.shape c.a_pos
  have p : Ev (∀ i, BShape d (pom H i)) :=
    eventually_all.mpr fun i => (h.phase i).shape c.a_pos
  have w : Ev (∀ θ, BShape d (hem H θ)) :=
    ev_forall.mpr fun θ => (h.wave θ).shape c.a_pos
  filter_upwards [g,p,w] with _ g p w using ⟨g,p,w⟩

lemma Reg.chatter {H : Hy Story} (h : c.Reg d H) :
    ∀ᶠ m in atTop, Ev (Chatter d m H) := by
  obtain ⟨m,h⟩ := h.trig
  filter_upwards [eventually_ge_atTop m] with _ le
  filter_upwards [h,c.a_pos] with _ h a
  filter_upwards [eventually_bOK a] with b hb z hz
  obtain ⟨h,w⟩ := h b hb z hz
  exact ⟨h.mono le,w⟩

lemma lifted {H D : Hy Story} (g : c.Hall d)
    (hH : c.Reg d (lower 1 H)) (hD : c.Reg d D) :
    ∃ m : ℕ, Ev (∃ k, ∃ r : Roll (Panel k), c.c.Lifted d m H D r) := by
  obtain ⟨m,hm,hd⟩ := (hH.unweight.chatter.and hD.chatter).exists
  exact ⟨m, by
    filter_upwards [g.shell, hH.molds, hD.molds, hm, hd] with i g h k m d
    exact exists_lifted g h k m d⟩

lemma meal_shapes (g : c.Hall d) {H D : Hy Story} (hH : c.Reg d H) (hD : c.Reg d D) :
    Ev (∀ j, BShape d (c.c.meal H D j)) := by
  have h : Clean d (fun _ z => c.c.base (c.c.chart z)) :=
    Clean.cart fun _ hz => (g.chart_jet hz).comp_left (g.core.base (g.chart hz))
  refine eventually_all.mpr ?_
  rintro (_|_)
  · exact (((h.bclass).add hH.mean).shape c.a_pos)
  · exact hD.mean.shape c.a_pos

private lemma onBox_div_kap {f : Hy (BCoord → ℝ)}
    (h : ∀ q : Hy BCoord, Ev (q ∈ bDom 1 d) → TameAt .base f q) :
    OnBox d Set.univ (fun q => f q / kap q.2.1 q.2.2.1) := by
  intro q a
  simp only [div_eq_mul_inv]
  have hf := h q a
  have hk := round_jet (g := fun q => (kap q.2.1 q.2.2.1)⁻¹) a
    (fun q _ h => ((contDiffAt_kap h).comp (f := roundQ) q roundQ_cd.contDiffAt).inv h.ne')
  exact .plain (by jgrow [hf,hk])

lemma Hall.clean_peel (g : c.Hall d) : Clean d c.c.peel := by
  refine ⟨_, onBox_div_kap fun _ => g.blend_jet, ?_⟩
  filter_upwards [g.shell] with i g s p z b a hs hp he
  rw [Cove.peel, g.core.phase_eq (g.dia a.2.2.2.1) hs hp he, rho_sh hs.le he, sh_time]
  simp [blend,mul_div_mul_left _ _ hs.ne']

lemma Hall.clean_lag (g : c.Hall d) (h : Half) :
    Clean d (fun b z => c.c.offset b 0 h (c.c.chart z) / rho b z) := by
  refine ⟨_, onBox_div_kap fun _ a => g.slope_jet a h, ?_⟩
  filter_upwards [g.shell] with i g s p z b a hs hp he
  dsimp only
  rw [g.core.offset_eq (g.dia a.2.2.2.1) hs hp he, rho_sh hs.le he]
  simp [mul_div_mul_left _ _ hs.ne']

lemma silk_shapes (g : c.Hall d) {H D : Hy Story} (hH : c.Reg d H) (hD : c.Reg d D) :
    Ev (∀ j, BShape d (c.c.silk H D j)) := by
  have hp := g.clean_peel
  have w {H : Hy Story} (h : c.Reg d H) : B c.cost c.a d (weave H) := by
    have a (i) := ((Clean.mixer i).bclass).mul (h.phase i)
    exact (a .out).add (a .back)
  refine eventually_all.mpr ?_
  rintro (_|_)
  · exact ((hp.bclass).add (w hH)).shape c.a_pos
  · exact (w hD).shape c.a_pos

end Pier

end

end Branching.Stab.Laser.Polar.Reef

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
