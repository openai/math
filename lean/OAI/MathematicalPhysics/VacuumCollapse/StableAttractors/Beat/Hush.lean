module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Acoustic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack

/-!
# The horizontal estimate

We feed the scanner its inputs (for `Hall.listen` in Beat.Listening). `Hush` plays the role
of a wave front condition, for the still wildly oscillating signals,
throughout the listening arc. Formulated using the same tests as for
our ordinary weak bounds but with an added phase. Via
`hushDepot_wide` and `Clear.bright`, the required bounds on the
demodulated emission are then automatic.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open ER Filter Topology Weak
open scoped Accelerate FastAdditive

variable {K : Scale} {P U : Set Z} {z : Z} {φ : ℝ × Z → ℝ} {t : ℝ}
  {f g : ℋ (𝒲 (Z → ℂ))} {k : ℋ ℝ} {ψ : ℋ (Z → ℝ)}

abbrev twistField (ψ : Z → ℝ) (k : ℝ) (f : Z → ℂ) := fun z => chirp k (ψ z) * f z

/-- No vertical wave front at frequencies up to the carrier, modulo
subpower frequencies. -/
def Hush (K : Scale) (f : ℋ (𝒲 (Z → ℂ))) (z : Z) : Prop :=
  ∀ (φ : ℝ × Z → ℝ) (t), Spun φ t z →
    ∀ᶠ U in patches z, ∀ᶠ V in patches t, ∀ s k : ℋ ℝ,
      Ev (s ∈ V) → K.Bd 1 k → ¬ K.Bd 0 k →
        ∀ m, WBound K U 0 m (twistField (fun p => φ (s, p)) k f)

private lemma box_good {p : Set (Z × ℝ) → Prop} (h : ∀ᶠ W in patches (z, t), p W) :
    ∀ᶠ U in patches z, ∀ᶠ V in patches t, p (U ×ˢ V) := by
  obtain ⟨W, hw, e⟩ := patches_iff.mp h
  obtain ⟨_, hu, _, hv, sub⟩ := mem_nhds_prod_iff.mp hw
  filter_upwards [patches_subset hu, patches_open z] with U hu ou
  filter_upwards [patches_subset hv, patches_open t] with V hv ov
  exact e _ ((Set.prod_mono hu hv).trans sub) (ou.prod ov)

private lemma Spun.bounds (K : Scale) (h : Spun φ t z) :
    ∀ᶠ U in patches z, ∀ᶠ V in patches t, ∀ s : ℋ ℝ, Ev (s ∈ V) →
      Bound K U 0 0 (fun p => φ (s, p)) ∧
        ∃ (i : Fin 3) (a : ℋ (Z → ℝ)), Bound K U 0 0 a ∧
          Ev (∀ p ∈ U, a p * pd (Sum.inr i) (fun z => φ (s, z)) p = 1) := by
  obtain ⟨i, k⟩ := h.tilt
  let F (p : Z × ℝ) := φ (p.2, p.1)
  have reg : ∀ᶠ p in 𝓝 (z, t), CAt ⊤ F p :=
    ((continuousAt_snd.prodMk_nhds continuousAt_fst).eventually h.reg).mono fun _ g =>
      g.chain (f := fun p : Z × ℝ => (p.2, p.1)) (contDiffAt_snd.prodMk contDiffAt_fst)
  let D := pd (Sum.inl (Sum.inr i)) F
  have d : ∀ᶠ p in 𝓝 (z, t), CAt ⊤ D p := reg.mono fun _ g => g.pd _ le_top
  have nz := d.self_of_nhds.continuousAt.eventually_ne
    (show D (z, t) ≠ 0 by unfold D; rw [pd_inl _ (reg.self_of_nhds.diff le_top)]; exact k)
  have gf : ∀ᶠ p in 𝓝 (z, t), CAt ⊤ (fun p => (D p)⁻¹) p :=
    (d.and nz).mono fun _ t => t.1.inv t.2
  refine (box_good (((Bound.near K reg).and (Bound.near K gf)).and
    (patches_subset (reg.and nz)))).mono fun U e => e.mono fun V g s hs =>
    ⟨g.1.1.slice hs, i, _, g.1.2.slice hs, ?_⟩
  evt [hs] with hs
  intro p hp
  obtain ⟨r, n⟩ := g.2 (show (p, s) ∈ U ×ˢ V from ⟨hp, hs⟩)
  have e : D (p, s) = pd (Sum.inr i) (fun z => φ (s, z)) p :=
    pd_inl _ (r.diff le_top)
  rw [← e, inv_mul_cancel₀ n]

private lemma pd_twistField (i : iZ) (k : ℝ) {ψ : Z → ℝ} {f : Z → ℂ}
    (reg : CAt ⊤ ψ z) (g : CAt ⊤ f z) :
    pd i (twistField ψ k f) z =
      Complex.I * k * pd i ψ z * twistField ψ k f z + twistField ψ k (pd i f) z := by
  have h := reg.diff le_top
  have d : DifferentiableAt ℝ (fun z => chirp k (ψ z)) z :=
    (((Complex.ofRealCLM.differentiableAt.comp _ h).const_mul _).mul_const _).cexp
  rw [pd_mul i d (g.diff le_top), pd_chirp h]
  unfold twistField
  ring

/-! ## Stability of Hush, and how to get it -/

lemma Hush.add (hf : Hush K f z) (hg : Hush K g z) : Hush K (fun p => f p + g p) z := by
  intro φ t r
  filter_upwards [hf φ t r, hg φ t r] with U hf hg
  filter_upwards [hf, hg] with V hf hg
  intro s k hs h n m
  unfold twistField
  simpa only [twistField, mul_add] using (hf s k hs h n m).add (hg s k hs h n m)

lemma Hush.neg (hf : Hush K f z) : Hush K (fun p => -f p) z :=
  fun φ t r => (hf φ t r).mono fun _ e => e.mono fun _ h s k hs a n m => by
    unfold twistField
    simpa only [twistField, mul_neg] using (h s k hs a n m).neg

lemma Hush.sub (hf : Hush K f z) (hg : Hush K g z) : Hush K (fun p => f p - g p) z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Hush.mul_left {a : ℋ (Z → ℂ)} (hf : Hush K f z)
    (ha : ∀ᶠ U in patches z, Bound K U 0 0 a) :
    Hush K (fun p => a p * f p) z := by
  intro φ t r
  filter_upwards [hf φ t r, ha] with U hf ha
  refine hf.mono fun _ h s k hs b n m => ?_
  unfold twistField
  simpa only [zero_add, twistField, mul_left_comm] using (h s k hs b n m).mul_left ha

lemma hush_tiny (h : ∀ᶠ U in patches z, WTiny K U f) : Hush K f z := by
  intro φ t r
  filter_upwards [r.bounds K, h] with U e h
  exact e.mono fun _ e s k hs b _ m =>
    ((h.mul_left ((e s hs).1.chirp b zero_le_one).poly) m).cap zero_le_one

lemma Hush.pd (hf : Hush K f z) (v : ∀ᶠ U in patches z, Ev (Valid U f)) (i : iZ) :
    Hush K (pd i f) z := by
  intro φ t r
  filter_upwards [hf φ t r, r.bounds K, v, patches_open z] with U hf e v ho
  filter_upwards [hf, e] with V hf e
  intro s k hs b n m
  have c := (e s hs).1
  have d := (hf s k hs b n m).pd i
  rw [add_zero] at d
  have a := (Bound.const₀ Complex.I).mul ((Bound.const b).clm Complex.ofRealCLM)
    |>.mul ((c.pd i).clm Complex.ofRealCLM)
  refine (d.sub (((hf s k hs b n (m-1)).mul_left a).inc (by linarith only))).eqOn ho ?_
  evt [c.smooth, v] with reg v
  intro _ p hp
  dsimp only
  rw [pd_twistField _ _ (reg p hp) (v.smooth p hp)]
  simp

/-- Nonstationary phase. If the field is constant in a direction (modulo
negligible), we get decay after modulation by a phase which tilts in
that direction, since taking the directional derivative of this modulation
gains a factor of k. -/
private lemma ground_twist (hf : WPoly K U f) (ho : IsOpen U)
    (c : Bound K U 0 0 ψ) {i : iZ} (d : WTiny K U (pd i f))
    {a : ℋ (Z → ℝ)} (ha : Bound K U 0 0 a) (eq : Ev (∀ p ∈ U, a p * pd i ψ p = 1))
    (b : K.Bd 1 k) (n : ¬ K.Bd 0 k) (m) :
    WBound K U 0 m (twistField ψ k f) := by
  obtain ⟨e, he, g⟩ := Scale.not_bd_iff.mp n
  have t := (c.chirp b zero_le_one).poly
  obtain ⟨l, h⟩ := hf.mul_left t
  refine arch_back (fun m => WBound K U 0 m (twistField ψ k f)) he l
    (fun _ z => (h.cap zero_le_one).inc z) (fun _ _ ih => ?_)
  have a' := ((Bound.const₀ Complex.I⁻¹).mul
    ((Bound.const g.inv).clm Complex.ofRealCLM)).mul (ha.clm Complex.ofRealCLM)
  refine ((((ih.pd i).sub ((d.mul_left t _).cap zero_le_one)).mul_left a').inc
    (by linarith only)).eqOn ho ?_
  evt [c.smooth, hf.valid, g.ne_zero, eq] with reg v kn eq
  intro _ p hp
  dsimp only
  rw [pd_twistField _ _ (reg p hp) (v.smooth p hp)]
  unfold twistField
  simp only [add_sub_cancel_right, Complex.ofRealCLM_apply, Complex.ofReal_inv]
  rw [← mul_assoc]
  apply (congrArg (· * _) _).trans (one_mul _)
  rw [mul_mul_mul_comm _ (a p : ℂ), ← Complex.ofReal_mul, eq p hp, Complex.ofReal_one,
    mul_one, mul_mul_mul_comm]
  simp [kn]

lemma hush_ground (hf : ∀ᶠ U in patches z, WPoly K U f)
    (d : ∀ i : Fin 3, ∀ᶠ U in patches z, WTiny K U (pd (Sum.inr i) f)) :
    Hush K f z := by
  intro φ t h
  filter_upwards [hf, eventually_all.mpr d, h.bounds K, patches_open z] with U hf d b ho
  exact b.mono fun _ b s _ hs bk n m =>
    let ⟨c, i, _, ha, eq⟩ := b s hs
    ground_twist hf ho c (d i) ha eq bk n m

lemma cPair_twistField (ψ : Z → ℝ) (k : ℝ) (f : 𝒲 (Z → ℂ)) (a : Z → ℂ) :
    cPair (twistField ψ k f) a = cPair f (fun z => a z * chirp k (ψ z)) := by
  simp only [cPair, twistField, smul_eq_mul, mul_assoc]

private lemma from_rapid {x : ℋ ℂ} (n : ¬ K.Bd 0 k) (b : ℝ)
    (h : ∀ j : ℕ, ∃ C : ℝ, Ev ((1+|k|)^j * ‖x‖ ≤ C * K.val ^ b)) :
    K.Negl x := by
  obtain ⟨e, he, hk⟩ := Scale.not_bd_iff.mp n
  have l : K.Lo e (1 + |k|) := hk.mono_left (Ev.all (by
    intro; simpa using (le_add_of_nonneg_left zero_le_one).trans (le_abs_self (1 + |k|))))
  intro a
  apply Scale.Bd.of_norm
  obtain ⟨j, hj⟩ := Archimedean.arch (0+b-a) he
  have hj : 0+b - e*j ≤ a :=
    sub_le_comm.mp (by simpa only [nsmul_eq_mul, mul_comm _ e] using hj)
  obtain ⟨C, h⟩ := h j
  refine ((((K.const_bd C).mul (K.pow_mag b).bd).div (l.pow j)).mono hj).mono_left ?_
  evt [h] with h
  rw [norm_norm]
  exact ((le_div_iff₀' (by positivity)).mpr h).trans (le_abs_self _)

/-- For a fixed horizontal field, the estimate follows by testing
the ordinary rapid decay along tilted phases. -/
lemma Bright.hush {u : 𝒲 (Z → ℂ)} (h : Bright u z) (K : Scale) : Hush K u z := by
  intro φ t r
  obtain ⟨W, w, V, v, rapid⟩ := h.rapid r
  filter_upwards [WBound.near K h.valid, patches_subset w, r.bounds K] with U hu sub g
  filter_upwards [patches_subset v, g] with T tv g
  intro s k hs b n m
  refine ⟨(hu.1.mul_left (((g s hs).1.chirp b zero_le_one).poly)).valid,
    fun {c a} ht ha => from_rapid n (c+1) (fun j => ?_) _⟩
  obtain ⟨l, C, f⟩ := rapid j
  have hcb := (ha.clm Complex.ofRealCLM).cBd (b := c+1) (m := l) le_rfl (by linarith only)
  use C
  evt [ht, hs, hcb] with ht hs hb
  rw [pair_cPair_real, cPair_twistField]
  exact f _ ((ht.mono sub).clm Complex.ofRealCLM) _ hb _ (tv hs) k

/-! ## Scanner estimates from Hush -/

private lemma twisted {a : ℋ (Z → ℂ)} (hf : Ev (Valid U f)) (hg : Ev (Valid U g))
    (b : K.Bd 1 k) (c : Bound K U 0 0 ψ) (ht : Ev (Test U a))
    (ha : Bound K Set.univ 0 0 a) {m}
    (w : WBound K U 0 m (twistField ψ k (fun p => f p - g p))) :
    K.Bd m
      (cPair f (fun p => a p * chirp k (ψ p)) - cPair g (fun p => a p * chirp k (ψ p))) := by
  have r := w.ctest ht (ha.mono (Set.subset_univ _))
  rw [add_zero] at r
  refine r.congr ?_
  evt [hf, hg, ht, (c.chirp b zero_le_one).smooth] with hf hg ht cr
  rw [cPair_twistField]
  exact hf.cPair_sub hg (ht.mul cr)

lemma fades (hf : ∀ᶠ U in patches z, Ev (Valid U f))
    (hg : ∀ᶠ U in patches z, Ev (Valid U g))
    (h : Hush K (fun p => f p - g p) z) : Fades K f g z := by
  intro φ t r
  obtain ⟨U, o, u, ⟨hf, hg⟩, w, e⟩ := get_patch
    ((hf.and hg).and ((h φ t r).and (r.bounds K)))
  obtain ⟨V, p, v, w, e⟩ := get_patch (w.and e)
  refine ⟨U, o.mem_nhds u, V, p.mem_nhds v, fun s hs a ht ha m =>
    twisted hf hg K.val_mag.bd (e s hs).1 ht ha
      (w s _ hs K.val_mag.bd (fun h => not_le.mpr zero_lt_one (K.val_mag.lo.le h)) m)⟩

lemma leads (hf : ∀ᶠ U in patches z, Ev (Valid U f))
    (hg : ∀ᶠ U in patches z, Ev (Valid U g))
    (h : Hush K (fun p => f p - g p) z)
    (l : ∀ᶠ U in patches z, WBound K U 0 lo (fun p => f p - g p)) :
    Leads K f g z := by
  intro φ t r
  obtain ⟨U, o, u, ⟨hf, hg⟩, l, w, e⟩ := get_patch
    ((hf.and hg).and (l.and ((h φ t r).and (r.bounds K))))
  obtain ⟨V, p, v, w, e⟩ := get_patch (w.and e)
  refine ⟨U, o.mem_nhds u, V, p.mem_nhds v, fun s k hs b a ht ha => ?_⟩
  have c := (e s hs).1
  by_cases n : K.Bd 0 k
  · exact ((((K.const_bd (1 : ℝ)).add n.norm).pow 2).smul
      (twisted hf hg b c ht ha (l.mul_left (c.chirp n le_rfl)))).mono (by norm_num [lo])
  · exact (((((K.const_bd (1 : ℝ)).mono zero_le_one).add b.norm).pow 2).smul
      (twisted hf hg b c ht ha (w s k hs b n (lo-2)))).mono (by norm_num [lo])

/-! ## Hush condition as a differential subalgebra of A -/

variable {x y : A K P}

/-- Horizontal estimates for the weak part, plus ordinary slow estimates
for the strong part. -/
def Hushed (x : A K P) : Prop :=
  ∃ r, Rep r x ∧ ∀ z ∈ P, (∀ᶠ U in patches z, Bound K U 0 0 r.f) ∧ Hush K r.w z

lemma WShows.regular (w : WShows f x) (hz : z ∈ P) :
    ∀ᶠ U in patches z, Ev (Valid U f) :=
  (along_iff.mp w.poly _ hz).mono fun _ t => t.valid

lemma wk_d (x : A K P) (i) : wk (d i x) = d i (wk x) := by
  rw [wk_def, wk_def, Diff.sub, compat_d]

namespace Hushed

lemma add (a : Hushed x) (b : Hushed y) : Hushed (x + y) :=
  let ⟨_, f, h⟩ := a
  let ⟨_, g, k⟩ := b
  ⟨_, f.add g, fun z hz =>
    ⟨((h z hz).1.and (k z hz).1).mono (fun _ e => e.1.add e.2), (h z hz).2.add (k z hz).2⟩⟩

lemma mul (a : Hushed x) (b : Hushed y) : Hushed (x * y) :=
  let ⟨_, f, h⟩ := a
  let ⟨_, g, k⟩ := b
  ⟨_, f.mul g, fun z hz =>
    let ⟨a, b⟩ := h z hz
    let ⟨c, d⟩ := k z hz
    ⟨(a.and c).mono (fun _ e => (e.1.mul e.2).inc (add_zero _).le),
     (d.mul_left a).add (b.mul_left c)⟩⟩

lemma deriv (a : Hushed x) (i) : Hushed (d i x) :=
  let ⟨_, f, h⟩ := a
  ⟨_, f.d i, fun z hz =>
    ⟨(h z hz).1.mono (fun _ e => (e.pd i).inc (add_zero _).le),
     (h z hz).2.pd (f.wshows.regular hz) i⟩⟩

lemma white (w : white.has x) : Hushed x := by
  have t := x.rel.project
  rw [w.1] at t
  exact ⟨_, t, fun z hz =>
    ⟨(along_iff.mp w.2 z hz).mono fun _ e => e.1,
     hush_tiny (Eventually.of_forall fun _ => .zero)⟩⟩

lemma of_weak (w : WShows f x) (h : ∀ z ∈ P, Hush K f z) : Hushed x :=
  ⟨_, w, fun z hz => ⟨Eventually.of_forall fun _ => .zero, h z hz⟩⟩

lemma ground (a : Ground d x) (p : pr x = 0) : Hushed x := by
  have w := x.rel.wshows
  rw [wk_of p] at w
  exact of_weak w fun z hz => hush_ground (along_iff.mp w.poly z hz)
    fun i => along_iff.mp (WShows.zero_iff.mp (a i ▸ w.d _)) z hz

lemma hush (a : Hushed x) (w : WShows f (wk x)) (hz : z ∈ P) : Hush K f z := by
  obtain ⟨_, g, h⟩ := a
  simpa using (hush_tiny (along_iff.mp ((w.eq g.wshows).mp rfl) z hz)).add (h z hz).2

lemma fades (a : Hushed x) (w : WShows f (wk x)) (hz : z ∈ P) :
    Fades K f (fun _ => 0) z :=
  Beat.fades (w.regular hz) (WShows.zero (K := K) |>.regular hz)
    (by simpa using a.hush w hz)

end Hushed

abbrev hushDepot : Depot (d : Diff iZ (A K P)) where
  rel x _ := Hushed x
  add h k := h.add k
  mul h k := h.mul k
  deriv i _ _ h := h.deriv i
  rat q := Hushed.white (white.rat q)

lemma hushDepot_wide : (hushDepot (K := K) (P := P)).Wide :=
  ⟨fun _ => Hushed.white, Hushed.ground⟩

lemma Hears.hushed {u : 𝒲 (Z → ℝ)} (w : Hears u x)
    (h : ∀ z ∈ P, Clear u z) : Hushed x :=
  Hushed.of_weak w fun z hz => ((h z hz).clm Complex.ofRealCLM).bright.hush K

lemma WShows.fades (a : WShows f x) (b : WShows g x) (hz : z ∈ P) : Fades K f g z :=
  Beat.fades (a.regular hz) (b.regular hz) (hush_tiny (along_iff.mp ((a.eq b).mp rfl) z hz))

/-! ## Reading out the algebraic result

For the scanner, take as B the **weak part** of a representative
of the signal from `Deck.replay`. `Deck.freq` shows how this choice
of sector interacts with the ray derivative and demodulation.
-/

lemma WShows.matching (w : WShows f x)
    (eq : ∀ᶠ U in along P, Ev (∀ [Tick], U.EqOn f g)) : WShows g x := by
  apply w.congr
  filter_upwards [w.poly, eq, along_open P] with U p e o
  evt [p.valid, e] with v e
  exact fun z hz => (v.wAt (o.mem_nhds hz)).eq
    (eventually_of_mem (o.mem_nhds hz) fun _ hy => e hy)

lemma wk_left (h : pr x = x) (y : A K P) : wk (x*y) = x * wk y := by
  rw [wk_def, wk_def, mul_sub, map_mul, h]

lemma wk_rayD (h : pr x = x) (y : A K P) : wk (rayD d x y) = rayD d x (wk y) := by
  simp only [rayD, bracket, map_add, map_sum, map_sub, dx, dp, restrictDiff, wk_d,
    fun i => wk_left (show pr (d i x) = d i x by rw [compat_d, h])]

lemma ik_neg_one (K : Scale) [Cur] :
    ik K (-1) = (Complex.I * K.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ik_one, ← ik_add, neg_add_cancel, ik_zero])

open Set
open Source (Config)

variable {c : Config} {s : Station c}
  {u : Dark} {l : Step K} {v : ℋ (Cube Dark)}
  {V : 𝒲 VecF} {Ψ : Bool → ScalF} {U : Set ST}
  {h : Hall u l v V Ψ z P} {b : Deck h U}

lemma Hall.clear_ripple (h : Hall u l v V Ψ z P) :
    Clear (ripple u V (joint Ψ)) z :=
  let ⟨_, _, _, p, _⟩ := h.pluck false
  (h.valid _ h.event).clear_ripple p.held.valid
    (nhds_le_nhdsSet h.start (((h.reg false).and (h.reg true)).mono fun _ k => k.1.add k.2))

abbrev ceiling (φ : ScalF) (z : Z) := φ z.1

namespace Deck

lemma wave₂ (b : Deck h U) :
    Shows (fun z => chirp K.val (-ceiling (joint Ψ) z)) b.F₂ := by
  have t := b.voices.pitch₂.minus.air (floor_above P)
  rw [Voices.f₂, map_mul] at t
  exact t

lemma ray (b : Deck h U) (w : WShows f x) :
    WShows (fun z => fderiv ℝ f z (z.ray u.G)) (rayD d b.base.H x) := by
  have g := b.tracks.tells_H
  apply ((w.d (hx 0)).add (WShows.sum (fun (i : i3) =>
    ((w.d (hx i.succ)).mul_left (g.d (vp i)).shows).sub
      ((w.d (vp i)).mul_left (g.d (hx i.succ)).shows)))).matching
  refine along_iff.mpr fun j hj => ?_
  have v := h.valid j hj
  exact (patches_subset ((continuousAt_fst.eventually v.temporal).and
    (continuousAt_snd.eventually_ne v.nonzero))).mono fun _ e => Ev.all fun hw =>
      (ray_apply (e hw).1 (e hw).2 f).symm

lemma freq (b : Deck h U) (met : u.G = s.glass) (w : WShows f (wk x)) :
    WShows (Freq s (ceiling (joint Ψ)) K.val f) (wk (b.amplified x)) := by
  unfold Freq amplified
  rw [wk_left (pr_powK _), wk_left b.wave₂.fixed,
    wk_rayD (show pr b.base.H = _ from b.tracks.tells_H.fixed), ← met]
  simpa only [ik_neg_one, mul_assoc] using ((b.ray w).mul_left b.wave₂).mul_left (shows_powK (-1))

variable {p : Z → ℂ}

lemma Replay.film (a : b.Replay x p) : Hushed (b.amplified x) :=
  a.wide hushDepot_wide (b.tracks.hears_y.hushed fun z hz => (h.valid z hz).clear)

lemma Replay.close (a : b.Replay x p) (w : WShows f (wk (b.amplified x))) :
    Leads K f (fun w => p w * (ripple u V (joint Ψ) w : ℂ)) z := by
  obtain ⟨_, wf, g⟩ := a.principal
  apply leads (w.regular h.event) (wf.regular rfl)
    ((a.film.hush w h.event).sub
      (((h.clear_ripple.clm Complex.ofRealCLM).cmul a.reg).bright.hush K))
  rw [← along_singleton]
  refine ((w.res (Set.singleton_subset_iff.mpr h.event)).sub wf).low.mp ?_
  rw [res_wk]
  simpa only [map_sub, wk_of wf.null] using g.tangent

lemma Replay.wash (a : b.Replay x p) (w : WShows f (wk x)) {j} (hj : j ∈ P)
    (o : j.1 ∉ U) (q : Quiet K l.δ v.metric j.1) :
    Fades K f (mixedPhase l.δ v) j ∧
      (AllLinear v j → Fades K f (fun _ => 0) j) := by
  have g := w.res (Set.singleton_subset_iff.mpr hj)
  rw [res_wk] at g
  change WShows f (wk (here hj x)) at g
  rw [a.cut hj o q] at g
  refine ⟨WShows.fades g ?_ rfl, fun lin => ?_⟩
  · have t := b.tracks.beat.res (Set.singleton_subset_iff.mpr hj)
    rw [wk_of t.null]
    exact t
  · have r : Hushed (here hj (jc b.song)) := b.endpoint hj q lin hushDepot_wide
    exact r.fades g rfl

end Deck

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
