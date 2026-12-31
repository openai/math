module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsManMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot

/-!
# Normalization of wall clocks

See ADi2 and ADl. We have navigation along reference rays (`Nav`),
and a small warp (and time shift) in the wall marking. Here we build

* the offset clock from the reference cut in that marking `(U=0)`,
* the ordinary wall marking as a function of ordinary cylinder
  coordinates, and
* its rescaling that determines how an interval of retarded times is
  read on the marked cylinder relative to that clock.

The rescaling limits to the identity, smoothly on compact sets. There is
no assumption that clock discrepancies for twins are controlled in units
of the small scale; the synchronization here is at all larger powers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Reading

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Ultra.NearJet.Extensions

open _root_.Set _root_.Filter Ultra ADS.Tangent
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Convergence of maps -/

section
variable {i j k : ℕ} {M : Mfd i} {N : Mfd j} {P : Mfd k}
variable {l : ℕ∞ω} {f : Hy (M → N)} {f₀ : M → N}

/-- `TendsMCAt` everywhere. -/
def Conv (M : Mfd i) (N : Mfd j) (l : ℕ∞ω) (f : Hy (M → N)) (f₀ : M → N) :=
  ∀ x, TendsMCAt M N l uf @f f₀ x

namespace Conv

lemma near (h : Conv M N l f f₀) {x : Hy M} {x₀ : M} (nx : Near (𝓝 x₀) x) :
    Near (𝓝 (f₀ x₀)) (f x) :=
  (h x₀).tendsto_apply nx.tendsto

lemma fixed (c : Cd M N l f₀) : Conv M N l f₀ f₀ :=
  fun x => (c x).tendsMCAt

lemma const {y : Hy N} {y₀ : N} (n : Near (𝓝 y₀) y) :
    Conv M N l (fun _ => y) (fun _ => y₀) :=
  fun _ => tendsMCAt_const n.tendsto

@[elab_without_expected_type]
lemma comp (h : Conv M N l f f₀) {g : Hy (P → M)} {g₀}
    (s : Conv P M l g g₀) :
    Conv P N l (fun x => f (g x)) (fun x => f₀ (g₀ x)) :=
  fun x => (s x).andThen (h _)

@[elab_without_expected_type]
lemma pair (h : Conv M N l f f₀) {g : Hy (M → P)} {g₀}
    (s : Conv M P l g g₀) :
    Conv M (N ×ᵐ P) l (fun x => (f x, g x)) (fun x => (f₀ x, g₀ x)) :=
  fun x => (h x).prodMk (s x)

protected lemma fst {g : Hy (M → N × P)} {g₀} (h : Conv M (N ×ᵐ P) l g g₀) :
    Conv M N l (fun x => (g x).1) (fun x => (g₀ x).1) :=
  fun x => (h x).fst

protected lemma snd {g : Hy (M → N × P)} {g₀} (h : Conv M (N ×ᵐ P) l g g₀) :
    Conv M P l (fun x => (g x).2) (fun x => (g₀ x).2) :=
  fun x => (h x).snd

lemma congr {g : Hy (M → N)} {g₀} (h : Conv M N l f f₀)
    (he : Ev (∀ x, f x = g x)) (he₀ : ∀ x, f₀ x = g₀ x) :
    Conv M N l g g₀ :=
  fun x => (h x).congr
    (by filter_upwards [tendsto_fst.eventually he] with z e using e _) (.of_forall he₀)

lemma of_le (h : Conv M N l f f₀) {l'} (hl : l' ≤ l) : Conv M N l' f f₀ :=
  fun x => (h x).of_le hl

section
variable [NormedAddCommGroup N] [NormedSpace ℝ N] [LinearCharts (M := N)]

lemma post (h : Conv M N l f f₀) (P : Mfd k) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [LinearCharts (M := P)]
    (g : N → P) (hg : ContDiff ℝ l g) :
    Conv M P l (fun x => g (f x)) (fun x => g (f₀ x)) :=
  (fixed ((cd_iff_contDiff N P).mpr hg)).comp h

@[elab_without_expected_type]
lemma add (h : Conv M N l f f₀) {g : Hy (M → N)} {g₀} (s : Conv M N l g g₀) :
    Conv M N l (fun x => f x + g x) (fun x => f₀ x + g₀ x) :=
  (h.pair s).post N (fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd)

@[elab_without_expected_type]
lemma sub (h : Conv M N l f f₀) {g : Hy (M → N)} {g₀} (s : Conv M N l g g₀) :
    Conv M N l (fun x => f x - g x) (fun x => f₀ x - g₀ x) :=
  (h.pair s).post N (fun z => z.1 - z.2) (contDiff_fst.sub contDiff_snd)

@[elab_without_expected_type]
lemma smul {a : Hy (M → ℝ)} {a₀} (c : Conv M line l a a₀) (h : Conv M N l f f₀) :
    Conv M N l (fun x => a x • f x) (fun x => a₀ x • f₀ x) :=
  (c.pair h).post N (fun z => z.1 • z.2) (contDiff_fst.smul contDiff_snd)

end

/-- Blow up a vanishing scalar error in the first variable. -/
lemma divide (hr : Reg M ∞) {g : Hy (ℝ × M → ℝ)}
    (h : Conv (line ×ᵐ M) line ∞ g (fun _ => 0))
    (he : Ev (∀ x, g (0, x) = 0))
    {r : Hy ℝ} {a} (n : Near (𝓝 a) r) (ne : Ev (r ≠ 0)) :
    Conv M line ∞ (fun x => r⁻¹ • g (r,x)) (fun _ => 0) := by
  intro x
  let e := M.chart x
  have u := hr.isChart x
  rw [tendsMCAt_iff_source u (M.mem x), tendsMCAt_iff_tendsCAt]
  let z : ℝ × V i := (a, e x)
  let G : Hy (ℝ × V i → ℝ) := fun y => g (y.1, e.symm y.2)
  have hg : TendsCAt (∞ + 1) uf @G (fun _ => 0) z := by
    have c := reg_linear (line ×ᵐ flat i) (k := ∞) z
    have d := u.symm_cdAt (e.map_source (M.mem x))
    have hc := c.fst.prodMk (d.comp (M := line ×ᵐ flat i) (N := flat i) (f := Prod.snd) z c.snd)
    exact (tendsMCAt_iff_tendsCAt (line ×ᵐ flat i) line).mp (hc.tendsMCAt.andThen (h _))
  have hn : fderiv ℝ Prod.fst z ≠ 0 := by
    rw [fderiv_fst]
    intro h
    exact one_ne_zero (DFunLike.congr_fun h (1,0))
  have q := TendsCAt.quot contDiffAt_fst.tendsCAt hg le_rfl (fun _ => hn)
    (by
      filter_upwards [tendsto_fst.eventually he] with ⟨j, y⟩ h h0
      change y.1 = 0 at h0
      simpa only [G, h0] using h (e.symm y.2))
    (by simp)
  have t := ((tendsCAt_const (x := e x) n.tendsto).prodMk tendsCAt_id).andThen q
  refine t.congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually ne] with z hn
    rw [Division.quot, ite_eq_right hn]
    rfl
  · apply Eventually.of_forall
    intro
    dsimp only [Division.quot]
    split <;> simp

lemma cd [CompactSpace M] (h : Conv M N l f f₀) (hr : Reg M l) (hs : Reg N l)
    (hl : l ≠ ∞) : Ev (Cd M N l f) := by
  refine ev_forall.mpr fun x => ?_
  obtain ⟨y, n⟩ := exists_near_of_compactSpace x
  exact n.index_pair.ev ((h y).eventually_cdAt hr hs hl)

variable [Nonempty M] {g : Hy (M → M)}

lemma bijective [CompactSpace M] (h : Conv M M l g id) (hl : 1 ≤ l) :
    Ev (Function.Bijective g) := by
  have ht : TendsMCOn M M l uf @g id univ := fun x _ => h x
  obtain ⟨f, _, -, a, -, b, -⟩ := ht.exists_inverse hl isCompact_univ (injOn_id _)
    (fun _ _ => by rw [jac_id, Matrix.det_one]; exact one_ne_zero)
  rw [image_id] at b
  obtain ⟨p, hp, q, hq, e⟩ := eventually_prod_iff.mp (a.and b)
  rw [nhdsSet_univ, eventually_top] at hq
  filter_upwards [hp] with i hi
  exact ⟨(show Function.LeftInverse (f i) g from fun x => (e hi (hq x)).1).injective,
    fun y => ⟨f i y, (e hi (hq y)).2⟩⟩

lemma inverse (h : Conv M M l g id) (hl : 1 ≤ l) (bij : Ev (Function.Bijective g)) :
    Conv M M l (Function.invFun g) id := by
  intro x
  apply (h x).inverse hl (by rw [jac_id, Matrix.det_one]; exact one_ne_zero)
  · filter_upwards [tendsto_fst.eventually bij] with z h using Function.leftInverse_invFun h.1 _
  exact .of_forall (fun _ => rfl)

lemma smooth_inverse [CompactSpace M] (h : Conv M M ∞ g id)
    (c : Ev (Cd M M ∞ g)) : Ev (Cd M M ∞ (Function.invFun g)) := by
  have det : Ev (∀ x, (jac M M g x).det ≠ 0) := by
    refine ev_forall.mpr fun x => ?_
    obtain ⟨y, n⟩ := exists_near_of_compactSpace x
    exact n.index_pair.ev ((h y).eventually_det_ne (by decide)
      (by rw [jac_id, Matrix.det_one]; exact one_ne_zero))
  filter_upwards [h.bijective (by decide), det, c] with i b d c
  intro x
  obtain ⟨y, rfl⟩ := b.2 x
  have t := (c y).tendsMCAt (l := uf)
  have r := t.inverse (by decide) (d y)
    (g := fun _ => Function.invFun g) (g₀ := Function.invFun g)
    (.of_forall (fun _ => Function.leftInverse_invFun b.1 _))
    (.of_forall (Function.leftInverse_invFun b.1))
  exact r.cdAt

end Conv
end

/-! ## Chart tests -/

lemma stable_sph {x : Hy (sph 2)} {y} (n : Near (𝓝 y) x) :
    ∃ z, y ∈ ((sph 2).chart z).source ∧ Ev ((sph 2).chart x = (sph 2).chart z) := by
  obtain ⟨b, nb⟩ := exists_near_of_compactSpace (sph.side x)
  have e : Ev (sph.side x = b) := nb.open (s := {b}) (isOpen_discrete _) rfl
  obtain ⟨z, ez⟩ := e.exists_point
  refine ⟨@x z, ?_, e.mono (fun h => by rw [sph.chart, sph.chart, h, ez])⟩
  rw [sph.chart, sph.mem_stereo_source, ez]
  have d := n.map_nhds ((sph.contDiff_denom b 1).continuous.comp
    continuous_subtype_val).continuousAt
  have pos := (Near.const 1).le d (e.mono (fun h => by
    simpa only [Function.comp_apply, h] using sph.denom_side x))
  exact (zero_lt_one.trans_le pos).ne'

lemma stable_cyl {x : Hy cyl} {y} (n : Near (𝓝 y) x) :
    ∃ z, y ∈ (cyl.chart z).source ∧ Ev (cyl.chart x = cyl.chart z) := by
  obtain ⟨z, hz, e⟩ := stable_sph n.snd
  refine ⟨(y.1,z), ⟨⟨line.mem _, hz⟩, trivial⟩, ?_⟩
  filter_upwards [e] with i h
  exact congrArg (prodChart line (sph 2) (line.chart y.1)) h

lemma close {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f : Hy (E → F)} {g : E → F} {x : Hy E} {x₀} (nx : Near (𝓝 x₀) x)
    (h : NearJet k f g x x₀) {ε : ℝ} (hp : 0 < ε) :
    Ev (JetClose k ε f g x) := by
  apply (finite_Iic k).eventually_all.mpr
  intro j hj
  have n := ((h.iter j hj).sub ((h.cd₀.nearJet nx).iter j hj)).norm
  rw [sub_self, norm_zero] at n
  exact n.ev_lt (.const _) hp

lemma Conv.close {k : ℕ} {f : Hy (sph 2 → ℝ)} {g}
    (h : Conv (sph 2) line k f g) {ε : ℝ} (hp : 0 < ε) :
    Ev (ClockClose k ε f g) := by
  refine ev_forall.mpr fun x => ?_
  obtain ⟨y, ny⟩ := exists_near_of_compactSpace x
  obtain ⟨z, hz, e⟩ := stable_sph ny
  have t := h y
  rw [tendsMCAt_iff_source ((sph.reg _ _).isChart z) hz, tendsMCAt_iff_tendsCAt] at t
  have nz := ny.map_nhds (((sph 2).chart z).continuousAt hz)
  filter_upwards [e, Reading.close nz (t.nearJet nz) hp] with i e d
  rwa [e]

lemma close_scaled {k : ℕ} {f g : Hy (sph 2 → ℝ)}
    (hf : Ev (Cd (sph 2) line k f)) (hg : Ev (Cd (sph 2) line k g))
    {a : Hy ℝ} (hp : Ev (0 < a))
    (h : Conv (sph 2) line k (fun x => a⁻¹ • (f x - g x)) (fun _ => 0)) :
    Ev (ClockClose k a f g) := by
  filter_upwards [hf, hg, hp, h.close zero_lt_one] with i cf cg p hc
  intro x j hj
  let e := (sph 2).chart x
  have c {u : sph 2 → ℝ} (cu : Cd (sph 2) line k u) :
      ContDiffAt ℝ j (u ∘ e.symm) (e x) :=
    (cdAt_iff_contDiffAt (flat 2) line).mp <| CdAt.of_le
      (CdAt.comp _ (cu _) (((sph.reg _ _).isChart _).symm_cdAt (e.map_source ((sph 2).mem x))))
      (by exact_mod_cast hj)
  have h' := hc x j hj
  change ‖iteratedFDeriv ℝ j (a⁻¹ • ((f ∘ e.symm) - (g ∘ e.symm))) (e x)
    - iteratedFDeriv ℝ j 0 (e x)‖ < 1 at h'
  have cd : ContDiffAt ℝ j ((f ∘ e.symm) - (g ∘ e.symm)) (e x) := (c cf).sub (c cg)
  rwa [iteratedFDeriv_const_smul_apply cd, iteratedFDeriv_sub_apply (c cf) (c cg),
    iteratedFDeriv_zero, Pi.zero_apply, sub_zero, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr p.le),
    inv_mul_lt_iff₀ p, mul_one] at h'

/-! ## Warp estimates -/

/-- Extrinsic error from marking adjustment (ignoring a pure time translation). -/
def error (T : ℝ) (b : cyl → cyl) (x : cyl) := cylMap (b x) - cylMap x - tx T 0

section
variable [Request] [Design] [Scene]

lemma power_gap [Sparse] {q r : ℝ} (h : q < r) : (m ^ q)⁻¹ * m ^ r ≺[MP] 1 := by
  have t := mt (Budget.bound_rpow_iff (u := MP) (x := 1) (y := m) (Budget.poly_powers ..)
    (.const (r - q)) (ev_const.mpr (sub_pos.mpr h)) (ev_const.mpr zero_le_one)
    (.of_forall m_pos.le)).mp tiny_m
  have e : (m ^ (r - q) : Hy ℝ) = (fun [UIdx] => (m ^ q)⁻¹ * m ^ r) := by
    funext i
    rw [Real.rpow_sub m_pos, div_eq_inv_mul]
  simp only [Real.one_rpow] at t
  rwa [← e]

variable {T : Hy ℝ} {b : Hy (cyl → cyl)}

/-- Promote the moving chart jet tests in `Adjusted` to smooth convergence
after any downweighting larger than the small scale. For a near point the
preferred chart is standard (finite stereographic choices) and still good
at the shadow. This reduces to comparing jets of smooth maps in the two
fixed charts in play. -/
lemma scaled_error [Sparse] (hb : Adjusted T b) {q : ℝ} (hq : q < 1) :
    Conv cyl (flat 4) ∞ (fun x => (m ^ q)⁻¹ • error T b x) (fun _ => 0) := by
  let f : Hy (cyl → V 4) := fun x => (m ^ q)⁻¹ • error T b x
  intro x
  apply TendsMCAt.infty
  intro k
  let e := cyl.chart x
  have u := (reg_cyl (k := k)).isChart x
  rw [tendsMCAt_iff_source u (cyl.mem x), tendsMCAt_flat_iff]
  apply TendsCAt.of_nearJet
  intro y ny
  have n : Near (𝓝 x) (e.symm y) := ny.map (e.tendsto_symm (cyl.mem x))
  obtain ⟨a, ha, eq⟩ := stable_cyl n
  let d := cyl.chart a
  have nd := n.map_nhds (d.continuousAt ha)
  have dmem := n.open d.open_source ha
  have v := (reg_cyl (k := k)).isChart a
  have j : JetAt MP k m (error T b ∘ d.symm) (d (e.symm y)) := by
    constructor
    · filter_upwards [hb.warp, dmem] with i w p
      obtain ⟨_, h⟩ := w
      have c : Cd cyl (flat 4) ∞ (error T b) :=
        ((cd_cylMap.comp h.cd).sub cd_cylMap).sub cd_const
      exact (cdAt_iff_contDiffAt (flat 3) (flat 4)).mp
        (CdAt.comp _ ((c _).of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
          (v.symm_cdAt (d.map_source p)))
    · refine Budget.Bound.trans (Budget.Bound.of_ev_eq ?_) (hb.small _ (bounded_of_near n.fst) k)
      exact eq.mono fun h => by
        have := congrArg (fun D : OpenPartialHomeomorph cyl (V 3) =>
          jnorm k (error T b ∘ D.symm) (D (e.symm y))) h.symm
        exact this
  have outer : NearJet k (f ∘ d.symm) (fun _ => 0) (d (e.symm y)) (d x) :=
    near_of_jet (j.const_smul .rfl) (by simpa only [Real.rpow_one] using power_gap hq) nd
  have ht := e.map_source (cyl.mem x)
  have e₀ := e.left_inv (cyl.mem x)
  have ed : ContDiffAt ℝ k (d ∘ e.symm) (e x) :=
    (cdAt_iff_contDiffAt (flat 3) (flat 3)).mp <|
      CdAt.comp _ (v.cdAt (show e.symm (e x) ∈ d.source from e₀.symm ▸ ha)) (u.symm_cdAt ht)
  have ee : d x = (d ∘ e.symm) (e x) := congrArg d e₀.symm
  rw [ee] at outer
  have hn := (ed.nearJet ny).andThen outer
  refine hn.congr ?_ (.of_forall fun _ => rfl)
  refine ((ny.open e.open_target ht).and dmem).mono fun h => ?_
  exact ((e.continuousAt_symm h.1).eventually (d.open_source.mem_nhds h.2)).mono fun z hz =>
    congrArg f (d.left_inv hz)

end

/-! ## The dial -/

section
variable (p : Pol) (n : Nav) (b : cyl → cyl)

def base : ℝ := p.sign * (π / 2)

/-- Nominal times zoomed in about the base. -/
def focus (r : ℝ) (z : cyl) : cyl := (base p + p.sign * r * z.1, z.2)

/-- Coordinates on the rim of the reference congruence. -/
def rim (θ : sph 2) := n.shoot ((π / 2) • θ.1)

def turn (θ : sph 2) := sph.toSph (sp (rim n θ))

def raw (z : cyl) : cyl :=
  (z.1 + p.sign * ((rim n z.2) 0 - π / 2), turn n z.2)

/-- `z` has nominal time and ray angle; read actual wall marking. -/
def dial := b ∘ raw p n

/-- Like `dial`, up to the time translation. -/
def faceDial (T : ℝ) := cylShift (-T) ∘ dial p n b

/-- Angular reparametrization at the base time. -/
def ringAngle (θ : sph 2) := (dial p n b (base p, θ)).2

/-- Clock giving the marking graph at the base time. -/
def clock (θ : sph 2) :=
  (dial p n b (base p, Function.invFun (ringAngle p n b) θ)).1

end

lemma rim_rad (θ : sph 2) : rad ((π / 2) • θ.1) = π / 2 := by
  rw [rad_smul, show rad θ.1 = 1 from sph.rad_incl θ, mul_one, abs_of_pos (by positivity)]

lemma cd_rimInput : Cd (sph 2) (flat 3) ∞ (fun θ => (π / 2) • θ.1) :=
  cd_const.smul (sph.cd_incl _)

/-- Testing at radius π / 2 suffices for restriction to the rim. -/
lemma restrict_rim {g : Hy (V 3 → V 4)} {g₀}
    (h : ∀ {k : ℕ} {v : Hy (V 3)} {v₀}, Near (𝓝 v₀) v →
      Ev (rad v = π / 2) → v₀ ≠ 0 → NearJet k g g₀ v v₀) :
    Conv (sph 2) (flat 4) ∞ (fun θ => g ((π / 2) • θ.1)) (fun θ => g₀ ((π / 2) • θ.1)) := by
  intro θ
  let e := (sph 2).chart θ
  apply TendsMCAt.infty
  intro k
  have hx := (sph 2).mem θ
  have c := (sph.reg 2 k).isChart θ
  rw [tendsMCAt_iff_source c hx, tendsMCAt_flat_iff]
  apply TendsCAt.of_nearJet
  intro y ny
  have d := (cdAt_iff_contDiffAt (flat 2) (flat 3)).mp
    (CdAt.comp _ ((cd_rimInput _).of_le (WithTop.coe_le_coe.mpr le_top))
      (c.symm_cdAt (e.map_source hx)))
  have j := d.nearJet ny
  exact j.andThen (h j.near (.of_forall (rim_rad _))
    (smul_ne_zero (by positivity) (sph.incl_ne_zero _)))

section
variable {i : ℕ} {M : Mfd i} {k : ℕ∞ω}

lemma Conv.of_incl {f : Hy (M → sph 2)} {g : M → sph 2}
    (h : Conv M (flat 3) k (fun x => (f x).1) (fun x => (g x).1)) :
    Conv M (sph 2) k f g := by
  intro x
  have hf := (h x).post (sph.cdAt_toSph (sph.incl_ne_zero (g x)))
  exact hf.congr (.of_forall (fun _ => sph.toSph_incl _)) (.of_forall (fun _ => sph.toSph_incl _))

lemma Conv.incl {f : Hy (M → sph 2)} {g : M → sph 2}
    (h : Conv M (sph 2) k f g) :
    Conv M (flat 3) k (fun x => (f x).1) (fun x => (g x).1) :=
  (fixed (sph.cd_incl _)).comp h

@[elab_without_expected_type]
lemma Conv.scale {f : Hy (M → ℝ)} {g}
    (h : Conv M line k f g) (a : ℝ) :
    Conv M line k (fun x => a * f x) (fun x => a * g x) :=
  (const (.const a)).smul h

end

variable [Request] [Design] [Scene] [Sparse]
variable {n n' : Hy Nav}

lemma rim_box : Ev (∀ v, rad v = π / 2 → v ∈ box) := by
  have nz := (Near.const 1.96).mul near_r0
  rw [mul_zero] at nz
  filter_upwards [nz.ev_lt (.const (π / 2)) (by positivity)] with i h v hv
  exact ⟨h.le.trans hv.ge, hv.le⟩

lemma rim_exact (h : Tame n) :
    Ev (Cd (sph 2) (flat 4) ∞ (rim n) ∧ ∀ θ, (π / 2) • (turn n θ).1 = sp (rim n θ)) := by
  filter_upwards [h.sound, rim_box] with i s b
  constructor
  · intro θ
    have d := (s.source _ (b _ (rim_rad θ))).self_of_nhds.1
    exact ((cdAt_iff_contDiffAt (flat 3) (flat 4)).mpr d).comp θ (cd_rimInput θ)
  · intro θ
    have d : rad (sp (rim n θ)) = π / 2 :=
      (s.source _ (b _ (rim_rad θ))).self_of_nhds.2.1.trans (rim_rad _)
    have v := sph.rad_smul_incl_toSph (sp (rim n θ))
    rwa [d] at v

lemma conv_rim (h : Tame n) :
    Conv (sph 2) (flat 4) ∞ (rim n) (fun θ => tx (π/2) ((π/2) • θ.1)) :=
  (restrict_rim (fun nx e ne =>
    h.jet_shoot ((rim_box.and e).mono fun b => b.1 _ b.2) nx ne)).congr
    (.of_forall (fun _ => rfl)) (fun θ => by rw [rim_rad])

lemma turn_eq (h : Tame n) :
    Ev (∀ θ, (turn n θ).1 = (π/2)⁻¹ • sp (rim n θ)) := by
  filter_upwards [(rim_exact h).right] with i e θ
  rw [← e θ, inv_smul_smul₀ (by positivity : π / 2 ≠ 0)]

lemma conv_turn (h : Tame n) : Conv (sph 2) (sph 2) ∞ (turn n) id := by
  have c := (Conv.const (N := line) (.const (π/2)⁻¹)).smul
    ((Conv.fixed cd_sp).comp (conv_rim h))
  refine .of_incl (c.congr ((turn_eq h).mono fun e θ => (e θ).symm) (fun θ => ?_))
  rw [sp_tx, inv_smul_smul₀ (by positivity : π / 2 ≠ 0)]
  rfl

lemma cd_raw (p : Pol) (h : Tame n) : Ev (Cd cyl cyl ∞ (raw p n)) := by
  filter_upwards [(rim_exact h).left, turn_eq h] with i c eq
  have d : Cd (sph 2) (sph 2) ∞ (turn n) := by
    rw [sph.cd_iff_incl, show sph.incl ∘ turn n = _ from funext eq]
    exact cd_const.smul (cd_sp.comp c)
  have t : Cd (flat 4) line ∞ (fun v => v 0) :=
    (cd_iff_contDiff (flat 4) line).mpr (contDiff_apply ℝ ℝ 0)
  have z : Cd cyl cyl ∞ id := reg_cyl
  exact (z.fst.add (cd_const.smul ((t.comp (c.comp z.snd)).sub cd_const))).prodMk (d.comp z.snd)

lemma conv_raw (p : Pol) (h : Tame n) : Conv cyl cyl ∞ (raw p n) id := by
  have z := Conv.fixed (reg_cyl (k := ∞))
  have t := ((conv_rim h).comp z.snd).post line (fun v => v 0) (contDiff_apply ℝ ℝ 0)
  have d := (t.sub (.const (.const (π/2)))).scale p.sign
  have u := (z.fst.add d).pair ((conv_turn h).comp z.snd)
  refine u.congr (.of_forall (fun _ => rfl)) ?_
  intro x
  rw [tx_zero, sub_self, mul_zero, add_zero]
  rfl

lemma scaled_rim (rel : Related n n') {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Conv (sph 2) (flat 4) ∞ (fun θ => (m ^ q)⁻¹ • (rim n θ - rim n' θ)) (fun _ => 0) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hq'
  refine restrict_rim (g := fun v => (m ^ q)⁻¹ • (n.shoot v - n'.shoot v)) (g₀ := fun _ => 0) ?_
  intro k v v₀ nx e _
  exact near_of_jet ((rel _ e _ (hq.trans_lt hr) hr' k).const_smul .rfl)
    (fun h => power_gap hr (h.mono (Budget.base_le _))) nx

variable {T : Hy ℝ} {b b' : Hy (cyl → cyl)}

lemma scaled_dial (p : Pol) (h : Tame n) (h' : Tame n') (hb : Adjusted T b)
    (hb' : Adjusted T b') (rel : Related n n') {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Conv cyl (flat 4) ∞
      (fun z => (m ^ q)⁻¹ • (cylMap (dial p n b z) - cylMap (dial p n' b' z)))
      (fun _ => 0) := by
  have r := (scaled_rim rel hq hq').comp (Conv.fixed reg_cyl).snd
  have d := r.post (flat 4) (fun v => tx (p.sign * v 0) ((π / 2)⁻¹ • sp v))
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).tx ((contDiff_const (c := (π/2)⁻¹)).smul contDiff_sp))
  have u := ((scaled_error hb hq').comp (conv_raw p h)).sub
    ((scaled_error hb' hq').comp (conv_raw p h'))
  refine (u.add d).congr ?_ (fun _ => by
    change 0 - 0 + tx (p.sign * 0) ((π/2)⁻¹ • sp 0) = (0 : V 4)
    rw [sub_self, zero_add, mul_zero, sp_zero, smul_zero, tx_zero_zero])
  refine ((turn_eq h).and (turn_eq h')).mono fun ⟨e,e'⟩ z => ?_
  have eq : (m ^ q)⁻¹ • (cylMap (raw p n z) - cylMap (raw p n' z)) =
      let v := (m ^ q)⁻¹ • (rim n z.2 - rim n' z.2)
      tx (p.sign * v 0) ((π / 2)⁻¹ • sp v) := by
    dsimp only [cylMap, raw]
    rw [e, e', ← tx_sub, ← tx_smul, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right,
      mul_left_comm, sp_smul, sp_sub, ← smul_sub, smul_comm]
    rfl
  refine (congrArg (_ + ·) eq.symm).trans ?_
  rw [← smul_sub, ← smul_add]
  unfold error dial
  simp only [Function.comp_apply]
  congr 1
  abel

/-- Adjustment without translation converges smoothly to identity. -/
lemma adj (hb : Adjusted T b) : Conv cyl cyl ∞ (cylShift (-T) ∘ b) id := by
  have u : Conv cyl (flat 4) ∞ (error T b) (fun _ => 0) := by
    simpa only [Real.rpow_zero, inv_one, one_smul] using scaled_error hb zero_lt_one
  have d : Conv cyl (flat 4) ∞ (cylMap ∘ cylShift (-T) ∘ b) cylMap := by
    refine (u.add (.fixed cd_cylMap)).congr (.of_forall ?_) (fun _ => zero_add _)
    intro i x
    rw [error, sub_right_comm, sub_add_cancel]
    dsimp [cylMap, cylShift]
    rw [← tx_sub, sub_zero, sub_eq_add_neg]
  have t := d.post line (fun v => v 0) (contDiff_apply ℝ ℝ 0)
  have s := (Conv.fixed cd_sp).comp d
  simp only [Function.comp_apply, cylMap, tx_zero, sp_tx] at t s
  exact t.pair (.of_incl s)

lemma face_twist (p : Pol) (h : Tame n) (hb : Adjusted T b) :
    Conv cyl cyl ∞ (faceDial p n b T) id :=
  (adj hb).comp (conv_raw p h)

lemma face_bij (p : Pol) (h : Tame n) (hb : Adjusted T b) :
    Ev (Function.Bijective (dial p n b)) := by
  filter_upwards [(conv_turn h).bijective (by decide), hb.warp] with i t w
  obtain ⟨_, u⟩ := w
  refine u.bij.comp (f := raw p n) ⟨?_, ?_⟩
  · rintro ⟨x, θ⟩ ⟨y, θ'⟩ e
    rw [raw, raw, Prod.mk.injEq] at e
    obtain rfl := t.1 e.2
    exact Prod.ext (add_right_cancel e.1) rfl
  · rintro ⟨x, θ⟩
    obtain ⟨y, rfl⟩ := t.2 θ
    exact ⟨(x - p.sign * ((rim n y) 0 - π / 2), y), Prod.ext (sub_add_cancel ..) rfl⟩

lemma cd_dial (p : Pol) (h : Tame n) (hb : Adjusted T b) :
    Ev (Cd cyl cyl ∞ (dial p n b)) := by
  filter_upwards [hb.warp, cd_raw p h] with i w d
  exact w.choose_spec.cd.comp d

/-! ## The offset -/

lemma ring_conv (p : Pol) (h : Tame n) (hb : Adjusted T b) :
    Conv (sph 2) (sph 2) ∞ (ringAngle p n b) id :=
  ((face_twist p h hb).comp
    ((Conv.const (.const (base p))).pair (.fixed (sph.reg 2 ∞)))).snd

lemma ring_inv (p : Pol) (h : Tame n) (hb : Adjusted T b) :
    Conv (sph 2) (sph 2) ∞ (Function.invFun (ringAngle p n b)) id :=
  (ring_conv p h hb).inverse (by decide) ((ring_conv p h hb).bijective (by decide))

lemma rim_clock (p : Pol) (h : Tame n) (hb : Adjusted T b) :
    Ev (∀ θ, clock p n b (ringAngle p n b θ) = (dial p n b (base p, θ)).1) :=
  ((ring_conv p h hb).bijective (by decide)).mono fun g θ => by
    rw [clock, Function.leftInverse_invFun g.1]

lemma clock_smooth (p : Pol) (h : Tame n) (hb : Adjusted T b) :
    Ev (Cd (sph 2) line ∞ (clock p n b)) := by
  have r : Ev (Cd (sph 2) (sph 2) ∞ (ringAngle p n b)) :=
    (cd_dial p h hb).mono fun d => (d.comp (cd_const.prodMk (sph.reg 2 ∞))).snd
  filter_upwards [cd_dial p h hb, (ring_conv p h hb).smooth_inverse r] with i d u
  exact (d.comp (cd_const.prodMk u)).fst

lemma clock_conv (p : Pol) (h : Tame n) (hb : Adjusted T b) :
    Conv (sph 2) line ∞ (fun x => clock p n b x + -T) (fun _ => base p) :=
  ((face_twist p h hb).comp
    ((Conv.const (.const (base p))).pair (ring_inv p h hb))).fst

omit [Request] [Design] [Scene] [Sparse] in
/-- If sphere maps are very close, so are compositions. -/
lemma swing {f g : Hy (sph 2 → sph 2)} {φ : Hy (sph 2 → ℝ)} {c : ℝ}
    (hf : Conv (sph 2) (sph 2) ∞ f id)
    (hφ : Conv (sph 2) line ∞ φ (fun _ => c))
    {s : Hy ℝ} {a} (n : Near (𝓝 a) s) (hn : Ev (s ≠ 0))
    (δ : Conv (sph 2) (flat 3) ∞ (fun x => s⁻¹ • ((g x).1 - (f x).1)) (fun _ => 0)) :
    Conv (sph 2) line ∞ (fun x => s⁻¹ • (φ (g x) - φ (f x))) (fun _ => 0) := by
  have z := Conv.fixed (reg_cyl (k := ∞))
  let v : Hy (cyl → V 3) :=
    fun z => (f z.2).1 + z.1 • s⁻¹ • ((g z.2).1 - (f z.2).1)
  have t : Conv cyl (flat 3) ∞ v (fun z => z.2.1) := by
    simpa only [smul_zero, add_zero] using!
      (hf.incl.comp z.snd).add (z.fst.smul (δ.comp z.snd))
  have path : Conv cyl (sph 2) ∞ (sph.toSph ∘ v) Prod.snd := by
    intro x
    exact ((t x).post (sph.cdAt_toSph (sph.incl_ne_zero x.2))).congr
      (.of_forall (fun _ => rfl)) (.of_forall (fun _ => sph.toSph_incl _))
  have d : Conv cyl line ∞ (fun x => φ (sph.toSph (v x)) - φ (f x.2)) (fun _ => 0) := by
    simpa only [sub_self] using! (hφ.comp path).sub (hφ.comp (hf.comp z.snd))
  have vz : Ev (∀ y, φ (sph.toSph (v (0,y))) - φ (f y) = 0) := .of_forall (fun y => by
    dsimp only [v]
    rw [zero_smul, add_zero, show sph.toSph (f y).1 = f y from sph.toSph_incl _, sub_self])
  refine (d.divide (sph.reg 2 ∞) vz n hn).congr ?_ (fun _ => rfl)
  refine hn.mono fun h x => ?_
  dsimp only [v]
  rw [smul_inv_smul₀ h, add_sub_cancel, show sph.toSph (g x).1 = g x from sph.toSph_incl _]

/-- Synchronization after adjustment, including the angular remapping.
We first test at common input angle, so only have to compare the second
offset at two nearby output angles. Finally undo the first angular
remapping. -/
lemma scaled_clock (p : Pol) (h : Tame n) (h' : Tame n') (hb : Adjusted T b)
    (hb' : Adjusted T b') (rel : Related n n') {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Conv (sph 2) line ∞ (fun x => (m ^ q)⁻¹ • (clock p n b x - clock p n' b' x))
      (fun _ => 0) := by
  have pos : Ev (m ^ q ≠ 0) := .of_forall (Real.rpow_pos_of_pos m_pos _).ne'
  have nq : Near (𝓝 ((0 : ℝ) ^ q)) (m ^ q) := by
    rcases hq.eq_or_lt with e | lt
    · simp only [← e, Real.rpow_zero]; exact .const _
    · exact near_m.tendsto.rpow_const (.inr lt.le)
  let D : Hy (sph 2 → V 4) :=
    fun θ => (m ^ q)⁻¹ • (cylMap (dial p n b (base p, θ)) - cylMap (dial p n' b' (base p, θ)))
  have d : Conv (sph 2) (flat 4) ∞ D (fun _ => 0) :=
    (scaled_dial p h h' hb hb' rel hq hq').comp
      ((Conv.const (.const (base p))).pair (.fixed (sph.reg 2 ∞)))
  let y : Hy (sph 2 → sph 2) := ringAngle p n b
  let y' : Hy (sph 2 → sph 2) := ringAngle p n' b'
  have ang : Conv (sph 2) (flat 3) ∞ (fun x => (m ^ q)⁻¹ • ((y x).1 - (y' x).1)) (fun _ => 0) := by
    simpa only [D, sp_zero, sp_smul, sp_sub, cylMap, sp_tx] using!
      (Conv.fixed cd_sp).comp d
  have t := d.post line (fun v => v 0) (contDiff_apply ℝ ℝ 0)
  have s := swing (ring_conv p h' hb') (clock_conv p h' hb') nq pos ang
  have along : Conv (sph 2) line ∞
      (fun x => (m ^ q)⁻¹ • (clock p n b (y x) - clock p n' b' (y x))) (fun _ => 0) := by
    refine (t.sub s).congr ?_ (fun _ => sub_zero (0 : ℝ))
    refine ((rim_clock p h hb).and (rim_clock p h' hb')).mono fun ⟨e,e'⟩ θ => ?_
    dsimp only [D, cylMap, y, y']
    rw [Pi.smul_apply, Pi.sub_apply, tx_zero, tx_zero, add_sub_add_right_eq_sub,
      ← e, ← e', ← smul_sub, sub_sub_sub_cancel_right]
  refine (along.comp (ring_inv p h hb)).congr ?_ (fun _ => rfl)
  refine ((ring_conv p h hb).bijective (by decide)).mono fun b θ => ?_
  simp only [y, Function.rightInverse_invFun b.2 θ]

@[instance_reducible] def makeClocks [Navigation] : Clocks where
  offset p B b := clock p (navigate B) b

omit [Request] [Design] [Scene] [Sparse] in
lemma tol_pos (k : ℕ) : 0 < tol k := by unfold tol; positivity

attribute [local instance] makeClocks

theorem makeClockAPI [Navigation] [PilotAPI] : @ClockAPI _ _ _ makeClocks where
  pure_shift T := by
    refine ⟨.of_forall ⟨_, isWarp_cylShift _⟩, fun q _ j => ?_⟩
    refine Budget.Bound.trans (Budget.Bound.of_ev_eq (.of_forall ?_)) Budget.Bound.zero
    intro i
    have e : markError T (cylShift T) q = 0 := by
      funext x
      dsimp only [markError, cylShift, cylMap, Pi.zero_apply]
      rw [← tx_sub, add_sub_cancel_left, sub_self, sub_self]
    rw [e, jnorm_zero_fun]
  center {T b} hb k := by
    refine ev_forall.mpr fun θ => ?_
    obtain ⟨_, n⟩ := exists_near_of_compactSpace θ
    have d := (adj hb).fst.near ((Near.const 0).prodMk n)
    have c : Near (𝓝 0) ((b (0,θ)).1 - (T - r0)) := by
      have t := d.add near_r0
      change Near (𝓝 (0 + 0 : ℝ)) _ at t
      rw [zero_add] at t
      refine t.congr (.of_forall ?_)
      intro i
      dsimp [cylShift]
      abel
    have := c.norm
    rw [norm_zero] at this
    exact this.ev_lt (.const _) (tol_pos _)
  smooth p {T B b} hB hb := clock_smooth p (PilotAPI.tame hB) hb
  timing p {T B b} hB hb k := by
    have hn := PilotAPI.tame hB
    apply close_scaled
    · exact (clock_smooth p hn hb).mono fun c => c.of_le (WithTop.coe_le_coe.mpr le_top)
    · exact .of_forall cd_const
    · exact .of_forall (tol_pos k)
    have r : Conv (sph 2) line ∞ (fun _ => r0) (fun _ => 0) := .const near_r0
    have d := (((clock_conv p hn hb).add r).sub (.const (.const (base p)))).scale (tol k)⁻¹
    refine (d.congr (.of_forall ?_) (fun _ => by simp)).of_le (WithTop.coe_le_coe.mpr le_top)
    intro i x
    dsimp only [base, offset, makeClocks]
    rw [smul_eq_mul]
    congr 1
    abel
  sync p {T B B' b b'} hB hb hB' hb' twins k := by
    have hn := PilotAPI.tame hB
    have hn' := PilotAPI.tame hB'
    apply close_scaled
    · exact (clock_smooth p hn hb).mono fun c => c.of_le (WithTop.coe_le_coe.mpr le_top)
    · exact (clock_smooth p hn' hb').mono fun c => c.of_le (WithTop.coe_le_coe.mpr le_top)
    · exact .of_forall (Real.rpow_pos_of_pos m_pos _)
    have hp : 0 ≤ 1 - tol k :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity)))
    exact (scaled_clock p hn hn' hb hb' (PilotAPI.related hB hB' twins)
      hp (sub_lt_self _ (tol_pos k))).of_le (WithTop.coe_le_coe.mpr le_top)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.Reading.makeClocks
  SmoothBranching.ADS.Layer.Reading.makeClockAPI

/-! ## Normalized drive -/

section
omit [Request] [Design] [Scene] [Sparse]

/-- Undo the calibration. -/
def read (r : ℝ) (p : Pol) (t : sph 2 → ℝ) (z : cyl) : cyl :=
  ((z.1 - t z.2) / (p.sign * r), z.2)

/-- The dial in units of the small scale, read in clock calibration. -/
def drive (r : ℝ) (p : Pol) (n : Nav) (b : cyl → cyl) :=
  read r p (clock p n b) ∘ dial p n b ∘ focus p r

lemma sign_ne (p : Pol) : p.sign ≠ 0 := by cases p <;> simp [Pol.sign]

lemma stamp_read {r : ℝ} (hr : r ≠ 0) (p : Pol) (t : sph 2 → ℝ) (z : cyl) :
    stamp r p t (read r p t z) = z := by
  dsimp only [stamp, read]
  rw [mul_div_cancel₀ _ (mul_ne_zero (sign_ne _) hr), add_sub_cancel]

lemma read_stamp {r : ℝ} (hr : r ≠ 0) (p : Pol) (t : sph 2 → ℝ) (z : cyl) :
    read r p t (stamp r p t z) = z := by
  dsimp only [stamp, read]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (mul_ne_zero (sign_ne _) hr)]

lemma stamp_drive {r : ℝ} (hr : r ≠ 0) (p : Pol) (n : Nav) (b : cyl → cyl) (z : cyl) :
    stamp r p (clock p n b) (drive r p n b z) = dial p n b (focus p r z) :=
  stamp_read hr ..

lemma read_bij {r : ℝ} (hr : r ≠ 0) (p : Pol) (t : sph 2 → ℝ) :
    Function.Bijective (read r p t) :=
  ⟨Function.LeftInverse.injective (stamp_read hr p t), Function.RightInverse.surjective
    (read_stamp hr p t)⟩

lemma stamp_bij {r : ℝ} (hr : r ≠ 0) (p : Pol) (t : sph 2 → ℝ) :
    Function.Bijective (stamp r p t) :=
  ⟨Function.LeftInverse.injective (read_stamp hr p t), Function.RightInverse.surjective
    (stamp_read hr p t)⟩

lemma vary_focus (p : Pol) :
    Conv (line ×ᵐ cyl) cyl ∞ (Function.uncurry (focus p)) (Function.uncurry (focus p)) := by
  have z := Conv.fixed ((reg_linear line (k := ∞)).prod reg_cyl)
  exact ((Conv.const (.const (base p))).add
    ((z.fst.scale p.sign).smul z.snd.fst)).pair z.snd.snd

end

lemma drive_bij (p : Pol) (h : Tame n) (hb : Adjusted T b) :
    Ev (Function.Bijective (drive m p n b)) :=
  (face_bij p h hb).mono fun d =>
    (read_bij m_pos.ne' _ _).comp (d.comp (stamp_bij m_pos.ne' p (fun _ => base p)))

lemma drive_conv (p : Pol) (h : Tame n) (hb : Adjusted T b) :
    Conv cyl cyl ∞ (drive m p n b) id := by
  -- Error against the nominal time and actual arrival angle:
  -- the subtraction of the clock ensures exact vanishing at base time.
  let E : Hy (ℝ × cyl → ℝ) := fun z =>
    let x := dial p n b (focus p z.1 z.2)
    x.1 - clock p n b x.2 - p.sign * z.1 * z.2.1
  have f := (face_twist p h hb).comp (vary_focus p)
  have e : Conv (line ×ᵐ cyl) line ∞ E (fun _ => 0) := by
    have z := Conv.fixed ((reg_linear line (k := ∞)).prod reg_cyl)
    refine ((f.fst.sub ((clock_conv p h hb).comp f.snd)).sub
      ((z.fst.scale p.sign).smul z.snd.fst)).congr (.of_forall ?_) ?_
    · intro i x
      dsimp only [faceDial, cylShift, Function.comp_apply]
      rw [add_sub_add_right_eq_sub]
      rfl
    · intro x
      dsimp only [id_eq, focus, Function.uncurry]
      rw [add_sub_cancel_left, smul_eq_mul, sub_self]
  have he : Ev (∀ z, E (0, z) = 0) :=
    (rim_clock p h hb).mono fun w z => by
      dsimp only [E, focus]
      rw [mul_zero, zero_mul, add_zero, ← w, sub_zero, ringAngle, sub_self]
  have t := (e.divide reg_cyl he near_m (.of_forall m_pos.ne')).scale p.sign⁻¹
  have c := Conv.fixed (reg_cyl (k := ∞))
  refine ((t.add c.fst).pair
    (f.snd.comp ((Conv.const near_m).pair c))).congr (.of_forall ?_) ?_
  · intro i z
    refine Prod.ext ?_ rfl
    dsimp only [drive, read, Function.comp_apply, E, id_eq]
    rw [smul_eq_mul, ← mul_assoc, ← mul_inv, mul_sub, inv_mul_cancel_left₀
        (mul_ne_zero (sign_ne _) m_pos.ne'), sub_add_cancel, div_eq_inv_mul]
  · intro z
    rw [mul_zero, zero_add]
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Reading
