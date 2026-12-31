module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveScreenChannelBands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Algebra of radial fields and families

Includes translation, changes of radial and angular argument,
parameter derivatives and division.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Work

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

open scoped ZoomCalc.KGrow KArith

open ZoomCalc Wave Echo
open Echo.Rays (Dir Vec)
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [KmanTheory]
  [Box.LocalTheory] [Box.ChartTheory] [Rays.Theory] [TorusTheory] [Box.StainTheory]

variable {P : Plan} {σ : Dir} {R : Reach} {x y a : K} {r : ℝ}
variable {n : KS2} {l : Phase} {u η : Box.Patch}
variable {f g : Channel.Field K}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {F : Channel.Field A}

local notation "road" => Set.Icc 0 (K.pi/2)
local notation "wall" => K.pi / 2

attribute [local instance] domains strides halos footprint regularity through

/-! ## Quiet fields and the tangent patch -/

namespace SiteBox
variable (b : SiteBox P σ) (G : Good P)
include G

lemma point_hol : Hol b.pt (Box.tile _) := by
  intro v av dv
  have ang := Box.hol_moveN ((Arc.const b.n).pair ((Arc.const (mon P.p)).smul av.snd))
    (fun t ht => by
      have h : Price 0 (v t).2 := (dv ht).2
      exact ⟨trivial, show Price 0 (mon P.p • (v t).2) from (by zprice [h, G.pos])⟩)
  exact ((Arc.const _).add ((Arc.const _).mul av.fst)).pair ang

lemma pt_angle (hu : u ∈ Box.tile _) : Price P.p ((b.pt u).2.1 - b.n.1) :=
  Box.price_moveN _ (by zprice [Box.mem_tile.mp hu])

lemma quiet {g : K → KS2 → A}
    (ha : ∀ x ∈ middle P, ∀ n, Hol (g x) (kBall P.p n))
    (hr : ∀ x ∈ middle P, ∀ n, Hol (fun y => g y n) (window x (stride P σ x))) :
    Hol (fun u => g (b.pt u).1 (b.pt u).2) (Box.tile _) := by
  intro v av dv
  let z t := b.pt (v t)
  have az : Arc z := b.point_hol G av dv
  have md t (ht : t ∈ delta) : (z t).1 ∈ middle P := b.pt_mono G (dv ht)
  apply arc_diag (fun t r => g (z t).1 (z r).2)
  · intro t ht
    apply ha _ (md t ht) (z 0).2 az.snd
    have am : Arc (fun t => (z t).2.1) := az.snd
    intro r dr
    change High P.p ((z r).2.1 - (z 0).2.1)
    simpa only [sub_sub_sub_cancel_right] using
      (am.sub (.const b.n.1)).high_sub (fun _ h => b.pt_angle G (dv h)) dr zero_mem_delta
  · intro r _
    apply hr _ (md 0 zero_mem_delta) (z r).2 az.fst
    have hu : Price 0 (((z 0).1-b.x)/stride P σ b.x) := by
      simp only [z, pt, tangent, add_sub_cancel_left, mul_div_cancel_left₀ _ (strideNE G σ b.x)]
      exact (dv zero_mem_delta).1
    intro t ht
    have h := av.fst.high_sub (fun _ h => (dv h).1) ht zero_mem_delta
    have e : (z t).1 - (z 0).1 = stride P σ b.x * ((v t).1 - (v 0).1) := by
      simp [z, pt, tangent, mul_sub]
    exact (mem_window (strideNE G σ _)).mpr (by rw [e]; zprice [h, pace G σ hu])
end SiteBox

lemma wfVia
    (h : ∀ (b : SiteBox P σ) (l : Phase), l.Label → ∀ η, Box.WF (b.coeff f l) η →
      Tangential P σ b.x b.n l η) (l : Phase) (hl : l.Label) : AxisWF P σ l (cf f l) :=
  fun x hx n => h ⟨x, n, hx⟩ l hl

lemma groundField (σ : Dir) (h : Ready P R) {g : K → KS2 → K}
    (lift : LiftsOn (Function.uncurry g) (R.dom ×ˢ Set.univ))
    (ha : ∀ x ∈ R.dom, ∀ n, Hol (g x) (kBall P.p n))
    (hr : ∀ x ∈ R.dom, ∀ n, Arc (fun t => g (x+band P σ R x*t) n)) :
    Tint P σ R (fun _ => g) where
  lifts := lift.comp LiftsOn.id.snd (fun _ hx => ⟨hx, trivial⟩)
  per _ _ _ _ _ _ := rfl
  order _ _ _ := .const _ _
  neutral _ _ _ _ _ _ := rfl
  angle _ hx _ _ := ha _ hx
  radial x hx hm _ n := by rw [←band_end σ _ hm]; exact hr _ hx n
  wf := wfVia (by
    classical
    intro b l hl η hw
    have e u : b.coeff (fun _ => g) l u =
        if l = 0 then (g (b.pt u).1 (b.pt u).2 : KC) else 0 :=
      Phase.coeff_const _ hl
    by_cases he : l = 0
    · subst l
      simp only [ite_true] at e
      have hw' := hw.congr (fun u _ => e u)
      have ll := (lift.comp (b.pt_lifts.mono (Set.subset_univ (Box.tile _)))
        (fun _ hu => ⟨b.pt_in h hu, trivial⟩)).ofK
      have hz := b.quiet h.toGood (fun _ hx => ha _ (h.sub hx)) (fun x hx n => by
        rw [← band_middle _ R hx]; exact arcWindow.mp (hr _ (h.sub hx) n))
      exact tanLow ((Box.hol_tile_iff_wf ll).mp (fun _ az dz => (hz az dz).ofK) η hw')
    · simp only [ite_eq_right he] at e
      exact False.elim (Box.not_wf_zero (hw.congr (fun u _ => e u))))

lemma translate (hf : Tint P σ R f) (h : Ready P R) (φ : Phase) :
    Tint P σ R (fun θ => f (θ+φ)) where
  lifts := hf.lifts.comp ((LiftsOn.id.fst.add (.const φ)).pair LiftsOn.id.snd) (fun _ hx => hx)
  per x hx n := (hf.per _ hx n).translate _
  order x hx n := (hf.order _ hx n).translate _
  neutral _ hx hm _ _ := hf.neutral _ hx hm _ _
  angle _ hx hm _ := hf.angle _ hx hm _
  radial _ hx hm _ := hf.radial _ hx hm _
  wf := wfVia (by
    intro b l hl η hw
    apply b.wave hf hl
    apply Box.WF.of_const_mul (z := l.wave φ)
    apply hw.congr
    intro u hu
    exact Phase.coeff_translate (phaseLifts hf (b.pt_in h hu) _).ofK
      (phasePer hf (b.pt_in h hu) _) hl φ)

lemma mono {R' : Reach} (hf : Tint P σ R f) (h : Subreach P R' R) : Tint P σ R' f where
  lifts := hf.lifts.mono (fun _ hx => h.sub hx)
  per _ hx := hf.per _ (h.sub hx)
  order _ hx := hf.order _ (h.sub hx)
  neutral _ hx := hf.neutral _ (h.sub hx)
  angle _ hx := hf.angle _ (h.sub hx)
  radial x hx hm θ n := by
    obtain ⟨a, ha, e⟩ := h.rad x hx hm
    rw [e]
    exact (arcWindow (g := fun y => f θ y n)).mpr
      (((arcWindow (g := fun y => f θ y n)).mp (hf.radial _ (h.sub hx) hm θ n)).mono (window_mul_sub ha))
  wf := hf.wf

lemma heat (hf : Tint P σ R f) (j) : Tint {P with heat := j} σ R f :=
  { hf with
    wf := by
      intro l hl x hx n η hw
      obtain ⟨v, ⟨ι, S, r, ξ, ha, e₁, e₂⟩, low⟩ := hf.wf l hl x hx n η hw
      refine ⟨v, ⟨ι, S, r, ξ, ?_, e₁, e₂⟩, low⟩
      intro i hi
      obtain ⟨⟨p, q, e⟩, a, b, φ, m, v, g⟩ := ha i hi
      exact ⟨⟨p, q, e⟩, a, b, φ, m, v, g⟩ }

lemma ofQuiet {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    (σ : Dir) (h : Ready P R) {g : K → KS2 → A}
    (lift : LiftsOn (Function.uncurry g) (R.dom ×ˢ Set.univ))
    (ha : ∀ x ∈ R.dom, ∀ n, Hol (g x) (kBall P.p n))
    (hr : ∀ x ∈ R.dom, ∀ n, Arc (fun t => g (x+band P σ R x*t) n)) :
    Color P σ R (fun _ => g) := fun i =>
  groundField σ h (lift.coord.apply i)
    (fun x hx n _ am dm => Cart.arc_iff.mp (ha x hx n am dm) i)
    (fun x hx n => Cart.arc_iff.mp (hr x hx n) i)

lemma lineArc (x a : K) : Arc (fun t => x + a*t) := (Arc.const _).add ((Arc.const _).mul Arc.id)

lemma linePrice (x : K) (ha : Price 0 a) : ∀ t ∈ delta, Price 0 ((x+a*t) - (x+a*0)) :=
  fun t ht => by rw [mul_zero, add_zero, add_sub_cancel_left]; zprice [ha, ht]

lemma ground : API.Ground where
  of_quiet := fun σ h => ofQuiet σ h
  const := fun σ h _ _ => groundField σ h (.const _) (fun _ _ _ => .const _) (fun _ _ _ => .const _)
  radius σ h := ofQuiet σ h LiftsOn.id.fst (fun _ _ _ => .const _) (fun _ _ _ => lineArc _ _)
  sin σ h := ofQuiet σ h LiftsOn.id.fst.sin (fun _ _ _ => .const _)
    (fun _ hx _ => (lineArc _ _).sin (linePrice _ (h.band_price σ hx)))
  cos σ h := ofQuiet σ h LiftsOn.id.fst.cos (fun _ _ _ => .const _)
    (fun _ hx _ => (lineArc _ _).cos (linePrice _ (h.band_price σ hx)))
  dir σ h := ofQuiet σ h LiftsOn.id.snd.ksph_val (fun _ _ _ _ az _ => az)
    (fun _ _ _ => Arc.const _)
  heat := fun hf j i => heat (hf i) j
  mono := fun hf h i => mono (hf i) h
  translate := fun hf h φ i => translate (hf i) h φ

attribute [local instance] ground

/-! ## Algebra -/

lemma add (hf : Tint P σ R f) (hg : Tint P σ R g) :
    Tint P σ R (fun θ x n => f θ x n + g θ x n) where
  lifts := hf.lifts.add hg.lifts
  per _ hx n := (hf.per _ hx n).add (hg.per _ hx n)
  order _ hx n := (hf.order _ hx n).add (hg.order _ hx n)
  neutral _ hx hm θ φ n := congrArg₂ _ (hf.neutral _ hx hm θ φ n) (hg.neutral _ hx hm θ φ n)
  angle _ hx hm θ n := (hf.angle _ hx hm θ n).add (hg.angle _ hx hm θ n)
  radial _ hx hm θ n := (hf.radial _ hx hm θ n).add (hg.radial _ hx hm θ n)
  wf := by
    intro l hl x hx n η hw
    simp only [Function.uncurry, KC.ofK_add, Phase.coeff_add] at hw
    exact hw.of_add.elim (hf.wf l hl x hx n η) (hg.wf l hl x hx n η)

lemma mul (hf : Tint P σ R f) (hg : Tint P σ R g) (h : Ready P R) :
    Tint P σ R (fun θ x n => f θ x n * g θ x n) where
  lifts := hf.lifts.mul hg.lifts
  per _ hx n := (hf.per _ hx n).mul (hg.per _ hx n)
  order x hx n := by
    classical
    obtain ⟨_, hk⟩ := h.valid
    obtain ⟨i, j, d⟩ := Rays.hit_pair hk (axis σ x n)
    apply Phase.Order.of_depends (s := {i, j}) ((Finset.card_insert_le ..).trans (by simp))
    intro θ φ e
    have e' k (hk : Rays.Hit P (axis σ x n) k) := e k (by simpa using d k hk)
    exact congrArg₂ _ (depends hf h hx n θ φ e') (depends hg h hx n θ φ e')
  neutral _ hx hm θ φ n := congrArg₂ _ (hf.neutral _ hx hm θ φ n) (hg.neutral _ hx hm θ φ n)
  angle _ hx hm θ n := (hf.angle _ hx hm θ n).mul (hg.angle _ hx hm θ n)
  radial _ hx hm θ n := (hf.radial _ hx hm θ n).mul (hg.radial _ hx hm θ n)
  wf := wfVia (by
    intro b l hl η hw
    obtain ⟨_, _, _, _, ha, hb, rfl, rfl, v, w⟩ := Box.wf_stain_mul
      (b.field_lifts hf h) (b.field_lifts hg h)
      (fun _ hu => phasePer hf (b.pt_in h hu) _)
      (fun _ hu => phaseOrder hf (b.pt_in h hu) _)
      hl (hw.congr (fun _ _ => congrArg (fun g => Phase.coeff g l) (funext fun _ => KC.ofK_mul ..)))
    exact tanAdd (b.wave hf ha v) (b.wave hg hb w))

lemma closed (hr : Ready P R)
    (ha : ∀ p, ∃ g, Tint P σ R g ∧ Cost p R.dom (fun θ x n => g θ x n - f θ x n)) :
    Tint P σ R f := by
  choose g hg hp using ha
  have lift : LiftsOn f.flat (belt R.dom) := .limit fun p =>
    ⟨_, (hg p).lifts, fun _ h => hp p _ _ h _⟩
  have lim (θ) (x) (hx : x ∈ R.dom) n : Convs (fun j => g j θ x n) (f θ x n) :=
    fun _ => (Filter.eventually_ge_atTop _).mono fun j hj => (hp _ θ x hx n).mono (Nat.ceil_le.mp hj)
  have same (θ φ) (x) (hx : x ∈ R.dom) n (e : ∀ p, g p θ x n = g p φ x n) :
      f θ x n = f φ x n :=
    eq_of_price (fun p => (hp p θ x hx n).sub_symm.sub_trans (by rw [e p]; exact hp p φ x hx n))
  refine {
    lifts := lift
    per _ hx n θ k hk := same _ _ _ hx n (fun p => (hg p).per _ hx n θ k hk)
    order _ hx n := Phase.order_limit (fun _ => (hg _).order _ hx n) (fun θ => lim θ _ hx n)
    neutral _ hx hm θ φ n := same θ φ _ hx n (fun p => (hg p).neutral _ hx hm θ φ n)
    angle x hx hm θ n _ am dm := arc_of_convs
      (fun _ => (hg _).angle x hx hm θ n am dm) (fun _ _ => lim θ _ hx _)
    radial _ hx hm θ n := arc_of_convs (fun _ => (hg _).radial _ hx hm θ n)
      (fun t ht => lim θ _ (hr.stay _ hx hm t ht).1 n)
    wf := wfVia ?_ }
  intro b l hl η hw
  have lp : LiftsOn (Function.uncurry (b.field f)) (Box.tile _ ×ˢ Set.univ) :=
    (lift.comp (LiftsOn.id.snd.pair (b.pt_lifts.comp LiftsOn.id.fst (fun _ _ => trivial)))
      (fun _ h => b.pt_in hr h.1)).ofK
  have app := hw.of_approx (P := fun f => ∃ p, f = b.coeff (g p) l) (Phase.liftsOn_coeff lp (.const l))
  apply Exists.elim (app ?_)
  · rintro _ ⟨⟨p, rfl⟩, hw'⟩
    exact b.wave (hg p) hl hw'
  · intro s _ sub p
    refine ⟨_, ⟨p, rfl⟩, b.coeff_lifts (hg p) hr l, fun u hu => ?_⟩
    unfold SiteBox.coeff
    rw [←Phase.coeff_sub]
    apply Phase.price_coeff
    · exact ((b.field_lifts (hg p) hr).sub lp).comp ((LiftsOn.const u).pair LiftsOn.id)
        (fun _ _ => ⟨sub hu, trivial⟩)
    · intro θ
      simp only [SiteBox.field, ←KC.ofK_sub]
      exact (hp p θ _ (b.pt_in hr (sub hu)) _).ofK

lemma tintCongr (hf : Tint P σ R f) (hr : Ready P R)
    (e : ∀ θ, ∀ x ∈ R.dom, ∀ n, f θ x n = g θ x n) : Tint P σ R g :=
  closed hr fun _ => ⟨_, hf, fun θ x hx n => by beta_reduce; rw [e θ x hx, sub_self]; exact .zero⟩

lemma algebra : API.Algebra where
  add := fun hf hg h i => tintCongr (add (hf i) (hg i)) h (fun _ _ _ _ => by rw [map_add]; rfl)
  mul hf hg h := (mul hf.tint hg.tint h).color
  closed := fun h ha i => closed h (fun p =>
    let ⟨_, hg, hp⟩ := ha p
    ⟨_, hg i, fun θ x hx n => by
      have hi := Cart.price_iff.mp (hp θ x hx n) i
      rw [map_sub] at hi
      exact hi⟩)

attribute [local instance] algebra

/-! ## Families -/

lemma power (hf : Color P σ R f) (h : Ready P R) (i : ℕ) :
    Color P σ R (fun θ x n => f θ x n ^ i) := by
  induction i with
  | zero => simp only [pow_zero]; exact Color.const _ h _
  | succ i ih => simp only [pow_succ]; exact ih.mul hf h

section
variable {f : K → Channel.Field A} {p q : ℝ} (h : Ready P R)
    (hf : ∀ t ∈ delta, Color P σ R (f t))
    (ha : ∀ θ, ∀ x ∈ R.dom, ∀ n, Arc (fun t => f t θ x n))
    (hp : ∀ t ∈ delta, Cost p R.dom (f t))
include h hf ha hp

lemma familyCoeff (i : ℕ) : Color P σ R (fun θ x n => coeffZ (fun t => f t θ x n) i) := by
  apply Color.closed h
  intro r
  let k (z : belt R.dom) (t : K) := (f t).flat z
  obtain ⟨m, u, c, hu, _, he⟩ := arc_interp_coeffZ (f := k)
    (fun z => ha _ _ z.property _) (fun t ht => ⟨_, fun z => hp _ ht _ _ z.property _⟩)
    zero_lt_one r i
  have good := Color.sum (s := Finset.univ) h fun j _ =>
    (Color.const σ h (c j)).smul (hf _ (mem_delta.mpr ((hu j).high zero_lt_one))) h
  exact ⟨_, good, fun θ x hx n => (he ⟨(θ, x, n), hx⟩).sub_symm⟩

lemma substitute (hg : Color P σ R g) (hq : Cost q R.dom g) (pos : 0 < q) :
    Color P σ R (fun θ x n => f (g θ x n) θ x n) := by
  apply Color.closed h
  intro r
  obtain ⟨m, hm⟩ := exists_nat_gt ((r-p)/q)
  have le : r ≤ p + m*q := by karith [(div_lt_iff₀ pos).mp hm]
  refine ⟨_, Color.sum (s := Finset.range m) h
      (fun i _ => (power hg h i).smul (familyCoeff h hf ha hp i) h), fun θ x hx n => ?_⟩
  exact ((ha θ x hx n).price_sub_sum_range (fun _ ht => hp _ ht θ x hx n) pos
    (hq θ x hx n) m).sub_symm.mono le

lemma familyDiff (a) (d : a ∈ delta) (v) :
    Color P σ R (fun θ x n => difZ (fun t => f t θ x n) a v) := by
  have path : Set.MapsTo (fun t => a + t • (1 : K)) delta delta := by
    intro t ht; beta_reduce; rw [smul_eq_mul, mul_one]; zprice [ht, d]
  have c := familyCoeff (f := fun t => f (a + t • (1 : K))) h (fun _ ht => hf _ (path ht))
    (fun θ x hx n => (ha θ x hx n).comp (.line a 1) path) (fun _ ht => hp _ (path ht)) 1
  refine ((Color.const _ h v).smul c h).congr h (fun θ x hx n => ?_)
  rw [coeffZ_one, difZ_line (f := fun t => f t θ x n)]
  exact (((ha θ x hx n).atZ d).difZ_eq_smul v).symm

end

lemma nearInv {p} (hf : Color P σ R f) (h : Ready P R)
    (hp : Cost p R.dom (fun θ x n => f θ x n - 1)) (pos : 0 < p) :
    Color P σ R (fun θ x n => (f θ x n)⁻¹) := by
  have e t (ht : t ∈ delta) : ExactPrice 0 (t+1) := by zprice [ht]
  have hi := (Arc.id.add (Arc.const 1)).inv (fun t ht => (e t ht).price) (e _ zero_mem_delta).low
  simpa only [sub_add_cancel] using substitute h
    (fun t _ => Color.const _ h (t+1)⁻¹) (fun _ _ _ _ => hi)
    (fun t ht _ _ _ _ => (e t ht).low.inv)
    (hf.sub (Color.const _ h 1) h) hp pos

section
variable {α T : Type} [Reps α T] {μ : MeasureZ α} [μ.Finite]

lemma coeffIntegral {f : α → Phase → K}
    (lift : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (l : Phase) :
    Phase.coeff (fun θ => ((∫ᶻ a, f a θ ∂μ : K) : KC)) l =
      ∫ᶻ a, Phase.coeff (fun θ => (f a θ : KC)) l ∂μ := by
  refine Eq.trans ?_ (Phase.coeff_integralZ (f := fun a θ => (f a θ : KC)) lift.ofK l)
  exact congrArg (fun g => Phase.coeff g l) (funext fun θ => map_integralZ μ _ castK)

lemma familyIntegral (h : Ready P R) {f : α → Channel.Field K}
    (lift : LiftsOn (fun z => (f z.1).flat z.2) (μ.set ×ˢ belt R.dom))
    (hf : ∀ a ∈ μ.set, Tint P σ R (f a)) :
    Tint P σ R (fun θ x n => ∫ᶻ a, f a θ x n ∂μ) := by
  have atPt {x} (hx : x ∈ R.dom) θ n : LiftsOn (fun a => f a θ x n) μ.set :=
    lift.comp (LiftsOn.id.pair (.const (θ, x, n))) (fun _ ha => ⟨ha, hx⟩)
  refine {
    lifts := LiftsOn.integralZ_finite (f := fun z a => (f a).flat z)
      (lift.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ hz => ⟨hz.2, hz.1⟩))
    per _ hx n θ k hk := integralZ_congr (fun a ha => (hf a ha).per _ hx n θ k hk)
    order _ hx n := Phase.Order.integralZ (fun a ha => (hf a ha).order _ hx n)
    neutral _ hx hm θ φ n := integralZ_congr (fun a ha => (hf a ha).neutral _ hx hm θ φ n)
    angle x hx hm θ n m am dm := arc_integralZ_finite (f := fun t a => f a θ x (m t))
      (fun a ha => (hf a ha).angle _ hx hm θ n am dm) (fun _ _ => atPt hx _ _)
    radial x hx hm θ n := arc_integralZ_finite (f := fun t a => f a θ (x+R.rad x*t) n)
      (fun a ha => (hf a ha).radial _ hx hm θ n)
      (fun t ht => atPt (h.stay _ hx hm t ht).1 _ _)
    wf := wfVia ?_ }
  intro b l hl η hw
  have hw' : Box.WF (fun u => ∫ᶻ a, b.coeff (f a) l u ∂μ) η :=
    hw.congr (fun u hu => coeffIntegral (f := fun a θ => f a θ (b.pt u).1 (b.pt u).2)
      (lift.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.pair (.const (b.pt u))))
        (fun _ hz => ⟨hz.1, b.pt_in h hu⟩)) l)
  let k (z : α × Box.Patch) := b.field (f z.1) z.2
  have lk : LiftsOn (Function.uncurry k) ((μ.set ×ˢ Box.tile _) ×ˢ Set.univ) := by
    let s := (μ.set ×ˢ Box.tile Box.Patch) ×ˢ (Set.univ : Set Phase)
    have i := LiftsOn.id (U := s)
    have a := i.snd.pair (b.pt_lifts.comp i.fst.snd (fun _ _ => trivial))
    have o := lift.comp (i.fst.fst.pair a) (fun _ hz => ⟨hz.1.1, b.pt_in h hz.1.2⟩)
    exact o.ofK
  have c := Phase.liftsOn_coeff lk (.const l)
  obtain ⟨a, ha, w⟩ := Box.WF.of_integralZ (f := fun a => b.coeff (f a) l) hw' c
  exact b.wave (hf a ha) hl w
end

lemma families : API.Families where
  substitute := fun h => substitute h
  difZ := fun h => familyDiff h
  inv_near_one := nearInv
  integralZ := fun h l hf i =>
    tintCongr (familyIntegral h (l.coord.apply i) (fun a ha => hf a ha i)) h
      (fun _ _ _ _ => (Cart.coord_integralZ _ _ _).symm)

attribute [local instance] families

/-! ## Motion in angle -/

lemma angleMap (hf : Tint P σ R f) (k : KS2 → KS2) (lift : Lifts k)
    (hol : ∀ n, Hol k (kBall P.p n))
    (maps : ∀ n, Set.MapsTo k (kBall P.p n) (kBall P.p (k n)))
    (wave : ∀ (b : SiteBox P σ) (l : Phase), l.Label → ∀ η,
      Box.WF (b.coeff (fun θ x n => f θ x (k n)) l) η → Tangential P σ b.x b.n l η) :
    Tint P σ R (fun θ x n => f θ x (k n)) where
  lifts := hf.lifts.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
    (lift.comp LiftsOn.id.snd.snd (fun _ _ => trivial)))) (fun _ hx => hx)
  per _ hx _ := hf.per _ hx _
  order _ hx _ := hf.order _ hx _
  neutral _ hx hm _ _ _ := hf.neutral _ hx hm _ _ _
  angle _ hx hm _ n := (hf.angle _ hx hm _ _).comp (hol n) (maps n)
  radial _ hx hm _ _ := hf.radial _ hx hm _ _
  wf := wfVia wave

lemma moveSmall (n : KS2) {p : ℝ} {v : Vec} (hv : High p v) :
    Box.moveN n.1 v ∈ kBall p n :=
  let ⟨_, h, hv⟩ := hv
  show High _ _ from ⟨_, h, Box.price_moveN n hv⟩

lemma moveNeg {v : Vec} (hv : High 0 v) :
    Box.moveN (-n).val v = - Box.moveN n.1 v := by
  let m := Box.moveN n.1 v
  have h := (tightZ_ksph_neg 2).mapsTo le_rfl n trivial (moveSmall n hv)
  have e : Box.diffN (-n).1 (-m).1 = Box.diffN n.1 m.1 := by
    change Box.diffN (-n.1) (-m.1) = _
    simp [Box.diffN, neg_kcross3, kcross3_neg]
  have hh := Box.moveN_diffN (nearDot h).2 (-(n.1 ⬝ᵥ v))
  rw [e, Box.diffN_moveN, show (-n).val = -n.val from rfl,
    neg_smul, smul_neg, neg_neg, add_sub_cancel] at hh
  exact hh

lemma antipode (hf : Tint P σ R f) (G : Good P) :
    Tint P σ R (fun θ x n => f θ x (-n)) := by
  have k := tightZ_ksph_neg 2
  refine angleMap hf _ (k.lifts.mono subset_kThick)
    (fun _ => k.hol.mono (fun _ _ => subset_kThick (Set.mem_univ _)))
    (fun n => k.mapsTo G.pos.le n trivial) ?_
  intro b l hl η hw
  let c : SiteBox P σ := ⟨b.x, -b.n, b.hx⟩
  have w : Box.WF (c.coeff f l) η := by
    refine hw.congr fun u hu => ?_
    change cf f l _ (- (Box.moveN b.n.1 _)) = cf f l _ (Box.moveN (-b.n).1 _)
    rw [moveNeg (by zprice [G.pos, Box.mem_tile.mp hu])]
    rfl
  obtain ⟨v, a, e⟩ := c.wave hf hl w
  obtain ⟨_, hk⟩ := G.valid
  have iv : KESU.inversion (axis σ c.x c.n) = axis σ b.x b.n := by
    simp [axis, KESU.inversion, c, KS3.polar_inv]
    exact congrArg _ (Subtype.ext (neg_neg _))
  exact ⟨Rays.inversionView v, iv ▸ a.inversion hk, e⟩

lemma moveLift (v : Vec) : Lifts (fun n : KS2 => Box.moveN n.1 v) :=
  Box.lifts_moveN.comp (LiftsOn.id.pair (.const v)) (fun _ _ => trivial)

lemma moveHol {v : Vec} (hv : Price 0 v) : Hol (fun n : KS2 => Box.moveN n.1 v) Set.univ := by
  intro z a _
  have h := Box.hol_moveN (a.pair (.const v)) (fun _ _ => ⟨trivial, hv⟩)
  exact h

lemma perturb {m : KS2} (hm : m ∈ kBall 0 n) {v : Vec} (hv : Price r v) (pos : 0 < r) :
    Price r (Box.diffN n.1 (Box.moveN m.1 v).1 - Box.diffN n.1 m.1) := by
  let w := (mon r)⁻¹ • v
  have pz t (ht : t ∈ delta) : High 0 (t • w) := by unfold w; zprice [hv, ht]
  have near t ht := kBall_trans (moveSmall m (pz t ht)) hm
  have am := Box.hol_moveN ((Arc.const m).pair (Arc.id.smul (.const w)))
    (fun t ht => ⟨trivial, (pz t ht).price⟩)
  have h := (diffArc am near).price_sub
    (fun t ht => (diffSmall (near t ht) le_rfl).price)
    (show mon r ∈ delta by zprice [pos]) zero_mem_delta
    (by rw [sub_zero]; exact .mon _)
  simpa only [zero_add, w, smul_smul, mul_inv_cancel₀ (mon_pos _).ne', one_smul,
    zero_mul, zero_smul, Box.moveN_zero] using h

namespace SiteBox
variable (b : SiteBox P σ)

def off (v : Vec) (u : Box.Patch) : Box.Patch :=
  (0, (mon P.p)⁻¹ • (Box.diffN b.n.1 (Box.moveN (b.pt u).2.1 v).1 - Box.diffN b.n.1 (b.pt u).2.1))

variable (G : Good P) {v : Vec}
include G

lemma nearN (hu : u ∈ Box.tile _) : (b.pt u).2 ∈ kBall 0 b.n :=
  (b.pt_angle G hu).high G.pos

lemma off_pt (hv : High 0 v) (hu : u ∈ Box.tile _) :
    b.pt (b.off v u + u) = ((b.pt u).1, Box.moveN (b.pt u).2.1 v) := by
  apply Prod.ext
  · simp only [pt, tangent, off, Prod.fst_add, zero_add]
  · let m := Box.moveN (b.pt u).2.1 v
    let c := b.n.1 ⬝ᵥ (mon P.p • u.2)
    have d : Box.diffN b.n.1 (b.pt u).2.1 = mon P.p • u.2 - c • b.n.1 := Box.diffN_moveN ..
    have e : mon P.p • (b.off v u + u).2 = c • b.n.1 + Box.diffN b.n.1 m.1 := by
      rw [Prod.snd_add, off, smul_add, smul_smul, mul_inv_cancel₀ (mon_pos _).ne', one_smul, d]
      simp [m, sub_eq_add_neg]; abel
    change Box.moveN _ _ = m
    rw [e, Box.moveN_add]
    exact backN (kBall_trans (moveSmall _ hv) (b.nearN G hu))

lemma diff_quiet : Box.Quiet (fun u => Box.diffN b.n.1 (b.pt u).2.1) := by
  have lift := b.pt_lifts.snd.ksph_val
  have lift' := Box.liftsOn_diffN.comp ((LiftsOn.const b.n.1).pair
    (lift.mono (Set.subset_univ (Box.tile _)))) (fun _ hu => (nearDot (b.nearN G hu)).2.ne')
  refine ⟨lift', ?_⟩
  intro z az dz
  have a := diffArc (b.point_hol G az dz).snd (fun _ ht => b.nearN G (dz ht))
  exact a

lemma off_quiet (hv : High 0 v) : Box.Quiet (b.off v) := by
  let m u := Box.moveN (b.pt u).2.1 v
  have near u (hu : u ∈ Box.tile _) : m u ∈ kBall 0 b.n :=
    kBall_trans (moveSmall _ hv) (b.nearN G hu)
  have lift := ((moveLift v).comp b.pt_lifts.snd (fun _ _ => trivial)).ksph_val
  have lm := Box.liftsOn_diffN.comp ((LiftsOn.const b.n.1).pair (lift.mono (Set.subset_univ _)))
    (fun _ hu => (nearDot (near _ hu)).2.ne')
  have q := b.diff_quiet G
  constructor
  · exact (LiftsOn.const _).pair ((LiftsOn.const _).smul (lm.sub q.lifts))
  · intro z az dz
    have am := moveHol hv.price (b.point_hol G az dz).snd (fun _ _ => trivial)
    have ad := diffArc am (fun _ ht => near _ (dz ht))
    exact (Arc.const _).pair ((Arc.const _).smul (ad.sub (q.hol az dz)))

lemma off_price (hv : Price (3*P.p) v) (hu : u ∈ Box.tile _) : Price (2*P.p) (b.off v u) := by
  unfold off
  zprice [perturb (b.nearN G hu) hv (by karith [G.pos])]
end SiteBox

lemma undo {f : Box.Patch → KC} {d : Box.Patch → Box.Patch} {p : ℝ} (pos : 0 < p)
    (hw : Box.WF (fun u => f (d u+u)) η) (lift : LiftsOn f (Box.tile _))
    (price : ∀ η, Box.WF f η → Price (-p) η)
    (qd : Box.Quiet d) (dp : ∀ u ∈ Box.tile _, Price (2*p) (d u)) : Box.WF f η := by
  let F (z : Box.Patch × Box.Patch) := f (mon (2*p) • z.2 + z.1)
  let g u := (mon (2*p))⁻¹ • d u
  have mul (u) (hu : u ∈ Box.tile Box.Patch) : High p (mon (2*p) • u) := by
    zprice [Box.mem_tile.mp hu, pos]
  have app : Box.WF (fun u => F (u, g u)) η := hw.congr (fun u _ => by
    dsimp [F, g]; rw [smul_smul, mul_inv_cancel₀ (mon_pos _).ne', one_smul])
  have lf : LiftsOn F (Box.tile _) :=
    lift.comp (((LiftsOn.const _).smul LiftsOn.id.snd).add LiftsOn.id.fst)
      (fun z hz => Price.add ((mul z.2 hz.2).price.mono pos.le) hz.1)
  have hol u (hu : u ∈ Box.tile _) : Hol (fun v => F (u, v)) (Box.tile _) :=
    ((Box.hol_iff_wf lift pos.le).mpr price u hu).comp (((Hol.const _).smul Hol.id).add (.const u))
      (fun v hv => by rw [mem_disc]; simp only [add_sub_cancel_right]; exact mul v hv)
  obtain ⟨v, hv, w⟩ := Box.WF.of_eval (f := F) (g := g) app lf hol
    ⟨(LiftsOn.const _).smul qd.lifts, (Hol.const _).smul qd.hol⟩
    (fun u hu => Box.mem_tile.mpr (by unfold g; zprice [dp u hu]))
  exact Box.WF.of_translate w lift ((mul v hv).price.mono pos.le)

lemma tinyMove (hf : Tint P σ R f) (h : Ready P R) {v : Vec} (hv : Price (3*P.p) v) :
    Tint P σ R (fun θ x n => f θ x (Box.moveN n.1 v)) := by
  have pos := h.toGood.pos
  have h1 : High P.p v := by zprice [pos, hv]
  have h0 : High 0 v := h1.mono pos.le
  refine angleMap hf _ (moveLift v) (fun _ => (moveHol h0.price).mono (Set.subset_univ _))
    (fun n m hm => kBall_trans (kBall_trans (moveSmall _ h1) hm) (kBall_symm (moveSmall n h1))) ?_
  intro b l hl η hw
  apply b.wave hf hl
  have q := b.off_quiet h.toGood h0
  apply undo pos _ (b.coeff_lifts hf h l) (fun _ w => rate h.toGood (b.wave hf hl w)) q
    (fun _ hu => b.off_price h.toGood hv hu)
  refine hw.congr (fun u hu => ?_)
  change cf f l _ _ = cf f l (b.pt _).1 (b.pt _).2
  rw [b.off_pt h.toGood h0 hu]

/-! ## Motion in radius -/

lemma tinyDisc (ha : High r a) (x : K) : x+a ∈ disc r x := by
  rw [mem_disc, add_sub_cancel_left]; exact ha

lemma tinyShift (hf : Tint P σ R f) (h : Broad P R r) (ha : High r a) :
    Tint P σ R (fun θ x => f θ (x+a)) := by
  have inD x (hx : x ∈ R.dom) := thickDisc h hx (tinyDisc ha x)
  have rad x (hx : x ∈ R.dom) hm := disc_sub_window (h.low_radius hx hm) (tinyDisc ha x)
  have endp x (hx : x ∈ R.dom) hm := (h.toReady.window_radius hx hm (rad x hx hm)).2
  refine {
    lifts := hf.lifts.comp (LiftsOn.id.fst.pair
      ((LiftsOn.id.snd.fst.add (.const a)).pair LiftsOn.id.snd.snd)) (fun _ hx => inD _ hx)
    per _ hx := hf.per _ (inD _ hx)
    order _ hx := hf.order _ (inD _ hx)
    neutral _ hx hm := hf.neutral _ (inD _ hx) (endp _ hx hm)
    angle _ hx hm := hf.angle _ (inD _ hx) (endp _ hx hm)
    radial := ?_
    wf := wfVia ?_ }
  · intro x hx hm θ n
    have hv : High 0 (a/R.rad x) := by zprice [ha, h.low_radius hx hm]
    refine ((hf.radial x hx hm θ n).comp (Arc.id.add (.const (a/R.rad x)))
      (fun t ht => mem_delta.mpr ((mem_delta.mp ht).add hv))).congr ?_
    intro t _
    dsimp
    rw [mul_add, mul_div_cancel₀ _ (h.low_radius hx hm).ne_zero, add_assoc]
  · intro b l hl η hw
    let d : Box.Patch := (a/stride P σ b.x, 0)
    have hd : d ∈ Box.tile _ := Box.mem_tile.mpr (by
      unfold d; zprice [ha, strideWide h.wide σ b.x, h.toGood.pos])
    apply b.wave hf hl
    refine Box.WF.of_translate (hw.congr ?_) (b.coeff_lifts hf h.toReady l) hd
    intro u _
    change cf f l ((b.pt u).1+a) (b.pt u).2 = cf f l (b.pt (d+u)).1 (b.pt (d+u)).2
    simp only [SiteBox.pt, tangent, d, Prod.fst_add, Prod.snd_add, mul_add, zero_add,
      mul_div_cancel₀ _ (strideNE h.toGood σ b.x)]
    rw [add_assoc, add_comm _ a]

/-! ## Derivatives -/

lemma pathDiff {X : Type} [AddCommGroup X] [Module K X] (x : X) (g : X → A) (v : X) (r : ℝ)
    (ha : Arc (fun t => g (x + t • mon r • v))) :
    (mon r)⁻¹ • coeffZ (fun t => g (x+t • mon r • v)) 1 = difZ g x v := by
  have e := ((hasDifZ_of_arc ha).dir_smul (mon r)⁻¹).difZ
  rw [inv_smul_smul₀ (mon_pos r).ne'] at e
  rw [coeffZ_one, difZ_line]; exact e.symm

lemma sliceHol (hf : Color P σ R F) (h : Ready P R) (hx : x ∈ R.dom) θ n :
    Hol (fun z : Phase × KS2 => F z.1 x z.2) (disc 0 θ ×ˢ kBall (2*P.p) n) := by
  intro z az dz
  have a := az.fst.pair ((Arc.const x).pair az.snd)
  by_cases hm : x ∈ middle P
  · exact holMiddle hf h hm θ n a (fun _ ht => ⟨(dz ht).1, self_mem_window .., (dz ht).2⟩)
  · have le : P.p ≤ 2*P.p := by karith [h.toGood.pos]
    exact holEnd hf h hx hm n a (fun _ ht => ⟨trivial, self_mem_window .., kBall_anti le (dz ht).2⟩)

lemma spin (hf : Color P σ R F) (h : Ready P R) (bound : Bounded R.dom F) (v : Phase) :
    Color P σ R (fun θ x n => difZ (fun φ => F φ x n) θ v) := by
  obtain ⟨_, hp⟩ := bound
  obtain ⟨p, hv⟩ := exists_price v
  let w := mon (-p) • v
  have ha θ x (hx : x ∈ R.dom) n : Arc (fun t => F (θ+t • w) x n) := by
    have line : Arc (fun t => θ + t • w) := Phase.arc_iff.mpr fun i => .line (θ i) (w i)
    have maps t (ht : t ∈ delta) : θ + t • w ∈ disc 0 θ := by
      rw [mem_disc, add_sub_cancel_left]
      have pw : Price 0 w := by unfold w; zprice [hv]
      zprice [ht, pw]
    have a := sliceHol hf h hx θ n (line.pair (.const n)) (fun t ht => ⟨maps t ht, mem_kBall⟩)
    exact a
  have c := familyCoeff h (fun t _ => hf.translate h (t • w)) ha (fun _ _ θ => hp _) 1
  exact ((Color.const σ h (mon (-p))⁻¹).smul c h).congr h
    (fun θ x hx n => pathDiff θ (fun φ => F φ x n) v (-p) (ha θ x hx n))

lemma rise (hf : Color P σ R F) (h : Broad P R r) (bound : Bounded R.dom F) :
    Color P σ R (fun θ x n => difZ (fun y => F θ y n) x 1) := by
  obtain ⟨_, hp⟩ := bound
  let w := mon r • (1 : K)
  have high t (ht : t ∈ delta) : High r (t • w) := by unfold w; zprice [ht]
  have ha θ x (hx : x ∈ R.dom) n := holRay hf h hx θ n (.line x w)
    (fun t ht => tinyDisc (high t ht) x)
  have loc t (ht : t ∈ delta) : Color P σ R (fun θ x => F θ (x+t • w)) :=
    fun i => tinyShift (hf i) h (high t ht)
  have c := familyCoeff h.toReady loc ha (fun t ht θ x hx => hp θ _ (thickDisc h hx (tinyDisc (high t ht) x))) 1
  exact ((Color.const σ h.toReady (mon r)⁻¹).smul c h.toReady).congr h.toReady
    (fun θ x hx n => pathDiff x (fun y => F θ y n) 1 r (ha θ x hx n))

lemma angular (hf : Color P σ R F) (h : Ready P R) (bound : Bounded R.dom F) (i : Fin 3) :
    Color P σ R (fun θ x => kRderiv i (F θ x)) := by
  obtain ⟨_, hp⟩ := bound
  let v : Vec := Pi.single i 1
  obtain ⟨p, hv⟩ := exists_price v
  let c := mon (3*P.p-p)
  let w (t : K) := t • c • v
  have pos := h.toGood.pos
  have high t (ht : t ∈ delta) : High (3*P.p) (w t) := by unfold w c; zprice [ht, hv]
  have mv (n : KS2) : Arc (fun t => Box.moveN n.1 (w t)) := by
    have aw : Arc w := Arc.id.smul (.const _)
    have pw t (ht : t ∈ delta) : Price 0 (w t) := by zprice [high t ht, pos]
    have a := Box.hol_moveN ((Arc.const n).pair aw) (fun t ht => ⟨trivial, pw t ht⟩)
    exact a
  have ha θ x (hx : x ∈ R.dom) (n : KS2) : Arc (fun t => F θ x (Box.moveN n.1 (w t))) := by
    have aθ : Arc (fun _ => θ) := Phase.arc_iff.mpr (fun _ => .const _)
    have d := sliceHol hf h hx θ n (aθ.pair (mv n)) (fun t ht =>
      ⟨by simp only [mem_disc, sub_self]; exact .zero, moveSmall n ((high t ht).mono (by karith [pos]))⟩)
    exact d
  have loc t (ht : t ∈ delta) : Color P σ R (fun θ x n => F θ x (Box.moveN n.1 (w t))) :=
    fun i => tinyMove (hf i) h (high t ht).price
  have col := familyCoeff h loc ha (fun _ _ θ x hx n => hp θ x hx _) 1
  refine ((Color.const σ h c⁻¹).smul col h).congr h (fun θ x hx n => ?_)
  let g y := F θ x (KSph.toSph y)
  have e : (fun t => F θ x (Box.moveN n.1 (w t))) = (fun t => g (n.1+t • c • kRframe i n)) := by
    simp only [Box.moveN, w, smul_kcross3, v, kRframe, g]
  have az := ha θ x hx n
  rw [e] at az ⊢
  exact pathDiff n.1 g (kRframe i n) (3*P.p-p) az

lemma derivatives : API.Derivatives where
  antipode := fun hf h i => antipode (hf i) h.toGood
  shift := fun hf h _ ha i => tinyShift (hf i) h ha
  phaseDeriv := spin
  radialDeriv := rise
  kRderiv := angular

/-! ## Division along a radius -/

lemma unitForm {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    {g : K → A} (hl : LiftsOn g (Set.uIcc a x)) :
    (∫ᶻ y in a..x, g y) = (x-a) • ∫ᶻ t, g (a+(x-a)*t) ∂unitZ := by
  rw [boxZ_eq_unitZ (by rwa [boxZ_set_k]), Cart.content_k]
  rfl

variable [ZoomCalc.TransferTheory] [ZoomCalc.FilterTheory]

def derivField (f : Channel.Field K) : Channel.Field K :=
  fun θ x n => difZ (fun y => f θ y n) x 1

lemma derivLift (hf : Color P σ R f) (h : Broad P R r) :
    LiftsOn (derivField f).flat (belt R.dom) := by
  let g (z : Phase × K × KS2) y := f z.1 y z.2.2
  let s : Set ((Phase × K × KS2) × K) := {p | p.1 ∈ belt R.dom ∧ p.2 ∈ disc r p.1.2.1}
  have i := LiftsOn.id (U := s)
  have l := hf.lifts.comp (i.fst.fst.pair (i.snd.pair i.fst.snd.snd))
    (fun _ hz => thickDisc h hz.1 hz.2)
  have a := LiftsOn.difZ_family (U := belt R.dom) (r := r) (f := g) (a := fun z => z.2.1)
    l (fun _ hz => holRay hf h hz _ _) LiftsOn.id.snd.fst (.const 1)
  exact a

lemma liftSlice (lift : LiftsOn f.flat (belt R.dom)) θ n : LiftsOn (fun y => f θ y n) R.dom :=
  lift.comp ((LiftsOn.const θ).pair (LiftsOn.id.pair (.const n))) (fun _ hy => hy)

lemma segmentPeel (hf : Color P σ R f) (h : Broad P R r) (hs : Set.uIcc a x ⊆ R.dom)
    θ n (hz : f θ a n = 0) :
    peel a f θ x n = ∫ᶻ t, derivField f θ (a+(x-a)*t) n ∂unitZ := by
  classical
  by_cases e : x = a
  · subst x
    simp only [peel, ite_true, sub_self, zero_mul, add_zero, integralZ_const, unitZ_mass, one_smul]
    rfl
  have lf := (liftSlice hf.lifts θ n).mono hs
  have ld := (liftSlice (derivLift hf h) θ n).mono hs
  have ftc := integralZ_eq_sub lf ld (fun y hy =>
    (show HolAt (fun y => f θ y n) y from
      ⟨_, holRay hf h (hs (Set.uIoo_subset_uIcc_self hy)) θ n⟩).hasDifZ 1)
  rw [unitForm ld, hz, sub_zero] at ftc
  rw [peel, ite_eq_right e, ←ftc, inv_smul_smul₀ (sub_ne_zero.mpr e)]

lemma disc_seg (hd : High r (x-a)) : Set.uIcc a x ⊆ disc r x := by
  rintro y hy
  rw [mem_disc]
  rcases Set.mem_uIcc.mp hy with ⟨hl, hr⟩|⟨hl, hr⟩
  · zprice +sign [hd, sub_nonneg.mpr hl, sub_nonneg.mpr hr, sub_add_sub_cancel x y a]
  · zprice +sign [hd, sub_nonneg.mpr hl, sub_nonneg.mpr hr, sub_add_sub_cancel a y x]

lemma unitSeg {t : K} (a x : K) (ht : t ∈ unitZ.set) : a+(x-a)*t ∈ Set.uIcc a x := by
  rw [unitZ_set_k] at ht
  apply Set.mem_uIcc.mpr
  rcases le_total a x with h|h
  · left; constructor <;> karith [h * ht.1, h * ht.2]
  · right; constructor <;> karith [h * ht.1, h * ht.2]

lemma liftPeel (hf : Color P σ R f) (h : Broad P R r) (hz : a ∈ R.dom → ∀ θ n, f θ a n = 0) :
    LiftsOn (peel a f).flat (belt R.dom) := by
  have i := LiftsOn.id (U := belt R.dom)
  refine LiftsOn.glue₂ (.ne i.snd.fst (.const a)) (.high (i.snd.fst.sub (.const a)) r) ?_ ?_ ?_
  · intro z _
    by_cases e : z.2.1 = a
    · right; rw [e, sub_self]; exact .zero
    · exact .inl e
  · have pr : ∀ {x}, x ≠ a → x-a ≠ 0 := fun h => sub_ne_zero.mpr h
    exact (((LiftsOn.id.snd.fst.sub (.const a)).inv (fun _ hx => pr hx.2)).smul
      (hf.lifts.mono (fun _ hx => hx.1))).congr (fun z hx => by
        dsimp only [Field.flat, peel]; rw [ite_eq_right hx.2])
  let s := {z ∈ belt R.dom | High r (z.2.1-a)}
  have seg z (hz : z ∈ s) := (disc_seg hz.2).trans (thickDisc h hz.1)
  have j := LiftsOn.id (U := s ×ˢ (unitZ : MeasureZ K).set)
  have l := (LiftsOn.const a).add ((j.fst.snd.fst.sub (.const a)).mul j.snd)
  have ld := (derivLift hf h).comp (j.fst.fst.pair (l.pair j.fst.snd.snd))
    (fun _ hw => seg _ hw.1 (unitSeg _ _ hw.2))
  have integral := LiftsOn.integralZ_finite (s := s) (μ := unitZ)
    (f := fun z t => derivField f z.1 (a+(z.2.1-a)*t) z.2.2) ld
  exact integral.congr (fun z hs => (segmentPeel hf h (seg _ hs) _ _
    (hz ((seg _ hs) Set.left_mem_uIcc) _ _)).symm)

lemma peel_eq_slope (θ) (hz : F θ a n = 0) :
    peel a F θ x n = slopeZ (fun y => F θ y n) a 1 (x-a) := by
  by_cases hx : x = a
  · rw [peel, ite_eq_left hx, hx, sub_self, slopeZ_zero]
  rw [peel, ite_eq_right hx, slopeZ_of_ne _ _ _ (sub_ne_zero.mpr hx)]
  simp only [smul_eq_mul, mul_one, add_sub_cancel, hz, sub_zero]

lemma windowRel {w : K} (hw : w ≠ 0) (ha : a ∈ window x w) (hy : y ∈ window x w) :
    y ∈ window a w := by
  rw [mem_window hw] at *
  rw [←sub_sub_sub_cancel_right _ _ x, sub_div]
  exact hy.sub ha

lemma outsideInv {w : K} (hw : w ≠ 0) (ha : a ∉ window x w) :
    Hol (fun y => (y-a)⁻¹) (window x w) := by
  obtain ⟨p, hp⟩ := exists_exact (sub_ne_zero.mpr (show x ≠ a from fun e => ha (by rw [←e]; exact self_mem_window ..)))
  have he (y) (hy : y ∈ window x w) : ExactPrice p (y-a) := by
    rw [mem_window hw] at hy ha
    zprice [hy, ha, hw, hp, sub_add_sub_cancel y x a]
  exact fun _ az dz => (az.sub (.const a)).inv (fun _ ht => (he _ (dz ht)).price)
    (he _ (dz zero_mem_delta)).low

lemma atRay (hf : Color P σ R F) (h : Broad P R r) (hx : x ∈ R.dom) θ n :
    HolAt (fun y => F θ y n) x := ⟨_, holRay hf h hx θ n⟩

lemma peelEnd (hf : Color P σ R F) (h : Broad P R r) (hx : x ∈ R.dom)
    (hz : a ∈ R.dom → ∀ θ n, F θ a n = 0)
    (hm : x ∉ middle P) θ n :
    Hol (Function.uncurry (peel a F θ)) (window x (R.rad x) ×ˢ kBall P.p n) := by
  have hw := (h.low_radius hx hm).ne_zero
  have hh : Hol (Function.uncurry (F θ)) (window x (R.rad x) ×ˢ kBall P.p n) :=
    fun _ az dz => holEnd hf h.toReady hx hm n ((Arc.const θ).pair az) (fun _ ht => ⟨trivial, dz ht⟩)
  intro z az dz
  by_cases ha : a ∈ window x (R.rad x)
  case neg =>
    refine ((outsideInv hw ha az.fst (fun _ ht => (dz ht).1)).smul (hh az dz)).congr (fun t ht => ?_)
    have ne : (z t).1 ≠ a := fun e => ha (e ▸ (dz ht).1)
    exact (ite_eq_right ne).symm
  have ma := (h.toReady.window_radius hx hm ha).1
  have back := windowRel hw ha (self_mem_window _ _)
  have line u (hu : u ∈ delta) : a + u • R.rad x ∈ window x (R.rad x) :=
    windowRel hw back ⟨u, hu, by rw [smul_eq_mul, mul_comm u]⟩
  let s t := ((z t).1-a)/R.rad x
  have as' : Arc s := by
    simp only [s, div_eq_mul_inv]
    exact (az.fst.sub (.const _)).mul (.const _)
  have ds : Set.MapsTo s delta delta := fun _ ht =>
    mem_delta.mpr ((mem_window hw).mp (windowRel hw ha (dz ht).1))
  have asl := arc_slopeZ (f := fun t y => F θ y (z t).2) (x := fun _ => a) (v := fun _ => R.rad x)
    (fun t ht => hh ((Arc.line a (R.rad x)).pair (.const (z t).2))
      (fun _ hu => ⟨line _ hu, (dz ht).2⟩))
    (fun u hu => hh ((Arc.const (a+u • R.rad x)).pair az.snd)
      (fun _ ht => ⟨line _ hu, (dz ht).2⟩)) as' ds
  refine ((Arc.const (R.rad x)⁻¹).smul asl).congr (fun t _ => Eq.symm ?_)
  dsimp only [Function.uncurry]
  rw [peel_eq_slope θ (hz ma θ _), (atRay hf h ma θ _).slope_scale _ hw,
      smul_eq_mul, mul_one]

lemma peelMid (hf : Color P σ R F) (h : Broad P R r) (ha : a ∉ middle P) :
    Mid P σ (peel a F) := by
  have bare := h.toGood.ready_bare
  have ne x (hx : x ∈ middle P) : x ≠ a := fun e => ha (e ▸ hx)
  have low : Mid P σ (fun _ x _ => (x-a)⁻¹) := by
    refine Color.of_radius bare ((LiftsOn.id.sub (.const a)).inv
      (fun x hx => sub_ne_zero.mpr (ne x hx))) ?_
    intro x hx
    have out : a ∉ window x (band P σ _ x) := fun h' => ha (room bare σ hx h')
    exact (arcWindow (g := fun y => (y-a)⁻¹)).mpr
      (outsideInv (low h.wide.broad_bare σ hx).ne_zero out)
  exact (low.smul (hf.mid h.toReady) bare).congr bare (fun _ x hx _ => (ite_eq_right (ne x hx)).symm)

lemma peelScalar (hf : Color P σ R f) (h : Broad P R r) (ha : a ∉ middle P)
    (hz : a ∈ R.dom → ∀ θ n, f θ a n = 0) :
    Color P σ R (peel a f) := by
  apply Color.of_mid (peelMid hf h ha) (liftPeel hf h hz)
  · intro x hx hm θ φ n
    unfold peel
    split
    · refine difZ_congr ?_ _
      rw [Filter.eventuallyEq_iff_exists_mem]
      exact ⟨disc r x, mem_nhdsZ.mpr ⟨r, .rfl⟩, fun _ hy =>
        let ⟨hy, hy'⟩ := h.toReady.window_radius hx hm (disc_sub_window (h.low_radius hx hm) hy)
        hf.neutral _ hy hy' θ φ n⟩
    · rw [hf.neutral x hx hm θ φ n]
  · intro x hx hm θ n z az dz
    have e := peelEnd hf h hx hz hm θ n ((Arc.const x).pair az) (fun _ ht => ⟨self_mem_window .., dz ht⟩)
    exact e
  · intro x hx hm θ n
    have e := peelEnd hf h hx hz hm θ n ((lineArc x _).pair (.const n)) (fun t ht => ⟨⟨t, ht, rfl⟩, mem_kBall⟩)
    exact e

lemma peelColor (hf : Color P σ R F) (h : Broad P R r) (ha : a ∉ middle P)
    (hz : a ∈ R.dom → ∀ θ n, F θ a n = 0) :
    Color P σ R (peel a F) := by
  apply Color.of_coord
  intro i
  let L : A →ₗ[K] K := (LinearMap.proj i).comp Cart.coord.toLinearMap
  refine (peelScalar (hf.linear h.toReady L) h ha (fun ma θ n => by rw [hz ma, map_zero])).congr h.toReady ?_
  intro θ x hx n
  change _ = L _
  unfold peel
  split
  · exact (atRay hf h hx θ n).difZ_linear L _
  · rw [map_smul]

lemma peelCost {p} (hf : Color P σ R F) (h : Broad P R r)
    (hp : Cost p R.dom F) (hz : a ∈ R.dom → ∀ θ n, F θ a n = 0) :
    Cost (p-r) R.dom (peel a F) := by
  intro θ x hx n
  have price y (hy : y ∈ disc r x) := hp θ y (thickDisc h hx hy) n
  have ray := holRay hf h hx θ n
  rw [peel]
  split
  · simpa only [add_zero] using ray.price_difZ_disc price mem_disc_self Price.one
  · rename_i ne
    obtain ⟨s, hs⟩ := exists_exact (sub_ne_zero.mpr ne)
    rcases le_or_gt s r with lo|hi
    · zprice [hp θ x hx n, lo, hs]
    · have ma : a ∈ disc r x := (hs.price.high hi).sub_symm
      have g := ray.price_sub_disc price mem_disc_self ma hs.price
      rw [hz (thickDisc h hx ma), sub_zero] at g
      zprice [g, hs]

/-- Neutral coefficient is regular even on the wider middle windows. -/
lemma cfZero (hf : Tint P σ R f) (h : Ready P R) (hx : x ∈ middle P) n :
    Hol (Function.uncurry (cf f 0)) (window x (stride P σ x) ×ˢ kBall P.p n) := by
  let b : SiteBox P σ := ⟨x, n, hx⟩
  have g := b.cf_hol hf h .zero le_rfl (fun η hη => by
    rw [neg_zero]; exact quiet h.toGood hη hx.1)
  simpa only [SiteBox.shelf, b, mon_zero, one_mul, add_zero] using g

lemma radialInv (h : Ready P R) {g : K → K} (col : Color P σ R (fun _ x _ => g x))
    (he : ∀ x ∈ R.dom, ExactPrice 0 (g x)) :
    Color P σ R (fun _ x _ => (g x)⁻¹) := by
  let n : KS2 := KSph.toSph 0
  apply Color.of_radius h ((liftSlice col.lifts 0 n).inv (fun _ hx => (he _ hx).ne_zero))
  intro x hx
  have e t ht := he _ (h.window_band σ hx ⟨t, ht, rfl⟩)
  apply Arc.inv _ (fun _ ht => (e _ ht).price) (e _ zero_mem_delta).low
  by_cases m : x ∈ middle P
  · rw [band_middle _ _ m]
    have hz := cfZero col.tint h m n ((lineArc x _).pair (.const n)) (fun t ht => ⟨⟨t, ht, rfl⟩, mem_kBall⟩)
    simpa only [Function.uncurry, cf, Phase.coeff_const _ .zero, ite_true, KC.ofK_re] using hz.re
  · rw [band_end _ _ m]; exact col.radial x hx m 0 n

lemma sineUnit (hd : x ∈ road ∨ High 0 x ∨ High 0 (wall-x)) (hne : x ≠ 0) :
    ExactPrice 0 (x⁻¹ * K.sin x) := by
  by_cases hs : |x| ≤ wall
  · obtain ⟨p, hp⟩ := exists_exact hne
    have he : ExactPrice p (K.sin x) :=
      ⟨hp.price.sin_of, fun ⟨_, h, hp'⟩ => hp.low ⟨_, h, Price.of_sin hs hp'⟩⟩
    zprice [hp, he]
  rcases hd with h|h|h
  · exact (hs ((abs_of_nonneg h.1).le.trans h.2)).elim
  · exact (hs (by kgrow [h])).elim
  have hs : High 0 (K.sin x - 1) :=
    h.sub_symm.of_abs_le (by nth_rw 1 [←K.sin_pi_div_two]; exact K.abs_sin_sub_sin_le ..)
  zprice [hs, h]

lemma around (h : Ready P R) (hx : x ∈ R.dom) :
    x ∈ road ∨ High 0 x ∨ High 0 (wall-x) := by
  by_cases hm : x ∈ middle P
  · exact .inl hm.1
  · exact .inr ((h.ends _ hx hm).imp (centerHigh h.toGood) (edgeHigh h.toGood))

open Classical in
def ratio (a : K) (g : K → K) (x : K) : K :=
  if x = a then difZ g x 1 else (x-a)⁻¹ * g x

lemma sin0 : ratio 0 K.sin 0 = 1 := by
  rw [ratio, ite_eq_left rfl, (hasDifZ_sin _ _).difZ, K.cos_zero, mul_one]

lemma cos0 : ratio wall K.cos wall = -1 := by
  rw [ratio, ite_eq_left rfl, (hasDifZ_cos _ _).difZ, K.sin_pi_div_two, mul_one]

lemma sinRatio (h : Ready P R) (x) (hx : x ∈ R.dom) : ExactPrice 0 (ratio 0 K.sin x) := by
  by_cases e : x = 0
  · rw [e, sin0]; exact .one
  rw [ratio, ite_eq_right e, sub_zero]; exact sineUnit (around h hx) e

lemma cosRatio (h : Ready P R) (x) (hx : x ∈ R.dom) : ExactPrice 0 (ratio wall K.cos x) := by
  by_cases e : x = wall
  · rw [e, cos0]; exact ExactPrice.one.neg
  rw [ratio, ite_eq_right e, ←K.sin_pi_div_two_sub, ←neg_sub (wall) x, inv_neg, neg_mul]
  apply ExactPrice.neg
  refine sineUnit ?_ (sub_ne_zero.mpr (Ne.symm e))
  rw [sub_sub_cancel]
  exact (around h hx).imp (fun g => ⟨sub_nonneg.mpr g.2, sub_le_self _ g.1⟩) Or.symm

lemma awayRatio (g : K → K) (e : x ≠ a) (θ) :
    (ratio a g x)⁻¹ • peel a F θ x n = (g x)⁻¹ • F θ x n := by
  rw [ratio, peel, ite_eq_right e, ite_eq_right e, smul_smul, mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr e), mul_one]

lemma viaSin (F : Channel.Field A) :
    peelSin F = fun θ x n => (ratio 0 K.sin x)⁻¹ • peel 0 F θ x n := by
  funext θ x n
  by_cases e : x = 0
  · rw [e, sin0, inv_one, one_smul, peel, ite_eq_left rfl, peelSin, ite_eq_left rfl]
  · rw [awayRatio _ e, peelSin, ite_eq_right e]

lemma viaCos (F : Channel.Field A) :
    peelCos F = fun θ x n => (ratio wall K.cos x)⁻¹ • peel (wall) F θ x n := by
  funext θ x n
  by_cases e : x = wall
  · rw [e, cos0, inv_neg, inv_one, neg_smul, one_smul, peel, ite_eq_left rfl, peelCos, ite_eq_left rfl]
  · rw [awayRatio _ e, peelCos, ite_eq_right e]

lemma quotientColor (hf : Color P σ R F) (h : Broad P R r)
    (ha : a ∉ middle P) (hz : a ∈ R.dom → ∀ θ n, F θ a n = 0)
    {g : K → K} (hg : Color P σ R (fun _ x _ => g x)) (zero : g a = 0)
    (he : ∀ x ∈ R.dom, ExactPrice 0 (ratio a g x)) :
    Color P σ R (fun θ x n => (ratio a g x)⁻¹ • peel a F θ x n) :=
  (radialInv h.toReady (g := ratio a g) (peelColor hg h ha (fun _ _ _ => zero)) he).smul
    (peelColor hf h ha hz) h.toReady

lemma costRatio {p : ℝ} (hp : Cost p R.dom F)
    {g : K → K} (he : ∀ x ∈ R.dom, ExactPrice 0 (ratio a g x)) :
    Cost p R.dom (fun θ x n => (ratio a g x)⁻¹ • F θ x n) := by
  intro θ x hx n
  beta_reduce
  zprice [hp θ x hx n, he x hx]

lemma peeling : API.Peeling where
  peel := fun hf h ha => peelColor hf h (ha.elim Center.not_middle Edge.not_middle)
  cost_peel := peelCost
  peelSin := fun hf h hz => by
    rw [viaSin]
    exact quotientColor hf h (center_zero _).not_middle hz (Color.sin _ h.toReady)
      K.sin_zero (sinRatio h.toReady)
  peelCos := fun hf h hz => by
    rw [viaCos]
    exact quotientColor hf h (edge_wall _).not_middle hz (Color.cos _ h.toReady)
      K.cos_pi_div_two (cosRatio h.toReady)
  cost_peelSin := fun hf h hp hz => by
    rw [viaSin]
    exact costRatio (peelCost hf h hp hz) (sinRatio h.toReady)
  cost_peelCos := fun hf h hp hz => by
    rw [viaCos]
    exact costRatio (peelCost hf h hp hz) (cosRatio h.toReady)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Work
