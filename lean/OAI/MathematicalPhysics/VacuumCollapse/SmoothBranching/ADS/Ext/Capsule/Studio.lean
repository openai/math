module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Capsule.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.OAverageSync

/-!
# Studio ether and dilation

To support replay for the aperture theorem (`O.Capsule.Film`),
we construct the algebra of angular backgrounds in the
replay chamber. We also prepare the dilation law for the new
averaging steps in that chamber.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Capsule

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set ZoomCalc DSL Lucid Pen Score
open Avg (Port)
open Raw (PriceOn)
open OpticK (Phase)

section
variable [Zoom]
variable {s : Staff} {t : Tune} {σ β ρ : Type}

section
/-! ## Regularized inverse

Extend the inverse of height off the large chamber. Need
some global width, not necessarily respecting the cost of
the averaging steps! We'll keep much better holomorphy in
the chamber.

We can use a regularizing imaginary part because the extended
inverse is just for the optical ether construction.
-/

private def guardHeight (r : ℝ) (x : K) : KC := KC.mk x (mon r * radialCutZ r x)

private theorem guardHeight_low (r : ℝ) (x : K) : Low r (guardHeight r x) := by
  intro h
  have hre := h.re
  have him := h.im
  rw [guardHeight, KC.mk_re] at hre
  rw [guardHeight, KC.mk_im, radialCutZ_one hre, mul_one] at him
  exact (ExactPrice.mon r).low him

variable [ArcTheory]

private theorem guarded [ElemTheory] (r : ℝ) :
    UniformZ r (fun x => (guardHeight r x)⁻¹) where
  lifts := by
    have l : Lifts (guardHeight r) :=
      LiftsOn.id.mk ((LiftsOn.const _).mul (lifts_radialCutZ _))
    exact l.inv fun x _ => (guardHeight_low r x).ne_zero
  hol x := by
    have h : Hol (guardHeight r) (disc r x) :=
      fun _ arc path => arc.mk ((Arc.const _).mul (hol_radialCutZ r x arc path))
    obtain ⟨p, hp⟩ := exists_exact (guardHeight_low r x).ne_zero
    have le : p ≤ r := hp.price.le (guardHeight_low r x)
    have price (y) (hy : y ∈ disc r x) : Price p (guardHeight r y) := by
      have px := hp.price.re
      rw [guardHeight, KC.mk_re] at px
      refine Price.mk ?_ (((Price.mon r).mul (price_radialCutZ r y)).mono (by rwa [add_zero]))
      exact sub_add_cancel y x ▸ ((mem_disc.mp hy).price.mono le).add px
    refine h.inv (p := p) (fun y hy => ?_)
    have z := hp.add (mem_disc.mp (h.mapsTo_disc price hy))
    rwa [add_sub_cancel] at z

theorem extension [ElemTheory] {S : Focus.Studio} {F : Film s t σ β ρ} {δ}
    (valid : S.Valid F.key F.p F.ct δ) :
    ∃ I : OH,
      (∀ z ∈ S.Ω, I z = ((S.height z)⁻¹ : K)) ∧
      (∀ h, Hol I (S.stratum h)) ∧
      (∃ v, UniformZ v I) := by
  obtain ⟨r, gt⟩ := exists_gt (F.key.w 10000)
  let I : OH := fun z => (guardHeight r (S.height z))⁻¹
  have eq (z) (hz : z ∈ S.Ω) : I z = ((S.height z)⁻¹ : K) := by
    have cut : radialCutZ r (S.height z) = 0 := by
      by_contra ne
      exact valid.low z hz ((radialCutZ_support ne).high gt)
    unfold I
    rw [KC.ofK_inv, guardHeight, cut, mul_zero]
    congr 1
    ext <;> simp only [KC.mk_re, KC.ofK_re, KC.mk_im, KC.ofK_im]
  refine ⟨I, eq, ?_, ?_⟩
  · intro h
    have hol : Hol S.height (S.stratum h) := valid.hol.mono fun _ hz => hz.1
    have inv := hol.inv (fun _ hz => hz.2)
    intro z arc path
    exact (inv arc path).ofK.congr fun _ ht => (eq _ (path ht).1).symm

  · obtain ⟨p, bound⟩ := valid.bounded
    obtain ⟨w, h⟩ := valid.uniform
    let v := max w (r - p + w)
    have map (z) : MapsTo S.height (disc v z) (disc r (S.height z)) := by
      intro x hx
      have k := (h.hol z).high_sub_disc (fun y _ => bound y)
        (disc_anti (le_max_left ..) hx) mem_disc_self (mem_disc.mp hx)
      exact k.mono (by linarith only [show r - p + w ≤ v from le_max_right ..])
    exact ⟨v, (guarded r).lifts.comp h.lifts (mapsTo_univ ..), fun z =>
      ((guarded r).hol _).comp ((h.hol z).mono (disc_anti (le_max_left ..))) (map z)⟩

/-! ## Ether -/

def ether (S : Focus.Studio) (v : ℝ) : Ether β ρ :=
  fun c => ∃ f : OH, UniformZ v f ∧ (∀ h, Hol f (S.stratum h)) ∧
    c = fun _ z => f z.2

variable [TransferTheory] [FilterTheory]

theorem fluid {S : Focus.Studio} (wide : ∀ h, WideZ (S.stratum h))
    (v : ℝ) : (ether (β := β) (ρ := ρ) S v).Fluid := by
  have deriv {c} (hc : ether (β := β) (ρ := ρ) S v c) (u : Phase 4) :
      ether S v (fun b z => difZ (Backdrop.slice c (b, z.1)) z.2 u) := by
    obtain ⟨f, hf, hol, rfl⟩ := hc
    refine ⟨fun z => difZ f z u, ⟨?_, ?_⟩,
      fun h => (hol h).hol_difZ_const (wide h) u, rfl⟩
    · exact (hf.lifts.difZ_local (fun _ _ => ⟨subset_univ _, hf.hol _⟩)).comp
        (f := fun z : Phase 4 => (z, u))
        (LiftsOn.id.pair (LiftsOn.const u)) (fun _ _ => ⟨trivial, trivial⟩)
    · exact fun z => (hf.hol z).hol_difZ_const ⟨_, fun _ => disc_subset⟩ _

  constructor
  · exact ⟨fun _ => 1, ⟨.const 1, fun _ => .const 1⟩, fun _ => .const 1, rfl⟩
  · intro i
    have hol {U : Port} : Hol (fun z : Phase 4 => (z.2 i : KC)) U :=
      fun _ arc _ => (arc.snd.apply i).ofK
    exact ⟨_, ⟨(LiftsOn.id.snd.apply i).ofK, fun _ => hol⟩, fun _ => hol, rfl⟩
  · rintro _ _ ⟨f, hf, hol, rfl⟩ ⟨g, hg, hol', rfl⟩
    exact ⟨f * g, ⟨hf.lifts.mul hg.lifts, fun _ => (hf.hol _).mul (hg.hol _)⟩,
      fun _ => (hol _).mul (hol' _), rfl⟩
  · exact fun hc j => deriv hc (Pi.single j 1, 0)
  · exact fun hc j => deriv hc (0, Pi.single j 1)
  · refine ⟨v, ?_⟩
    rintro _ ⟨f, hf, _, rfl⟩ _
    exact ⟨hf.lifts.comp LiftsOn.id.snd (mapsTo_univ ..),
      fun _ => (hf.hol _).comp Hol.id.snd (fun _ hz => (mem_disc.mp hz).snd)⟩

theorem Film.Play.room [ElemTheory] [FocusTheory]
    {F : Film s t σ β ρ} (h : F.Play)
    {e : Bool} {x : K4} {z : K} {a : Coord K} {d : K4}
    {δ} (pos : 0 < δ) (le : δ ≤ F.key.w 0) :
    let f := (F.p.stave.wing e).poseFrame F.p.nom d z a
    (F.p.stave.wing e).Places e F.ct x z a → z ∈ F.r.band (1 / 10) (9 / 10) →
    f.Test F.r.b → ∃ R, R.δ = δ ∧ F.Open R ∧ F.Access R x f := by
  intro f place band test
  obtain ⟨laws, scale, S, valid, entry⟩ :=
    FocusTheory.studio h.illum h.wide place band test pos le
  obtain ⟨I, inverse, hol, v, uniform⟩ := extension valid
  refine ⟨⟨S, ether S v, I, δ⟩, rfl,
    ⟨pos, le.trans ((F.key.mono (by decide)).trans h.width),
      valid, fluid (fun _ => ⟨_, valid.wide_stratum _⟩) _, ?_,
      ⟨_, uniform, hol, rfl⟩, inverse⟩, laws, scale, entry⟩
  rintro _ ⟨_, _, k, rfl⟩ _ p
  exact k p

end

/-! ## Dilation

The shutter and trace matrix use no momentum here. Under momentum
scaling the angular factor, being the reciprocal of height
in the studio, transforms with inverse weight there. Thus we
have device matching on the open set where both calculations
are valid. The rotation theory for a single axis ensures we
retain homogeneity in replaying an axis.
-/

open Rotate

namespace Film

variable {F : Film s t σ β ρ} {R : Room β ρ} {c : K}

def Room.range (R : Room β ρ) (c : K) : Port :=
  {z | z ∈ R.S.Ω ∧ (z.1, c • z.2) ∈ R.S.Ω}

theorem lift_id (c : K) (z : Phase 4) :
    Map.ident.lift c z = (z.1, c • z.2) := by
  rw [Map.lift, Map.iso_ident, Iso.pos_ident, Iso.m_ident, Matrix.one_mulVec]

theorem Open.scale (r : F.Open R) {z} (hz : z ∈ R.range c) :
    R.I (z.1, c • z.2) = (c : KC)⁻¹ * R.I z := by
  rw [r.inverse _ hz.2, r.inverse _ hz.1, r.valid.scale hz.1 hz.2,
    mul_inv, KC.ofK_mul, KC.ofK_inv]

variable {i : Type} [Finite i]

omit [Finite i] in
theorem Open.weight (r : F.Open R) {z} (hz : z ∈ R.range c) (f : Focus i) (k) :
    f.weight R.iris k (z.1, c • z.2) = (c : KC)⁻¹ * f.weight R.iris k z := by
  unfold Focus.weight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change R.I _ * _ = _
  rw [r.scale hz, mul_assoc]
  rfl

theorem Open.device (r : F.Open R) (hc : c ≠ 0) (f : Focus i) (kind) :
    let guard := f.watch R.iris R.S.Ω
    let d := f.dev F.p kind R.iris
    DeviceMatch .ident (R.range c) c false R.S.Ω R.S.Ω guard guard d d := by
  intro _ _
  constructor
  · intro z _
    rw [Map.scalar_ident]
    rfl
  · intro z _
    rw [Map.mat_ident, lift_id]
    change Matrix.of (fun j k => F.p.traceM kind j k _) =
      Matrix.of (fun j k => F.p.traceM kind j k _)
    unfold Snap.traceM
    split <;> rfl
  · intro u v _ _ h θ θ' mirror z hz
    change θ' = θ at mirror
    rw [mirror, lift_id, pow_one, Map.scalar_ident, KC.smul_def]
    change Scope.paint _ v _ = (c : KC) • Scope.paint (f.weight R.iris) u (θ, z)
    rw [Scope.paint_apply, Scope.paint_apply, ← synthZ_smul]
    have eq : (fun t => v (t, z.1, c • z.2)) = fun t => (c : KC) ^ 2 • u (t, z) := by
      funext t
      have := h (θ := t) (θ' := t) rfl hz
      rwa [lift_id, Map.scalar_ident, KC.smul_def, KC.ofK_pow] at this

    refine congrArg (fun f : Clock i → KC => synthZ f θ) (funext fun k => ?_)
    have mode : Clock.mode v k (z.1, c • z.2) = (c : KC) ^ 2 * Clock.mode u k z := by
      rw [Clock.mode, eq]
      exact fourierCoeffZ_smul _ (fun t => u (t, z)) _
    have ne : (c : KC) ≠ 0 := mt (KC.ofK_eq_zero _).mp hc
    rw [mode, r.weight hz, smul_eq_mul, mul_mul_mul_comm, pow_two,
      ← mul_assoc (c : KC)⁻¹, inv_mul_cancel₀ ne, one_mul]

theorem Open.domain (r : F.Open R) (hc : c ≠ 0) :
    PhaseDomain .ident (R.range c) c R.S.Ω R.S.Ω where
  ne_zero := hc
  sub _ hz := hz.1
  mapsTo _ hz := by rw [lift_id]; exact hz.2
  near := by
    intro z hz
    let w := F.key.w 500000
    have wide : Avg.Wide w R.S.Ω := r.valid.wide
    obtain ⟨p, hp⟩ := exists_exact hc
    refine ⟨max w (w - p), fun y hy => ?_⟩
    have small : High w (y - z) := (mem_disc.mp hy).mono (le_max_left ..)
    refine ⟨wide _ hz.1 small, wide _ hz.2 (High.pair small.fst ?_)⟩
    have := hp.price.smul_high ((mem_disc.mp hy).snd.mono (le_max_right ..))
    rw [add_sub_cancel] at this
    change High w (c • _ - c • _)
    rw [← smul_sub]
    exact this

theorem Open.covariant [PhaseTheory] [Finite σ] (r : F.Open R) :
    F.Covariant R := by
  intro i _ f kind H session ray n hn x p c hc hz hz'
  unfold Aperture at session
  have cover : Coverage (Equiv.refl σ) F.τ.D F.τ.D F.τ.D :=
    ⟨session.down, Subset.rfl, fun _ h => h⟩
  have agree : InSync (Equiv.refl σ) F.τ.D
      (WaveMatch .ident (R.range c) c (Mirror false) 2) H H := by
    intro n hn θ θ' h z hz
    change θ' = θ at h
    rw [h, Map.scalar_ident, lift_id]
    exact ray n hn θ z.1 z.2 c hc hz.1 hz.2
  have synced := (PhaseTheory.sync session session cover (r.domain hc)
      (r.device hc f kind) agree).2
  have k := synced hn (show (x, p) ∈ R.range c from ⟨hz, hz'⟩)
  rw [lift_id, Map.scalar_ident] at k
  exact k

end Film

end

theorem makeTheory [Score.Theory] [PriceTheory] [Avg.SolverTheory]
    [Rotate.PhaseTheory] [LucidTheory] [ScopeTheory] [FocusTheory]
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] :
    Theory where
  wide h := by
    intro _ _ _ _ _ _ place band test n hn hn0
    refine h.angular (fun δ pos le => ?_) hn hn0
    obtain ⟨R, rfl, r, a⟩ := h.room pos le place band test
    exact ⟨R, rfl, r, a, r.covariant⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Capsule.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Capsule
