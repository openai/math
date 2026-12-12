module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ArcWidth
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ArcFiltration

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Formal arcs along coordinate axes
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

open FormalFlags

open scoped Classical in
abbrev shoot {n : FI} (Y : HodgeEstimate n.α) (i : Y.ι) (ζ : ℂ) : Y.ι → ℂ :=
  Pi.single i ζ

section
variable [M : World] {n : Ix}

abbrev ray (Y : EstimateFamily n) (i : Ax Y) (z : ★ℂ) : Y.Slope := ☆(shoot Y i z)

variable [Arith M] [AutWorld M] [Finite n.E] {Y : EstimateFamily n} [Finite (Ax Y)]
    {S : Scale} {y} (r : CompatibleFrame Y S y)

def CompatibleFrame.tread (i : Ax Y) (c : S.K) :=
  (r.frameFamily.arcFrame (Pi.single i c)).weave

end

lemma ray_pin : ∀ᵂ M, ∀ {n : Ix} {Y : EstimateFamily n} (i : Ax Y) {S : Scale} (c : S.K) (j : Y.Axis),
    Y.valAt (ray Y i c) j ∈ S.K := by
  eventually M =>
  intro n Y i S c j
  have h : Y.valAt (ray Y i c) j = 0 ∨ Y.valAt (ray Y i c) j = c := by
    transfer; classical unfold shoot; rw [Pi.single_apply]; split_ifs <;> simp
  rcases h with h|h
  · rw [h]; exact S.K.zero_mem
  · rw [h]; exact c.prop

private lemma ray_dir : ∀ᵂ M, ∀ [AutWorld M] {n : Ix} {Y : EstimateFamily n} (i : Ax Y)
    {S : Scale} (c : S.K) (p : S.Pick),
    Y.direction S p (ray Y i c) = ray Y i (S.twist p c) := by
  eventually M =>
  intro _ n Y i S c p
  change _ = ray Y i (p.map c)
  transfer
  classical
  ext j
  simp only [Function.comp_apply, shoot, Pi.single_apply]
  split_ifs <;> simp

private lemma ray_leg : ∀ᵂ M, ∀ [AutWorld M] {n : Ix} {Y : EstimateFamily n} (i : Ax Y)
    {S : Scale} (c : S.K) (p : S.Pick) (y : Y.Mark) (u : Y.Step),
    Y.Admitted S p y u → ∀ z : ★ℂ,
    Y.straight (Y.landing u) (ray Y i (S.twist p c)) z → ∀ j,
      loc Y (Y.visit (Y.landing u) (ray Y i (S.twist p c)) z) j =
        p.map (loc Y y j) + z * S.twist p ((Pi.single i c : Ax Y → S.K) j) := by
  eventually M =>
  intro _ n Y i S c p y u hu z hz j
  have h := hu.right
  have e : readSlope Y (ray Y i (S.twist p c)) j =
      S.twist p ((Pi.single i c : Ax Y → S.K) j) := by
    rw [Pi.single_apply]
    split_ifs with hji
    · subst j; transfer; classical exact Pi.single_eq_same _ _
    · rw [_root_.map_zero]
      transfer [hji]
      classical exact Pi.single_eq_of_ne hji _
  rw [← e]
  transfer [hz,h]
  unfold HodgeEstimate.Straight at hz
  rw [hz,Pi.add_apply,← h.1]
  exact congrArg (· + _) ((u.spec _).symm.trans (DFunLike.congr_fun h.2 _))

private lemma ray_form : ∀ᵂ M, ∀ {n : Ix} (Y : EstimateFamily n) (i : Ax Y) (ζ : ★ℂ) (y : Y.Mark),
    Y.form y (ray Y i ζ) = ζ • formAt Y i y := by
  eventually M =>
  intro n Y i ζ y
  ext a b
  simp only [EstimateFamily.form, formAt, Matrix.smul_apply, asMat, of_apply, smul_eq_mul]
  transfer
  have e : Y.form y (shoot Y i ζ) = ζ • connectionEntry Y y i := by
    classical
    simp [HodgeEstimate.form, shoot, Pi.single_apply, ite_smul]
    rfl
  rw [e]
  rfl

lemma CompatibleFrame.cue : ∀ᵂ M,
    ∀ [AutWorld M] {n : Ix} [Finite n.E] {Y : EstimateFamily n} [Finite (Ax Y)] {S : Scale}
    {y} (r : CompatibleFrame Y S y) (i : Ax Y) (c : S.K) {d} {u},
    Y.Cert S d y u → Y.ArcInput S u (ray Y i c) (r.tread i c) := by
  eventually M =>
  intro _ n _ Y _ S y r i c d u h
  let W := r.frameFamily.arcFrame (Pi.single i c)
  change Y.ArcInput _ _ _ W.weave
  have w := ‡CompatibleFrame.wide r
  refine ⟨‡ray_pin i c,r.labels,W.ready,W.griff w none,fun p => ?_⟩
  rw [‡ray_dir]
  let σ := S.twist p
  have hs : σ ∈ r.arcCoordinates.picks := Or.inr ⟨p,rfl⟩
  let a := ray Y i (σ c)
  let x := Y.landing (u p)
  let f (z : {z // Y.straight x a z}) : r.arcCoordinates.ArcPoint (Pi.single i c) σ :=
    ⟨z.val,Y.visit x a z.val, fun j => by
      have l := ‡ray_leg i c p y (u p) (h.admits p) z.val z.prop j
      rw [r.here] at l; exact l⟩
  constructor
  · intro b d
    have e : W.weave.ω = PowerSeries.C c • W.ω i := by
      simp [FrameFamily.ArcFrame.weave, Pi.single_apply, apply_ite PowerSeries.C, ite_smul]
    rw [e]
    have t := ‡ray_form Y i (σ c)
    change SpecializesOn σ _ _ (fun z => Y.form (Y.visit x a z) (ray Y i (σ c)) b d)
    simp_rw [t]
    exact (((r.ω_color i).expand w (W.ω_yarn i) σ hs).smul (RationalSpecialization.constant c)).pull f b d
  · intro b d
    exact (r.g_color.expand w W.g_yarn σ hs).pull f b d
