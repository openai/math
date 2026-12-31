module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastFrontEpochConfined
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPINorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APICritical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastActionAPIConePane

/-!
# Players and the cold window shortcut

Tools for using and assembling the slots in the critical estimates.
See ADS Xray (rough, regular, dispersed fields); we are working at
the level of the rescaled inputs, before estimating their interactions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Keep shared context of infrastructure/estimates across internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

/-!
## Cold window shortcut

Where the critical nonlinearity is weak enough, there is no need
to split a field using a front. We can use a trivial splitting
in `Stellar`, allowing a size-one tail.
-/

section
namespace Null
open Front
open Ultra RM Years Micro Action
open scoped FastInstances FastInstances.Normed

variable [Request] [Design] [Scene] {i : HPane}

omit [Request] [Design] [Scene] in
theorem LocalScale.packet_zero [Period] (s : LocalScale) (r : Rake) (L : Set r.Label) :
    s.packet r 0 L = 0 := by
  funext t
  simp [packet]

theorem Dispersed.zero [Pace] [Span] [RakeData] : Dispersed i 0 where
  cross _ _ _ _ _ _ _ := by
    simp only [LocalScale.packet_zero, T_zero]
    exact .zero
  driver _ _ _ _ := by
    refine ⟨0, .of_forall Tpath.zero, ?_, ?_⟩
    · simp only [LocalScale.packet_zero, sub_zero, T_zero]
      exact .zero
    · simp only [deriv_zero, MeasureTheory.lpNorm_zero, mul_zero]
      exact .zero

omit [Request] [Design] [Scene] in
private theorem edit {b : Budget} {u v w : Hy ℝ} (h : u ≲[b] w) (e : Ev (u = v)) :
    v ≲[b] w := by aprice [e, h]

theorem Dispersed.congr [Pace] [Span] [RakeData] {x y : Hy Wave}
    (h : Dispersed i x) (e : Ev (x = y)) : Dispersed i y where
  cross s p hs q δ hd hq :=
    edit (h.cross s p hs q δ hd hq) (e.mono fun he => by rw [he])
  driver s p hs hp := by
    obtain ⟨a, ha, hc, hf⟩ := h.driver s p hs hp
    refine ⟨a, ha, edit hc (e.mono fun he => ?_), hf⟩
    dsimp only
    rw [he]

theorem Acceptable.trivial_zero : Acceptable 0 where
  motif := by
    constructor
    · intro l
      exact .of_forall (by intro; rw [MatOp.ap_zero]; exact .zero)
    · intro l _
      simp only [MatOp.ap_zero]
      exact .zero
  cone := .of_forall (by rw [MatOp.ap_zero]; exact .zero)
  tt := .of_forall (by rw [MatOp.ap_zero]; exact .zero)
  drawable := .of_forall Drawable.zero

theorem Player.trivial_zero [Kit] : Player i 0 where
  toAcceptable := .trivial_zero
  around := by
    intro j _
    simp only [MatOp.ap_zero]
    exact .zero
  bound := by
    simp only [DNorm_zero]
    exact .zero

open scoped Years.TimePrice Front.Epoch.Rates

variable [Pace] [Span] [Kit]

theorem Tested.trivial_zero : Tested i 0 where
  toPlayer := .trivial_zero
  through := ⟨m * P (mark i), by price [], by price [], Confined.zero⟩

theorem Stellar.of_tested [RakeData] {x : Hy RunField} (hx : Tested i x)
    (mirror : Reflected x)
    (width : ∃ p : Hy ℝ, Ev (0 < p) ∧ (p ≺[faint] P (mark i)) ∧ Leak.Bw (N ^ 20) p x) :
    Stellar i x 1 where
  toTested := hx
  mirror := mirror
  width := width
  beta_nonneg := .of_forall zero_le_one
  beta_le := .rfl
  split := by
    refine ⟨0, 0, x, .trivial_zero, .trivial_zero, hx, .zero, ?_, .of_forall (MatOp.ap_zero _),
      .of_forall (by simp)⟩
    simp only [MatOp.ap_zero]
    exact .zero

end Null
end

/-!
## Local pairs

For the early-window argument (ADS Y) we need to decompose fields
of given local size and make normalized tests and inputs out of them.
Here we collect helpers for that.

* `Sized`: around a window with the basic regularity and a size bound.
* `Thin`: time frequencies below the window's envelope.
* Arithmetic (scaling in particular), high pass cutoff.
-/

section
namespace Front.Epoch
open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice Rates

variable [Request] [Design] [Scene] {i : HPane} {a p : Hy ℝ}

/-- Time bandwidth well below the window envelope. -/
def Thin [Pace] [Span] {I : Type} (i : HPane) (x : Hy (CField I)) : Prop :=
  ∃ p : Hy ℝ, Ev (0 < p) ∧ (p ≺[faint] P (mark i)) ∧ TimeConfined p x

namespace Thin

variable [Pace] [Span] {I : Type} {x y : Hy (CField I)}

theorem congr (hx : Thin i x) (e : Ev (x = y)) : Thin i y := by
  obtain ⟨p,hp,lo,h⟩ := hx
  exact ⟨_,hp,lo,Confined.congr h e⟩

theorem zero : Thin (I := I) i 0 :=
  ⟨m * P (mark i), by price [], by price [], Confined.zero⟩

theorem rsmul (hx : Thin i x) (ha : a ≲[coarse] 1) : Thin i (a • x) := by
  obtain ⟨p,hp,lo,h⟩ := hx
  exact ⟨_,hp,lo,Confined.rsmul h ha⟩

theorem add (hx : Thin i x) (hy : Thin i y) : Thin i (x + y) := by
  obtain ⟨p,hp,lo,h⟩ := hx
  obtain ⟨q,hq,lq,k⟩ := hy
  exact ⟨max p q, by aprice [hp,hq], by aprice [lo,lq],
    (Confined.mono h (.of_forall (le_max_left ..))).add
    (Confined.mono k (.of_forall (le_max_right ..)))⟩

theorem neg (hx : Thin i x) : Thin i (-x) := by
  obtain ⟨p,hp,lo,h⟩ := hx
  exact ⟨_,hp,lo,Confined.neg h⟩

theorem sub (hx : Thin i x) (hy : Thin i y) : Thin i (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem of_freq (hp : Ev (0 < p)) (lo : p ≺[faint] P (mark i)) (h : Confined lam p x) :
    Thin i x := ⟨_,hp,lo,h.time⟩

theorem of_bw [Leak.BandAPI] [Fintype I] {l : Hy ℝ} (bw : Leak.Bw l p x)
    (hp : Ev (0 < p)) (lo : p ≺[faint] P (mark i)) : Thin i x := by
  let q : Hy ℝ := Real.sqrt (p * P (mark i))
  have hq : Ev (0 < q) := by unfold q; price [hp]
  exact ⟨q,hq, by unfold q; price [hp,lo],
    bw.timeConfined (by unfold q; price [hp,lo]) hq⟩

end Thin

/-- A local slot at scale `L`. -/
structure Sized [Kit] (i : HPane) (x : Hy RunField) (L : Hy ℝ) : Prop
    extends Acceptable x where
  around : Around x i
  bound : DNorm x ≲[faint] L

attribute [scoped price_rule DNorm] DNorm_nonneg

variable {x y : Hy RunField} {L₁ L₂ : Hy ℝ}

section
variable [Kit]

theorem Sized.mono (hx : Sized i x L₁) (h : L₁ ≲[faint] L₂) : Sized i x L₂ :=
  ⟨hx.toAcceptable, hx.around, hx.bound.trans h⟩

theorem Sized.zero : Sized i 0 L₁ :=
  ⟨.trivial_zero, (Player.trivial_zero (i := i)).around, by simp only [DNorm_zero]; exact .zero⟩

theorem Sized.player (hx : Sized i x 1) : Player i x :=
  ⟨hx.toAcceptable, hx.around, hx.bound⟩

theorem Sized.of_player (hx : Player i x) : Sized i x 1 :=
  ⟨hx.toAcceptable, hx.around, hx.bound⟩

theorem Sized.tested [Pace] [Span] (hx : Sized i x 1) (h : Thin i x) : Tested i x :=
  ⟨hx.player, h⟩

theorem Sized.wave (hx : Sized i x L₁) :
    X opPath (wavePart x) ≲[faint] L₁ := by
  have h : Ev (0 ≤ X opPath (wavePart x) ∧ X opPath (wavePart x) ≤ DNorm x) :=
    .of_forall ⟨Xr_nonneg .., X_le_DNorm x⟩
  aprice [hx.bound,h]

theorem Sized.ball (hx : Sized i x L₁) : OBall faint 1 x L₁ :=
  (RBall.of_ball (hx.drawable.mono fun h => h.l2)).trans hx.bound

end

variable [RoughAPI]

theorem acceptable_add (hx : Acceptable x) (hy : Acceptable y) :
    Acceptable (x + y) where
  motif := hx.motif.add hy.motif
  cone := (hx.cone.and hy.cone).mono fun h => by rw [map_add]; exact h.1.add h.2
  tt := (hx.tt.and hy.tt).mono fun h => by rw [map_add]; exact h.1.add h.2
  drawable := (hx.drawable.and hy.drawable).mono fun h => h.1.add h.2

theorem acceptable_rsmul (hx : Acceptable x) (ha : a ≲[coarse] 1) :
    Acceptable (a • x) where
  motif := by simpa only [one_mul] using hx.motif.rsmul ha
  cone := hx.cone.mono fun h => by rw [LinearMap.map_smul_of_tower]; exact h.rsmul a
  tt := hx.tt.mono fun h => by rw [LinearMap.map_smul_of_tower]; exact h.rsmul a
  drawable := hx.drawable.mono fun h => h.rsmul _

theorem acceptable_neg (hx : Acceptable x) : Acceptable (-x) := by
  simpa using acceptable_rsmul (a := -1) hx (by aprice [])

theorem acceptable_sub (hx : Acceptable x) (hy : Acceptable y) :
    Acceptable (x - y) := by
  simpa only [sub_eq_add_neg] using acceptable_add hx (acceptable_neg hy)

theorem acceptable_congr (hx : Acceptable x) (e : Ev (x = y)) :
    Acceptable y where
  motif := hx.motif.congr e
  cone := (hx.cone.and e).mono fun h => h.2 ▸ h.1
  tt := (hx.tt.and e).mono fun h => h.2 ▸ h.1
  drawable := (hx.drawable.and e).mono fun h => h.2 ▸ h.1

variable [GalaxyAPI]

namespace Sized

variable [Kit]

theorem congr (hx : Sized i x L₁) (e : Ev (x = y)) : Sized i y L₁ where
  toAcceptable := acceptable_congr hx.toAcceptable e
  around := hx.around.congr e
  bound := by
    have h : Ev (DNorm x = DNorm y) := e.mono fun h => congrArg _ h
    aprice [h,hx.bound]

theorem rsmul (hx : Sized i x L₁) (ha : a ≲[coarse] 1) :
    Sized i (a • x) (a * L₁) where
  toAcceptable := acceptable_rsmul hx.toAcceptable ha
  around := by
    have s : ‖(a : ℂ)‖ ≲[coarse] 1 := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
      aprice [ha]
    simpa only [Complex.coe_smul] using hx.around.smul s
  bound := by
    simp only [DNorm_rsmul]
    aprice [hx.bound]

theorem unit (hx : Sized i x L₁) (lo : 1 ≲[coarse] L₁) :
    Sized i (L₁⁻¹ • x) 1 :=
  (hx.rsmul (by aprice [lo])).mono (by aprice [])

theorem native (hx : Sized i x L₁) (pos : Ev (0 < L₁)) (poly : L₁ ≐[coarse] 1) :
    Native i x L₁ :=
  ⟨pos, poly, (hx.unit (by aprice [poly])).player⟩

theorem neg (hx : Sized i x L₁) : Sized i (-x) L₁ := by
  simpa only [neg_one_smul] using (hx.rsmul (a := -1) (by aprice [])).mono (by aprice [])

theorem add (hx : Sized i x L₁) (hy : Sized i y L₁) : Sized i (x + y) L₁ where
  toAcceptable := acceptable_add hx.toAcceptable hy.toAcceptable
  around := hx.around.add hy.around
  bound := by
    have le : Ev (DNorm (x + y) ≤ DNorm x + DNorm y) :=
      (hx.drawable.and hy.drawable).mono fun h => DNorm_add_le h.1 h.2
    price [le,hx.bound,hy.bound]

theorem sub (hx : Sized i x L₁) (hy : Sized i y L₁) : Sized i (x - y) L₁ := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem refine (hx : Sized i x L₁) (h : DNorm x ≲[faint] L₂) : Sized i x L₂ :=
  ⟨hx.toAcceptable, hx.around, h⟩

end Sized

variable [JointAPI] [ConAPI]

theorem acceptable (hm : Motif 8 x) (hc : Ev (InCone 0.3 (wavePart x)))
    (ht : Ev (IsTT (wavePart x))) :
    Acceptable x where
  motif := hm
  cone := hc
  tt := ht
  drawable := by
    have hf : Ev (Fits (temp 1) x) := by
      simpa only [Nat.cast_one] using (hm.lower (show 1 ≤ 8 by decide)).temp.fits
    exact (hc.and hf).mono fun h => .of_cone (by norm_num) h.1 h.2

variable [BrightSky]

theorem sized_wide [Kit] [BaseAPI] [SplitAPI] (i : HPane) {w : ℝ}
    (hw : w ≤ 0.2) (hm : Motif 8 x) (hc : Ev (InCone w (wavePart x)))
    (ht : Ev (IsTT (wavePart x)))
    (h : DNorm (Wide i x) ≲[faint] L₁) :
    Sized i (Wide i x) L₁ where
  toAcceptable := acceptable
    (hm.rough₁ ((smooth_Wide _ i).rough.tt le_rfl))
    (hc.mono fun c => by rw [sumLeft_Wide]; exact (c.map_Wide _).mono (by linarith))
    (ht.mono fun t => by rw [sumLeft_Wide]; exact t.map_Wide _)
  around := around_Wide i hm.ball
  bound := h

variable [SpectralAPI] [FlashGate]

theorem acceptable_high (hx : Acceptable x) (hp : Ev (1 ≤ p)) :
    Acceptable (hicut p x) :=
  acceptable (hx.motif.rough₁ (by
    classical
    exact ((principal_hicut (by aprice [hp])).smooth.rough.tt le_rfl).mono_budget (Budget.base_le _)))
    (hx.cone.mono fun h => by rw [sumLeft_hicut]; exact h.map_hicut _)
    (hx.tt.mono fun h => by rw [sumLeft_hicut]; exact h.map_hicut _)

theorem deep_hicut {I : Type} [Fintype I] (hp : Ev (1 ≤ p)) :
    Deep (hicut (I := I) p) :=
  deep_lam_high _ (by aprice [hp]) (by aprice [hp])

theorem Sized.high [Kit] [GraphAPI] (hx : Sized i x L₁) (hp : Ev (1 ≤ p)) :
    Sized i (hicut p x) L₁ where
  toAcceptable := acceptable_high hx.toAcceptable hp
  around := hx.around.op (deep_hicut hp) (RBd.of_ball (.of_forall (mbd_hicut ..))) hx.motif.ball
  bound := by
    have h := DNorm_hicut (show Ev (0 < p) by aprice [hp]) hx.drawable
    aprice [h,hx.bound]

theorem low_band {I : Type} (hp : Ev (1 ≤ p)) (z : Hy (CField I)) :
    Confined lam (2*p) (z - hicut p z) := by
  refine .of_supp (hp.mono fun h j hj => ?_)
  rw [Pi.sub_apply, hicut_one (by linarith) z hj.le, sub_self]

end Front.Epoch
end

/-!
## Pure slots

Pairs with only one nonzero component, for combining and splitting the
two equations.
-/

namespace Front.Epoch
open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice Rates

abbrev waveIn := wavePart†
abbrev ellIn := ellPart†

theorem pair_ext {x y : RunField} (hw : wavePart x = wavePart y) (he : ellPart x = ellPart y) :
    x = y := sum_ext hw he

theorem split_pair (x : RunField) : waveIn (wavePart x) + ellIn (ellPart x) = x :=
  sumPair_parts x

theorem wave_waveIn (x) : wavePart (waveIn x) = x := sumLeft_sumLeft x

theorem ell_waveIn (x) : ellPart (waveIn x) = 0 := sumRight_sumLeft x

theorem wave_ellIn (x) : wavePart (ellIn x) = 0 := sumLeft_sumRight x

theorem ell_ellIn (x) : ellPart (ellIn x) = x := sumRight_sumRight x

section
variable [Period] [KitPt]

theorem DNorm_waveIn (x) : DNorm (waveIn x) = X opPath x := by
  rw [DNorm, wave_waveIn, ell_waveIn, wnorm_zero, add_zero]

theorem DNorm_ellIn (x) : DNorm (ellIn x) = wnorm 1 x := by
  rw [DNorm, wave_ellIn, ell_ellIn, X, Xr_zero, zero_add]

end

theorem aligned_waveIn [AlignedAPI] [Period] {w : ℝ} {x}
    (hc : InCone w x) (ht : IsTT x)
    (hm : reflectWave .wall x = x) (hr : cbar x = x) :
    Aligned w (waveIn x) where
  cone := by rwa [wave_waveIn]
  tt := by rwa [wave_waveIn]
  mirror := by
    rw [reflectRun_ap,wave_waveIn,ell_waveIn,hm,map_zero,sumPair,map_zero,add_zero]
  real := by
    exact pair_ext (by rwa [sumLeft_cbar, wave_waveIn])
      (by rw [sumRight_cbar, ell_waveIn,map_zero])

theorem Wide_waveIn [SplitAPI] [Request] [Design] [Moment] (i) (x) :
    Wide i (waveIn x) = waveIn (Wide i x) := by
  apply pair_ext
  · rw [sumLeft_Wide,wave_waveIn,wave_waveIn]
  · rw [sumRight_Wide,ell_waveIn,ell_waveIn,map_zero]

variable [Request] [Design] [Scene]
  [RoughAPI] [GalaxyAPI] [BrightSky] [ConAPI]

/-- Operator properties for passing between slots. -/
structure Pass {I J : Type} (T : Hy (COp I J)) : Prop where
  rough : Rough coarse 1 0 .T .T T
  deep : Deep T

namespace Pass

variable {I J : Type} [Fintype I] [Fintype J] {T : Hy (COp I J)}
  {i : HPane} {k : ℕ} {x y : Hy (CField I)}

theorem smooth (hs : Smooth .base 1 0 T) (hd : Deep T) : Pass T :=
  ⟨(hs.rough.tt le_rfl).mono_budget (Budget.base_le _), hd⟩

theorem motif (h : Pass T) (hx : Motif k x) : Motif k (T x) :=
  hx.rough₁ h.rough

theorem omb (h : Pass T) : OMB coarse 1 1 T 1 := by
  simpa using h.rough.shift.bound 0

theorem dag (h : Pass T) : Pass (T†) :=
  ⟨h.rough.dag, h.deep.dag (h.rough.shift.bound 0).maps⟩

theorem around (h : Pass T) (hx : Motif k x) (ha : Around x i) : Around (T x) i :=
  ha.op h.deep h.omb hx.ball

theorem near (h : Pass T) (hx : Motif k x) (ha : RM.Near x i) : RM.Near (T x) i :=
  ha.op h.deep h.omb hx.ball

theorem agree (h : Pass T) (hx : Motif k x) (hy : Motif k y) (ha : Agree x y i) :
    Agree (T x) (T y) i :=
  ha.op h.deep h.omb (hx.ball.sub hy.ball)

end Pass

variable [SplitAPI] [SplitDeepAPI]

theorem wave_pass : Pass wavePart := .smooth smooth_sumLeft deep_sumLeft

theorem waveIn_pass : Pass waveIn := wave_pass.dag

theorem ell_pass : Pass ellPart := .smooth smooth_sumRight deep_sumRight

theorem ellIn_pass : Pass ellIn := ell_pass.dag

variable [JointAPI] [Kit] {i : HPane} {L₁ : Hy ℝ} {x : Hy RunField}

theorem wave_sized {z : Hy Wave}
    (hm : Motif 8 z) (hc : Ev (InCone 0.3 z)) (ht : Ev (IsTT z))
    (ha : Around z i) (hb : X opPath z ≲[faint] L₁) :
    Sized i (waveIn z) L₁ where
  toAcceptable := acceptable (waveIn_pass.motif hm)
    (hc.mono fun h => by rwa [wave_waveIn])
    (ht.mono fun h => by rwa [wave_waveIn])
  around := waveIn_pass.around hm ha
  bound := by simp only [DNorm_waveIn]; exact hb

theorem ell_sized {z : Hy (CField EllIx)}
    (hm : Motif 8 z) (ha : Around z i) (hb : wnorm 1 z ≲[faint] L₁) :
    Sized i (ellIn z) L₁ where
  toAcceptable := acceptable (ellIn_pass.motif hm)
    (.of_forall (by intro; rw [wave_ellIn]; exact .zero))
    (.of_forall (by intro; rw [wave_ellIn]; exact .zero))
  around := ellIn_pass.around hm ha
  bound := by simp only [DNorm_ellIn]; exact hb

theorem Sized.only_wave (hx : Sized i x L₁) :
    Sized i (waveIn (wavePart x)) L₁ :=
  wave_sized (wave_pass.motif hx.motif) hx.cone hx.tt
    (wave_pass.around hx.motif hx.around) hx.wave

theorem Sized.only_ell (hx : Sized i x L₁) :
    Sized i (ellIn (ellPart x)) L₁ :=
  (hx.sub hx.only_wave).congr (.of_forall (sub_eq_of_eq_add' (split_pair x).symm))

end Front.Epoch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
