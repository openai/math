module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroScaled
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Scaled norms in V.D10

`C` and `H` measure the cylinder jets and Sobolev norms at frequency `N`,
arbitrary standard orders. All estimates here allow subpower losses.
In particular we localize the tame estimate from `Micro.Scaled`; this is
important since only *some* of the derivatives in an application may be
bounded pointwise.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Render Micro
open scoped Matrix.Norms.Elementwise Render.ModuleShortcut
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open Filter
open scoped Topology ContDiff

local notation "N" => Freq.N

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [Freq]

abbrev C (k : ℕ) (A : Hy ℝ) (f : Hy (V 4 → E)) :=
  f ≲g[subpow, scC N k] A

abbrev H (k : ℕ) (A : Hy ℝ) (f : Hy (V 4 → E)) :=
  f ≲g[subpow, scH N k] A

variable {k i j : ℕ} {A B D : Hy ℝ} {f f' : Hy (V 4 → E)} {g : Hy (V 4 → F)}

theorem wide : Ev (1 ≤ N) :=
  Freq.huge.one_lt.mono fun h => h.le

namespace C

theorem trans (hf : C k A f) (h : A ≲ₛ B) : C k B f :=
  GBound.trans hf h

theorem congr (hf : C k A f) (h : Ev (f = f')) : C k A f' :=
  GBound.congr hf h

theorem zero : C (E := E) k A 0 :=
  scC_evValid.zero

theorem add (hf : C k A f) (hg : C k A f') : C k A (f + f') :=
  scC_evValid.add hf hg

theorem sub (hf : C k A f) (hg : C k A f') : C k A (f - f') :=
  scC_evValid.sub hf hg

theorem smul (hf : C k A f) (a : Hy ℝ) : C k (a * A) (a • f) :=
  scC_evValid.smul (.refl a) hf

theorem lower (hf : C k A f) (hi : i ≤ k) : C i A f :=
  hf.map (.of_forall fun _ => scC_mono hi)

theorem of_cd (hf : f ≲g[subpow, cdGauge k] A) : C k A f :=
  hf.map (wide.mono fun h _ => scC_of_cd h)

theorem cd_levels : C k A f ↔ ∀ j : ℕ, j ≤ k → f ≲g[subpow, cdGauge j] (N ^ (j : ℝ) * A) := by
  simp only [Real.rpow_natCast]
  exact gbound_scC Freq.huge.pos

theorem cd (hf : C k A f) (j : ℕ) (hj : j ≤ k) :
    f ≲g[subpow, cdGauge j] (N ^ (j : ℝ) * A) :=
  cd_levels.mp hf j hj

theorem cd0 (hf : C k A f) : f ≲g[subpow, cdGauge 0] A := by
  simpa using hf.cd 0 (Nat.zero_le k)

theorem isCd (hf : C k A f) : Ev (IsCd k f) :=
  ((scC_jet wide).mp hf).1

theorem origin (hf : C k A f) : Ev (f 0 = 0) :=
  hf.isCd.mono fun h => h.1

theorem jet (hf : C k A f) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    JetAt subpow k A (fun y => f (x + (rad x / N) • y)) 0 :=
  ((scC_jet wide).mp hf).2 x hx

theorem val (hf : C k A f) (x : Hy (V 4)) : ‖f x‖ ≲ₛ A :=
  gbound_ofNorm_iff.mp (hf.cd0.map (.of_forall fun _ h => h.eval x))

theorem pair (hf : C k A f) (hg : C k A g) : C k A (fun x => (f x, g x)) :=
  (scC_jet wide).mpr
    ⟨(hf.isCd.and hg.isCd).mono fun h => h.1.prodMk h.2, fun _ hx => (hf.jet hx).prodMk (hg.jet hx)⟩

theorem bi (L : E →L[ℝ] F →L[ℝ] G) (hf : C k A f) (hg : C k B g) :
    C k (A * B) (fun x => L (f x) (g x)) :=
  (scC_jet wide).mpr
    ⟨(hf.isCd.and hg.isCd).mono fun h => h.1.bilinear L h.2,
      fun _ hx => (hf.jet hx).bilinear L (hg.jet hx) (.const k)⟩

theorem clm (hf : C k A f) (L : E →L[ℝ] F) : C k A (fun x => L (f x)) :=
  (scC_jet wide).mpr
    ⟨hf.isCd.mono fun h => h.clm_comp L, fun _ hx => (hf.jet hx).map L⟩

theorem rdiff (hf : C (k + 1) A f) (i : Fin 4) : C k (N * A) (rpd i f) := by
  apply cd_levels.mpr
  intro j hj
  obtain ⟨c, _, hc⟩ := exists_cd_rpd_bound (E := E) (n := 4) j
  refine ((hf.cd (j + 1) (by omega)).map_const_factor c ?_).trans
    (by push_cast; dgrow [freq_hints])
  exact .of_forall (hc i f)

end C

theorem C.pi {ι : Type} [Fintype ι] {f : Hy (V 4 → ι → E)}
    (hf : ∀ i, C k A (fun x => f x i)) : C k A f := by
  refine (scC_jet wide).mpr ⟨?_, fun _ hx => JetAt.pi fun i => (hf i).jet hx⟩
  have h : Ev (∀ i, IsCd k (fun x => f x i)) := eventually_all.mpr fun i => (hf i).isCd
  exact h.mono isCd_pi.mpr

namespace H

theorem trans (hf : H k A f) (h : A ≲ₛ B) : H k B f :=
  GBound.trans hf h

theorem congr (hf : H k A f) (h : Ev (f = f')) : H k A f' :=
  GBound.congr hf h

theorem zero : H (E := E) k A 0 :=
  twoG_evValid.zero

theorem add (hf : H k A f) (hg : H k A f') : H k A (f + f') :=
  twoG_evValid.add hf hg

theorem sub (hf : H k A f) (hg : H k A f') : H k A (f - f') :=
  twoG_evValid.sub hf hg

theorem smul (hf : H k A f) (a : Hy ℝ) : H k (a * A) (a • f) :=
  twoG_evValid.smul (.refl a) hf

theorem lower (hf : H k A f) (hi : i ≤ k) : H i A f :=
  hf.map (Freq.huge.pos.mono fun hp _ => twoG_mono hp (by positivity) (Nat.cast_le.mpr hi))

theorem both :
    H k A f ↔ (f ≲g[subpow, hLoc 0] A) ∧
      (f ≲g[subpow, hLoc k] (N ^ (k : ℝ) * A)) :=
  gbound_scH Freq.huge.pos

theorem low (hf : H k A f) : f ≲g[subpow, hLoc 0] A := (both.mp hf).1

theorem high (hf : H k A f) : f ≲g[subpow, hLoc k] (N ^ (k : ℝ) * A) := (both.mp hf).2

theorem level (hf : H k A f) {s : ℝ} (hs : 0 ≤ s) (hk : s ≤ k) :
    f ≲g[subpow, hLoc s] (N ^ s * A) := by
  simpa only [sub_zero] using gbound_twoG_at Freq.huge.pos hf (.of_forall hs) (.of_forall hk)

theorem origin (hf : H k A f) : Ev (f 0 = 0) :=
  hf.low.loc_at_zero

theorem toC [FiniteDimensional ℝ E] (hf : H k A f) {s : ℝ} (hs : 2 < s) (hk : i + s ≤ k) :
    C i (N ^ s * A) f := by
  apply C.cd_levels.mpr
  intro j hj
  have : 0 < s := (by norm_num : (0:ℝ) < 2).trans hs
  have hs' : j + ((4 : ℕ) : ℝ) / 2 < j + s := add_lt_add_right (by norm_num; exact hs) _
  refine ((hf.level (s := j + s) (by positivity)
    (le_trans (by gcongr) hk)).loc_cd hs').trans ?_
  exact .of_ev_eq (Freq.huge.pos.mono fun hp => by rw [Real.rpow_add hp, mul_assoc])

theorem pair (hf : H k A f) (hg : H k A g) : H k A (fun x => (f x, g x)) :=
  both.mpr ⟨hf.low.loc_prod hg.low, hf.high.loc_prod hg.high⟩

theorem pi {ι : Type} [Fintype ι] {f : Hy (V 4 → ι → E)}
    (hf : ∀ i, H k A (fun x => f x i)) : H k A f :=
  both.mpr ⟨GBound.loc_pi (fun i => (hf i).low), GBound.loc_pi (fun i => (hf i).high)⟩

theorem clm (hf : H k A f) (L : E →L[ℝ] F) : H k A (fun x => L (f x)) :=
  both.mpr ⟨hf.low.loc_clm L, hf.high.loc_clm L⟩

variable [DilationAPI]

theorem rdiff (hf : H (k + 1) A f) (hc : Ev (IsCd 1 f)) (i : Fin 4) : H k (N * A) (rpd i f) := by
  apply both.mpr
  constructor
  · simpa only [sub_self, Real.rpow_one] using
      (hf.level (s := 1) zero_le_one (by simp)).loc_rpd hc i
  · have d := hf.high.loc_rpd hc i
    rw [Nat.cast_add_one, add_sub_cancel_right] at d
    exact d.trans (by dgrow [freq_hints])

theorem of_diff (hf : H k A f) (hc : Ev (IsCd 1 f)) (hd : ∀ i, H k (N * A) (rpd i f)) :
    H (k + 1) A f := by
  refine both.mpr ⟨hf.low, ?_⟩
  rw [Nat.cast_add_one]
  refine (hf.high.trans (by dgrow [freq_hints])).loc_of_rpd hc fun i => ?_
  exact (hd i).high.trans (by dgrow [freq_hints])

theorem look_tor (hf : H k A f) {η} (hη : Mask η) (j : Hy ℤ) :
    TorH subpow N k A (look j η f) :=
  ⟨hf.low.loc_look hη j, hf.high.loc_look hη j⟩

omit [DilationAPI] in
theorem of_spot (h : Ev (f 0 = 0)) (hs : ∀ j : Hy ℤ, TorH subpow N k A (spot j f)) :
    H k A f :=
  both.mpr ⟨GBound.loc_of_spot h (fun j => (hs j).low), GBound.loc_of_spot h (fun j => (hs j).high)⟩

end H

theorem C.toH (hf : C k A f) : H k A f :=
  H.both.mpr ⟨by simpa only [Nat.cast_zero] using hf.cd0.cd_loc, (hf.cd k le_rfl).cd_loc⟩

theorem C.look_tor (hf : C k A f) {η} (hη : Mask η) (m : Hy ℤ) :
    TorC subpow N k A (look m η f) where
  per := .of_forall (tPer_look _ _ _)
  jet x := (JetAt.zoom_iff wide).mpr fun j hj => by
    obtain ⟨c, _, hc⟩ := look_cd_bound (E := E) hη j
    obtain ⟨b, hb, hs⟩ := hf.cd j hj
    exact .of_bound (by simpa using Budget.Bound.mul (.const c) hs)
      (hb.mono fun hb => ⟨(contDiff_look (k := ↑j) hη (WithTop.coe_le_coe.mpr le_top) m hb.1).contDiffAt, hc m _ _ hb x⟩)

section
variable [DilationAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem H.mulC (L : E →L[ℝ] F →L[ℝ] G) (hf : H k A f) (hg : C k B g) :
    H k (A * B) (fun x => L (f x) (g x)) := by
  obtain ⟨θ, hθ, he⟩ := (mask_spotIn (n := 4)).enlarge
  exact .of_spot (hf.origin.mono fun h => by simp [h]) fun m =>
    ((hf.look_tor mask_spotIn m).mulC L (hg.look_tor hθ m) wide).congr
      (.of_forall (look_bilin he L f g m).symm)

theorem C.mulH (L : E →L[ℝ] F →L[ℝ] G) (hf : C k A f) (hg : H k B g) :
    H k (A * B) (fun x => L (f x) (g x)) :=
  (hg.mulC L.flip hf).trans (.of_ev_eq (.of_forall (mul_comm ..)))

theorem H.tame (L : E →L[ℝ] F →L[ℝ] G) {a b : Hy ℝ}
    (hf : H k A f) (hg : H k B g) (hc : C i a f) (hd : C j b g)
    (hk : k ≤ i + j) (hs : A * b ≲ₛ D) (ht : a * B ≲ₛ D) :
    H k D (fun x => L (f x) (g x)) := by
  obtain ⟨θ, hθ, he⟩ := (mask_spotIn (n := 4)).enlarge
  exact .of_spot (hf.origin.mono fun h => by simp [h]) fun m =>
    ((hf.look_tor mask_spotIn m).tame L (hg.look_tor hθ m) (hc.look_tor mask_spotIn m)
      (hd.look_tor hθ m) wide hk hs ht).congr (.of_forall (look_bilin he L f g m).symm)

end

/-! ## Smooth postcomposition at a background point -/

def duo (f : V 4 → E) (g : V 4 → F) := fun x => (f x, g x)

def post (Φ : E → F) (f : V 4 → E) := puncture fun x => Φ (f x)

structure Ground (S : Set E) where
  ref : Hy (V 4 → E)
  halo {x : Hy (V 4)} : Ev (x ≠ 0) → Halo 2 S (ref x)

/-- The common ground point -- membership is infinitesimal proximity (even in
the subpower budget). It need not be standard. -/
def At {S : Set E} (p : Ground S) (f : Hy (V 4 → E)) :=
  ∀ ⦃x : Hy (V 4)⦄, Ev (x ≠ 0) → ‖f x - p.ref x‖ ≺ₛ 1

variable {S : Set E} {U : Set F} {p : Ground S} {q : Ground U}

omit [NormedSpace ℝ E] in
theorem Ground.at_ref (p : Ground S) : At p p.ref := by
  intro x hx; simp only [sub_self, norm_zero]; fgrow []

theorem At.plus (hf : At p f) (hg : C k A f') (h : A ≺ₛ 1) :
    At p (f + f') := by
  intro x hx
  simp only [Pi.add_apply, add_sub_right_comm]
  have hs : ‖f x - p.ref x + f' x‖ ≲ₛ ‖f x - p.ref x‖ + ‖f' x‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))
  fgrow [hf hx, hg.val x, h, hs]

def Ground.zero : Ground ({0} : Set E) where
  ref := 0
  halo _ := .const rfl

theorem C.at_zero (hf : C k A f) (h : A ≺ₛ 1) : At Ground.zero f := by
  intro x hx
  change ‖f x - 0‖ ≺ₛ 1
  simp only [sub_zero]
  fgrow [hf.val x, h]

def Ground.prod (p : Ground S) (q : Ground U) : Ground (S ×ˢ U) where
  ref := duo p.ref q.ref
  halo h := (p.halo h).prod (q.halo h)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem At.prod (hf : At p f) (hg : At q g) : At (p.prod q) (duo f g) := by
  intro x hx
  change ‖(f x - p.ref x, g x - q.ref x)‖ ≺ₛ 1
  have hs : ‖(f x - p.ref x, g x - q.ref x)‖ ≲ₛ ‖f x - p.ref x‖ + ‖g x - q.ref x‖ := by
    refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  fgrow [hs, hf hx, hg hx]

def diag (S : Set E) := (fun x => (x,x)) '' S

def Ground.diagonal (p : Ground S) : Ground (diag S) where
  ref := duo p.ref p.ref
  halo h := (p.halo h).map (fun _ _ => continuousAt_id.prodMk_nhds continuousAt_id)
    (Set.mapsTo_image ..)

omit [NormedSpace ℝ E] in
theorem At.diagonal (hf : At p f) (hg : At p f') : At p.diagonal (duo f f') :=
  hf.prod hg

section
variable [Later]

omit [NormedSpace ℝ E] in
theorem At.halo (hf : At p f) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) : Halo 2 S (f x) :=
  (p.halo hx).perturb_norm fun h => hf hx (h.mono sharp_le)

omit [NormedSpace ℝ E] in
theorem At.ev (hf : At p f) {r : E → Prop} (h : ∀ z ∈ S, ∀ᶠ y in 𝓝 z, r y) :
    Ev (∀ x, x ≠ 0 → r (f x)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (hf.halo hx).ev h

variable {Φ : E → F}

theorem C.post (hf : C k 1 f) (hp : At p f) (hd : ∀ z ∈ S, ContDiffAt ℝ ∞ Φ z) :
    C k 1 (post Φ f) := by
  have hd' : ∀ z ∈ S, ContDiffAt ℝ k Φ z :=
    fun z h => (hd z h).of_le (WithTop.coe_le_coe.mpr le_top)
  refine (scC_jet wide).mpr ⟨?_, fun x hx => ?_⟩
  · exact (hf.isCd.and (hp.ev fun z h => (hd' z h).eventually (by simp))).mono
      fun ⟨h,h'⟩ => isCd_puncture fun x hx => (h' x hx).comp _ (h.contDiffAt hx)
  · refine ((hf.jet hx).comp_left (g := Φ) ?_ (.const k)).congr ?_
    · simpa using ((hp.halo hx).jetAt hd').mono_budget sharp_le
    · refine hx.mono fun hx => ?_
      have h : ContinuousAt (fun y => x + (rad x / N) • y) 0 :=
        continuousAt_const.add ((continuousAt_id (x := (0 : V 4))).const_smul (rad x / N))
      exact (puncture_ev _ (by simpa using hx)).comp_tendsto h

theorem chord_post [CompleteSpace F] (hf : At p f) (hg : At p f')
    (hd : ∀ z ∈ S, ContDiffAt ℝ ∞ Φ z) :
    Ev ((fun x => post (chord Φ) (duo f f') x ((f - f') x)) = post Φ f - post Φ f') := by
  have h := (hf.diagonal hg).ev (r := fun a => chord Φ a (a.1 - a.2) = Φ a.1 - Φ a.2) (by
    rintro _ ⟨z, hz, rfl⟩
    apply eventually_chord_apply_sub
    simpa using (hd z hz).of_le (show (1 : ℕ∞ω) ≤ ∞ by decide))
  refine h.mono fun h => funext fun x => ?_
  by_cases hx : x = 0
  · subst x; simp [post]
  · simpa only [duo, post, puncture_eq _ hx, Pi.sub_apply] using h x hx

end

omit [Freq] in
theorem chord_diag_cd {Φ : E → F} (hd : ∀ z ∈ S, ContDiffAt ℝ ∞ Φ z) :
    ∀ z ∈ diag S, ContDiffAt ℝ ∞ (chord Φ) z := by
  rintro _ ⟨z,hz,rfl⟩
  exact contDiffAt_chord (by simpa using hd z hz) (by decide)

theorem At.chain [Later] {Φ : E → F} (hf : At p f) (hc : Ev (IsCd 1 f))
    (hd : ∀ z ∈ S, ContDiffAt ℝ ∞ Φ z) (l : Fin 4) :
    Ev ((fun x => post (fderiv ℝ Φ) f x (rpd l f x)) = rpd l (post Φ f)) := by
  have h := hf.ev fun z hz =>
    ((hd z hz).of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)).eventually (by decide)
  refine (hc.and h).mono fun ⟨hc,h⟩ => funext fun x => ?_
  by_cases hx : x = 0
  · subst x; simp
  rw [post, post, rpd_puncture, puncture_eq _ hx, rpd, pd, rpd, pd,
    fderiv_fun_comp x ((h x hx).differentiableAt one_ne_zero) (hc.differentiableAt hx one_ne_zero),
    map_smul]
  rfl

theorem C.first (hf : C k A f) (hk : 1 ≤ k) : Ev (IsCd 1 f) := by
  simpa using (hf.lower hk).isCd

/-! ## Two-colour estimates

A rough field with a smoother companion. The remainder (difference) is
smaller in scaled H than in the (fewer) pointwise jets.
-/

structure Wash (k j : ℕ) (e A : Hy ℝ) (f m : Hy (V 4 → E)) : Prop where
  actual : C j A f
  base : C j A m
  smooth : C k A m
  err : H k (e * A) (f - m)

variable {m m' : Hy (V 4 → E)} {n : Hy (V 4 → F)} {e : Hy ℝ}

namespace Wash

theorem congr (hf : Wash k j e A f m) (h : Ev (f = f')) (h' : Ev (m = m')) :
    Wash k j e A f' m' :=
  ⟨hf.actual.congr h, hf.base.congr h', hf.smooth.congr h',
    hf.err.congr ((h.and h').mono fun w => congrArg₂ (· - ·) w.1 w.2)⟩

theorem lower (hf : Wash k j e A f m) (hi : i ≤ k) : Wash i j e A f m :=
  ⟨hf.actual, hf.base, hf.smooth.lower hi, hf.err.lower hi⟩

theorem trans (hf : Wash k j e A f m) (h : A ≲ₛ B) : Wash k j e B f m :=
  ⟨hf.actual.trans h, hf.base.trans h, hf.smooth.trans h, hf.err.trans (.mul .rfl h)⟩

theorem rough (ha : C j A f) (hb : H k (e * A) f) : Wash k j e A f 0 :=
  ⟨ha, .zero, .zero, by simpa only [sub_zero]⟩

theorem clear (ha : C k A f) (hj : j ≤ k) : Wash k j e A f f :=
  ⟨ha.lower hj, ha.lower hj, ha, by simp only [sub_self]; exact .zero⟩

theorem add (hf : Wash k j e A f m) (hg : Wash k j e A f' m') :
    Wash k j e A (f + f') (m + m') :=
  ⟨hf.actual.add hg.actual, hf.base.add hg.base, hf.smooth.add hg.smooth,
    (hf.err.add hg.err).congr (.of_forall (sub_add_sub_comm ..))⟩

theorem smul (hf : Wash k j e A f m) (a : Hy ℝ) : Wash k j e (a * A) (a • f) (a • m) :=
  ⟨hf.actual.smul a, hf.base.smul a, hf.smooth.smul a,
    ((hf.err.smul a).congr (.of_forall (smul_sub ..))).trans
      (.of_ev_eq (.of_forall (mul_left_comm ..)))⟩

theorem pair (hf : Wash k j e A f m) (hg : Wash k j e A g n) :
    Wash k j e A (duo f g) (duo m n) :=
  ⟨hf.actual.pair hg.actual, hf.base.pair hg.base, hf.smooth.pair hg.smooth, hf.err.pair hg.err⟩

theorem sob (hf : Wash k j e A f m) (he : e ≲ₛ 1) : H k A f :=
  ((hf.err.trans (by fgrow [he])).add hf.smooth.toH).congr (.of_forall (sub_add_cancel ..))

variable [DilationAPI]

theorem deriv (hf : Wash (k + 1) (j + 1) e A f m) (l : Fin 4) :
    Wash k j e (N * A) (rpd l f) (rpd l m) := by
  have hd := (hf.actual.first (by omega)).and (hf.base.first (by omega))
  exact ⟨hf.actual.rdiff l, hf.base.rdiff l, hf.smooth.rdiff l,
    ((hf.err.rdiff (hd.mono fun h => h.1.sub h.2) l).congr
      (hd.mono fun h => rpd_sub _ h.1 h.2)).trans (.of_ev_eq (.of_forall (mul_left_comm ..)))⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem bi (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Wash k i e A f m) (hg : Wash k j e B g n) (hk : k ≤ i + j) (hj : j ≤ i) :
    Wash k j e (A * B) (fun x => L (f x) (g x)) (fun x => L (m x) (n x)) := by
  refine ⟨(hf.actual.lower hj).bi L hg.actual, (hf.base.lower hj).bi L hg.base,
    hf.smooth.bi L hg.smooth, ?_⟩
  have h₁ := hf.smooth.mulH L hg.err
  have h₂ := hf.err.mulC L hg.smooth
  have ha : A * (e * B) ≲ₛ e * (A * B) := .of_ev_eq (.of_forall (mul_left_comm ..))
  have hb : e * A * B ≲ₛ e * (A * B) := .of_ev_eq (.of_forall (mul_assoc ..))
  have h₃ := hf.err.tame L hg.err (hf.actual.sub hf.base) (hg.actual.sub hg.base) hk hb ha
  refine (((h₁.trans ha).add (h₂.trans hb)).add h₃).congr (.of_forall (funext fun x => ?_))
  simp only [Pi.add_apply, Pi.sub_apply, map_sub, _root_.sub_apply]
  abel

variable [Later]

theorem post_aux (hf : Wash k (j + 1) e 1 f m) (hk : k ≤ 2 * (j + 1))
    (ha : At p f) (hb : At p m) {Φ : E → F} (hd : ∀ z ∈ S, ContDiffAt ℝ ∞ Φ z) :
    Wash k (j + 1) e 1 (post Φ f) (post Φ m) := by
  induction k generalizing F with
  | zero =>
    refine ⟨hf.actual.post ha hd, hf.base.post hb hd, hf.smooth.post hb hd, ?_⟩
    have hh := (hf.actual.pair hf.base).post (ha.diagonal hb) (chord_diag_cd hd)
    simpa only [one_mul] using
      ((hh.lower (Nat.zero_le _)).mulH (ContinuousLinearMap.id ℝ _) hf.err).congr
        (chord_post ha hb hd)
  | succ k ih =>
    have h₁ := ih (hf.lower (by omega)) (by omega) hd
    have h₂ := ih (hf.lower (by omega)) (by omega)
      (fun z hz => (hd z hz).fderiv_right (show ∞ + 1 ≤ ∞ by decide))
    have hc := (h₁.actual.first (by omega)).and (h₁.base.first (by omega))
    refine ⟨h₁.actual, h₁.base, hf.smooth.post hb hd,
      h₁.err.of_diff (hc.mono fun h => h.1.sub h.2) fun l => ?_⟩
    have w := (h₂.bi (ContinuousLinearMap.id ℝ _) (hf.deriv l) (by omega) (by omega)).congr
      (ha.chain (hf.actual.first (by omega)) hd l) (hb.chain (hf.base.first (by omega)) hd l)
    exact (w.err.congr (hc.mono fun h => (rpd_sub l h.1 h.2).symm)).trans
      (.of_ev_eq (.of_forall (by intro; rw [one_mul, mul_left_comm])))

end Wash

/-- Parameters of the two-point estimates. -/
structure Bath where
  k : ℕ
  j : ℕ
  e : Hy ℝ
  τ : Hy ℝ
  enough : k ≤ 2 * j
  big : 0 < j
  high : j ≤ k

abbrev Duo (E : Type) := Bool → V 4 → E

def jump (f : Duo E) := f true - f false

/-- Two colours (smooth companion `m`) and two points (`true,false`). -/
structure Dip (b : Bath) (A : Hy ℝ) (f m : Hy (Duo E)) : Prop where
  endpt (i : Bool) : Wash b.k b.j b.e A (f i) (m i)
  gap : Wash b.k b.j b.e (b.τ * A) (jump f) (jump m)

/-- All fields are at a common ground point. -/
structure Side (p : Ground S) (f m : Hy (Duo E)) : Prop where
  main (i : Bool) : At p (f i)
  base (i : Bool) : At p (m i)

variable {x y x' y' : Hy (Duo E)} {z w : Hy (Duo F)} {b : Bath}

namespace Dip

theorem congr (h : Dip b A x y) (hx : ∀ i, Ev (x i = x' i)) (hy : ∀ i, Ev (y i = y' i)) :
    Dip b A x' y' :=
  ⟨fun i => (h.endpt i).congr (hx i) (hy i), h.gap.congr
    (((hx true).and (hx false)).mono fun h => congrArg₂ (· - ·) h.1 h.2)
    (((hy true).and (hy false)).mono fun h => congrArg₂ (· - ·) h.1 h.2)⟩

theorem trans (h : Dip b A x y) (s : A ≲ₛ B) : Dip b B x y :=
  ⟨fun i => (h.endpt i).trans s, h.gap.trans (.mul .rfl s)⟩

theorem add (h : Dip b A x y) (h' : Dip b A x' y') : Dip b A (x + x') (y + y') :=
  ⟨fun i => (h.endpt i).add (h'.endpt i), (h.gap.add h'.gap).congr
    (.of_forall (sub_add_sub_comm ..)) (.of_forall (sub_add_sub_comm ..))⟩

theorem smul (h : Dip b A x y) (a : Hy ℝ) : Dip b (a * A) (a • x) (a • y) :=
  ⟨fun i => (h.endpt i).smul a,
    ((h.gap.smul a).congr (.of_forall (smul_sub ..)) (.of_forall (smul_sub ..))).trans
      (.of_ev_eq (.of_forall (mul_left_comm ..)))⟩

theorem pair (h : Dip b A x y) (h' : Dip b A z w) :
    Dip b A (fun i => duo (x i) (z i)) (fun i => duo (y i) (w i)) :=
  ⟨fun i => (h.endpt i).pair (h'.endpt i), h.gap.pair h'.gap⟩

theorem clear (h : ∀ i, C b.k A (x i)) (hg : C b.k (b.τ * A) (jump x)) :
    Dip b A x x :=
  ⟨fun i => .clear (h i) b.high, .clear hg b.high⟩

theorem fixed (b : Bath) (h : C b.k A f) :
    Dip b A (fun _ => f) (fun _ => f) :=
  clear (fun _ => h) (C.zero.congr (.of_forall (sub_self _).symm))

theorem rough (h : ∀ i, C b.j A (x i) ∧ H b.k (b.e * A) (x i))
    (hg : C b.j (b.τ * A) (jump x) ∧ H b.k (b.e * (b.τ * A)) (jump x)) :
    Dip b A x 0 :=
  ⟨fun i => .rough (h i).1 (h i).2, by simp only [jump, Pi.zero_apply, sub_self]; exact .rough hg.1 hg.2⟩

theorem roughen (h : Dip b (b.e * A) x y) (he : b.e ≲ₛ 1) : Dip b A x 0 :=
  rough (fun i => ⟨(h.endpt i).actual.trans (by fgrow [he]), (h.endpt i).sob he⟩)
    ⟨h.gap.actual.trans (by fgrow [he]), (h.gap.sob he).trans
      (.of_ev_eq (.of_forall (mul_left_comm ..)))⟩

theorem end_H (h : Dip b A x 0) (i : Bool) : H b.k (b.e * A) (x i) :=
  (h.endpt i).err.congr (.of_forall (sub_zero ..))

theorem gap_H (h : Dip b A x 0) : H b.k (b.e * (b.τ * A)) (jump x) := by
  simpa only [jump, Pi.zero_apply, sub_self, sub_zero] using h.gap.err

theorem side_zero (h : Dip b A x y) (hs : A ≺ₛ 1) : Side Ground.zero x y :=
  ⟨fun i => (h.endpt i).actual.at_zero hs, fun i => (h.endpt i).base.at_zero hs⟩

end Dip

theorem Side.plus (h : Side p x y) (d : Dip b A x' y') (hs : A ≺ₛ 1) :
    Side p (x + x') (y + y') :=
  ⟨fun i => (h.main i).plus (d.endpt i).actual hs, fun i => (h.base i).plus (d.endpt i).base hs⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Side.prod (h : Side p x y) (h' : Side q z w) :
    Side (p.prod q) (fun i => duo (x i) (z i)) (fun i => duo (y i) (w i)) :=
  ⟨fun i => (h.main i).prod (h'.main i), fun i => (h.base i).prod (h'.base i)⟩

variable [DilationAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem Dip.bi (L : E →L[ℝ] F →L[ℝ] G)
    (h : Dip b A x y) (h' : Dip b B z w) :
    Dip b (A * B) (fun i a => L (x i a) (z i a)) (fun i a => L (y i a) (w i a)) := by
  have hk : b.k ≤ b.j + b.j := by simpa only [two_mul] using b.enough
  refine ⟨fun i => (h.endpt i).bi L (h'.endpt i) hk le_rfl, ?_⟩
  have h₁ := (h.gap.bi L (h'.endpt true) hk le_rfl).trans (.of_ev_eq (.of_forall (mul_assoc ..)))
  have h₂ := ((h.endpt false).bi L h'.gap hk le_rfl).trans
    (.of_ev_eq (.of_forall (mul_left_comm ..)))
  refine (h₁.add h₂).congr ?_ ?_ <;> refine .of_forall (funext fun a => ?_) <;>
    simp only [jump, Pi.add_apply, Pi.sub_apply, map_sub, _root_.sub_apply, sub_add_sub_cancel]

variable [Later] {Φ : E → F}

theorem Wash.compose (hf : Wash b.k b.j b.e 1 f m)
    (ha : At p f) (hb : At p m) (hd : ∀ z ∈ S, ContDiffAt ℝ ∞ Φ z) :
    Wash b.k b.j b.e 1 (post Φ f) (post Φ m) := by
  have hk := b.enough
  rw [← Nat.succ_pred_eq_of_pos b.big] at hf hk ⊢
  exact hf.post_aux hk ha hb hd

theorem Dip.compose (h : Dip b 1 x y) (hs : Side p x y)
    (hd : ∀ z ∈ S, ContDiffAt ℝ ∞ Φ z) :
    Dip b 1 (fun i => post Φ (x i)) (fun i => post Φ (y i)) := by
  refine ⟨fun i => (h.endpt i).compose (hs.main i) (hs.base i) hd, ?_⟩
  have hf := ((h.endpt true).pair (h.endpt false)).compose
    ((hs.main true).diagonal (hs.main false)) ((hs.base true).diagonal (hs.base false))
    (chord_diag_cd hd)
  exact ((hf.bi (ContinuousLinearMap.id ℝ _) h.gap
    (by simpa only [two_mul] using b.enough) le_rfl).congr
      (chord_post (hs.main true) (hs.main false) hd)
      (chord_post (hs.base true) (hs.base false) hd)).trans
        (.of_ev_eq (.of_forall (one_mul _)))

theorem Dip.echo (h : Dip b 1 x y) (hs : Side p x y) (h' : Dip b A x' y') (ha : A ≺ₛ 1)
    (hd : ∀ z ∈ S, ContDiffAt ℝ ∞ Φ z) :
    Dip b A (fun i => post Φ (x i + x' i) - post Φ (x i))
      (fun i => post Φ (y i + y' i) - post Φ (y i)) := by
  have hs' := hs.plus h' ha
  have hf := ((h.add (h'.trans ha.bound)).pair h).compose
    (p := p.diagonal)
    ⟨fun i => (hs'.main i).diagonal (hs.main i), fun i => (hs'.base i).diagonal (hs.base i)⟩
    (chord_diag_cd hd)
  refine ((hf.bi (ContinuousLinearMap.id ℝ _) h').congr (fun i => ?_) (fun i => ?_)).trans
    (.of_ev_eq (.of_forall (one_mul _)))
  · simpa only [Pi.add_apply, add_sub_cancel_left] using! chord_post (hs'.main i) (hs.main i) hd
  · simpa only [Pi.add_apply, add_sub_cancel_left] using! chord_post (hs'.base i) (hs.base i) hd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect
