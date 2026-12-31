module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.H1.SecondTailExterior
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BranchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Crop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step

/-!
# Projection onto subdomains containing the horizon region

Implementation for `Tail.Restrict`. We treat general subdomains
(`Zone`); deck specializations go in the API file.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.H1

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter
open scoped Topology

open Cyl Aug Kernel

/-! ## Some linear algebra helpers -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma finite_fredholm [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    Fredholm A 0 := by
  rw [← sub_self (Module.finrank ℝ E : ℤ)]
  exact Fredholm.finiteDimension

lemma intertwine_zpow [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F)
    (A : E ≃L[ℝ] E) (B : F ≃L[ℝ] F) (h : Function.Semiconj f A B) (i : ℤ) :
    Function.Semiconj f (⇑(A ^ i)) (⇑(B ^ i)) := by
  induction i using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero]; exact fun x => rfl
  | succ n ih =>
    rw [zpow_add, zpow_add, zpow_one, zpow_one]
    exact ih.comp_right h
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one]
    exact ih.comp_right (h.inverses_right A.apply_symm_apply B.symm_apply_apply)

variable [NormedSpace ℂ E] (R : Reality E) (A : E →L[ℂ] E)

lemma no_real_fixed [CompleteSpace E] (h : ∀ x, A (R.conj x) = R.conj (A x))
    (hq : QuasiCompact A 1) (x : R.real)
    (hm : A x = x) (ht : R.reEnd (outerProj A 1 x) = 0) : x = 0 := by
  have e : R.reEnd x = x := congrArg Subtype.val (R.re_coe x)
  rw [← R.map_re _ _ (hq.left.conj R h), e] at ht
  have lim := (hq.outerProj_eq_zero_iff _).mp ht
  apply Subtype.ext
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds lim
  filter_upwards [] with i
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih =>
    rw [pow_succ]
    exact ih.trans (congrArg _ hm.symm)

end

/-! ## Restriction basics -/

variable {c : Source.Config} {D : Set (X 4)} {k : ℕ} {p : Play c}

open Aug.Play (crop seam_proj)

lemma crop_run (h : D ⊆ p.D) {u x} (hx : p.IsRun u x) : (p.crop D).IsRun u x :=
  ⟨Play.Crop.lin h hx.lin, Play.Crop.reg h hx.reg, fun t => (hx.has t).mono (Play.Crop.slice h t)⟩

variable [c.Ready] {s : Station c}

/-- A literal crop containing the horizon region. -/
structure Zone (s : Station c) (D : Set (X 4)) : Prop where
  good : s.Good
  host : (crop s.orbit D).Host
  inside : ∀ x, gap (s.H .inner) x < 0 → s.orbit.psi x ∈ D

lemma deck {d : Wedge.Drum} (hd : s.Deck d) : Zone s d.wedge :=
  ⟨hd.good, hd.host, fun x hx => hd.nest.inside x hx.le⟩

lemma outer_zero (hs : s.Good) {x : Space c (work c)}
    (hx : Snap.Agree {y | gap (s.H .inner) (s.orbit.phi (X.cons 0 y)) < 0} x.val.decode 0) :
    outerProj (s.orbit.mono (work c)) 1 x = 0 := by
  obtain ⟨l⟩ := lamp_exists hs
  exact l.outer_zero (hx.mono (fun _ hy => l.lit_zero.mp hy))

/-! ## Spectral identities in the common ambient space -/

local notation "Sp" => (Space c (work c))
local notation "J" => (HScale.reality (level c) (work c))

omit [c.Ready] in
def rmap (hp : p.Valid) : Sp →L[ℂ] Sp :=
  ((hp.project_op c (work c)).choose_spec 0).clm

omit [c.Ready] in
lemma rmap_val (hp : p.Valid) (x : Sp) : (rmap hp x).val = p.project 0 x.val := rfl

def outer (p : Play c) := outerProj (p.mono (work c)) 1

/-- Outer projection ignores state extension choices, since monodromy does. -/
lemma outer_project (hp : p.Host) (x : Sp) :
    outer p (rmap hp.stage x) = outer p x := by
  have h : p.mono (work c) (rmap hp.stage x) = p.mono (work c) x := by
    apply HScale.Space.ext
    rw [hp.mono_val work_working, hp.mono_val work_working, rmap_val,
      hp.mon_project work_working x.property]
  rw [outer, ←(hp.mono_quasi work_working).left.outerInv_mul]
  exact congrArg (outerInv _ _) h

omit [c.Ready] in
lemma rmap_re (hp : p.Valid) (x : Sp) : rmap hp ((J).reEnd x) = (J).reEnd (rmap hp x) := by
  apply Reality.map_re
  exact fun y => HScale.Space.ext ((hp.isProj c 0).real y.property.reg).symm

local notation "P" => (s.orbit)
local notation "Q" => (crop s.orbit D)

namespace Zone

variable (h : Zone s D)
include h

lemma big : (P).Host := h.good.host

omit [c.Ready] in
lemma sub : D ⊆ (P).D := h.host.stage.small

lemma restrict_mon (hk : Working c k) {x : State c} (hx : x.Has k) :
    (Q).project 0 ((P).mon x) = (Q).mon ((Q).project 0 x) := by
  rw [h.host.mon_project hk hx]
  exact Play.Crop.mon h.sub h.big h.host hk hx

def R := rmap h.host.stage

lemma mono (x : Sp) :
    h.R ((P).mono (work c) x) = (Q).mono (work c) (h.R x) := by
  apply HScale.Space.ext
  rw [R, rmap_val, h.big.mono_val work_working, h.host.mono_val work_working, rmap_val]
  exact h.restrict_mon work_working x.property

/-- Restriction carries the outer projection to that on the crop
(via monodromy intertwining). -/
lemma R_outer (x : Sp) :
    h.R (outer P x) = outer Q x := by
  refine Eq.trans ?_ (outer_project h.host x)
  exact DFunLike.congr_fun ((h.big.mono_quasi work_working).left.intertwine
    (h.host.mono_quasi work_working).left h.R (DFunLike.ext _ _ h.mono)) x

/-- Outer projection is insensitive to inserting restriction
(via extinction calculated in `Tail.Exterior`). -/
lemma outer_R (x : Sp) :
    outer P (h.R x) = outer P x := by
  rw [← sub_eq_zero, ← map_sub]
  apply outer_zero h.good
  have hs : Snap.Agree ((Q).slice 0) x.val.decode (h.R x).val.decode :=
    (h.host.stage.holds_project (t := 0) five_work x.property).agree
  have hd := hs.symm.sub (Snap.Agree.refl _ x.val.decode)
  rw [sub_self, ← State.decode_sub five_work (h.R x).property x.property] at hd
  apply hd.mono
  obtain ⟨l⟩ := lamp_exists h.good
  intro y hy
  have i := h.inside _ hy
  rw [l.charts.psi_phi] at i
  exact i

lemma stable : (P).Stable ↔ (Q).Stable := by
  rw [h.big.stable_iff work_working, h.host.stable_iff work_working,
    (h.big.mono_quasi work_working).isStable_iff, (h.host.mono_quasi work_working).isStable_iff]
  change outer P = 0 ↔ outer Q = 0
  constructor
  · intro e; apply DFunLike.ext; intro x
    rw [← h.R_outer, e]; exact ContinuousLinearMap.map_zero _
  · intro e; apply DFunLike.ext; intro x
    have hi : outer P (outer P x) = outer P x :=
      DFunLike.congr_fun (h.big.mono_quasi work_working).left.idempotent x
    rw [← hi, ← h.outer_R (outer P x), h.R_outer, e]
    exact ContinuousLinearMap.map_zero _

lemma take_R (x : Sp) : (P).take (h.R x) = (P).take x := by
  apply Subtype.ext
  rw [h.big.dynamics.take, h.big.dynamics.take]
  exact congrArg _ (h.outer_R x)

lemma R_take (x : Sp) : h.R ((P).take x) = ((Q).take x).val := by
  rw [h.big.dynamics.take, h.host.dynamics.take]
  exact (rmap_re h.host.stage _).trans (congrArg _ (h.R_outer x))

lemma R_u (b : (P).Unstable) : h.R b = ((Q).take b).val := by
  rw [← h.R_take, h.big.dynamics.left]

/-- Restriction, implemented as projection onto the respective target each way. -/
def iso : (P).Unstable ≃L[ℝ] (Q).Unstable :=
  ContinuousLinearEquiv.equivOfInverse
    ((Q).take.comp (P).Unstable.subtypeL)
    ((P).take.comp (Q).Unstable.subtypeL)
    (fun b => by
      change (P).take ((Q).take b) = b
      rw [← h.R_u, h.take_R, h.big.dynamics.left])
    (fun b => by
      change (Q).take ((P).take b) = b
      apply Subtype.ext; rw [← h.R_u, h.R_take, h.host.dynamics.left])

lemma val (b : (P).Unstable) : (h.iso b).val = h.R b := (h.R_u b).symm

lemma take (x : Sp) : h.iso ((P).take x) = (Q).take x :=
  Subtype.ext ((h.val _).trans (h.R_take x))

lemma act (b : (P).Unstable) : h.iso ((P).act b) = (Q).act (h.iso b) := by
  apply Subtype.ext
  calc
    _ = h.R ((P).mono (work c) b) := (h.val _).trans (congrArg _ (h.big.dynamics.act b))
    _ = (Q).mono (work c) (h.iso b) := (h.mono _).trans (congrArg _ (h.val _).symm)
    _ = _ := (h.host.dynamics.act _).symm

lemma zpow (i : ℤ) (b : (P).Unstable) :
    h.iso (((P).act ^ i) b) = ((Q).act ^ i) (h.iso b) :=
  intertwine_zpow _ _ _ h.act i b

omit [c.Ready] in
lemma bundle_proj {x : State c} (hx : x.Has (work c)) :
    ((Q).project 0 x).bundle (work c) = h.R (x.bundle (work c)) := by
  apply HScale.Space.ext
  rw [State.val_bundle (h.host.stage.holds_project five_work hx).has,
    R, rmap_val, State.val_bundle hx]

lemma part_proj {x : State c} (hx : x.Has (work c)) :
    h.iso ((P).part x) = (Q).part ((Q).project 0 x) := by
  rw [Play.part, Play.part, h.bundle_proj hx]
  exact (congrArg h.iso (h.take_R _).symm).trans (h.take _)

end Zone

/-! ## Continued modes and retarded responses -/

omit [c.Ready] in
lemma encode (hp : p.Valid) (hk : 5 ≤ k) {u x t}
    (hx : (p.linSnap u x t).Has (p.slice t) k) :
    p.Holds k t (p.linSnap u x t).ofReal (p.linState u x t) :=
  hp.holds_encode hk hx

omit [c.Ready] in
lemma enc_run (hp : p.Host) {u x} (hx : p.IsRun u x) (t) :
    p.Holds (work c) t (p.linSnap u x t).ofReal (p.linState u x t) :=
  encode hp.stage five_work (hx.has t)

lemma unique (hp : p.Host) {x y} (hx : p.IsRun 0 x) (hy : p.IsRun 0 y)
    (eq : ∀ m : ℤ, p.linState 0 x (m*p.L) = p.linState 0 y (m*p.L)) :
    p.Same univ x y := by
  have he (m : ℤ) : p.Same p.block (x.shift (m*p.L)) (y.shift (m*p.L)) := by
    refine hp.unique hp.stage.pos (hp.window false) Source.Valid.zero
      (hx.lin.shift hp m (by simp)) (hy.lin.shift hp m (by simp)) ?_
    rw [hp.linSnap_shift, hp.linSnap_shift]
    have e : p.slice (0 + m*p.L) = p.slice 0 := by simpa using hp.stage.echo.zsmul m 0
    rw [← e, zero_add, ← Snap.agree_real]
    exact ((enc_run hp hx _).agree_iff hp.stage five_work (enc_run hp hy _)).mpr (eq m)
  constructor
  · intro t _
    obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ico hp.stage.pos t 0
    rw [zero_add, zsmul_eq_mul] at hm
    have h := (he m).slots (Ico_subset_Icc_self hm)
    change x.slots (_ + _) = y.slots (_ + _) at h
    simpa using h
  · intro z hz
    have hz' : z ∈ p.domain := image_mono (fun _ h => h.1) hz
    obtain ⟨m, hm⟩ := hp.to_lab hz'
    have h := (he (-m)).g hm
    change x.g (_ + _) = y.g (_ + _) at h
    have e : X.cons ((-m : ℤ)*p.L) 0 = -(m • X.cons p.L (0 : X 3)) := by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      simpa using X.cons_smul (↑(-m : ℤ)) p.L (0 : X 3)
    rw [e, add_neg_cancel_right] at h
    exact h

lemma same_ret_state (hp : p.Host) {f : ER.TenF} {x y}
    (hx : p.IsRun (.ofForce f) x) (hy : p.IsRun (.ofForce f) y) (he : p.Same univ x y) (t) :
    p.linState 0 x t = p.linState 0 y t := by
  apply ((enc_run hp hx t).agree_iff hp.stage five_work (enc_run hp hy t)).mp
  exact Snap.agree_real.mpr (hp.linSnap_congr (lt_add_one t) Source.Valid.zero rfl rfl
    (hx.reg.mono (subset_univ _)) (hy.reg.mono (subset_univ _)) (he.mono (subset_univ _))
    (left_mem_Icc.mpr (lt_add_one t).le))

omit [c.Ready] in
lemma late {L} (hl : 0 < L) {f} (hf : Transient c f) : ∃ i : ℤ, During (Iic (i * L)) f := by
  obtain ⟨t, ht⟩ := hf.stop
  obtain ⟨i, hi⟩ := exists_int_gt (t/L)
  exact ⟨i, ht.mono (Iic_subset_Iic.mpr ((div_lt_iff₀ hl).mp hi).le)⟩

namespace Zone

variable (h : Zone s D)
include h

lemma linState (hk : 5 ≤ k) {u x t} (hx : ((P).linSnap u x t).Has ((P).slice t) k) :
    (Q).project t ((P).linState u x t) = (Q).linState u x t :=
  ((Play.Crop.holds h.sub h.host.stage hk (encode h.big.stage hk hx)).encode_eq h.host.stage hk).symm

lemma seam (x : Run c ℝ) (i : ℤ)
    (hx : ((P).linSnap 0 x (i * (P).L)).Has ((P).slice (i * (P).L)) (work c)) :
    h.iso ((P).seamU x i) = (Q).seamU x i := by
  rw [Play.seamU, h.part_proj (encode h.big.stage five_work hx).has,
    ← seam_proj h.host.stage i]
  exact congrArg (Q).part (h.linState five_work hx)

lemma continued (b : (P).Unstable) :
    (Q).Same univ ((Q).continued (h.iso b)) ((P).continued b) := by
  have hx := h.big.dynamics.continued b
  refine unique h.host (h.host.dynamics.continued _) (crop_run h.sub hx) (fun i => ?_)
  rw [h.host.dynamics.continued_state, ← h.zpow, h.val, R, rmap_val, ← seam_proj h.host.stage i,
    ← h.big.dynamics.continued_state]
  exact h.linState five_work (hx.has _)

lemma ret {f} (hf : Retarded c f) :
    (Q).Same univ ((Q).ret f) ((P).ret f) := by
  obtain ⟨a, ha⟩ := hf.start
  exact h.host.dynamics.ret_unique hf (Play.Crop.lin h.sub (h.big.dynamics.ret hf).lin)
    ⟨a, Play.Crop.same h.sub (h.big.dynamics.ret_start hf ha)⟩

lemma seam_ret {f} (hf : Retarded c f) (i : ℤ) :
    h.iso ((P).seamU ((P).ret f) i) = (Q).seamU ((Q).ret f) i := by
  have hx := h.big.dynamics.ret hf
  rw [h.seam _ i (hx.has _)]
  exact congrArg (Q).part (same_ret_state h.host (h.host.dynamics.ret hf)
    (crop_run h.sub hx) (h.ret hf) _).symm

lemma retU {f} (hf : Transient c f) :
    h.iso ((P).retU f) = (Q).retU f := by
  obtain ⟨i, hi⟩ := late h.big.stage.pos hf
  apply ((Q).act ^ i).injective
  exact (h.zpow i _).symm.trans <|
    ((congrArg h.iso (h.big.dynamics.seam_late hf.toRetarded hi).symm).trans
       (h.seam_ret hf.toRetarded i)).trans (h.host.dynamics.seam_late hf.toRetarded hi)

end Zone

lemma retU_zero (l : Lamp s) {f} (hf : Transient c f)
    (hz : ∀ x, gap (s.H .inner) x < 0 → f x = 0) :
    s.orbit.retU f = 0 := by
  have hp := l.good.host
  obtain ⟨i, hi⟩ := late hp.stage.pos hf
  apply (s.orbit.act ^ i).injective
  rw [ContinuousLinearEquiv.map_zero, ← hp.dynamics.seam_late hf.toRetarded hi, Play.seamU, Play.part]
  apply Subtype.ext
  rw [hp.dynamics.take, l.outer_zero, ContinuousLinearMap.map_zero]
  · rfl
  have hx : s.orbit.Holds (work c) (i*s.orbit.L)
      (s.orbit.linSnap 0 (s.orbit.ret f) (i*s.orbit.L)).ofReal
      (s.orbit.linState 0 (s.orbit.ret f) (i*s.orbit.L)) :=
    enc_run hp (hp.dynamics.ret hf.toRetarded) _
  have hb := l.black (t := i*s.orbit.L) hf.toRetarded (fun x _ => hz x)
  have e : l.face 0 0 = l.face 0 (i*s.orbit.L) := by
    simpa using! (l.face_shift (t := 0) (h := 0) i).symm
  rw [Lamp.Blind, e, State.val_bundle hx.has]
  exact (hx.agree.symm.mono l.face_slice).trans hb.snap

/-! ## Comparison also with twins -/

omit [c.Ready] in
lemma twin_near (hp : p.Host) {q : Play c} (hq : q.Candidate) (ht : p.Twin q) :
    Aug.Near p q where
  stage := Eventually.of_forall fun _ => ht.stage.symm
  candidate := Eventually.of_forall fun _ => hq
  path := by
    have h := (hp.solves.twin_iff hp.stage hq.solves ht.stage.symm ht.feed.symm).mp ht
    exact h ▸ tendsto_const_nhds
  speed := .inr (Eventually.of_forall fun _ => by simp [Play.rates, ← ht.feed])
  profile := by simpa [Play.profile, ← ht.feed] using (Aug.Near.refl hp).profile
  feed := by simpa [← ht.feed] using (Aug.Near.refl hp).feed

lemma stable_of (hs : s.Good) (hp : p.Host)
    (ht : p.Twin (crop s.orbit p.D))
    (hin : ∀ x, gap (s.H .inner) x < 0 → s.orbit.psi x ∈ p.D)
    (hst : p.Stable) : s.orbit.Stable := by
  have hn := twin_near hp (Play.Crop.candidate hp.stage.small hs.host.candidate) ht
  have z : Zone s p.D := ⟨hs, (hn.host hp).exists.choose_spec, hin⟩
  exact z.stable.mpr (hn.stable hp hst).exists.choose_spec

/-!
## The common grid

Design the grid just on the unstable quotient of the real space.
It works here by construction and is insensitive to restriction.
-/

local notation "RSp" => (RealSpace c (work c))

lemma no_fixed (hp : p.Host) (x : RSp) (hm : p.mon x.raw = x.raw) (ht : p.take x = 0) :
    x = 0 := by
  refine no_real_fixed J _ (hp.mono_conj work_working) (hp.mono_quasi work_working) x
    (HScale.Space.ext ((hp.mono_val work_working _).trans hm)) ?_
  rw [← hp.dynamics.take, ht]; rfl

variable {n : ℕ}

omit [c.Ready] in
lemma step_zero (p : Play c) (g : Grid c n) :
    p.stepR (g.control 0) = p.mon := by
  rw [Grid.control, map_zero]; rfl

omit [c.Ready] in
lemma valid_control {g : Grid c n} {z} (hv : Source.Valid (g.knob z)) :
    p.AdmitsC k (g.control z).ofReal :=
  (Play.Admits.ofProfile hv).ofReal

lemma grid (hs : s.Good) (hc : (P).Controlled) :
    ∃ (n : ℕ) (g : Grid c n),
      (∀ D, Zone s D → g.Works (crop P D)) ∧
      ∀ D, Zone s D → ∀ v : State c, v.Has (work c) → ∀ z,
        g.read ((crop P D).project 0 v) z = g.read v z := by
  have hp := hs.host
  let π := (P).take.comp (J).real.subtypeL
  have hπ : Function.Surjective π :=
    fun u => ⟨⟨_, u.property.1⟩, hp.dynamics.left u⟩
  have hi (x : RSp) : π ((P).monoR _ x) = (P).act (π x) :=
    (congrArg (P).take (hp.monoR_coe work_working x)).trans (hp.dynamics.commute _)
  have := hp.dynamics.finite
  have := FiniteDimensional.complete ℝ (P).Unstable
  obtain ⟨n, g, valid, obs, test⟩ :=
    hc.sensor hp π (P).act hπ hi (finite_fredholm _)
  refine ⟨n, g, ?_, ?_⟩
  · intro D h
    refine ⟨valid, fun z v hv hr hvz hread => ?_⟩
    let x := v.realBundle (work c)
    have xe : x.raw = v := State.raw_realBundle hv hr
    obtain ⟨y, hy, hobs⟩ := test x z hread
    change y.val.val = _ at hy
    -- Zero jump on restriction means y (the state after one period of
    -- uncropped evolution) restricts back to x. Thus y and x have the
    -- same unstable projection; the detector applies.
    have e : h.R y.val = x.val :=
      HScale.Space.ext (by
        rw [Zone.R, rmap_val, hy, show x.val.val = v from xe, xe]
        exact (Play.Crop.step h.sub hp h.host work_working (valid_control (valid z))
          (valid_control (valid z)) hv).trans hvz)
    obtain ⟨hx, hz⟩ := hobs ((h.take_R y.val).symm.trans (congrArg _ e))
    change (P).take x.val = 0 at hx
    -- With knobs and unstable projection zero on restriction, nothing
    -- is left: no nonzero fixed vector escapes unstable projection.
    rw [hz, step_zero, ← xe] at hvz
    have vx := no_fixed h.host x hvz (by rw [← h.take, hx, h.iso.map_zero])
    exact ⟨xe.symm.trans (congrArg RealSpace.raw vx), hz⟩
  · intro D h v hv z
    -- restriction commutes with taking real part; then take ignores restriction
    have e := (congrArg (J).reEnd (h.bundle_proj hv)).trans (rmap_re _ _).symm
    exact obs _ _ z ((congrArg (P).take e).trans (h.take_R _))

lemma zone_refl (hs : s.Good) : Zone s (P).D := by
  refine ⟨hs, hs.host, fun x hx => ?_⟩
  obtain ⟨l⟩ := lamp_exists hs
  exact (l.charts.psi_tube (by norm_num)).mpr (l.rad_lt hx.le).le

/-! ## Branches -/

lemma state (hp : p.Host) : p.Holds (work c) 0 (p.snap 0).ofReal (p.state 0) :=
  ((hp.data_high 0).lower (by unfold work high; omega)).holds hp.stage five_work

namespace Branches

variable {g : Grid c n} (hd : D ⊆ p.D) (hp : p.Host) (hv : (crop p D).Valid)
include hd hp hv

lemma state_eq : (crop p D).state 0 = (crop p D).project 0 (p.state 0) :=
  (Play.Crop.holds hd hv five_work (state hp)).encode_eq hv five_work

variable (read : ∀ v : State c, v.Has (work c) → ∀ z,
        g.read ((crop p D).project 0 v) z = g.read v z)
include read

/-- Restrict a nearby solution too. Even the bordered readout compatibility
persists under the factoring condition on the readout: in computing the
change in initial state, restriction amounts to one fixed projection
(despite alignment depending on solution). -/
lemma trial {q : Play c} {u y z} (hq : q.Host) (ht : g.Trial p u y z q) :
    g.Trial (crop p D) u y z (crop q D) ∧
      (crop p D).delta (crop q D) ≤ p.delta q := by
  have he := Play.Crop.stage D ht.stage
  have hd' : D ⊆ q.D := by rw [ht.stage]; exact hd
  have hc := Play.Crop.candidate hd' hq.candidate
  refine ⟨⟨he, ht.feed, hc, ?_⟩, ?_⟩
  · obtain ⟨_, op⟩ := hv.project_op c (work c)
    rw [state_eq hd' hq (by rwa [he]), state_eq hd hp hv, he,
      ←(op 0).sub (state hq).has (state hp).has,
      read _ ((state hq).has.sub (state hp).has), ht.read]
  · exact Play.Crop.delta hd hp.stage hv hp.solves hq.solves ht.stage

lemma branch (hg : g.Works p) {B} (hB : Box B) (b : Branch p g false B) :
    ∃ b' : Branch (crop p D) g false B,
      (∀ x, b'.knob x = b.knob x) ∧ (∀ x, b'.play x = crop (b.play x) D) := by
  have hb : ∀ᶠ x in 𝓝 0, (b.play x).Host :=
    eventually_of_follows (fun _ hx => (b.near hp hg (by simp) hB hx).host hp)
  have both := (hb.and b.trial).mono fun x h => trial hd hp hv read h.1 h.2
  have z : crop (b.play 0) D = crop p D := by rw [b.origin.2]
  refine ⟨⟨b.knob, fun x => crop (b.play x) D, ⟨b.origin.1, z⟩,
    both.mono (fun _ h => h.1), b.cont_knob, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  have ht : Tendsto (fun x => p.delta (b.play x)) (𝓝 0) (𝓝 0) := by
    simpa only [Play.delta, b.origin.2, dist_self] using
      (tendsto_const_nhds (x := p.monitor p.toStage)).dist b.cont.tendsto
  change Tendsto (fun x : Param p n B => _) (𝓝 0) (𝓝 ((crop (b.play 0) D).monitor _))
  rw [z, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [both] with x hx
  rw [dist_comm]
  exact hx.2

end Branches

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.H1
