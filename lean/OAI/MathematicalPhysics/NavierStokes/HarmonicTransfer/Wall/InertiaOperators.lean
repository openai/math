module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Inertia.Cloud
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Inertia.Column
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets

/-!
# The exterior quotient: operators

We instantiate `Algebraic` on the exterior quotient `Cloud`, building
the angular operators `cm` (mean), `ca` (angle derivative), `cf` (absolute
angular frequency) and the time derivative `ct`. We also supply the
`Vertical` operators up from the quotient on sheets to that on a bank.

## Angular multipliers

Products of angular terms vanish in the exterior quotient. The angular
mean therefore becomes multiplicative.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wall.Inertia

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale] {e : Reach}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X}

omit [Frame X] in
private lemma mean_coeff (f : Packet a) (i : Label) :
    mean f i = (if Label.m i = 0 then (1 : 𝓒) else 0) • f i := by
  rw [mean_apply]
  split
  · rw [one_smul]
  · rw [zero_smul]

lemma low_mean : Lowers e (mean (b := a)) :=
  fun _ _ _ hp => hp.mean

lemma low_da : Lowers e (da (b := a)) :=
  fun _ _ _ hp => hp.da

lemma low_scale {c : Label → 𝓒} (h : ∀ i, ‖c i‖ ≤ 1) :
    Lowers e (Pack.scale c h : Packet a →L[𝓒] Packet a) := by
  intro w p k hp
  refine ⟨hp.macro.scale h, fun x hx hz i => ?_⟩
  rw [Pack.scale_apply, TrigonometricField.smul_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans (hp.bound x hx hz i)

lemma low_am : Lowers e (am (b := a)) := low_scale _
lemma low_inv : Lowers e (amInv (b := a)) := low_scale _

section
omit [Frame X]
open Label

private lemma through (L : Packet a → Packet a) (c : ℤ → 𝓒)
    (hc : ∀ f i, L f i = c (m i) • f i) (p q : Packet a) :
    L (mean p * q) = mean p * L q := by
  apply Pack.ext
  intro i
  rw [hc, ← ((Pack.hasSum_mul _ _ _).const_smul _).tsum_eq, Pack.mul_apply]
  refine tsum_congr fun j => ?_
  rw [hc, mean_apply]
  split
  · rename_i h
    rw [map_sub m, h, sub_zero, mul_smul_comm]
  · rw [zero_mul, zero_mul, smul_zero]

private lemma mean_through (p q : Packet a) : mean (mean p * q) = mean p * mean q :=
  through mean (fun n => if n = 0 then 1 else 0) mean_coeff p q

private lemma am_through (p q : Packet a) :
    Packet.am (mean p * q) = mean p * Packet.am q :=
  through Packet.am (fun n => (|n| : ℤ)) am_apply p q

lemma da_da (p : Packet a) : da (da p) = -(Packet.am (Packet.am p)) := by
  refine Pack.ext fun i => ?_
  rw [Pack.neg_apply, da_apply, da_apply, am_apply, am_apply, smul_smul, smul_smul,
    im_eq, mul_mul_mul_comm, cI_mul_cI, neg_one_mul, neg_smul, ← sq, ← sq, Label.am,
    ← Int.cast_pow, ← Int.cast_pow, sq_abs]

lemma am_mean (p : Packet a) : Packet.am (mean p) = 0 := by
  refine Pack.ext fun i => ?_
  rw [am_apply, mean_apply, Pack.zero_apply]
  split
  · rename_i h
    rw [am_eq_zero.mpr h, zero_smul]
  · rw [smul_zero]

private lemma mean_am (p : Packet a) : mean (Packet.am p) = 0 := by
  refine Pack.ext fun i => ?_
  rw [mean_apply, am_apply, Pack.zero_apply]
  split
  · rename_i h
    rw [am_eq_zero.mpr h, zero_smul]
  · rfl

end

variable [Panel a] [Challenge]
variable {x y : Cloud e a} {f : Duo (Packet a)}

def cm : Cloud e a →+ Cloud e a := low_mean.descend
def ca : Cloud e a →+ Cloud e a := low_da.descend
def cf : Cloud e a →+ Cloud e a := low_am.descend

lemma Shadow.cm (h : Shadow e f x) : Shadow e (fun i => mean (f i)) (cm x) :=
  h.map low_mean

lemma Shadow.ca (h : Shadow e f x) : Shadow e (fun i => da (f i)) (ca x) :=
  h.map low_da

lemma Shadow.cf (h : Shadow e f x) : Shadow e (fun i => am (f i)) (cf x) :=
  h.map low_am

lemma Shadow.sub_cm (h : Shadow e f x) :
    Shadow e (fun i => pane (f i)) (x - Inertia.cm x) :=
  (h.sub h.cm).congr fun _ => (eq_sub_iff_add_eq.mpr ((add_comm ..).trans (mean_add_pane _)))

section
variable (x y)

lemma cm_cm : cm (cm x) = cm x :=
  (sample_spec x).cm.cm.transfer (sample_spec x).cm fun _ => mean_mean _

/-- Every angular field vanishes in the dry world in this region
(on picking an angular representative). -/
lemma shy_sub : Shy (x - cm x) := by
  have h := (sample_spec x).sub_cm
  apply h.shy
  intro z hz hz' i
  have ho := h.halo.dry.macro.core.zero_far (mean_pane _) hz (e.beyond hz')
  exact congrArg (fun q : Pack Label 𝓒 => q i) ho

lemma cm_ca : cm (ca x) = 0 :=
  (sample_spec x).ca.cm.transfer .zero fun _ => mean_da _

lemma cm_cf : cm (cf x) = 0 :=
  (sample_spec x).cf.cm.transfer .zero fun _ => mean_am _

lemma ca_mul : ca (x * y) = ca x * y + x * ca y :=
  let h := sample_spec x
  let g := sample_spec y
  (h.mul g).ca.transfer ((h.ca.mul g).add (h.mul g.ca)) fun _ => da_mul _ _

lemma cm_through : cm (cm x * y) = cm x * cm y :=
  let h := sample_spec x
  let g := sample_spec y
  (h.cm.mul g).cm.transfer (h.cm.mul g.cm) fun _ => mean_through _ _

lemma cf_through : cf (cm x * y) = cm x * cf y :=
  let h := sample_spec x
  let g := sample_spec y
  (h.cm.mul g).cf.transfer (h.cm.mul g.cf) fun _ => am_through _ _

end

lemma shy_cm (h : cm x = 0) : Shy x := by
  simpa only [h, sub_zero] using shy_sub x

lemma mul_cm (x) (h : cm y = 0) : x * y = cm x * y := by
  rw [← sub_eq_zero, ← sub_mul]
  exact (shy_sub x).mul (shy_cm h)

lemma cf_mul_cm (x) (h : cm y = 0) : cf (x * y) = x * cf y := by
  rw [mul_cm x h, cf_through, ← mul_cm x (cm_cf y)]

lemma ca_mul_cm (x) (h : cm y = 0) : ca (x * y) = x * ca y := by
  rw [ca_mul, (shy_cm (cm_ca x)).mul (shy_cm h), zero_add]

lemma cm_mul (x y : Cloud e a) : cm (x * y) = cm x * cm y := by
  have z : cm (y - cm y) = 0 := by rw [map_sub, cm_cm, sub_self]
  rw [← sub_add_cancel y (cm y), mul_add, map_add, mul_cm x z, cm_through, z,
    mul_zero, zero_add, mul_comm x, cm_through, mul_comm, sub_add_cancel]

lemma unique_angular (m : cm x = 0) (h : cf x = 0) : x = 0 := by
  have s := sample_spec x
  have e := (s.cf.map low_inv).transfer s.sub_cm fun _ => amInv_am _
  rw [m, sub_zero, h, map_zero] at e
  exact e.symm

end

/-!
## Horizontal operators

On the exterior quotient the axial derivative vanishes and reduction
is just projection onto the angular modes. The time derivative descends
and completes the algebra structure used in `Column`.
-/

section
lemma small_rate (w : Width) {z : 𝓡} (hz : e.radius < ‖z‖) :
    zRate w z ≤ e.ε := by
  refine (min_le_right ..).trans (le_trans ?_ e.tiny)
  have hm : 0 < min e.radius ‖P‖ :=
    lt_min ((Real.exp_pos _).trans_le e.large) (by tfast)
  exact div_le_div₀ (Real.exp_pos _).le ((w.zNum_le z).trans (by tfast))
    hm (le_min ((min_le_right ..).trans w.le_zFar)
      ((min_le_left ..).trans (hz.le.trans (le_max_right ..))))

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X} [Panel a]

omit [Panel a] [Model X X₀] in
private lemma patch {x : X} (hz : x ∈ e.zone) : ZPatch (Frame.z x) ⊆ (e.zone : Set X) := by
  intro y hy
  change _ < ‖Frame.z y‖
  rw [(mem_zPatch.mp hy).norm (Width.narrow.inv_zMax_lt.trans (e.beyond hz))]
  exact hz

lemma low_dt : Lowers e (dt (b := a)) := by
  intro w p k hp
  refine ⟨hp.macro.dt, fun x hx hz => ?_⟩
  have hk : 0 ≤ k := (hp.bound x hx hz).nonneg.1
  have ht := mul_le_of_le_one_left hk w.tRate_lt_one.le
  have h := (hp.bound.restrict (patch hz)).dt_far hp.macro (e.beyond hz)
  exact (h x hx (ZNear.refl ..)).mono ⟨ht, ht, ht⟩

lemma tiny_dz {w} {p : Packet a} (hp : Bnd w e.zone p 1) : Bnd w e.zone (dz p) e.ε := by
  refine ⟨hp.macro.dz, fun x hx hz => ?_⟩
  have h := (hp.bound.restrict (patch hz)).dz_rate_far hp.macro (e.beyond hz) (small_rate w hz)
  have he := (mul_one e.ε).le
  exact (h x hx (ZNear.refl ..)).mono ⟨he, he, he⟩

variable [Challenge] {x y : Cloud e a} {f g : Duo (Packet a)}

def ct : Cloud e a →+ Cloud e a := low_dt.descend

lemma Shadow.ct (h : Shadow e f x) : Shadow e (fun i => dt (f i)) (ct x) :=
  h.map low_dt

lemma cm_one : cm (1 : Cloud e a) = 1 :=
  Shadow.one.cm.transfer .one fun _ => Sole.one.mean_eq

def meanHom : Cloud e a →+* Cloud e a where
  __ := cm
  map_one' := cm_one
  map_mul' := cm_mul

instance : Algebraic (Cloud e a) where
  Deep := Depth
  half := number (1 / 2)
  Mean := meanHom
  Dt := ct
  Da := ca
  Freq := cf
  half_spec := half_eq
  dt_mul x y :=
    let h := sample_spec x
    let g := sample_spec y
    (h.mul g).ct.transfer ((h.ct.mul g).add (h.mul g.ct)) fun _ => pd_mul _ _ _
  dt_da x := (sample_spec x).ca.ct.transfer (sample_spec x).ct.ca fun _ => pd_da _ _
  mean_dt x := ((sample_spec x).cm.ct.transfer (sample_spec x).ct.cm fun _ => pd_mean _ _).symm
  freq_dt x := by
    refine ((sample_spec x).cf.ct.transfer (sample_spec x).ct.cf ?_).symm
    intro i
    refine Pack.ext fun l => ?_
    rw [dt, pd_apply, am_apply, am_apply, pd_apply, map_smul]
  freq_mean x := (sample_spec x).cm.cf.transfer .zero fun _ => am_mean _
  mean_idem := cm_cm
  mean_da := cm_ca
  da_sq x := (sample_spec x).ca.ca.transfer (sample_spec x).cf.cf.neg fun _ => da_da _
  da_mul_ang x _ h := ca_mul_cm x h
  freq_mul_ang x _ h := cf_mul_cm x h
  ang_mul_ang h g := (shy_cm h).mul (shy_cm g)
  unique := unique_angular
  deep_trivial := Depth.trivial
  deep_eq_zero := Depth.eq_zero
  deep_add := Depth.add
  deep_mul := Depth.mul
  deep_mean h := h.map low_mean
  deep_freq h := h.map low_am

/-! ## Dictionary for horizontal operators -/

lemma Shadow.mean (h : Shadow e f x) : Shadow e (fun i => mean (f i)) (Mean x) := h.cm
lemma Shadow.dt (h : Shadow e f x) : Shadow e (fun i => dt (f i)) (Dt x) := h.ct
lemma Shadow.da (h : Shadow e f x) : Shadow e (fun i => da (f i)) (Da x) := h.ca
lemma Shadow.am (h : Shadow e f x) : Shadow e (fun i => am (f i)) (Freq x) := h.cf
lemma Shadow.pane (h : Shadow e f x) : Shadow e (fun i => pane (f i)) (Ang x) := h.sub_cm

lemma Shadow.half : Shadow e (fun _ => ((1 / 2 : 𝓡) • 1 : Packet a)) half :=
  Shadow.number (by tfast)

lemma Shadow.faint_linear (h : Shadow e f x) (L : Packet a →L[𝓒] Packet a)
    (hL : ∀ ⦃w p⦄, Bnd w e.zone p 1 → Bnd w e.zone (L p) e.ε) :
    Shadow e (fun i => L (f i)) 0 :=
  zero_iff.mpr (h.halo.map_cost hL)

lemma Shadow.dz (h : Shadow e f x) : Shadow e (fun i => dz (f i)) 0 :=
  h.faint_linear _ (fun _ _ => tiny_dz)

lemma Shadow.kp (h : Shadow e f x) : Shadow e (fun i => kp (f i)) 0 := by
  apply h.faint_linear
  intro w p hp
  apply bnd hp.macro.kp
  intro z hz hz' l
  have : Packet.kp p l z = 0 := by
    rw [kp_apply]
    split
    · rename_i hl
      by_contra hn
      exact hl.not_low (hp.macro.core.low_far hz (e.beyond hz') hn)
    · rfl
  rw [this, norm_zero]
  exact e.pos.le

lemma Shadow.boost (h : Shadow e f x) : Shadow e (fun i => boost (f i)) x := by
  have h' := h.faint_linear (Packet.boost - .id _ _) (by
    intro w p hp
    change Bnd w e.zone (Packet.boost p - p) _
    apply bnd (hp.macro.boost.sub hp.macro)
    intro z hz hz' l
    rw [Pack.sub_apply, boost_apply, TrigonometricField.sub_apply, TrigonometricField.smul_apply]
    have eq : Label.cr l • p l z = p l z := by
      by_cases hp' : p l z = 0
      · rw [hp', smul_zero]
      rw [(hp.macro.core.low_far hz (e.beyond hz') hp').cr_eq, one_smul]
    rw [eq, sub_self, norm_zero]
    exact e.pos.le)
  exact ((h'.add h).rewrite (zero_add _)).congr fun _ => (sub_add_cancel ..).symm

lemma Shadow.relax_zero (h : Shadow e f 0) : Shadow e (fun i => relax (f i)) 0 :=
  zero_iff.mpr ((zero_iff.mp h).map (low_scale Label.norm_inv_cr_le))

lemma Shadow.red (h : Shadow e f x) : Shadow e (fun i => red (f i)) (Ang x) :=
  ((h.mean.dz.relax_zero.add h.pane).rewrite (zero_add _)).congr fun _ => red_eq _

lemma Shadow.gz (h : Shadow e f x) : Shadow e (fun i => gz (f i)) (Mean x) :=
  ((h.mean.boost.add h.pane.dz).rewrite (add_zero _)).congr fun _ => gz_eq _

end

/-!
## Vertical operators

The exterior quotient vertical operations between sheets and a bank.
Vertical integrations here refer to the continuum model (Engine),
not addressing any within-cell moments.
-/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X} [Panel a]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y] {b : Tile Y} [Panel b]

variable {L : Packet a →L[𝓒] Packet b}

lemma drops (h : Vert L) : Lowers e L := by
  intro w p k hp
  refine ⟨h.isMacro hp.macro, h.wOver_local hp.bound fun z _ _ hzx hz => ?_⟩
  change _ < ‖Frame.z z‖
  rw [hzx]
  exact hz

variable [Challenge]

lemma vertical (h : Vert L) : Commutes (drops (e := e) h).descend where
  mean x :=
    let s := sample_spec x
    (s.map (drops h)).mean.transfer (s.mean.map (drops h)) fun _ => (h.mean _).symm
  dt x :=
    let s := sample_spec x
    (s.map (drops h)).dt.transfer (s.dt.map (drops h)) fun _ => (h.dt _).symm
  freq x := by
    have s := sample_spec x
    apply (s.map (drops h)).am.transfer (s.am.map (drops h))
    obtain ⟨_, _, hm⟩ := h
    intro i
    refine Pack.ext fun l => ?_
    rw [hm, am_apply, am_apply, hm, map_smul]
  deep g := Depth.map g _

end

variable [Challenge]

abbrev CS (e : Reach) := Cloud e slab
abbrev CY (e : Reach) := Cloud e ySlab

/-- Vertical linear maps for a bank. -/
@[no_expose] def tower (e : Reach) : Vertical (CS e) (CY e) where
  up := (drops vert_liftY).descend
  all := (drops (vert_intY .core)).descend
  pre := (drops vert_priY).descend
  up_law := vertical vert_liftY
  all_law := vertical (vert_intY .core)
  pre_law := vertical vert_priY
  all_mul_up x y :=
    let s := sample_spec x
    let t := sample_spec y
    ((s.mul (t.map (drops vert_liftY))).map (drops (vert_intY .core))).transfer
      ((s.map (drops (vert_intY .core))).mul t) fun _ => intY_mul_liftY _ _ _

variable {f : Duo Skt} {g : Duo Ypk} {x : CS e} {y : CY e}

lemma Shadow.liftY (h : Shadow e f x) : Shadow e (fun i => liftY (f i)) ((tower e).up x) :=
  h.map (drops vert_liftY)

lemma Shadow.intY (h : Shadow e g y) : Shadow e (fun i => intY .core (g i)) ((tower e).all y) :=
  h.map (drops (vert_intY .core))

lemma Shadow.priY (h : Shadow e g y) : Shadow e (fun i => priY (g i)) ((tower e).pre y) :=
  h.map (drops vert_priY)

lemma Shadow.uppY (h : Shadow e g y) :
    Shadow e (fun i => uppY .core (g i)) ((tower e).up ((tower e).all y) - (tower e).pre y) :=
  (h.intY.liftY.sub h.priY).congr fun _ => by
    rw [uppY_apply, lowY_apply, ite_eq_right (by decide)]

end HarmonicTransfer.Wall.Inertia

end

end OAI.MathematicalPhysics.NavierStokes
