module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet.Law
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains

/-!
# Tangency for augmented motion

Part of the implementation of BasicReal, Seam, TangencyAPI.
Use the finite tape velocity formulas to differentiate, then put
the three ingredients (chart, law and velocity) together to obtain
the pointwise tangency identities. Also establish linearity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive
open Set Filter Topology
open Source (Config Slots)
open Cyl ER

variable {c : Config} {p q : Play c} {u v : Feed ℝ} {x y : Run c ℝ}
  {I J : Set ℝ} {k : ℕ} {free : Bool} {t : ℝ}

lemma event (p : Play c) (t) : (p.slots t).pose.event t = p.ray t := rfl

def SmoothBase (p : Play c) := COn ⊤ p.par.base.data (tube 1)

lemma smoothBase (hs : p.Settings) : SmoothBase p :=
  fun _ hz => Ports.base_data (by rw [top_add]; exact hs.base) hz

lemma smoothBase_same (hs : SmoothBase p) (he : q.toStage = p.toStage) : SmoothBase q := by
  unfold SmoothBase; rwa [he]

def V (p : Play c) (t) := Source.velocityTape
  (tape _ p.par.base.data (p.ray t)) (tape _ p.g (p.ray t)) p.rates (p.slots t)

-- Name the type of a velocity Jacobian. Spell out as an operator on
-- normed spaces, to keep instance paths through multilinear calculus
-- inexpensive.

abbrev Operator (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] := E →L[ℝ] F

abbrev MotionJac (c : Config) :=
  Operator (Source.DTape c.arity × Source.GTape c.arity × Rates × ℝ × Slots c) (Slots c)

def dV (p : Play c) (t : ℝ) : MotionJac c :=
  Source.velJac (tape _ p.par.base.data (p.ray t)) (tape _ p.g (p.ray t)) p.rates (p.slots t)

def LV (p : Play c) (u : Feed ℝ) (x : Run c ℝ) (t) :=
  dV p t (0, tape _ x.g (p.ray t), u.rates, 0, x.slots t)

variable [c.Ready]

namespace Base
variable (b : Base p I k) (hs : SmoothBase p)
include b hs

omit [c.Ready] in
lemma usable (ht : t ∈ I) :
    Source.Usable k p.par.base p.g p.rates t (p.slots t) :=
  have hz := b.ray_mem ht
  ⟨b.feed.rates, b.ok.pose _ ht, (event p t).symm ▸ b.ok.temporal _ hz,
    (event p t).symm ▸ b.reg.g _ hz,
    (event p t).symm ▸ (hs _ (b.small hz)).lower le_top⟩

lemma VE (ht : t ∈ I) : p.velocity t = V p t := by
  have h := Source.velocity_eq ((b.usable hs ht).of_le
    (le_self_add.trans (c.arity_one_W.trans (Nat.cast_le.mpr b.lo))))
  rw [event] at h; exact h

lemma LE (u) (hx : p.Reg I c.W x) (ht : t ∈ I) :
    p.linVelocity u x t = LV p u x t := by
  have hdx := (hx.g _ ((event p t).symm ▸ b.ray_mem ht)).lower c.arity_one_W
  have h := Source.linVelocity_eq
    ((b.usable hs ht).of_le (c.arity_one_W.trans (Nat.cast_le.mpr b.lo)))
    hdx u.rates (x.slots t)
  rw [event] at h; exact h

lemma L_congr (hx : p.Reg I c.W x) (hy : p.Reg I c.W y) (he : p.Same I x y)
    (hd : UniqueDiffOn ℝ (p.slab I)) (ht : t ∈ I) (u) :
    p.linVelocity u x t = p.linVelocity u y t := by
  have hz := b.ray_mem ht
  have hj := jet_unique (b.lab_unique hd) hz (hx.g _ hz) (hy.g _ hz)
    (eventually_mem_nhdsWithin.mono fun _ hm => he.g hm)
  rw [b.LE hs u hx ht, b.LE hs u hy ht, LV, LV, he.slots ht,
    hj.tape (le_self_add.trans c.arity_one_W)]

lemma L_add (u v) (hx : p.Reg I c.W x) (hy : p.Reg I c.W y) (ht : t ∈ I) :
    p.linVelocity (u+v) (x+y) t = p.linVelocity u x t + p.linVelocity v y t := by
  rw [b.LE hs _ (hx.add hy) ht, b.LE hs _ hx ht, b.LE hs _ hy ht]
  unfold LV
  rw [← map_add]
  have hz := b.ray_mem ht
  have hl : (c.arity : ℕ∞) ≤ c.W := le_self_add.trans c.arity_one_W
  exact congrArg (dV p t) (Prod.ext (zero_add _).symm
    (Prod.ext (tape_add ((hx.g _ hz).lower hl) ((hy.g _ hz).lower hl))
      (Prod.ext rfl (Prod.ext (zero_add _).symm rfl))))

lemma L_smul (r : ℝ) (u) (hx : p.Reg I c.W x) (ht : t ∈ I) :
    p.linVelocity (r • u) (r • x) t = r • p.linVelocity u x t := by
  rw [b.LE hs _ (hx.smul r) ht, b.LE hs _ hx ht]
  unfold LV
  rw [← map_smul]
  refine congrArg (dV p t) (Prod.ext (smul_zero _).symm
    (Prod.ext ?_ (Prod.ext rfl (Prod.ext (smul_zero _).symm rfl))))
  exact tape_clm (r • ContinuousLinearMap.id ℝ _)
    ((hx.g _ (b.ray_mem ht)).lower (le_self_add.trans c.arity_one_W))

lemma L_zero (ht : t ∈ I) : p.linVelocity 0 0 t = 0 := by
  simpa using b.L_smul hs 0 0 Play.Reg.zero ht

end Base

namespace Copy
variable (h : Copy p I q)
include h

omit [c.Ready] in
lemma ray (ht : t ∈ I) : q.ray t = p.ray t := h.phi (by simpa)

-- q.Settings may fail (inside support); only regularity of base needed.

variable (b : Base p I c.W) (hd : UniqueDiffOn ℝ (p.slab I))
include b hd

lemma jets (ht : t ∈ I) : JEq (p.ray t) c.W q.g p.g :=
  have hz := b.ray_mem ht
  jet_unique (b.lab_unique hd) hz (h.reg.g _ hz) (b.reg.g _ hz)
    (eventually_mem_nhdsWithin.mono fun _ hm => (h.same.g hm).symm)

lemma velocity (hs : SmoothBase p) (ht : t ∈ I) : q.velocity t = p.velocity t := by
  rw [(h.base b).VE (smoothBase_same hs h.stage) ht, b.VE hs ht]
  unfold V Play.rates
  rw [h.ray ht, h.stage, h.slots ht, h.feed,
    (h.jets b hd ht).tape (le_self_add.trans c.arity_one_W)]

lemma dV_eq (ht : t ∈ I) : dV q t = dV p t := by
  unfold dV Play.rates
  rw [h.ray ht, h.stage, h.slots ht, h.feed,
    (h.jets b hd ht).tape (by simpa using c.arity_one_W : ((c.arity+1 : ℕ) : ℕ∞) ≤ c.W)]

end Copy

namespace Plot
variable {f : ℝ → Play c} (h : Plot p I u f)
include h

lemma velocity_d (hs : SmoothBase p) (ht : t ∈ I) :
    HasDerivAt (fun r => (f r).velocity t) (p.linVelocity u (Play.dot f) t) 0 := by
  have hc := h.copy
  let q := f 0
  let g := fun r => (f r).g
  have hq := hc.base h.base
  have hu := (hq.usable (smoothBase_same hs hc.stage) ht).of_le c.arity_one_W
  have hg : CAt (c.arity+1) (Function.uncurry g) (0, (q.slots t).pose.event t) := by
    rw [event, hc.ray ht]
    exact (h.field _ (h.base.ray_mem ht)).lower (c.arity_one_W.trans (W_le c))
  have hd := Source.velocity_curve (g := g) hu hg
    ((hasDerivAt_affine p.rates u.rates 0).congr_of_eventuallyEq h.rates) (h.zd ht) rfl rfl
  rw [event] at hd
  change HasDerivAt _ (dV (f 0) t (0, tape _ (Play.dot f).g ((f 0).ray t), _, _, _)) 0 at hd
  rw [hc.dV_eq h.base h.unique ht, hc.ray ht] at hd
  rw [h.base.LE hs u h.small ht]
  refine hd.congr_of_eventuallyEq (h.stage.mono fun r he => ?_)
  change Source.velocity (f r).par.base _ _ _ _ =
    Source.velocity (f 0).par.base (f r).g (f r).rates t ((f r).slots t)
  rw [he, hc.stage]

lemma motion (hs : SmoothBase p) (ht : t ∈ I)
    (he : ∀ᶠ r in 𝓝 0, HasDerivAt (f r).slots ((f r).velocity t) t) :
    HasDerivAt (Play.dot f).slots (p.linVelocity u (Play.dot f) t) t := by
  have hd := variation_pd ((h.slots _ ht).lower (c.two_W.trans (W_le c))) ()
  simp only [scalar_pd] at hd
  have hv : deriv (Play.dot f).slots t = p.linVelocity u (Play.dot f) t :=
    hd.unique ((h.velocity_d hs ht).congr_of_eventuallyEq (he.mono fun _ h => h.deriv))
  rw [← hv]
  exact ((h.small.slots _ ht).diff h.base.one).hasDerivAt

lemma tangency (hs : p.Settings) (hp : EqOn (p.law.F p.g) p.force (p.lab I))
    (hR : Reads p (p.lab I) free)
    (he : ∀ t ∈ I, ∀ᶠ r in 𝓝 0, HasDerivAt (f r).slots ((f r).velocity t) t) :
    p.Tangency free I u f := by
  refine ⟨h.dot_reg, fun _ ht => h.motion (smoothBase hs) ht (he _ ht),
    fun _ => h.defect hp hR h.small ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun z hz => ?_, fun _ ht _ hw => h.snap ht hw, fun _ => h.zd⟩
  rw [(h.base.LG_eq h.small hz).self_of_nhds]; exact h.G_d hz

end Plot

/-! ## Translation and closure -/

section
omit [c.Ready]

lemma tr_ray (p : Play c) (τ t) :
    (tr p τ).ray t + X.cons τ 0 = p.ray (t+τ) := by
  unfold Play.ray
  rw [tr_phi, ← X.cons_add, add_zero]

lemma tr_feed (hf : Periodic p.force p.L) (m : ℤ) :
    (tr p (m*p.L)).feed = p.feed :=
  Prod.ext rfl (Prod.ext rfl (funext (echo hf m)))

lemma tr_base (b : Base p I k) (hf : Periodic p.force p.L) (m : ℤ)
    (hi : ∀ t ∈ J, t + m*p.L ∈ I) : Base (tr p (m*p.L)) J k :=
  ⟨b.stage, by rw [tr_feed hf]; exact b.feed,
    ⟨fun _ ht => b.ok.pose _ (hi _ ht), fun _ hz => b.ok.temporal _ (tr_lab b.stage m hi hz)⟩,
    tr_reg b.stage m hi b.reg, b.lo, b.hi⟩

lemma tape_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X 4 → E)
    (n : ℕ) (τ z) : tape n (shift τ f) z = tape n f (z + X.cons τ 0) :=
  tape_eq_iff.mpr fun _ _ => congrFun (pds_shift _ _ _) z

lemma tr_data (hp : p.par.Periodic p.L) (m : ℤ) (n : ℕ) (t) :
    tape n (tr p (m*p.L)).par.base.data ((tr p (m*p.L)).ray t) =
    tape n p.par.base.data (p.ray (t+m*p.L)) := by
  rw [← tr_ray, ← tape_shift, (hp.base m).data.shift_eq]; rfl

lemma tr_metric (p : Play c) (τ) (n : ℕ) (t) :
    tape n (tr p τ).g ((tr p τ).ray t) = tape n p.g (p.ray (t+τ)) := by
  rw [← tr_ray, ← tape_shift]; rfl

lemma tr_V (hp : p.par.Periodic p.L) (m : ℤ) (t) :
    V (tr p (m*p.L)) t = V p (t+m*p.L) := by
  unfold V; rw [tr_data hp, tr_metric]; rfl

lemma tr_dV (hp : p.par.Periodic p.L) (m : ℤ) (t) :
    dV (tr p (m*p.L)) t = dV p (t+m*p.L) := by
  unfold dV; rw [tr_data hp, tr_metric]; rfl

lemma tr_LV (hp : p.par.Periodic p.L) (m : ℤ) (u x t) :
    LV (tr p (m*p.L)) (u.shift (m*p.L)) (x.shift (m*p.L)) t = LV p u x (t+m*p.L) := by
  unfold LV; rw [tr_dV hp, ← tr_ray, ← tape_shift]; rfl

end

lemma tr_sol (h : p.Sol I) (b : Base p I c.W) (hs : SmoothBase p)
    (hp : p.par.Periodic p.L) (hf : Periodic p.force p.L) (m : ℤ)
    (hi : ∀ t ∈ J, t + m*p.L ∈ I) : (tr p (m*p.L)).Sol J := by
  have b' := tr_base b hf m hi
  refine ⟨b'.reg, b'.ok, fun z hz => ?_, fun t ht => ?_⟩
  · rw [F_tr b.stage hp]
    exact h.wave (tr_lab b.stage m hi hz)
  · rw [b'.VE (smoothBase_same hs rfl) ht, tr_V hp, ← b.VE hs (hi _ ht)]
    exact HasDerivAt.comp_add_const _ _ (h.slots _ (hi _ ht))

lemma periodic_sol (h : p.Sol p.block) (b : Base p p.block c.W)
    (hs : SmoothBase p) (hp : p.par.Periodic p.L) (he : p.Periodic) : p.Sol univ := by
  have each (t) : p.Sol {t} := by
    obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico b.stage.pos t 0).exists
    rw [zsmul_eq_mul, zero_add] at hn
    have hh := tr_sol h b hs hp he.force n (J := {t}) (by rintro _ rfl; exact ⟨hn.1, hn.2.le⟩)
    rwa [tr_eq he] at hh
  have hz {z} (hm : z ∈ p.lab univ) : z ∈ p.lab {z 0} := (lab_full p z).mpr ⟨hm, rfl⟩
  exact ⟨⟨fun t _ => (each t).reg.slots _ rfl, fun _ hm => (each _).reg.g _ (hz hm)⟩,
    ⟨fun t _ => (each t).ok.pose _ rfl, fun _ hm => (each _).ok.temporal _ (hz hm)⟩,
    fun _ hm => (each _).wave (hz hm), fun t _ => (each t).slots _ rfl⟩

lemma derivEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hd : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (he : EqOn f g I) {v} (hf : HasDerivAt f v t) (hg : DifferentiableAt ℝ g t) :
    HasDerivAt g v t := by
  rw [(hd _ ht).eq_deriv I
    (hf.hasDerivWithinAt.congr_of_mem (fun _ hm => he.symm hm) ht)
    hg.hasDerivAt.hasDerivWithinAt]
  exact hg.hasDerivAt

lemma glued (hv : p.Valid) (hs : p.Settings) (hg : p.feed.Good c)
    (h : p.Sol p.block) (hc : Copy p p.block q) (he : q.Periodic) : q.Sol univ := by
  have b := sol_base hv hg h
  have hd := hv.lip_block.uniqueDiffOn
  have hq := hc.base b
  have hR := reads_block (free := false) b hs
  have hl : q.Sol p.block := by
    refine ⟨hq.reg, hq.ok, fun z hz => ?_, fun t ht => ?_⟩
    · rw [hc.stage]
      rw [hc.lab] at hz
      exact hc.wave b h.wave hR hd hz
    · rw [hc.velocity b hd (smoothBase hs) ht]
      exact derivEq (uniqueDiffOn_Icc hv.pos) ht hc.same.slots (h.slots _ ht)
        ((hq.reg.slots _ ht).diff hq.one)
  rw [← hc.stage] at hl hq
  exact periodic_sol hl hq (smoothBase_same (smoothBase hs) hc.stage)
    (by rw [hc.stage]; exact hs.periodic) he

omit [c.Ready] in
lemma LWave (h : p.LinWith free I u x) : EqOn (LRes p free p.g x.g) u.force (p.lab I) := h.wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet
