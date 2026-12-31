module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.BracketAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Run
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Frame jet lemmas

Local regularity and finite-jet dependence for frame quantities.
`Space`: joint families of pose and spatial metric slice; `Plot` for
spacetime and frame (pose + angle). Smoothness of tape models follows
from applying these joint family results to polynomial representatives.
`Twin` for dependence on finite jets only.

Resources in Motion / velocity arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FJ

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Filter Topology Cyl

variable {c : Config} {k : ℕ∞} {n : ℕ}

open scoped EO Est

section Families

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P} {v : P → Rates} {z w : P → Pose c} {g : P → X 3 → Mat 4}

structure Space (k : ℕ∞) (z : P → Pose c) (g : P → X 3 → Mat 4) (p : P) : Prop where
  reg : CAt k z p
  valid : (z p).Valid
  field : CAt k (Function.uncurry g) (p, (z p).center)
  temp : Temporal (g p (z p).center)

theorem anchor (hz : CAt k z p) (hv : (z p).Valid) :
    CAt k (fun q : P × Stage => (z q.1).cot (lift q.2)) (p, pole) := by
  have e : CAt k (fun q : P × Stage => (z q.1, lift q.2)) (p, pole) := by est [lift_reg]
  exact e.thenPost ((hv.smooth_cot _).lower le_top)

theorem ray_ne {a : Pose c} (h : a.Valid) : a.ray.2 ≠ 0 :=
  fun e => h.ray_neg.ne (congrFun e 0)

theorem generator (hz : CAt k z p) (hv : (z p).Valid) (hw : CAt k w p) :
    CAt k (fun q => fiber ((z q.1).field (w q.1)) q.2) (p, pole) := by
  have e : CAt k (fun q : P × Stage => (z q.1, w q.1, q.2.1)) (p, pole) := by est
  have ef := e.thenPost ((hv.smooth_field _ _).lower le_top)
  dsimp only at ef
  unfold fiber; est

theorem Space.h (hf : Space k z g p) (hw : CAt k w p) :
    CAt k (fun q => (z q.1).h (w q.1) (g q.1) q.2) (p, pole) := by
  have ha := anchor hf.reg hf.valid
  have hb := CAt.thenPost (contDiffAt_fst.prodMk ha.fst) hf.field
  have hr := (Ray.radicand_zero_pos hf.temp).mpr (ray_ne hf.valid)
  have hc := CAt.thenPost (hb.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk ha.snd))
    ((Ray.ham_reg hf.temp hr).lower le_top)
  exact hc.neg.sub (generator hf.reg hf.valid hw)

theorem target_reg (hv : CAt k v p) : CAt k (fun q => target c (v q)) p := by
  simpa only [targetL_apply] using hv.clm (targetL c)

theorem Space.vel (hf : Space (k+c.N+1) z g p) (hv : CAt k v p) :
    CAt k (fun q => poseVel (g q) (v q) (z q)) p := by
  have he := read_reg c (n := k) (p := p) (f := fun q => (z q).h 0 (g q))
    (hf.h (w := fun _ => 0) contDiffAt_const)
  have hr := he.sub (target_reg (c := c) hv).fst
  have hz := hf.reg.lower (l := k) (by enat_omega)
  exact CAt.thenPost (hz.prodMk hr) ((hf.valid.smooth_unaction _).lower le_top)

variable {z w : P → Frame c} {t : P → ℝ} {g : P → GField}

structure Plot (k : ℕ∞) (z : P → Frame c) (g : P → GField) (t : P → ℝ) (p : P) : Prop where
  reg : CAt k z p
  valid : (z p).Valid
  time : CAt k t p
  field : CAt k (Function.uncurry g) (p, (z p).1.event (t p))
  temp : Temporal (g p ((z p).1.event (t p)))

namespace Plot

theorem lower {l} (hf : Plot k z g t p) (hl : l ≤ k) : Plot l z g t p :=
  ⟨hf.reg.lower hl, hf.valid, hf.time.lower hl, hf.field.lower hl, hf.temp⟩

theorem space (hf : Plot k z g t p) :
    Space k (fun q => (z q).1) (fun q x => g q (X.cons (t q) x)) p := by
  refine ⟨hf.reg.fst, hf.valid, ?_, hf.temp⟩
  have ht := hf.time
  have hx : CAt k (fun y => (y.1, X.cons (t y.1) y.2)) (p, (z p).1.center) := by est
  exact hx.thenPost hf.field

theorem h (hf : Plot k z g t p) (hw : CAt k w p) :
    CAt k (Function.uncurry (fun q => (z q).h (w q) (g q) (t q))) (p, pole) :=
  hf.space.h (w := fun q => (w q).1) hw.fst

theorem cyl (hf : Plot (k+1) z g t p) :
    CAt k (fun q => spin (g q.1) (t q.1) ((z q.1).1.cot (lift q.2))) (p, pole) := by
  have hg := hf.lower (l := k) (by enat_omega)
  have ha := anchor hg.space.reg hg.valid
  have ht : CAt k (fun q => t q.1) (p, pole) := hg.time.comp _ contDiffAt_fst
  have hs := spin_cAt_joint (t := t p) (z := (z p).1.ray) hf.field hf.temp
    hf.valid.ray_neg.ne
  exact CAt.thenPost (contDiffAt_fst.prodMk (ht.prodMk ha)) hs

theorem spin (hf : Plot (k+1) z g t p) (hw : CAt k w p) :
    CAt k (Function.uncurry (fun q => (z q).spin (w q) (g q) (t q))) (p, pole) := by
  have he : CAt k (fun q => (w q.1).2) (p, pole) := by est
  exact hf.cyl.sub he

theorem vel (hf : Plot (k+c.N+1) z g t p) (hv : CAt k v p) :
    CAt k (fun q => frameVel (g q) (v q) (t q) (z q)) p := by
  have hs := (hf.lower (l := k+1) (by enat_omega)).cyl
  have hr := hs.left
  have ht := (target_reg (c := c) hv).snd
  exact (hf.space.vel hv).prodMk (hr.sub ht)

theorem error (hf : Plot (k+c.N+1) z g t p) (hw : CAt (k+c.N+1) w p)
    (hv : CAt k v p) :
    CAt k (fun q => (z q).error (w q) (g q) (v q) (t q)) p := by
  have hr := read_reg c (hf.h hw)
  have hs := ((hf.lower (l := k+1) (by enat_omega)).spin (hw.lower (by enat_omega))).left
  exact (hr.prodMk hs).sub (target_reg hv)

theorem static {G : GField} (hg : CAt k G ((z p).1.event (t p)))
    (ht : Temporal (G ((z p).1.event (t p))))
    (hz : (z p).Valid) (hr : CAt k z p) (hs : CAt k t p) :
    Plot k z (fun _ => G) t p :=
  ⟨hr, hz, hs, hg.comp (p, _) contDiffAt_snd, ht⟩

end Plot

end Families

section Model

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P}

abbrev Jet (d n : ℕ) := Tape (Fin d) (Mat 4) n

theorem center {z : P → Pose c} (hz : CAt k z p) (hv : (z p).Valid) :
    CAt k (fun q => (z q).center) p :=
  CAt.thenPost (hz.prodMk (contDiffAt_const (c := focus))) ((hv.smooth_fwd _).lower le_top)

theorem event {z : P → Pose c} {t : P → ℝ} (hz : CAt k z p) (hv : (z p).Valid)
    (ht : CAt k t p) : CAt k (fun q => (z q).event (t q)) p := by
  have h := center hz hv
  unfold Pose.event; est

theorem Space.model {z : P → Pose c} {b : P → Jet 3 n} (hz : CAt k z p)
    (hv : (z p).Valid) (hb : CAt k b p) (ht : Temporal (b p).value) :
    Space k z (fun q => (b q).evalAt (z q).center) p := by
  refine ⟨hz, hv, Tape.cAt_evalAt_family hb (center hz hv) _, ?_⟩
  rwa [Tape.evalAt_self]

theorem Plot.model {z : P → Frame c} {b : P → Jet 4 n} (hz : CAt k z p)
    (hv : (z p).Valid) (hb : CAt k b p) (ht : Temporal (b p).value) :
    Plot k z (fun q => (b q).evalAt ((z q).1.event 0)) (fun _ => 0) p := by
  refine ⟨hz, hv, contDiffAt_const,
    Tape.cAt_evalAt_family hb (event hz.fst hv (contDiffAt_const (c := 0))) _, ?_⟩
  rwa [Tape.evalAt_self]

end Model

section twin
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x y : E} {f g : E → F}

/-- Like `JEq`, but allowing different base points (e.g., different times). -/
structure Twin (x y : E) (k : ℕ∞) (f g : E → F) : Prop where
  left : CAt k f x
  right : CAt k g y
  jets (w : List ι) : w.length ≤ k → pds w f x = pds w g y

namespace Twin

theorem lower (h : Twin x y k f g) {l} (hl : l ≤ k) : Twin x y l f g :=
  ⟨h.left.lower hl, h.right.lower hl, fun w hw => h.jets w (hw.trans hl)⟩

theorem value (h : Twin x y k f g) : f x = g y := h.jets [] (by simp)

theorem eval [Fintype ι] (h : CAt n f x) (y : E) :
    Twin x y n f ((tape n f x).evalAt y) :=
  ⟨h, Tape.cAt_evalAt _ _ _, fun w hw => tape_eq_iff.mp
    (Tape.tape_evalAt (tape_symm h) y).symm w (Nat.cast_le.mp hw)⟩

theorem shift (h : Twin x y k f g) (δ : E) (he : δ+x = y) :
    JEq x k f (fun z => g (δ+z)) := by
  subst y
  have hd : CAt k (fun z => δ+z) x := contDiffAt_const.add contDiffAt_id
  refine ⟨h.left, hd.thenPost h.right, fun w hw => (h.jets w hw).trans ?_⟩
  simp_rw [add_comm δ, pds_comp_add_right]

theorem tapes [Fintype ι] (h : Twin x y k f g) (n : ℕ) {l : ℕ∞} (hl : l+n ≤ k) :
    Twin x y l (tape n f) (tape n g) := by
  refine ⟨h.left.tape n hl, h.right.tape n hl, fun w hw => ?_⟩
  ext u
  rw [← pds_apply w ((h.left.tape n hl).lower hw),
      ← pds_apply w ((h.right.tape n hl).lower hw)]
  change pds w (pds u.val f) x = pds w (pds u.val g) y
  rw [← pds_append, ← pds_append]
  exact h.jets _ (by have := u.property; rw [List.length_append]; enat_omega)

end Twin
end twin

theorem Twin.spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : X 4 → F} {t s : ℝ} {x : X 3}
    (h : Twin (X.cons t x) (X.cons s x) k f g) :
    JEq x k (fun y => f (X.cons t y)) (fun y => g (X.cons s y)) := by
  have e (y : X 3) : X.cons (s-t) 0 + X.cons t y = X.cons s y := by
    funext i; cases i using Fin.cases <;> simp
  have hr : CAt k (X.cons t) x := by change CAt k (fun y => X.cons t y) x; est
  have he := (h.shift _ (e x)).pre hr
  simpa only [Function.comp_def, e] using he

section
variable {z : Pose c} {f g : X 3 → Mat 4}

theorem cot_reg (hz : z.Valid) : CAt ⊤ (fun u => z.cot (lift u)) pole :=
  CAt.thenPost (contDiffAt_const.prodMk (lift_reg pole)) (hz.smooth_cot _)

theorem pose_jeq (hz : z.Valid) (h : JEq z.center k f g) (ht : Temporal (f z.center))
    (w : Pose c) : JEq pole k (z.h w f) (z.h w g) := by
  have hc := (cot_reg hz).lower (l := k) le_top
  have hp := (h.pre (p := fun u => (z.cot (lift u)).1) (y := pole) hc.fst).prodMk (JEq.refl
    ((contDiffAt_const (c := (0 : ℝ))).prodMk hc.snd))
  have hr := (Ray.radicand_zero_pos ht).mpr (ray_ne hz)
  have hh := hp.post (((Ray.ham_reg ht hr).lower le_top).neg)
  exact hh.sub (JEq.refl (fiber_reg ((hz.field_reg w _).lower le_top)))

theorem jeq_vel (hz : z.Valid) (h : JEq z.center ((c.N : ℕ∞)+1) f g)
    (ht : Temporal (f z.center)) (v : Rates) :
    poseVel f v z = poseVel g v z := by
  have he := pose_jeq hz h ht 0
  have hr : read c (z.h 0 f) = read c (z.h 0 g) := by
    funext i; rw [read_pds _ he.left, read_pds _ he.right]
    exact he.jets _ (by exact_mod_cast i.word_len)
  unfold poseVel; rw [hr]
end

section
variable {z : Frame c} {f g : GField} {t s : ℝ}

theorem spin_eq_tape_ev (hz : z.Valid) (hf : CAt 1 f (z.1.event t))
    (ht : Temporal (f (z.1.event t))) :
    ∀ᶠ u in 𝓝 pole, let a := z.1.cot (lift u)
      spin f t a = spinTape (tape 1 f (Ray.event t a)) a.2 := by
  have hc := cot_reg hz
  have he : CAt ⊤ (fun u => Ray.event t (z.1.cot (lift u))) pole := by
    unfold Ray.event; est
  have hb := HamOK.temporal ht (ray_ne hz)
  have hp := (he.lower le_top).thenPost hf
  have hr := (hp.prodMk (hc.lower le_top).snd).continuousAt
  filter_upwards [hr.eventually hb.eventually,
      he.continuousAt.eventually (hf.ev (by simp))] with u hu hv
  exact spin_eq_tape hu hv

theorem Twin.cyl (h : Twin (z.1.event t) (z.1.event s) (k+1) f g)
    (hz : z.Valid) (ht : Temporal (f (z.1.event t))) :
    JEq pole k (fun u => spin f t (z.1.cot (lift u))) (fun u => spin g s (z.1.cot (lift u))) := by
  have hh := h.tapes 1 (l := k) (by simp)
  have hs := hh.spatial
  have hc := (cot_reg hz).lower (l := k) le_top
  have hb := (hs.pre (p := fun u => (z.1.cot (lift u)).1) (y := pole) hc.fst).prodMk
    (JEq.refl hc.snd)
  have hj := hb.post ((spinTape_cAt (J := tape 1 f (z.1.event t)) ht hz.ray_neg.ne).lower le_top)
  have hf := spin_eq_tape_ev hz (h.left.lower (by enat_omega)) ht
  rw [h.value] at ht
  have hg := spin_eq_tape_ev hz (h.right.lower (by enat_omega)) ht
  exact (JEq.of_eq hj.left (hf.mono fun _ e => e.symm)).symm.trans
    (hj.trans (JEq.of_eq hj.right (hg.mono fun _ e => e.symm)))

theorem Twin.vel (h : Twin (z.1.event t) (z.1.event s) ((c.N : ℕ∞)+1) f g)
    (hz : z.Valid) (ht : Temporal (f (z.1.event t))) (v : Rates) :
    frameVel f v t z = frameVel g v s z := by
  have hp := jeq_vel hz h.spatial ht v
  have hs : spin f t z.1.ray = spin g s z.1.ray := (h.cyl hz ht).value
  unfold frameVel
  rw [hp, hs]

theorem Twin.coeff (h : Twin (z.1.event t) (z.1.event s) ((c.N : ℕ∞)+2) f g)
    (hz : z.Valid) (ht : Temporal (f (z.1.event t))) (v : Rates) :
    z.coeff f v t = z.coeff g v s := by
  let w := frameVel g v s z
  have hh : JEq pole ((c.N : ℕ∞)+2) (z.h w f t) (z.h w g s) :=
    pose_jeq hz h.spatial ht w.1
  have hs : JEq pole 1 (z.spin w f t) (z.spin w g s) :=
    (Twin.cyl (k := 1) (h.lower (by enat_omega)) hz ht).sub
      (JEq.refl (contDiffAt_const (c := w.2)))
  unfold Frame.coeff; dsimp only
  rw [Twin.vel (h.lower (by enat_omega)) hz ht, ad_eq _ hh.left hs.left,
    ad_eq _ hh.right hs.right, hh.tape (by simp), hs.tape (by simp)]
end

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F} {x : E}

theorem right (hf : CAt k (Function.uncurry f) (p, x)) : CAt k (f p) x :=
  hf.right

theorem left (hf : CAt k (Function.uncurry f) (p, x)) :
    CAt k (fun q => f q x) p :=
  hf.left

theorem right_ev (hf : CAt k (Function.uncurry f) (p, x)) (hk : k ≠ ⊤) :
    ∀ᶠ q in 𝓝 p, CAt k (f q) x :=
  ((tendsto_id.prodMk_nhds (tendsto_const_nhds (x := x))).eventually (hf.ev hk)).mono
    (fun _ h => right h)

end

theorem ad_smooth {h σ : P → Stage → ℝ}
    (hh : CAt ⊤ (Function.uncurry h) (p, pole))
    (hs : CAt ⊤ (Function.uncurry σ) (p, pole)) :
    CAt ⊤ (fun q => ad c (h q) (σ q)) p := by
  have ha := (hh.tape_joint (c.N+2) (l := ⊤) le_top).left.prodMk
    (hs.tape_joint 1 le_top).left
  have hb := CAt.thenPost ha (smooth_adTape c _)
  apply hb.congr_of_eventuallyEq
  filter_upwards [right_ev (hh.lower (l := (c.N : ℕ∞)+2) le_top) (by simp),
    right_ev (hs.lower (l := 1) le_top) (by simp)] with q h₁ h₂
  exact ad_eq c h₁ h₂

theorem Plot.coeff {z : P → Frame c} {g : P → GField} {t : P → ℝ} {v : P → Rates}
    (hf : Plot ⊤ z g t p) (hv : CAt ⊤ v p) :
    CAt ⊤ (fun q => (z q).coeff (g q) (v q) (t q)) p := by
  have hw := Plot.vel (k := ⊤) (hf.lower le_top) hv
  exact ad_smooth (hf.h hw) ((hf.lower le_top).spin hw)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FJ
