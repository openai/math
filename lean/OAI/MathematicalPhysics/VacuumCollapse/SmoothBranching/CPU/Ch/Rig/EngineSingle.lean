module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig.EngineTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineEnergy

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# The single localized step

We first develop step geometry, transferring between mixed phase coordinates
and either endpoint (`Tie`, `Probe`, `Couple`).
Then we estimate a step localized to a phase rectangle. The mixed
quadratic approximation to the phase yields an L² contraction times the
frozen matrix, up to small errors (`freeze`). Two different choices of
localization are used below.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix DecArith FilterAll Ultra.Grow

section

open Ultra Param Filter Bichar MeasureTheory SpK
open scoped FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-! ## Positive exponents -/

/-- Strictly positive precision. -/
structure Fine (a : Hy ℝ) : Prop where
  std : Std YY a
  pos : Ev (0 < a)

variable {a d e : Hy ℝ}

namespace Fine

variable (ha : Fine a)
include ha

theorem mul_left (r : ℝ) (hr : 0 < r) : Fine (r*a) :=
  ⟨ha.std.map _,ha.pos.mono (mul_pos hr)⟩

theorem add (hd : Fine d) : Fine (a+d) :=
  ⟨ha.std.map₂ hd.std (·+·), filter_all _ => add_pos ¡ha.pos ¡hd.pos⟩

theorem min (hd : Fine d) : Fine (min a d) :=
  ⟨ha.std.map₂ hd.std (fun x y => x ⊓ y), filter_all _ => lt_min ¡ha.pos ¡hd.pos⟩

end Fine

section
variable [Scale]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z : Hy E} {u v : Hy ℝ}

theorem Pitch.fine [Scene] (h : Pitch e x) : Fine e := ⟨h.std,h.epos⟩

theorem Quote.shift (h : Quote a x) (he : Ev (a = d)) : Quote d x :=
  h.out.trans (.of_ev_eq (he.mono (congrArg _)))

theorem Gap.shift (h : Gap a x y) (he : Ev (a = d)) : Gap d x y :=
  h.diff.shift he

theorem Gap.neg (h : Gap a x y) : Gap a (-x) (-y) :=
  h.symm.diff.congr (.of_forall (by intro; rw [neg_sub_neg]))

variable [Sound]

theorem Quote.tiny (h : Quote a x) (ha : Fine a) : ‖x‖ ≺[CPU.sub] 1 :=
  h.small ha.std ha.pos

theorem Quote.tiny_lim (h : Quote a x) (ha : Fine a) : Lim ‖x‖ :=
  Budget.StrictBound.bound (fun g => h.tiny ha (g.mono level_le_sub))

theorem Rate.inv (h : Rate a u) : Rate (-a) u⁻¹ := by
  apply of_real
  ugrow [h.real, ok.pos]

theorem Quote.div (h : Quote a u) (g : Rate d v) : Quote (a-d) (u/v) :=
  ((h.mul g.inv.weak).congr (.of_forall (div_eq_mul_inv ..).symm)).shift
    (.of_forall (sub_eq_add_neg ..).symm)

theorem Quote.of_div (h : Quote a (‖x‖/v)) (g : Rate d v) : Quote (a+d) x :=
  of_norm ((h.mul g.weak).congr (g.nz.mono (div_mul_cancel₀ _)))

theorem Gap.smul [NormedSpace ℝ E] (h : Gap a x y) (g : Quote d u) :
    Gap (d+a) (u • x) (u • y) :=
  (g.smul h.diff).congr (.of_forall (smul_sub ..))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem Quote.map (h : Quote a x) (T : E →L[ℝ] F) : Quote a (T x) :=
  ((Quote.const T).apply h).shift (.of_forall (zero_add _))

theorem Gap.map (h : Gap a x y) (T : E →L[ℝ] F) : Gap a (T x) (T y) :=
  (h.diff.map T).congr (.of_forall (map_sub ..))

end

/-! ## Ties -/

/-- A match of phase points to precision `a` at frequency exponent `e`. -/
structure Tie (e a : Hy ℝ) (p q : Hy Phase) : Prop where
  x : Gap a p.1 q.1
  k : Gap (a-e) p.2 q.2

variable {p q q' : Hy Phase} {K : Hy ℝ}

namespace Tie

theorem of_eq (h : Ev (p=q)) : Tie e a p q :=
  ⟨.of_eq (h.mono (congrArg Prod.fst)),.of_eq (h.mono (congrArg Prod.snd))⟩

theorem self : Tie e a p p := ⟨.self,.self⟩

variable (h : Tie e a p q)
include h

theorem symm : Tie e a q p := ⟨h.x.symm,h.k.symm⟩

theorem trans (g : Tie e a q q') : Tie e a p q' :=
  ⟨h.x.trans g.x,h.k.trans g.k⟩

theorem congr {p' : Hy Phase} (hp : Ev (p=p')) (hq : Ev (q=q')) : Tie e a p' q' :=
  (of_eq hp).symm.trans (h.trans (of_eq hq))

theorem shift {f : Hy ℝ} (he : Ev (e=f)) (ha : Ev (a=d)) : Tie f d p q :=
  ⟨h.x.shift ha,h.k.shift (filter_all _ => congrArg₂ _ ¡ha ¡he)⟩

theorem weak [Sound] (he : Ev (d ≤ a)) : Tie e d p q :=
  ⟨h.x.weak he,h.k.weak (he.mono (fun h => sub_le_sub_right h _))⟩

theorem pitch [Scene] (hp : Pitch e p.2) (ha : Fine a) : Pitch e q.2 :=
  hp.perturb h.k (ha.std.map₂ hp.std (·-·)) (ha.pos.mono fun g => by darith [g])

variable [Sound]

theorem err (hp : Rate (-e) K) : Quote a (phaseErr K p q) :=
  h.x.diff.norm.add ((h.k.diff.norm.div hp).shift (.of_forall (by intro; darith)))

omit h in
theorem of_err (hp : Rate (-e) K) (hk : Ev (0 < K)) (he : Quote a (phaseErr K p q)) :
    Tie e a p q := by
  have hn : Ev (0 ≤ ‖p.2-q.2‖ / K) :=
    hk.mono fun hk => div_nonneg (norm_nonneg _) hk.le
  have hq : Quote a (‖p.2-q.2‖ / K) :=
    he.of_le (hn.mono fun hn => (abs_of_nonneg hn).le.trans
      (le_add_of_nonneg_left (norm_nonneg _)))
  exact ⟨he.of_le (hn.mono le_add_of_nonneg_right),
    (hq.of_div hp).shift (.of_forall (sub_eq_add_neg ..).symm)⟩

end Tie

/-! ## Short ray geometry -/

variable [Scene] {s t u : Hy ℝ}

abbrev Near (s : Hy ℝ) : Prop := NearTime room.lo s

theorem ray_follow (hp : Pitch e p.2) (hs : Near s) (ht : Near t) (hu : Near u) :
    Ev (ray air t (ray air s p t) u = ray air s p u) :=
  filter_all _ => (¡(motor.medium.lives hs ht hp.nz)).comp ¡(motor.medium.lives hs hu hp.nz)

theorem ray_here : Ev (ray air s p s = p) := .of_forall (ray_self ..)

theorem pitch_ray (hp : Pitch e p.2) (hs : Near s) (ht : Lim (t-s)) :
    Pitch e (ray air s p t).2 :=
  hp.of_level (motor.medium.freq hs ht hp.nz)

theorem pitch_cov (hp : Pitch e p.2) (hs : Near s) : Pitch e (cov air s p) :=
  hp.of_level (motor.medium.norm_cov hs hp.nz)

namespace Tie

variable (h : Tie e a p q) (hp : Pitch e p.2)
include h hp

theorem err_norm : Quote a (phaseErr ‖p.2‖ p q) :=
  h.err hp.rate.norm

theorem ray (hq : Ev (q.2 ≠ 0)) (hs : Near s) (ht : Lim (t-s)) :
    Tie e a (ray air s p t) (ray air s q t) := by
  have hb := motor.medium.lip_ray hs ht ht (by simp only [sub_self]; exact .zero)
    hp.nz hq
  simp only [sub_self, abs_zero, zero_add] at hb
  exact of_err hp.rate.norm hp.pos
    (Quote.of_real ((hb.mono level_le_sub).trans (h.err_norm hp).real))

theorem cov (hq : Ev (q.2 ≠ 0)) (hs : Near s) (ht : Near t) (hst : Gap a s t) :
    Gap (a-e) (cov air s p) (cov air t q) :=
  let hb := motor.medium.lip_cov hs ht hp.nz hq
  let g := hst.diff.norm.add (h.err_norm hp)
  ((Quote.of_real ((hb.mono level_le_sub).trans g.real)).of_div hp.rate.norm).shift
    (.of_forall (sub_eq_add_neg ..).symm)

end Tie

def entry (F : Sym) (s t : ℝ) (q : Phase) : Phase :=
  (F.S.y s t q.1 q.2, q.2)

def exit (F : Sym) (s t : ℝ) (q : Phase) : Phase :=
  (q.1, F.S.p s t q.1 q.2)

namespace Probe

variable (h : Probe e s t q)
include h

theorem shift {f : Hy ℝ} (he : Ev (e=f)) : Probe f s t q :=
  ⟨h.slot,h.pitch.shift he,h.space⟩

theorem short : Lim (t-s) := motor.valid.short h.slot
theorem near : Near s := motor.valid.near_start h.slot
theorem near' : Near t := motor.valid.near_stop h.slot

theorem arrive : Ev (ray air s (entry film s t q) t = exit film s t q) :=
  h.generates.mono (·.arrival)

theorem pitch_entry : Pitch e (entry film s t q).2 := h.pitch

theorem pitch_exit : Pitch e (exit film s t q).2 :=
  (pitch_ray h.pitch_entry h.near h.short).congr (h.arrive.mono (congrArg Prod.snd))

theorem back : Ev (ray air t (exit film s t q) s = entry film s t q) := by
  filter_upwards [h.arrive,motor.medium.lives h.near h.near' h.pitch_entry.nz] with _ he hl
  rw [← he]; exact hl.back

variable (g : Probe d s t q')
include g

theorem forward (he : Tie e a (entry film s t q) (entry film s t q')) :
    Tie e a (exit film s t q) (exit film s t q') :=
  (he.ray h.pitch_entry g.pitch_entry.nz h.near h.short).congr h.arrive g.arrive

theorem backward (he : Tie e a (exit film s t q) (exit film s t q')) :
    Tie e a (entry film s t q) (entry film s t q') :=
  let hr : Lim (s-t) :=
    Budget.Bound.trans (.of_ev_eq (.of_forall (neg_sub ..).symm))
      (Budget.Bound.neg h.short)
  (he.ray h.pitch_exit g.pitch_exit.nz h.near' hr).congr h.back g.back

theorem of_entry (he : Tie e a (entry film s t q) (entry film s t q')) :
    Tie e a q q' :=
  ⟨(h.forward g he).x,he.k⟩

theorem of_exit (he : Tie e a (exit film s t q) (exit film s t q')) :
    Tie e a q q' :=
  ⟨he.x,(h.backward g he).k⟩

end Probe
end

/-! ## Gradients -/

section

theorem split_D {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {x : E} {y : F}
    (h : DifferentiableAt ℝ f (x,y)) (u : E) (v : F) :
    fderiv ℝ f (x,y) (u,v) =
      fderiv ℝ (fun z => f (z,y)) x u + fderiv ℝ (fun z => f (x,z)) y v := by
  have h₁ := h.hasFDerivAt.comp (f := fun z => (z,y)) x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have h₂ := h.hasFDerivAt.comp (f := fun z => (x,z)) y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  simp only [Function.comp_def] at h₁ h₂
  rw [h₁.fderiv,h₂.fderiv]
  change _ = fderiv ℝ f (x,y) (u,0) + fderiv ℝ f (x,y) (0,v)
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]

variable {S : Band} {s t : ℝ} {x k : V 3}

theorem frequency_D (S : Band) (s t : ℝ) (x k : V 3) :
    fderiv ℝ (S s t x) k = dotProductB (S.y s t x k) := by
  apply ContinuousLinearMap.ext
  intro v
  change _ = S.y s t x k ⬝ᵥ v
  rw [dotProduct_comm]
  exact fderiv_apply_eq_sum_pd ..

theorem raw_D (h : DifferentiableAt ℝ (raw S) (s,t,x,k))
    (ds dt : ℝ) (dx dk : V 3) :
    fderiv ℝ (raw S) (s,t,x,k) (ds,dt,dx,dk) =
      ds * deriv (fun r => S r t x k) s + dt * deriv (fun r => S s r x k) t +
        (dx ⬝ᵥ S.p s t x k) + (dk ⬝ᵥ S.y s t x k) := by
  have h₂ : DifferentiableAt ℝ (fun z => raw S (s,z)) (t,x,k) :=
    h.comp (t,x,k) (differentiableAt_const s |>.prodMk differentiableAt_id)
  have h₃ : DifferentiableAt ℝ (fun z => raw S (s,t,z)) (x,k) :=
    h₂.comp (x,k) (differentiableAt_const t |>.prodMk differentiableAt_id)
  rw [split_D h,split_D h₂,split_D h₃,fderiv_eq_smul_deriv,fderiv_eq_smul_deriv,
    ← add_assoc, ← add_assoc,fderiv_apply_eq_sum_pd,fderiv_apply_eq_sum_pd]
  rfl

/-- Normalized signature of arguments with physical momentum `k`. -/
def sign (K s t : ℝ) (x k : V 3) : Args := (s,t,x,K⁻¹ • k)

def stretch (K : ℝ) : Args →L[ℝ] Args :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((ContinuousLinearMap.id ℝ _).prodMap (K • ContinuousLinearMap.id ℝ _)))

def gradS (K : ℝ) (S : Band) := fderiv ℝ (phScale K S)
def hessS (K : ℝ) (S : Band) := fderiv ℝ (gradS K S)

variable {K : ℝ}

theorem grad_formula (hk : K ≠ 0) (h : DifferentiableAt ℝ (raw S) (s,t,x,k))
    (ds dt : ℝ) (dx dk : V 3) :
    gradS K S (sign K s t x k) (ds,dt,dx,dk) =
      fderiv ℝ (raw S) (s,t,x,k) (ds,dt,dx,K • dk) / K := by
  have e : stretch K (sign K s t x k) = (s,t,x,k) := by
    change (s,t,x,K • K⁻¹ • k) = _
    rw [smul_inv_smul₀ hk]
  have hd := h.hasFDerivAt
  rw [← e] at hd
  have hd' := (hd.comp _ (stretch K).hasFDerivAt).const_smul K⁻¹
  rw [e] at hd'
  have e' : phScale K S = K⁻¹ • (raw S ∘ stretch K) :=
    funext fun _ => div_eq_inv_mul ..
  rw [gradS,e',hd'.fderiv,div_eq_inv_mul]
  rfl

abbrev Dual := Args →L[ℝ] ℝ

def projY : Dual →L[ℝ] V 3 :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.apply ℝ ℝ (0,0,0,Pi.single i 1)
def projP : Dual →L[ℝ] V 3 :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.apply ℝ ℝ (0,0,Pi.single i 1,0)

theorem y_grad (hk : K ≠ 0) (h : DifferentiableAt ℝ (raw S) (s,t,x,k)) :
    projY (gradS K S (sign K s t x k)) = S.y s t x k := by
  funext i
  change gradS K S _ (0,0,0,Pi.single i 1) = _
  rw [grad_formula hk h,raw_D h]
  simp only [zero_mul,zero_add,zero_dotProduct,smul_dotProduct,single_dotProduct,
    smul_eq_mul,one_mul]
  exact mul_div_cancel_left₀ _ hk

theorem p_grad (hk : K ≠ 0) (h : DifferentiableAt ℝ (raw S) (s,t,x,k)) :
    K • projP (gradS K S (sign K s t x k)) = S.p s t x k := by
  funext i
  change K * gradS K S _ (0,0,Pi.single i 1,0) = _
  rw [grad_formula hk h,raw_D h, mul_div_cancel₀ _ hk]
  simp only [smul_zero,zero_mul,zero_add,zero_dotProduct,add_zero,single_dotProduct,one_mul]

def slideX : V 3 →L[ℝ] Args :=
  .prod 0 (.prod 0 (.prod (.id ℝ _) 0))

open ContinuousLinearMap in
def project : (Args →L[ℝ] Dual) →L[ℝ] (V 3 →L[ℝ] V 3) :=
  (compL ℝ (V 3) Dual (V 3) projY).comp
    ((compL ℝ (V 3) Args Dual).flip slideX)

def dY (S : Band) (s t : ℝ) (x k : V 3) :=
  fderiv ℝ (fun z => S.y s t z k) x

theorem y_deriv (hk : K ≠ 0) (h : ContDiffAt ℝ 1 (raw S) (s,t,x,k))
    (hd : DifferentiableAt ℝ (gradS K S) (sign K s t x k)) :
    HasFDerivAt (fun z => S.y s t z k) (project (hessS K S (sign K s t x k))) x := by
  have hx : HasFDerivAt (fun z => sign K s t z k) slideX x :=
    (hasFDerivAt_const s x).prodMk
      ((hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (K⁻¹ • k) x)))
  refine (projY.hasFDerivAt.comp x (hd.hasFDerivAt.comp (f := fun z => sign K s t z k) x hx))
    |>.congr_of_eventuallyEq ?_
  have ht : ContinuousAt (fun z => (s,t,z,k)) x :=
    continuousAt_const.prodMk
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const))
  exact (ht.eventually (h.eventually (by simp))).mono fun z hc =>
    (y_grad hk (hc.differentiableAt one_ne_zero)).symm

end

/-! ## Mean value -/

variable [Scale]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x y z : Hy E}

theorem Gap.seg (h : Gap a x y) (hz : Ev (z ∈ segment ℝ x y)) :
    Gap a x z := by
  refine h.diff.le ?_
  filter_upwards [hz] with _ hz
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x z]
  exact segment_subset_closedBall_left _ _ hz

variable [Sound] {f : Hy (E → F)}

/-- Apply the mean value bound with a derivative fee `d`. -/
theorem Gap.mean (h : Gap a x y) (d : Hy ℝ)
    (hf : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ Quote d (fderiv ℝ f z)) :
    Gap (d+a) (f x) (f y) := by
  obtain ⟨R,hr,_,hb⟩ := ceiling (· ∈ segment ℝ x y) (fun z => ‖fderiv ℝ f z‖)
    (fun z hz => (hf z hz).2.out)
  have hd : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (hf z hz).1
  exact ((Quote.of_real hr).mul h.diff.norm).of_le (filter_all _ =>
    (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le ¡hd ¡hb
      (right_mem_segment ..) (left_mem_segment ..))

theorem Gap.mean_zero (h : Gap a x y)
    (hf : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ Quote 0 (fderiv ℝ f z)) :
    Gap a (f x) (f y) :=
  (h.mean 0 hf).shift (.of_forall (zero_add _))

/-- Linear approximation from derivative errors. -/
theorem Gap.linear (h : Gap a x y) (d : Hy ℝ) (f : Hy (E → F)) (T : Hy (E →L[ℝ] F))
    (hf : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ Gap d (fderiv ℝ f z) T) :
    Gap (d+a) (f y - f x) (T (y-x)) := by
  let g : Hy (E → F) := f - (T : E → F)
  have hd (z : Hy E) (hz : Ev (z ∈ segment ℝ x y)) :
      Ev (DifferentiableAt ℝ g z) ∧ Quote d (fderiv ℝ g z) :=
    let hg : Ev (HasFDerivAt g (fderiv ℝ f z - T) z) :=
      (hf z hz).1.mono fun h => h.hasFDerivAt.sub T.hasFDerivAt
    ⟨hg.mono HasFDerivAt.differentiableAt, (hf z hz).2.diff.congr
      (hg.mono fun h => h.fderiv.symm)⟩
  refine (h.mean d hd).symm.diff.congr (.of_forall ?_)
  intro _
  change f y - T y - (f x - T x) = f y - f x - T (y-x)
  rw [map_sub, sub_sub_sub_comm]

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x y : Hy E} {f : Hy (E → F)} {p : Hy ℝ}

theorem diff_of_jet (k : ℕ) (hf : Jet (k+1) p a f x) :
    Ev (DifferentiableAt ℝ f x) :=
  hf.cd.mono fun h => h.differentiableAt (by exact_mod_cast Nat.succ_ne_zero k)

theorem jet_deriv (k : ℕ) (hf : Jet (k+1) 0 0 f x) : Jet k 0 0 (fderiv ℝ f) x :=
  (Jet.fderiv (k := fun {_} => k) hf).congr_cost (.of_forall (sub_self _))

variable [Sound]

theorem Gap.jet (h : Gap a x y) (k : ℕ) (p d : Hy ℝ)
    (hf : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → Jet (k+1) p d f z) :
    Gap (d-p+a) (f x) (f y) :=
  h.mean (d-p) fun z hz =>
    ⟨diff_of_jet k (hf z hz), (Jet.fderiv (k := fun {_} => k) (hf z hz)).val⟩

theorem Gap.typed (h : Gap a x y) (p : Hy ℝ)
    (hf : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → Typed p 0 f z) :
    Gap (a-p) (f x) (f y) :=
  (h.jet 0 p 0 (fun z hz => (hf z hz).jet (.const _))).shift (.of_forall (by intro; darith))

end

/-! ## Interpolation in the test region -/

def slab (C : Studio) : Set Args :=
  {z | C.Slot z.1 z.2.1 ∧ ‖z.2.2.1‖ ≤ 1}

omit [Scale] in
theorem convex_slab (C : Studio) : Convex ℝ (slab C) := by
  rintro z ⟨⟨zl,zm,zh,zd⟩,zx⟩ w ⟨⟨wl,wm,wh,wd⟩,wx⟩ a b ha hb he
  have mean {r s t u : ℝ} (h : r ≤ s) (g : t ≤ u) : a*r+b*t ≤ a*s+b*u :=
    add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left g hb)
  have c (r : ℝ) : a*r+b*r = r := by rw [← add_mul, he, one_mul]
  refine ⟨⟨(c _).ge.trans (mean zl wl), mean zm wm, (mean zh wh).trans (c _).le, ?_⟩, ?_⟩
  · change a * z.2.1 + b * w.2.1 - (a * z.1 + b * w.1) ≤ C.step
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
    exact (mean zd wd).trans (c _).le
  · change ‖a • z.2.2.1 + b • w.2.2.1‖ ≤ 1
    apply (norm_add_le ..).trans
    rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
    exact (mean zx wx).trans (c _).le

variable [Scene]

def Test (K e : Hy ℝ) (z : Hy Args) : Prop :=
  Studio.Test room K e z.1 z.2.1 z.2.2.1 z.2.2.2

variable {K : Hy ℝ} {z w : Hy Args}

namespace Test

variable (h : Test K e z)
include h

theorem test : Studio.Test room K e z.1 z.2.1 z.2.2.1 z.2.2.2 := h

theorem slab_mem : Ev (z ∈ slab room) :=
  filter_all _ => ⟨¡(h.test.slot),¡(h.test.space)⟩

theorem near (ha : Fine a) (hw : Ev (w ∈ slab room)) (g : Gap a z w) :
    Test K e w := by
  refine ⟨h.test.rng, hw.mono (·.1), hw.mono (·.2), ?_⟩
  have hs : ‖z.2.2.2-w.2.2.2‖ ≺[Budget.level YY] ‖z.2.2.2‖ :=
    fun he => g.snd.snd.snd.diff.tiny ha ((h.test.norm.2.trans he).mono level_le_sub)
  have hb := norm_cmp hs
  exact ⟨(hb.1.mono (Budget.level YY).base_le).trans h.test.norm.1,
    h.test.norm.2.trans (hb.2.mono (Budget.level YY).base_le)⟩

theorem phase : Jet 3 0 0 (phScale K film.S) z := by
  have hh := motor.test h.test
  refine ⟨(hh.phase.jet (.const _)).cd, fun j hj => ?_⟩
  simp only [mul_zero,sub_self,Real.rpow_zero]
  exact Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (hj.mono iteratedFDeriv_le_jnorm))
    (hh.low.mono level_le_sub)

theorem grad : Jet 2 0 0 (gradS K film.S) z := jet_deriv 2 h.phase
theorem hess : Jet 1 0 0 (hessS K film.S) z := jet_deriv 1 h.grad

end Test

structure Span (K e a : Hy ℝ) (z w : Hy Args) : Prop where
  gap : Gap a z w
  seg : ∀ v : Hy Args, Ev (v ∈ segment ℝ z w) → Test K e v

theorem Test.span (h : Test K e z) (ha : Fine a) (hw : Ev (w ∈ slab room))
    (g : Gap a z w) : Span K e a z w :=
  ⟨g,fun _ hv => h.near ha (filter_all _ =>
    (convex_slab room).segment_subset ¡h.slab_mem ¡hw ¡hv) (g.seg hv)⟩

namespace Span

variable (h : Span K e a z w)
include h

theorem left : Test K e z := h.seg z (.of_forall (left_mem_segment ..))
theorem right : Test K e w := h.seg w (.of_forall (right_mem_segment ..))

theorem grad : Gap a (gradS K film.S z) (gradS K film.S w) :=
  (h.gap.jet 1 0 0 (fun v hv => (h.seg v hv).grad)).shift (.of_forall (by intro; simp))

theorem hess : Gap a (hessS K film.S z) (hessS K film.S w) :=
  (h.gap.jet 0 0 0 (fun v hv => (h.seg v hv).hess)).shift (.of_forall (by intro; simp))

end Span

variable {s t t' : Hy ℝ} {q q' : Hy Phase}

namespace Probe

variable (h : Probe e s t q)
include h

theorem phase_one : Ev (ContDiffAt ℝ 1 (raw film.S) (s,t,q)) :=
  h.phase_cd (.const 1)

theorem phase_diff : Ev (DifferentiableAt ℝ (raw film.S) (s,t,q)) :=
  h.phase_one.mono fun h => h.differentiableAt one_ne_zero

theorem projY_eq (hp : Ev (0 < K)) :
    Ev (projY (gradS K film.S (sign K s t q.1 q.2)) = film.S.y s t q.1 q.2) :=
  filter_all _ => y_grad (¡hp).ne' ¡h.phase_diff

theorem projP_eq (hp : Ev (0 < K)) :
    Ev (K • projP (gradS K film.S (sign K s t q.1 q.2)) = film.S.p s t q.1 q.2) :=
  filter_all _ => p_grad (¡hp).ne' ¡h.phase_diff

theorem sign_test : Test ‖q.2‖ e (sign ‖q.2‖ s t q.1 q.2) := h.test h.lens

theorem y_has (ht : Test K e (sign K s t q.1 q.2)) :
    Ev (HasFDerivAt (fun x => film.S.y s t x q.2)
      (project (hessS K film.S (sign K s t q.1 q.2))) q.1) :=
  filter_all _ => y_deriv (¡(ht.test.rng.pos)).ne' ¡h.phase_one ¡(diff_of_jet 1 ht.grad)

theorem y_diff : Ev (DifferentiableAt ℝ (fun x => film.S.y s t x q.2) q.1) :=
  (h.y_has h.sign_test).mono (·.differentiableAt)

end Probe

/-- Nearby mixed phase points (also allowing a small change of the end time). -/
structure Couple (e a s t t' : Hy ℝ) (q q' : Hy Phase) : Prop where
  fine : Fine a
  left : Probe e s t q
  right : Probe e s t' q'
  time : Gap a t t'
  tie : Tie e a q q'

theorem Probe.couple (h : Probe e s t q) (g : Probe d s t q') (ha : Fine a)
    (he : Tie e a q q') : Couple e a s t t q q' :=
  ⟨ha,h,⟨g.slot,he.pitch h.pitch ha,g.space⟩,.self,he⟩

namespace Couple

variable (h : Couple e a s t t' q q')
include h

theorem span :
    Span ‖q.2‖ e a (sign ‖q.2‖ s t q.1 q.2) (sign ‖q.2‖ s t' q'.1 q'.2) :=
  h.left.sign_test.span h.fine (filter_all _ => ⟨¡h.right.slot,¡h.right.space⟩)
    (Gap.self.pair (h.time.pair (h.tie.x.pair
      ((h.tie.k.smul h.left.pitch.rate.norm.inv.weak).shift (.of_forall (by intro; darith))))))

theorem entry :
    Tie e a (entry film s t q) (entry film s t' q') :=
  let hp := h.left.pitch.pos
  ⟨(h.span.grad.map projY).congr (h.left.projY_eq hp) (h.right.projY_eq hp), h.tie.k⟩

theorem exit :
    Tie e a (exit film s t q) (exit film s t' q') :=
  let hp := h.left.pitch.pos
  ⟨h.tie.x, ((((h.span.grad.map projP).smul h.left.pitch.rate.norm.weak).congr
    (h.left.projP_eq hp) (h.right.projP_eq hp)).shift (.of_forall (by intro; darith)))⟩

theorem dy : Gap a (dY film.S s t q.1 q.2) (dY film.S s t' q'.1 q'.2) :=
  (h.span.hess.map project).congr
    ((h.left.y_has h.span.left).mono fun h => h.fderiv.symm)
    ((h.right.y_has h.span.right).mono fun h => h.fderiv.symm)

theorem typed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Hy ℝ) (f : Hy (ℝ → ℝ → V 3 → V 3 → E))
    (hf : ∀ (K : Hy ℝ) (v : Hy Args), Test K e v → Typed p 0 (onScale K f) v) :
    Gap (a-p) (f s t q.1 q.2) (f s t' q'.1 q'.2) := by
  have eq (u : Hy ℝ) (p : Hy Phase) :
      Ev (onScale ‖q.2‖ f (sign ‖q.2‖ s u p.1 p.2) = f s u p.1 p.2) := by
    filter_upwards [h.left.pitch.pos] with _ hp
    exact congrArg (f s u p.1) (smul_inv_smul₀ hp.ne' _)
  exact (h.span.gap.typed p fun v hv => hf _ v (h.span.seg v hv)).congr (eq t q) (eq t' q')

theorem mask {p : Hy ℝ} {m : Hy Band} (hm : Mask p m) :
    Gap (a-p*e) (m s t q.1 q.2) (m s t' q'.1 q'.2) :=
  h.typed _ _ fun _ _ ht => hm.typed ht.test

theorem amp (i : Hy Bool) :
    Gap (a-0.01*e) (film.a i s t q.1 q.2) (film.a i s t' q'.1 q'.2) :=
  h.typed _ _ fun _ _ ht => (motor.test ht.test).amp i

end Couple

/-! ## Cubic error for a rectangular phase difference -/

theorem Probe.freq_has (h : Probe e s t q) :
    Ev (HasFDerivAt (film.S s t q.1) (dotProductB (film.S.y s t q.1 q.2)) q.2) := by
  filter_upwards [h.phase_diff] with _ hd
  rw [← frequency_D]
  have hk : DifferentiableAt ℝ (film.S s t q.1) q.2 :=
    hd.comp (f := fun k => (s,t,q.1,k)) _
      (differentiableAt_const s |>.prodMk
        ((differentiableAt_const t).prodMk ((differentiableAt_const q.1).prodMk
          differentiableAt_id)))
  exact hk.hasFDerivAt

namespace Couple

variable {x x₀ k k₀ : Hy (V 3)} (h : Couple e a s t t (x₀,k₀) (x,k))
include h

theorem subrectangle {w l : Hy (V 3)} (hw : Ev (w ∈ segment ℝ x₀ x))
    (hl : Ev (l ∈ segment ℝ k₀ k)) :
    Couple e a s t t (x₀,k₀) (w,l) := by
  have he : Tie e a (x₀,k₀) (w,l) := ⟨h.tie.x.seg hw,h.tie.k.seg hl⟩
  refine ⟨h.fine,h.left,⟨h.left.slot,he.pitch h.left.pitch h.fine,?_⟩,.self,he⟩
  filter_upwards [hw,h.left.space,h.right.space] with _ hw h₀ hx
  exact (convexOn_univ_norm.convex_le 1).segment_subset
    ⟨Set.mem_univ _,h₀⟩ ⟨Set.mem_univ _,hx⟩ hw |>.2

theorem linear_y {l : Hy (V 3)} (hl : Ev (l ∈ segment ℝ k₀ k)) :
    Gap (a+a) (film.S.y s t x l - film.S.y s t x₀ l) (dY film.S s t x₀ k₀ (x-x₀)) :=
  h.tie.x.linear a (fun w => film.S.y s t w l) _ fun _ hw =>
    let g := h.subrectangle hw hl
    ⟨g.right.y_diff, g.dy.symm⟩

/-- Mixed Taylor estimate. Keeping both pure-axis phase terms, one can
replace the remaining phase by the mixed bilinear term with cubic error. -/
theorem mixed :
    Gap (3*a-e) ((film.S s t x k - film.S s t x₀ k) -
        (film.S s t x k₀ - film.S s t x₀ k₀))
      (dY film.S s t x₀ k₀ (x-x₀) ⬝ᵥ (k-k₀)) := by
  refine (h.tie.k.linear (a+a) (film.S s t x - film.S s t x₀)
    (dotProductB (dY film.S s t x₀ k₀ (x-x₀))) ?_).shift (.of_forall (by intro; darith))
  intro l hl
  have h₀ := (h.subrectangle (.of_forall (left_mem_segment ..)) hl).right.freq_has
  have hx := (h.subrectangle (.of_forall (right_mem_segment ..)) hl).right.freq_has
  have hd : Ev (HasFDerivAt (film.S s t x - film.S s t x₀)
      (dotProductB (film.S.y s t x l - film.S.y s t x₀ l)) l) :=
    filter_all _ => by rw [map_sub]; exact (¡hx).sub ¡h₀
  exact ⟨hd.mono HasFDerivAt.differentiableAt,
    (Gap.of_eq (hd.mono HasFDerivAt.fderiv)).trans ((h.linear_y hl).map dotProductB)⟩

end Couple

end

open Micro MeasureTheory Bichar Set SpK
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Freeze the symbol on a rectangle -/

/-- A separated localizer in mixed coordinates. -/
structure Window where
  l : V 3 → ℝ
  r : V 3 → ℝ

def Window.band (W : Window) : Band :=
  fun _ _ x k => W.l x * W.r k

structure Window.Valid (W : Window) : Prop where
  ctl : Continuous W.l
  ctr : Continuous W.r
  left (x : V 3) : |W.l x| ≤ 1
  right (k : V 3) : |W.r k| ≤ 1

/-- The data entering one localized quantization. -/
structure Still where
  x₀ : V 3
  k₀ : V 3
  χ : V 3 → ℝ
  W : Window
  S : V 3 → V 3 → ℝ
  a : SpK
  m : V 3 → V 3 → ℝ
  D : V 3 →L[ℝ] V 3

def shoot (F : Sym) (T : Take) (W : Window) (q : Phase) : Still where
  x₀ := q.1
  k₀ := q.2
  χ := F.χ
  W := W
  S := F.S T.s T.t
  a := F.a T.imp T.s T.t
  m := T.m T.s T.t
  D := dY F.S T.s T.t q.1 q.2

namespace Still

variable (P : Still)

def J := Real.sqrt |P.D.det|
def m₀ := P.m P.x₀ P.k₀
def a₀ := P.a P.x₀ P.k₀
def B : Mtx := P.J⁻¹ • P.a₀

def weight (x k : V 3) : ℝ := P.χ x * (P.W.l x * P.W.r k)

def coeff : SpK := fun x k =>
  P.weight x k • cis (P.S x k) • P.m x k • P.a x k

def y (x : V 3) := P.D (x-P.x₀)
def f (x : V 3) := P.S x P.k₀ - P.y x ⬝ᵥ P.k₀
def g (k : V 3) := P.S P.x₀ k - P.S P.x₀ P.k₀

def approx (x k : V 3) := P.f x + (P.y x ⬝ᵥ k + P.g k)

def model : Model where
  a x := (P.J * (P.m₀ * (P.χ x * P.W.l x))) • cis (P.f x)
  b k := P.W.r k • cis (P.g k)
  y := P.y

theorem scalar (x k : V 3) :
    P.model.scalar x k =
      (P.weight x k * (P.m₀ * P.J)) • cis (P.approx x k) := by
  simp only [Model.scalar,model,weight,approx,cis_add,mul_smul_comm,smul_mul_assoc,
    smul_smul,mul_assoc]
  congr 1
  ac_rfl

theorem frozen (hj : P.J ≠ 0) (x k : V 3) :
    P.model.mat P.B x k =
      P.weight x k • cis (P.approx x k) • P.m₀ • P.a₀ := by
  rw [Model.mat,B,scalar,smul_assoc,mul_smul,smul_comm _ (cis _),
    mul_smul, smul_inv_smul₀ hj]

theorem hasY (x : V 3) : HasFDerivAt P.y P.D x := by
  simpa only [show P.y = (P.D : V 3 → V 3) - fun _ => P.D P.x₀ from
      funext fun _ => map_sub .., sub_zero] using
    (P.D.hasFDerivAt.sub (hasFDerivAt_const (P.D P.x₀) x))

structure Proper (X K : Set (V 3)) : Prop where
  box : IsCompact X
  region : IsCompact K
  χ : Aperture P.χ
  window : P.W.Valid
  jac : 0 < P.J
  m : |P.m₀| ≤ 1
  x_mem : P.x₀ ∈ X
  k_mem : P.k₀ ∈ K
  left (x : V 3) : P.W.l x ≠ 0 → x ∈ X
  right (k : V 3) : P.W.r k ≠ 0 → k ∈ K
  ct (x : V 3) : x ∈ X → ∀ k ∈ K,
    ContinuousAt (Function.uncurry P.S) (x,k) ∧
    ContinuousAt (Function.uncurry P.m) (x,k) ∧
    ContinuousAt (Function.uncurry P.a) (x,k)

theorem ct_zero {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [Zero F]
    {s : Set E} (hs : IsClosed s) {f : E → F}
    (hsup : ∀ x, f x ≠ 0 → x ∈ s)
    (hc : ∀ x ∈ s, ContinuousAt f x) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ s
  · exact hc _ hx
  · refine continuousAt_const (y := (0 : F)) |>.congr ?_
    filter_upwards [hs.isOpen_compl.mem_nhds hx] with z hz
    exact (by_contra (mt (hsup z) hz)).symm

namespace Proper
open SmoothBranching.Extensions

variable {P} {X K : Set (V 3)} (h : P.Proper X K)
include h

theorem wt (x k : V 3) : ‖P.weight x k‖ ≤ 1 := by
  rw [Real.norm_eq_abs,weight,abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (h.χ.bd x)).trans
    ((mul_le_of_le_one_left (abs_nonneg _) (h.window.left x)).trans (h.window.right k))

theorem outside (x k : V 3) (hn : P.coeff x k ≠ 0) :
    x ∈ X ∩ disk ∧ k ∈ K := by
  have hw : P.χ x * (P.W.l x * P.W.r k) ≠ 0 :=
    fun he => hn (by rw [coeff,weight,he,zero_smul])
  have hz := right_ne_zero_of_mul hw
  exact ⟨⟨h.left _ (left_ne_zero_of_mul hz),
    by_contra (mt (h.χ.outside x) (left_ne_zero_of_mul hw))⟩,
    h.right _ (right_ne_zero_of_mul hz)⟩

theorem coat : Coat X K P.coeff where
  outside := h.outside
  ct := by
    refine ct_zero (h.box.prod h.region).isClosed (fun z hn =>
      let ⟨⟨hx,_⟩,hk⟩ := h.outside z.1 z.2 hn
      ⟨hx,hk⟩) ?_
    rintro ⟨x,k⟩ ⟨hx,hk⟩
    obtain ⟨hs,hm,ha⟩ := h.ct x hx k hk
    have hw : Continuous (Function.uncurry P.weight) :=
      (h.χ.ct.comp continuous_fst).mul
        ((h.window.ctl.comp continuous_fst).mul (h.window.ctr.comp continuous_snd))
    exact hw.continuousAt.smul
      ((continuous_cis.continuousAt.comp hs).smul (hm.smul ha))

theorem model_left (x : V 3) (hn : P.model.a x ≠ 0) : x ∈ X ∩ disk := by
  have hz : P.χ x * P.W.l x ≠ 0 := fun he => hn (by simp only [model,he,mul_zero,zero_smul])
  exact ⟨h.left _ (right_ne_zero_of_mul hz),by_contra (mt (h.χ.outside x)
    (left_ne_zero_of_mul hz))⟩

theorem model_right (k : V 3) (hn : P.model.b k ≠ 0) : k ∈ K :=
  h.right _ fun he => hn (by simp only [model,he,zero_smul])

theorem ct_a : Continuous P.model.a := by
  refine ct_zero h.box.isClosed (fun x hn => (h.model_left x hn).1) ?_
  intro x hx
  have hs := (h.ct x hx _ h.k_mem).1
  have hf : ContinuousAt P.f x :=
    (hs.comp (f := fun z => (z,P.k₀)) (continuousAt_id.prodMk continuousAt_const)).sub
      ((P.hasY x).continuousAt.dotProduct continuousAt_const)
  exact (continuousAt_const.mul (continuousAt_const.mul
    (h.χ.ct.continuousAt.mul h.window.ctl.continuousAt))).smul
    (continuous_cis.continuousAt.comp hf)

theorem ct_b : Continuous P.model.b := by
  refine ct_zero h.region.isClosed h.model_right ?_
  intro k hk
  have hs := (h.ct _ h.x_mem k hk).1
  have hg : ContinuousAt P.g k :=
    (hs.comp (continuousAt_const.prodMk continuousAt_id)).sub continuousAt_const
  exact h.window.ctr.continuousAt.smul (continuous_cis.continuousAt.comp hg)

theorem inj : Function.Injective P.y := by
  have hd : P.D.det ≠ 0 := (abs_pos.mp (Real.sqrt_pos.mp h.jac))
  have hin : Function.Injective P.D.toLinearMap :=
    LinearMap.ker_eq_bot.mp (by_contra (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hd))
  exact fun _ _ he => sub_left_inj.mp (hin he)

theorem patch : P.model.Patch X K where
  ct_a := h.ct_a
  ct_b := h.ct_b
  dy x _ := (P.hasY x).differentiableAt
  inj := h.inj.injOn
  left := h.model_left
  right := h.model_right
  bound_a x _ := by
    simp only [model,norm_smul,Real.norm_eq_abs,norm_cis,mul_one,(P.hasY x).fderiv]
    rw [abs_mul,abs_of_pos h.jac,abs_mul,abs_mul]
    exact mul_le_of_le_one_right h.jac.le
      ((mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h.m).trans
        ((mul_le_of_le_one_left (abs_nonneg _) (h.χ.bd x)).trans (h.window.left x)))
  bound_b k := by
    simpa only [model,norm_smul,Real.norm_eq_abs,norm_cis,mul_one] using h.window.right k

end Proper

end Still

theorem tap_shoot (F : Sym) (T : Take) (W : Window) (q : Phase) :
    (T.trim W.band).tap F = quant F.χ (shoot F T W q).coeff := by
  funext x y
  rw [quant,Take.tap,Sym.kernel,div_eq_inv_mul,mul_smul,
    ← intV_smul_real]
  refine congrArg (mass⁻¹ • ·) (intV_congr fun k => ?_)
  simp only [Sym.wave,Take.trim,Window.band,Pi.mul_apply,Still.coeff,Still.weight,shoot]
  rw [dotProduct_comm y,sub_eq_add_neg,add_comm,cis_add,mul_smul (cis _),
    smul_comm _ (cis _), mul_comm (T.m ..), mul_smul (W.l x * _),
    smul_comm (cis _) (W.l x * _), mul_comm (F.χ x) (F.χ y)]
  rw [mul_smul (F.χ y),mul_smul (F.χ x)]

open Ultra Param

variable [Scale]
variable {a d e : Hy ℝ}

section
variable {A E : Type} [NormedRing A] [NormedAddCommGroup E] [Module A E] [IsBoundedSMul A E]
  {u v : Hy A} {x y : Hy E}

theorem Quote.unit (h : Ev (‖x‖ ≤ 1)) : Quote 0 x :=
  .of_one (.of_le (.of_forall (norm_nonneg _)) h)

theorem quote_cis (u : Hy ℝ) : Quote 0 (cis u) :=
  .unit (.of_forall (norm_cis _).le)

variable [Sound]

theorem Quote.smul_zero (h : Quote 0 u) (g : Quote a x) : Quote a (u • x) :=
  (h.smul g).shift (.of_forall (zero_add _))

theorem Gap.fixed (h : Gap a x y) (hu : Quote 0 u) :
    Gap a (u • x) (u • y) :=
  (hu.smul_zero h.diff).congr (.of_forall (smul_sub ..))

theorem Gap.both (h : Gap a u v) (g : Gap a x y) (hu : Quote 0 u) (hy : Quote 0 y) :
    Gap a (u • x) (v • y) :=
  (g.fixed hu).trans (((h.diff.smul hy).shift (.of_forall (add_zero _))).congr
    (.of_forall (sub_smul ..)))

end

theorem Gap.cis {u v : Hy ℝ} (h : Gap a u v) : Gap a (cis u) (cis v) :=
  h.diff.le (.of_forall (norm_cis_sub_le ..))

theorem Quote.sqrt [Sound] {x : Hy ℝ} (h : Quote a x) :
    Quote (a/2) (Real.sqrt x) := by
  apply of_real
  ugrow [h.real,ok.pos]

variable {P : Hy Still} {X K : Hy (Set (V 3))}

theorem still_error [Sound] (h : Ev (P.Proper X K)) (h₀ : Quote 0 P.a₀)
    {x k : Hy (V 3)} (hm : Ev (|P.m x k| ≤ 1))
    (hs : Gap d (P.S x k) (P.approx x k))
    (hg : Gap d (P.m x k) P.m₀)
    (ha : Gap d (P.a x k) P.a₀) :
    Gap d (P.coeff x k) (P.model.mat P.B x k) :=
  let e₁ := hg.both ha (.unit hm) h₀
  let b : Quote 0 P.m₀ := .unit (h.mono (·.m))
  let e₂ := hs.cis.both e₁ (quote_cis _) (b.smul_zero h₀)
  let wt : Quote 0 (P.weight x k) := .unit (h.mono fun h => h.wt _ _)
  (e₂.fixed wt).trans (.of_eq (h.mono fun h => (P.frozen h.jac.ne' _ _).symm))

/-- The error estimate from pointwise coefficient error, via the localized
Hilbert-Schmidt bound. -/
theorem still_norm [Sound] {u v : Hy ℝ} (h : Ev (P.Proper X K))
    (hx : Quote u (volume.real X)) (hk : Quote v (volume.real K))
    (he : ∀ x k : Hy (V 3), Ev (x ∈ X) → Ev (k ∈ K) →
      Gap d (P.coeff x k) (P.model.mat P.B x k)) :
    ∃ U : Hy Op, Ev (Shrink U) ∧
      Gap (u/2+v/2+d) (quant P.χ P.coeff).op (actM P.B * U) := by
  obtain ⟨R,c,hR,hb⟩ := ceiling (fun z : Phase => z.1 ∈ X ∧ z.2 ∈ K)
    (fun z => ‖P.coeff z.1 z.2 - P.model.mat P.B z.1 z.2‖)
    (fun z hz => (he _ _ (hz.mono (·.1)) (hz.mono (·.2))).out)
  obtain ⟨U,g⟩ := ev_exists.mp (filter_all _ =>
    (¡h).patch.bound (¡h).χ (¡h).box (¡h).region (¡h).coat P.B ¡hR
      (fun x hx k hk => (¡hb) (x,k) ⟨hx,hk⟩))
  have c₁ := ((Quote.const hsFee).mul hx.sqrt).shift (.of_forall (zero_add _))
  exact ⟨U,g.mono (·.1), ((c₁.mul hk.sqrt).mul (.of_real c)).of_le (g.mono (·.2))⟩

/-! ## Localized step lemma -/

/-- Window localized about a center in phase. -/
structure Localized (e a : Hy ℝ) (q : Hy Phase) (W : Hy Window) : Prop where
  valid : Ev W.Valid
  x (z : Hy (V 3)) : Ev (W.l z ≠ 0) → Gap a q.1 z
  k (l : Hy (V 3)) : Ev (W.r l ≠ 0) → Gap (a-e) q.2 l

variable [Scene]

theorem aperture : Ev (Aperture film.χ) := by
  filter_upwards [envelope (.const 0), motor.χ_bound] with _ h b
  exact ⟨h.χ.continuous,b,fun _ => h.aperture⟩

theorem Quote.tiny_lt {E : Type} [NormedAddCommGroup E] {x : Hy E}
    (h : Quote a x) (ha : Fine a) (r : ℝ) (hr : 0 < r) : Ev (‖x‖ < r) := by
  ugrow [h.tiny ha, hr]

theorem passes_disk {T : Hy Take} {q : Hy Phase} (hg : Passes T q) : Ev (q.1 ∈ disk) :=
  filter_all _ => mem_disk.mpr ((¡motor.χ_supp) _ (¡hg).aperture)

theorem Probe.couple_of_disk {s t : Hy ℝ} {q q' : Hy Phase}
    (h : Probe e s t q) (hd : Ev (q.1 ∈ disk)) (ha : Fine a)
    (he : Tie e a q q') :
    Couple e a s t t q q' := by
  refine ⟨ha,h,⟨h.slot,he.pitch h.pitch ha,?_⟩,.self,he⟩
  filter_upwards [hd,he.x.symm.norm.diff.tiny_lt ha 0.5 (by darith)] with _ hd hh
  have hl : ‖q'.1‖ - ‖q.1‖ < 0.5 := (le_abs_self _).trans_lt hh
  darith [hl,mem_disk.mp hd]

/-- A compact set containing a center and a given support, of the same width. -/
structure Nest (a : Hy ℝ) (c : Hy (V 3)) (f : Hy (V 3 → ℝ))
    (X : Hy (Set (V 3))) : Prop where
  box : Ev (IsCompact X)
  center : Ev (c ∈ X)
  shell : Ev (∀ x, f x ≠ 0 → x ∈ X)
  gap (x : Hy (V 3)) : Ev (x ∈ X) → Gap a c x
  cost : Quote (3*a) (volume.real X)

theorem nest {c : Hy (V 3)} {f : Hy (V 3 → ℝ)}
    (h : ∀ x : Hy (V 3), Ev (f x ≠ 0) → Gap a c x) :
    ∃ X : Hy (Set (V 3)), Nest a c f X := by
  obtain ⟨R,u,hR,hb⟩ := ceiling (fun x => f x ≠ 0) (fun x => ‖x-c‖)
    (fun x hx => (h x hx).symm.out)
  refine ⟨Metric.closedBall c R,.of_forall (fun {_} => isCompact_closedBall c R),
    hR.mono Metric.mem_closedBall_self, ?_, ?_, ball_fee (.of_real u) hR _⟩
  · simpa only [Metric.mem_closedBall,dist_eq_norm] using hb
  · intro x hx
    simp only [Metric.mem_closedBall,dist_eq_norm] at hx
    exact .symm ((Quote.of_real u).of_le hx)

theorem Probe.jpos {s t : Hy ℝ} {q : Hy Phase} (h : Probe e s t q) :
    Ev (0 < film.S.J s t q.1 q.2) :=
  (h.jac.2.nz (.of_forall one_ne_zero)).mono fun ne =>
    lt_of_le_of_ne (Real.sqrt_nonneg _) ne.symm

variable {T : Hy Take} {p : Hy ℝ} {W : Hy Window} {q : Hy Phase}

def Still.Smooth (P : Still) (x k : V 3) : Prop :=
  ContinuousAt (Function.uncurry P.S) (x,k) ∧
  ContinuousAt (Function.uncurry P.m) (x,k) ∧
  ContinuousAt (Function.uncurry P.a) (x,k)

omit [Scale] [Scene] in
theorem shoot_cont {E : Type} [TopologicalSpace E]
    {f : ℝ → ℝ → V 3 → V 3 → E} {s t : ℝ} {x k : V 3}
    (h : ContinuousAt (raw f) (s,t,x,k)) :
    ContinuousAt (Function.uncurry (f s t)) (x,k) :=
  h.comp (f := fun z => (s,t,z))
    (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))

theorem shoot_ct (r : Ready p T) {x k : Hy (V 3)} (h : Probe e T.s T.t (x,k)) :
    Ev ((shoot film T W q).Smooth x k) := by
  filter_upwards [h.phase_diff,h.mask_cd (.const 0) r.mask,h.amp_cd (.const 0) T.imp]
    with _ hs hm ha
  exact ⟨shoot_cont hs.continuousAt,shoot_cont hm.continuousAt,shoot_cont ha.continuousAt⟩

omit [Scale] [Scene] in
theorem phase_difference (P : Still) (x k : V 3) :
    P.S x k - P.approx x k =
      ((P.S x k - P.S P.x₀ k) - (P.S x P.k₀ - P.S P.x₀ P.k₀)) -
        P.D (x-P.x₀) ⬝ᵥ (k-P.k₀) := by
  simp only [Still.approx,Still.f,Still.g,Still.y,dotProduct_sub]
  darith

def Close (d : Hy ℝ) (B : Hy Mtx) (K : Hy SpK) : Prop :=
  ∃ U : Hy Op, Ev (Shrink U) ∧ Gap d K.op (actM B * U)

theorem Close.weak {B : Hy Mtx} {L : Hy SpK} {c : Hy ℝ} (h : Close d B L) (he : Ev (c ≤ d)) :
    Close c B L :=
  let ⟨U,hu,g⟩ := h
  ⟨U,hu,g.weak he⟩

def Take.factor (T : Take) (F : Sym) (q : Phase) :=
  F.factor T.imp T.s T.t q.1 q.2

theorem freeze (r : Ready p T) (h : Probe e T.s T.t q) (hd : Ev (q.1 ∈ disk))
    (ha : Fine a) (w : Localized e a q W) (d : Hy ℝ)
    (hs : Ev (d ≤ 3*a-e)) (hm : Ev (d ≤ a-p*e)) (hb : Ev (d ≤ a-0.01*e)) :
    Close (3*a-1.5*e+d) (T.factor film q) ((T.trim W.band).tap film) := by
  obtain ⟨X,n⟩ := nest w.x
  obtain ⟨K,m⟩ := nest w.k
  let P : Hy Still := shoot film T W q
  have couple (x k : Hy (V 3)) (hx : Ev (x ∈ X)) (hk : Ev (k ∈ K)) :
      Couple e a T.s T.t T.t q (x,k) :=
    h.couple_of_disk hd ha ⟨n.gap x hx,m.gap k hk⟩
  have ct : Ev (∀ x ∈ X, ∀ k ∈ K, P.Smooth x k) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun k => ev_imp.mpr fun hk => shoot_ct r (couple x k hx hk).right
  have hp : Ev (P.Proper X K) :=
    filter_all _ =>
    ⟨¡n.box,¡m.box,¡aperture,¡w.valid,¡h.jpos,¡(h.mask r.mask),¡n.center,¡m.center,
      ¡n.shell,¡m.shell,¡ct⟩
  have h₀ : Quote 0 P.a₀ := .of_lim (h.bounded T.imp)
  have err (x k : Hy (V 3)) (hx : Ev (x ∈ X)) (hk : Ev (k ∈ K)) :
      Gap d (P.coeff x k) (P.model.mat P.B x k) := by
    have c := couple x k hx hk
    refine still_error hp h₀ (c.right.mask r.mask) ?_
      ((c.mask r.mask).symm.weak hm) ((c.amp T.imp).symm.weak hb)
    exact (Couple.mixed (x₀ := q.1) (k₀ := q.2) c |>.weak hs).diff.congr
      (.of_forall (phase_difference P x k).symm)
  obtain ⟨U,hu,g⟩ := still_norm hp n.cost m.cost err
  refine ⟨U,hu, (Gap.of_eq ?_).trans (g.shift (.of_forall (by intro; darith)))⟩
  exact .of_forall (congrArg SpK.op (tap_shoot film T W q))

theorem Probe.lim_sym_factor {s t : Hy ℝ} (h : Probe e s t q) (i : Hy Bool) :
    Lim ‖film.factor i s t q.1 q.2‖ := by
  simp only [Sym.factor,norm_smul,Real.norm_eq_abs]
  have hb : ‖film.a i s t q.1 q.2‖ ≲[Budget.level YY] 1 := h.bounded i
  unfold Lim
  ugrow [h.jac,hb]

theorem Probe.lim_factor (h : Probe e T.s T.t q) : Lim ‖T.factor film q‖ :=
  h.lim_sym_factor _

omit [Scale] [Scene] in
theorem Shrink.act {U : Op} (h : Shrink U) (B : Mtx) : ‖actM B * U‖ ≤ factor * ‖B‖ :=
  (norm_mul_le (actM B) U).trans ((mul_le_of_le_one_right (norm_nonneg (actM B)) h.small).trans
    (actM_bound _))

theorem Close.bound {B : Hy Mtx} {L : Hy SpK} (h : Close d B L) (hd : Fine d) :
    Ev (‖L.op‖ ≤ factor * ‖B‖ + 1) := by
  obtain ⟨U,hu,g⟩ := h
  filter_upwards [hu,g.diff.tiny_lt hd 1 one_pos] with _ hu hg
  rw [add_comm]
  exact (norm_le_norm_sub_add L.op (actM B * U)).trans (add_le_add hg.le (hu.act _))

theorem Close.lim {B : Hy Mtx} {L : Hy SpK} (h : Close d B L) (hd : Fine d)
    (hb : Lim ‖B‖) :
    Lim ‖L.op‖ :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg L.op)) (h.bound hd))
    (.add ((Budget.Bound.const _).mul_left hb) .rfl)

theorem Localized.weak (w : Localized e a q W) (he : Ev (d ≤ a)) :
    Localized e d q W :=
  ⟨w.valid, fun x hx => (w.x x hx).weak he,
    fun k hk => (w.k k hk).weak (he.mono fun g => sub_le_sub_right g _)⟩

/-- Rough localization, almost square-root scale (for later Cotlar bounds). -/
theorem lim_rough (r : Ready 0.49 T) (h : Probe e T.s T.t q) (hd : Ev (q.1 ∈ disk))
    (w : Localized e (0.498*e) q W) :
    Lim ‖((T.trim W.band).tap film).op‖ := by
  have hf := h.pitch.fine
  have ha : Fine (0.498*e) := hf.mul_left _ (by darith)
  have c := freeze r h hd ha w (0.008*e) (hf.pos.mono fun g => by darith [g])
    (hf.pos.mono fun g => by darith [g]) (hf.pos.mono fun g => by darith [g])
  exact (c.weak (c := 0.002*e) (.of_forall (by intro; darith))).lim
    (hf.mul_left _ (by darith)) h.lim_factor

/-- Coarser localization for sharper estimates; here only the lower mask
fee is allowed, and we keep the frozen matrix rather than paying its norm. -/
theorem close_sharp (r : Ready 0.41 T) (h : Probe e T.s T.t q) (hd : Ev (q.1 ∈ disk))
    (w : Localized e (0.484*e) q W) :
    Close (0.02*e) (T.factor film q) ((T.trim W.band).tap film) := by
  have hf := h.pitch.fine
  have ha : Fine (0.484*e) := hf.mul_left _ (by darith)
  have c := freeze r h hd ha w (0.074*e) (hf.pos.mono fun g => by darith [g])
    (hf.pos.mono fun g => by darith [g]) (hf.pos.mono fun g => by darith [g])
  exact c.weak (hf.pos.mono fun g => by darith [g])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig
