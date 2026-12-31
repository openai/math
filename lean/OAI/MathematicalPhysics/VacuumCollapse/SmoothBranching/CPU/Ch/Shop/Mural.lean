module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop.Hue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.WKB.Reel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local

/-!
# Short-step fronts under a coefficient envelope

We solve the short-step projection problem, bound the wave
symbols, and derive the phase and leading-symbol estimates of
`Art`. This is groundwork for the steps of the kernel argument
(Ch4) and for implementing clean station symbols (Ch6).

* Choose a step for any given low coefficient envelope. If the low
  estimates hold through an arbitrary limited-duration slab, we
  get a clear projection and small displacement (`Room`,
  `Brief`).
* `Parade` families combine this with higher jet bounds.
  Invert the projection with the corresponding bounds
  (`label_edge`).
* Estimate phase, Jacobian and leading displacement symbol.
  Jacobian estimation costs one order, but the exponent loss in
  the symbol bound starts only on further differentiation. We
  also control the matrix inverse, as needed for the amplitude
  recurrence.
* Estimates on terms of the amplitude (`phrase`) are by induction
  at year level, losing two derivatives per term. We start with
  order-one frequency; estimates for subpower frequencies, also in
  coefficient parameters, use homogeneity.
* Also record some truncation bounds. With lossless hypotheses
  through a large cutoff (`Dry` families), we estimate the WKB
  polynomials through a slightly smaller cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Bichar EAlg Param Ultra
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open WJ WJ.LC _root_.Filter _root_.Set WKB
open scoped _root_.ContDiff Topology

local notation "sm" => Budget.level YY

variable {l : Hy Coeff} {s t u : Hy ℝ} {x y k : Hy (V 3)}

/-! ## Choosing the short step -/

structure Crisp (l : Coeff) (s t : ℝ) (k : V 3) : Prop where
  clear : Clear l s t k
  rad (y : V 3) : rad (project l s t k y - y) ≤ 0.000001

section

private lemma Deck.project_near (h : Deck l s)
    (d : t - s ≺[sm] 1) (hk : ‖k‖ ≐[sm] 1) :
    Ev (‖1 - fderiv ℝ (project l s t k) y‖ ≤ 1 / 2) := by
  let f : Hy (ℝ → V 3 →L[ℝ] V 3) := fun u => fderiv ℝ (project l s u k) y
  have dt : ‖s-t‖ ≺[sm] 1 := by
    ugrow [d, show Ev (‖s-t‖ = ‖t-s‖) from .of_forall (norm_sub_rev ..)]
  have e : ‖f s - f t‖ ≲[sm] ‖s - t‖ := by
    refine mini_lip (f := f) (fun u hu => low_derivative fun [_] [_] => ?_) dt
    have a := (h.cast (θ := (0 : Hy ℝ))).ray_edge (e := (y,k)) (t := u)
      (by unfold Soon; ugrow [hu]) hk
    have b : Edge ivory (1 + 1) (fun z => project l s z.1 k z.2) (u,y) :=
      (a.fst.lower (j := 1 + 1) (.of_forall (by intro; decide))).pull
        (f := fun z : ℝ × V 3 => (0,s,z.1,z.2,k)) (.prod .const (.prod .const
          (.prod Edge.id.fst (.prod Edge.id.snd .const))))
    exact b.dright.edge.pull (.prod .id .const)
  have g : Ev (f s = 1) := .of_forall (by
    intro _
    unfold f project
    simp only [ray_self, fderiv_fun_id]
    rfl)
  have e' : Ev (‖f s - f t‖ ≤ 1/2) := by
    ugrow [dt,e]
  exact filter_all _ => (¡g ▸ ¡e')

lemma Deck.crisp_near (h : Deck l s)
    (d : t - s ≺[sm] 1) (hk : Ev (k ≠ 0)) : Ev (Crisp l s t k) := by
  have a : Ev (∀ y, LC.Along l s (y,k) t) :=
    ev_forall.mpr fun _ => h.along d.bound hk
  have b : Ev (∀ y, ‖1 - fderiv ℝ (project l s t k) y‖ ≤ 1 / 2) := by
    obtain ⟨r,p,m,_⟩ := normalize hk
    refine ev_forall.mpr fun y => ?_
    filter_upwards [p,h.project_near (y := y) d m] with i pos e'
    have e : project l s t (r • k) = project l s t k :=
      funext fun y => by
        have g := congrArg Prod.fst (ray_rescale (g := met l) (s := s)
          (t := t) (e := (y,k)) pos)
        exact g
    rw [← e]
    exact e'
  have c : Ev (∀ y, rad (project l s t k y - y) ≤ 0.000001) := by
    refine ev_forall.mpr fun y => ?_
    have v : ‖project l s t k y - y‖ ≲[sm] t-s := h.move_fst (e := (y,k)) hk d.bound
    have w : Ev (√(3:ℕ) * ‖project l s t k y - y‖ ≤ 0.000001) := by
      ugrow [v,d]
    exact w.mono fun h => (rad_le _).trans h
  exact filter_all _ => ⟨⟨¡a,¡b⟩,¡c⟩
end

def Shot (C : Pool) (r : ℝ) : Prop :=
  r ∈ Ioc (0:ℝ) 1 ∧
  ∀ l s, (∀ z : V 4, |z 0 - s| ≤ r⁻¹ → Safe C r l z) →
    ∀ t, |t-s| ≤ 20*r → ∀ k, k ≠ 0 → Crisp l s t k

/-- Doesn't need to be defined externally. -/
def radius (C : Pool) : ℝ := Classical.epsilon (Shot C)

variable {C : Hy Pool}

lemma Pool.Ok.shot (h : Pool.Ok C) : Ev (Shot C (radius C)) := by
  obtain ⟨r,d,p⟩ := (sm).exists_eps
  suffices a : Ev (Shot C r) from a.mono fun a => Classical.epsilon_spec ⟨_,a⟩
  refine Ev.and (show Ev (r ∈ Ioc (0:ℝ) 1) from p.and (by ugrow [d])) ?_
  refine ev_forall.mpr fun l => ev_forall.mpr fun s => ev_imp.mpr fun hl => ?_
  have a : Deck l s := by
    intro z hz
    have e : Ev (|z 0 - s| ≤ r⁻¹) := by ugrow [hz,p,d]
    exact Fresh.first ⟨r,d, filter_all _ => (¡hl) z ¡e⟩ h
  exact ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    ev_forall.mpr fun k => ev_imp.mpr (a.crisp_near (by ugrow [ht,d]))

variable [Gait]

/-- Short enough to work in clear ray coordinates. -/
def Brief (s t : Hy ℝ) := ∃ e : Hy ℝ, e ≺[sm] 1 ∧ Ev (|t-s| ≤ 10*step + e)

structure Room (l : Hy Coeff) (s : Hy ℝ) : Prop where
  deck : Deck l s
  reaches {u t : Hy ℝ} {k : Hy (V 3)} :
    Soon s u → Ev (|t-u| ≤ 20*step) → Ev (k ≠ 0) → Ev (Crisp l u t k)

/-- Relate the step to a chosen pool. -/
structure Gate (C : Hy Pool) : Prop where
  ok : Pool.Ok C
  shot : Ev (Shot C step)
  standard : Std YY step

lemma Gate.tempo (h : Gate C) : Tempo :=
  ⟨h.shot.mono (·.1.1), h.standard, h.shot.mono (·.1.2)⟩

lemma Gate.room (h : Gate C) (f : ∀ z : Hy (V 4), Soon s (z 0) → Fresh C l z) :
    Room l s where
  deck z hz := (f z hz).first h.ok
  reaches {u t k} hu ht hk := by
    have := h.tempo
    have hl : Ev (∀ z : V 4, |z 0 - u| ≤ step⁻¹ → Safe C step l z) :=
      ev_forall.mpr fun z => ev_imp.mpr fun hz =>
        (f z (hu.trans (by
          unfold Soon; ugrow [hz,(step_std.map Inv.inv).level_bound]))).safe step_std step_pos
    exact filter_all _ => (¡h.shot).2 l u ¡hl t ¡ht k ¡hk

lemma Room.shift (h : Room l s) (d : Soon s t) : Room l t where
  deck := h.deck.shift d
  reaches a := h.reaches (d.trans a)

section
variable [Tempo]

lemma Brief.bound (h : Brief s t) : Ev (|t-s| ≤ 20*step) := by
  obtain ⟨e,de,h⟩ := h
  have a : Ev (e ≤ step) := by ugrow [de,(step_std.map Inv.inv).level_bound,step_pos]
  exact filter_all _ => by linarith only [¡a,¡h,¡step_pos]

lemma Brief.soon (h : Brief s t) : Soon s t := by
  unfold Soon; ugrow [h.bound,step_std.level_bound]

omit [Tempo] in
lemma Brief.of_le (h : Ev (|t-s| ≤ 10*step)) : Brief s t :=
  ⟨0,by ugrow [],by simpa⟩

omit [Tempo] in
lemma Brief.of_span (h : Ev (|t-s| ≤ step)) : Brief s t :=
  .of_le (h.mono fun h => by linarith only [h,abs_nonneg (t-s)])

lemma Brief.refl : Brief s s :=
  .of_span (filter_all _ => by simpa using (¡step_pos).le)

omit [Tempo] in
lemma Brief.move {s' t' : Hy ℝ} (h : Brief s t)
    (hs : ‖s'-s‖ ≺[sm] 1) (ht : ‖t'-t‖ ≺[sm] 1) :
    Brief s' t' := by
  obtain ⟨e,de,h⟩ := h
  refine ⟨e + |s'-s| + |t'-t|, by ugrow [de,hs,ht], h.mono fun h => ?_⟩
  rw [abs_le] at *
  constructor
  · linarith only [h.1, le_abs_self (s'-s), neg_le_abs (t'-t)]
  · linarith only [h.2, neg_le_abs (s'-s), le_abs_self (t'-t)]

lemma Room.crisp (h : Room l s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (Crisp l s t k) :=
  h.reaches .refl d.bound hk

lemma Room.clear (h : Room l s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (Clear l s t k) :=
  (h.crisp d hk).mono (·.clear)

lemma Room.rad_label (h : Room l s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (rad (x - label l (s,t,x,k)) ≤ 0.000001) :=
  (h.crisp d hk).mono fun h => by simpa only [h.clear.forward] using h.rad (label l (s,t,x,k))

lemma Room.label_lim (h : Room l s) (d : Brief s t) (hk : Ev (k ≠ 0))
    (hx : ‖x‖ ≲[sm] 1) : ‖label l (s,t,x,k)‖ ≲[sm] 1 :=
  have a : Ev (‖x - label l (s,t,x,k)‖ ≤ 0.000001) :=
    (h.rad_label d hk).mono fun e => (norm_le_rad _).trans e
  by simpa only [sub_sub_cancel] using vbSub hx
      (show ‖x - label l (s,t,x,k)‖ ≲[sm] 1 by ugrow [a])

open ContinuousLinearMap in
lemma Room.project_warm (h : Room l s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Warm IsInvertible (fderiv ℝ (project l s t k) y) := by
  let L : Hy (V 3 →L[ℝ] V 3) := fderiv ℝ (project l s t k) y
  have a : Ev (‖1 - L‖ ≤ 1/2) :=
    (h.clear d hk).mono fun g => g.small _
  have v : ‖L‖ ≲[sm] 1 := by
    have e : ‖1 - L‖ ≲[sm] 1 := by ugrow [a]
    simpa only [sub_sub_cancel] using vbSub (x := 1) (.const _) e
  refine (warm_closed (P := fun L => ‖1-L‖ ≤ 1/2) v a (isClosed_le (by fun_prop)
    continuous_const)).mono (.of_forall fun z hz => ?_)
  obtain ⟨u,e⟩ := isUnit_one_sub_of_norm_lt_one (hz.trans_lt (by norm_num))
  rw [sub_sub_cancel] at e
  exact ⟨.ofUnit u,e⟩

end

/-! ## Inverting the projection -/

variable {c : Tint} {n : Hy ℕ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [Scale]

structure Parade (c : Tint) (n : Hy ℕ) (L : Hy (E → Coeff)) (θ : Hy E) (s : Hy ℝ) :
    Prop extends Cast c n L θ s where
  rooms {a : Hy E} : Glint θ a → Room (L a) s

omit [Gait] in
lemma Edge.cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {a : Hy E}
    (h : Edge c n f a) (hn : Std YY n) : Ev (ContDiffAt ℝ n f a) :=
  (h.center.cd hn).mono fun hi => by
    simpa only [sub_add_cancel] using hi.add (contDiffAt_const (c := f a))

lemma Room.parade [Fact Scale.Ok] (h : Room l s) {θ : Hy E} :
    Parade ivory 6 (fun _ => l) θ s :=
  ⟨h.deck.cast, fun _ => h⟩

variable {L : Hy (E → Coeff)} {θ : Hy E}

namespace Parade

lemma room (h : Parade c n L θ s) : Room (L θ) s :=
  h.rooms .refl

lemma shift (h : Parade c n L θ s) (d : Soon s t) : Parade c n L θ t :=
  ⟨h.toCast.shift d, fun ha => (h.rooms ha).shift d⟩

lemma move {a : Hy E} (h : Parade c n L θ s) (e : Glint θ a) : Parade c n L a s :=
  ⟨h.toCast.move e, fun ha => h.rooms (e.trans ha)⟩

variable [Tempo]

lemma clear_near (h : Parade c n L θ s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (∀ᶠ w in 𝓝 (θ,s,t,x,k), Clear (L w.1) w.2.1 w.2.2.1 w.2.2.2.2) := by
  have g : Ev (∀ᶠ w in 𝓝 (θ,s,t,x,k),
      w.2.2.2.2 ≠ 0 → Clear (L w.1) w.2.1 w.2.2.1 w.2.2.2.2) := by
    refine Glint.eventually fun w hw => ev_imp.mpr fun hw' => ?_
    have a := hw.snd.fst
    have b := d.move a.tiny hw.snd.snd.fst.tiny
    exact ((h.rooms hw.fst).reaches a.soon b.bound hw').mono (·.clear)
  filter_upwards [g,hk] with i g hk
  filter_upwards [g,continuousAt_snd.snd.snd.snd.eventually_ne hk] with w gw hw
  exact gw hw

variable [Fact Scale.Ok] [CompleteSpace E]

lemma miss_edge (h : Parade c n L θ s) (d : Brief s t) (hk : ‖k‖ ≐[sm] 1) :
    Edge c n (miss L) ((θ,s,t,x,k),y) :=
  have i : Edge c n (fun w => w) ((θ,s,t,x,k),y) := .id
  have r := h.ray_edge (e := (y,k)) d.soon hk
  (r.pull (i.fst.fst.prod (i.fst.snd.fst.prod (i.fst.snd.snd.fst.prod
    (i.snd.prod i.fst.snd.snd.snd.snd))))).fst.sub i.fst.snd.snd.snd.fst

open ContinuousLinearMap in
private lemma unit_miss (h : Parade c n L θ s) (d : Brief s t) (hk : ‖k‖ ≐[sm] 1) :
    UnitOn sub (fderiv ℝ (miss L) ((θ,s,t,x,k),y) ∘L .inr ℝ (E × Args) (V 3)) := by
  have hn := norm_ne hk
  have w := h.room.project_warm (y := y) d hn
  have v := w.limited (.const inverse) (.of_forall fun _ a =>
    (a.contDiffAt_map_inverse (n := ∞)).continuousAt)
  have u : UnitOn sub (fderiv ℝ (project (L θ) s t k) y) :=
    ⟨(h.room.clear d hn).mono (·.inv), v.mono level_le_sub⟩
  apply u.congr
  filter_upwards [(h.miss_edge (y := y) (x := x) d hk).cd h.std, h.pos] with i hm p
  have hd : HasFDerivAt (fun z => miss L ((θ,s,t,x,k),z))
      (fderiv ℝ (miss L) ((θ,s,t,x,k),y) ∘L .inr ℝ (E × Args) (V 3)) y :=
    (hm.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt p)).hasFDerivAt.comp y
      ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id y))
  rw [← hd.fderiv, miss_y]

lemma label_edge (h : Parade c n L θ s) (d : Brief s t) (hk : ‖k‖ ≐[sm] 1) :
    Edge c n (fun w => label (L w.1) w.2) (θ,s,t,x,k) := by
  have a := h.clear_near (x := x) d (norm_ne hk)
  have b := h.miss_edge (y := label (L θ) (s,t,x,k)) (x := x) d hk
  let g : Hy (E × Args → V 3) := fun w => label (L w.1) w.2
  have e : Ev (∀ᶠ w in 𝓝 (θ,s,t,x,k), miss L (w,g w) = 0) :=
    a.mono fun h => h.mono fun _ i => sub_eq_zero.mpr i.forward
  have v : ‖miss L ((θ,s,t,x,k),g (θ,s,t,x,k))‖ ≲[sub] 1 :=
    .trans (.of_ev_eq (e.mono fun h => by rw [h.self_of_nhds,norm_zero])) .zero
  refine .of_zoom_center ((b.zoom h.std v).implicit_hyper (g := g) h.pos (h.unit_miss d hk)
    ?_ e (sub_powers h.std)) ?_
  · filter_upwards [b.cd h.std,a,h.pos] with i m e p
    exact (cd_label (by exact_mod_cast Nat.ne_zero_of_lt p) m e).continuousAt
  · exact fun g => filter_all _ => cd_label (by simp) ¡(b.gloss g) ¡a

end Parade
end

variable {L : Hy (E → Coeff)} {θ : Hy E}

omit [Gait] in
lemma label_cd_any {p : Hy ℕ∞ω} (hk : Ev (k ≠ 0))
    (h : ∀ k' : Hy (V 3), ‖k'‖ ≐[sm] 1 →
      Ev (ContDiffAt ℝ p (label l) (s,t,x,k'))) :
    Ev (ContDiffAt ℝ p (label l) (s,t,x,k)) := by
  obtain ⟨r,pos,v,_⟩ := normalize hk
  filter_upwards [pos,h _ v] with i pos hd
  let f : Args → Args := fun w => (w.1,w.2.1,w.2.2.1,r • w.2.2.2)
  have hf : ContDiff ℝ p f := by unfold f; fun_prop
  rw [show label l = label l ∘ f from funext fun _ => (label_smul pos).symm]
  exact ContDiffAt.comp _ hd hf.contDiffAt

variable [Tempo]

lemma Room.stanza (h : Room l s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (Stanza l s t k) := by
  refine ensure_scale fun [_] [_] => ?_
  have p := h.parade (θ := (0 : Hy ℝ))
  have a : Ev (∀ x, ContDiffAt ℝ 2 (label l) (s,t,x,k)) := by
    refine ev_forall.mpr fun x => label_cd_any hk fun k' hk' => ?_
    have e : Edge ivory 6 (label l) (s,t,x,k') :=
      (p.label_edge d hk').pull (f := fun w => (0,w)) (.prod .const .id)
    exact (e.cd (.const _)).mono fun g => g.of_le (by decide)
  filter_upwards [a,p.clear_near (x := 0) d hk] with i a b
  let f : (ℝ × ℝ × V 3) → ℝ × Args := fun z => (0,z.1,z.2.1,0,z.2.2)
  have hf : Continuous f := by unfold f; fun_prop
  exact ⟨(hf.tendsto (s,t,k)).eventually b,a⟩

lemma Parade.tone_gloss [Scale] [Fact Scale.Ok] [CompleteSpace E]
    (h : Parade c n L θ s) (d : Brief s t) (hk : Ev (k ≠ 0)) (g : c.gloss) :
    Ev (ContDiffAt ℝ ∞ (tone (L θ)).all (s,t,x,k)) := by
  have a : Ev (ContDiffAt ℝ ∞ (label (L θ)) (s,t,x,k)) :=
    label_cd_any hk fun _ hk' =>
      ((h.label_edge d hk').pull (f := fun w => (θ,w)) (.prod .const .id)).gloss g
  apply a.mono
  intro i ha
  unfold Band.all; simp only [tone_eq]
  exact ha.dotProduct contDiffAt_snd.snd.snd

open ContinuousLinearMap in
lemma Room.roll_warm (h : Room l s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Warm (· ≠ 0) (roll l (s,t,x,k)) := by
  have w := h.project_warm (y := label l (s,t,x,k)) d hk
  refine (warm_map (fun L => L.det⁻¹) w ?_).congr ?_
  · exact .of_forall fun _ ⟨e,he⟩ => by
      subst he
      have dn : (e : V 3 →L[ℝ] V 3).det ≠ 0 := by
        change LinearMap.det (e.toLinearEquiv : V 3 →ₗ[ℝ] V 3) ≠ 0
        rw [← LinearEquiv.coe_det]
        exact Units.ne_zero _
      exact ⟨inv_ne_zero dn, continuous_det.continuousAt.inv₀ dn⟩
  · exact (h.stanza d hk).mono fun h => inv_eq_of_mul_eq_one_right h.unroll

/-! ## The leading symbol -/

section
omit [Gait] [Tempo]

lemma cd_det :
    ContDiff ℝ ∞ (fun L : V 3 →L[ℝ] V 3 => L.det) := by
  let m : (V 3 →L[ℝ] V 3) →ₗ[ℝ] Mat 3 3 :=
    LinearMap.toMatrix'.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  rw [show _ = Matrix.det ∘ m.toContinuousLinearMap from
    funext fun L => (LinearMap.det_toMatrix' L.toLinearMap).symm]
  exact contDiff_det.comp m.toContinuousLinearMap.contDiff

lemma cd_root_abs {r : ℝ} (h : r ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => √|x|) r := by
  have a := ((contDiffAt_id (n := ∞)).pow 2).sqrt (pow_ne_zero _ h)
  simp only [Real.sqrt_sq_eq_abs] at a
  exact a.sqrt (abs_ne_zero.mpr h)

lemma root_warm {r : Hy ℝ} (h : Warm (· ≠ 0) r) :
    Warm (· ≠ 0) √|r| :=
  warm_map (fun x => √|x|) h (.of_forall fun _ hx =>
    ⟨(Real.sqrt_pos.mpr (abs_pos.mpr hx)).ne', (cd_root_abs hx).continuousAt⟩)

abbrev RealM := Matrix SymIx SymIx ℝ

def decal (l : Coeff) (w : Args) : RealM :=
  √|roll l w| • transport0 l w.1 (label l w,w.2.2.2) w.2.1

lemma badge_decal (l : Coeff) (w : Args) :
    badge l w = castM (decal l w) := by
  obtain ⟨_,_,_,_⟩ := w; rw [badge_eq,decal,map_smul]

lemma cast_inverse {a : RealM} (h : IsUnit a) :
    (castM a)⁻¹ = castM a⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← map_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h), map_one])

lemma unit_open : IsOpen {a : RealM | IsUnit a} := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact isOpen_ne_fun (contDiff_det (k := ∞)).continuous continuous_const

def castL : RealM →L[ℝ] Mtx := castM.toLinearMap.toContinuousLinearMap

lemma cd_cast_inverse {a : RealM} (h : IsUnit a) :
    ContDiffAt ℝ ∞ (fun b => (castM b)⁻¹) a :=
  (castL.contDiff.comp_contDiffAt _ (contDiffAt_matrix_inv
    ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero)).congr_of_eventuallyEq
      ((unit_open.eventually_mem h).mono fun _ hb => cast_inverse hb)

end

lemma Room.decal_warm (h : Room l s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Warm IsUnit (decal l (s,t,x,k)) :=
  have a := root_warm (h.roll_warm (x := x) d hk)
  have b := h.deck.transport0_warm (e := (label l (s,t,x,k),k)) hk d.soon
  warm_map (x := (√|roll l (s,t,x,k)|,
    transport0 l s (label l (s,t,x,k),k) t)) (fun z : ℝ × RealM => z.1 • z.2)
    (a.prodMk b) (.of_forall fun _ hp =>
      ⟨hp.2.smul (Units.mk0 _ hp.1), continuousAt_fst.smul continuousAt_snd⟩)

attribute [irreducible] decal

lemma Room.J (h : Room l s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    (tone l).J s t x k ≐[sm] 1 := by
  have a : Warm (· ≠ 0) ((tone l).J s t x k) :=
    (root_warm (h.roll_warm (x := x) d hk)).congr
      ((h.stanza d hk).mono fun g => g.J.symm)
  ugrow [warm_ne a]

def gauge (l : Coeff) (w : Args) :=
  fderiv ℝ (fun x => label l (w.1,w.2.1,x,w.2.2.2)) w.2.2.1

lemma Room.gauge_lim (h : Room l s) (d : Brief s t) (hk : ‖k‖ ≐[sm] 1) :
    ‖gauge l (s,t,x,k)‖ ≲[sm] 1 := by
  refine (low_derivative (f := fun x => label l (s,t,x,k)) (fun [_] [_] => ?_)).2
  have a := (h.parade (θ := (0 : Hy ℝ))).label_edge (x := x) d hk
  exact (a.lower (.of_forall (by intro; decide))).pull (f := fun x => (0,s,t,x,k))
    (.prod .const (.prod .const (.prod .const (.prod .id .const))))

variable {m : Hy ℕ}

namespace Parade
variable [Scale] [Fact Scale.Ok] [CompleteSpace E]
variable (h : Parade c n L θ s) (d : Brief s t) (hk : ‖k‖ ≐[sm] 1)
include h d hk

lemma gauge_hue (e : Ev (m + 1 ≤ n)) :
    Hue c m 0 (fun w => gauge (L w.1) w.2) (θ,s,t,x,k) := by
  have a : Edge c (m+1) (fun w => w) ((θ,s,t,x,k),x) := .id
  have b := ((h.label_edge (x := x) d hk).lower e).pull (a.fst.fst.prod (a.fst.snd.fst.prod
    (a.fst.snd.snd.fst.prod (a.snd.prod a.fst.snd.snd.snd.snd))))
  have j : Edge c m (fun w => w) (θ,s,t,x,k) := .id
  exact b.dright.pull (j.prod j.snd.snd.snd.fst)

lemma roll_hue (e : Ev (m + 1 ≤ n)) :
    Hue c m 0 (fun w => roll (L w.1) w.2) (θ,s,t,x,k) := by
  unfold roll
  exact (h.gauge_hue d hk e).post ContinuousLinearMap.det
    (Warm.of_lim (h.room.gauge_lim d hk)) (.of_forall trivial)
    (.of_forall fun _ _ => cd_det.contDiffAt)

lemma launch_edge :
    Edge c n (fun w => (w.1,w.2.1,w.2.2.1,label (L w.1) w.2,w.2.2.2.2)) (θ,s,t,x,k) :=
  .prod Edge.id.fst (.prod Edge.id.snd.fst (.prod Edge.id.snd.snd.fst
    ((h.label_edge d hk).prod Edge.id.snd.snd.snd.snd)))

lemma decal_hue (e : Ev (m + 1 ≤ n)) :
    Hue c m 0 (fun w => decal (L w.1) w.2) (θ,s,t,x,k) := by
  have hn := norm_ne hk
  have r := h.room.roll_warm (x := x) d hn
  have j := (h.roll_hue d hk e).post (fun r => √|r|) r (norm_ne (warm_ne r))
    (.of_forall fun _ h => cd_root_abs h)
  let p : Hy Phase := (label (L θ) (s,t,x,k),k)
  have v := h.deck.transport0_lim (e := p) hn d.soon
  have b := ((h.amp_edge (e := p) d.soon hk).hue (v.mono level_le_sub)).pull (h.launch_edge d hk)
  unfold decal
  exact j.smul' (b.lower (e.mono fun i => (Nat.le_succ _).trans i))

lemma badge_hue (e : Ev (m + 1 ≤ n)) :
    Hue c m 0 (fun w => badge (L w.1) w.2) (θ,s,t,x,k) := by
  simp only [badge_decal]
  exact (h.decal_hue d hk e).map castL

lemma inverse_hue (e : Ev (m + 1 ≤ n)) :
    Hue c m 0 (fun w => (badge (L w.1) w.2)⁻¹) (θ,s,t,x,k) := by
  have a := h.room.decal_warm (x := x) d (norm_ne hk)
  simp only [badge_decal]
  exact (h.decal_hue d hk e).post _ a (a.of_isOpen (.const _) (.of_forall unit_open))
    (.of_forall fun _ h => cd_cast_inverse h)

lemma tone_hue (hx : ‖x‖ ≲[sm] 1) :
    Hue c n 0 (fun w => (tone (L w.1)).all w.2) (θ,s,t,x,k) := by
  have a : Edge c n (fun w => w) (θ,s,t,x,k) := .id
  have v := h.room.label_lim d (norm_ne hk) hx
  unfold Band.all; simp only [tone_eq]
  exact (((h.label_edge d hk).hue (v.mono level_le_sub)).bilinear dotProductB
    (a.snd.snd.snd.snd.hue (hk.1.mono level_le_sub))).cost (.of_forall (zero_add _))

end Parade

/-! ## Some matrix and differential operations on symbols -/

def mulC : Mtx →L[ℝ] Mtx →L[ℝ] Mtx :=
  bundle₂ (· * ·) add_mul (fun _ _ _ => smul_mul_assoc ..)
    mul_add (fun _ _ _ => mul_smul_comm ..)

def barL : Mtx →L[ℝ] Mtx := bar.toLinearMap.toContinuousLinearMap

section
omit [Gait] [Tempo]
variable [Scale] [Fact Scale.Ok]

lemma Cast.coin_hue {p : Hy Phase} (h : Cast c n L θ s) (hp : ‖p.2‖ ≐[sm] 1) :
    Hue c n 0 (fun w => coin (L w.1) w.2.1 w.2.2) (θ,s,p) := by
  have w := h.deck.tx_now.speed_unit (e := p) hp
  unfold coin
  refine ((h.tx.speed' (e := p) hp).hue (w.lim.mono level_le_sub)).post
    (fun x => (Complex.I * ↑(2*x))⁻¹) w (w.of_isOpen (.const _) (.of_forall isOpen_Ioi)) ?_
  exact .of_forall fun x hx =>
    ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt x
      (contDiffAt_const.mul contDiffAt_id))).inv
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (by norm_num) hx.ne'))))

namespace Hue
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : Hy ℝ} {g : Hy (E → Mtx)}

lemma csmul {f : Hy (E → ℂ)} (h : Hue c n a f θ) (h' : Hue c n b g θ) :
    Hue c n (a+b) (fun w => f w • g w) θ :=
  h.bilinear (.lsmul ℝ ℂ) h'

lemma csmul' {f : Hy (E → ℂ)} (h : Hue c n 0 f θ) (h' : Hue c n b g θ) :
    Hue c n b (fun w => f w • g w) θ :=
  (h.csmul h').cost (.of_forall (zero_add _))

lemma mmul {f : Hy (E → Mtx)} (h : Hue c n 0 f θ) (h' : Hue c n b g θ) :
    Hue c n b (fun w => f w * g w) θ :=
  (h.bilinear mulC h').cost (.of_forall (zero_add _))

omit [Fact Scale.Ok] in
lemma ite {f g : Hy (E → F)} {p : Hy Bool} (h : Hue c n a f θ) (h' : Hue c n a g θ) :
    Hue c n a (fun w => if p then f w else g w) θ := by
  by_cases t : Ev (p = true)
  · exact h.eq (t.mono fun h _ => ite_eq_left h)
  · exact h'.eq ((ev_not.mpr t).mono fun h _ => ite_eq_right h)

lemma finite_sum {I : Type} {s : Finset I} {f : Hy (I → E → F)}
    (h : ∀ i : I, Hue c n a (f i) θ) :
    Hue c n a (fun w => ∑ i ∈ s, f i w) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma entry {f : Hy (E → Mat 4 4)}
    (h : Hue c n a f θ) (i j : Fin 4) :
    Hue c n a (fun w => f w i j) θ :=
  h.map (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

lemma spare {f : Hy (E → F)} (h : Hue c (n+1) a f θ) :
    Hue c n (a-c.p) f θ :=
  (h.lower (.of_forall (Nat.le_succ _))).mono (c.nonneg.mono fun h => sub_le_self _ h)

variable {z : Hy (E × V 4)}

lemma dright_i {f : Hy (E → V 4 → F)}
    (h : Hue c (n+1) a (fun w => f w.1 w.2) z) (i : Fin 4) :
    Hue c n (a-c.p) (fun w => pd i (f w.1) w.2) z :=
  h.dright.map (.apply ℝ F (Pi.single i 1))

lemma cast {f : Hy (E → RealM)} (h : Hue c n a f θ) :
    Hue c n a (fun w => (f w).map Complex.ofReal) θ :=
  h.map castL

lemma index {f : Hy (E → Fin 4 → F)} (h : Hue c n a f θ) (i : Fin 4) :
    Hue c n a (fun w => f w i) θ :=
  h.map (.proj i)
protected lemma res {f : Hy (E → V 4 → Mtx)}
    (h : Hue c (n+2) a (fun w => f w.1 w.2) z)
    (hl : Hue c n 0 (fun w => L w.1 w.2) z) :
    Hue c n (a-c.p-c.p) (fun w => res (L w.1) (f w.1) w.2) z := by
  unfold res boxJet hess
  refine .neg (.add (finite_sum fun i => finite_sum fun j => ?_)
    (.add (finite_sum fun i => ?_) ?_))
  · exact (hl.fst.entry i j).smul' ((h.dright_i j).dright_i (f := fun w => pd j (f w)) i)
  · exact (hl.snd.fst.index i).cast.mmul (h.dright_i i).spare
  · exact hl.snd.snd.cast.mmul h.spare.spare

end Hue
end

/-- Spacetime derivative of a symbol. -/
def tap (i : Fin 4) (A : Args → Mtx) (z : Args) : Mtx :=
  pd i (A ∘ weave z.1 z.2.2.2) (tx z.2.1 z.2.2.1)

/-- Derivative expression in seam matching (used at the start). -/
def fault (A : Args → Mtx) (z : Args) : Mtx :=
  tap 0 A z + bar (tap 0 A (z.1,z.2.1,z.2.2.1,-z.2.2.2))

/-- Wave operator applied spacetime-wise. -/
def react (l : Coeff) (A : Args → Mtx) (z : Args) : Mtx :=
  res l (A ∘ weave z.1 z.2.2.2) (tx z.2.1 z.2.2.1)

section
omit [Gait] [Tempo]
variable [Scale] [Fact Scale.Ok] {a : Hy ℝ} {A : Hy (E → Args → Mtx)}

lemma Edge.weave {f : Hy (E → ℝ)} {g : Hy (E → V 3)} {h : Hy (E → V 4)}
    (hf : Edge c n f θ) (hg : Edge c n g θ) (hh : Edge c n h θ) :
    Edge c n (fun w => weave (f w) (g w) (h w)) θ :=
  hf.prod ((hh.map (.proj 0)).prod ((hh.map (spCLM 3)).prod hg))

private lemma insert_tx :
    Edge c n (fun w => (w, tx w.2.2.1 w.2.2.2.1)) (θ,s,t,x,k) :=
  .prod .id (.tx Edge.id.snd.snd.fst Edge.id.snd.snd.snd.fst)

def run (A : E → Args → Mtx) (w : E × Args) : V 4 → Mtx :=
  A w.1 ∘ weave w.2.1 w.2.2.2.2

lemma Hue.run' (h : Hue c n a (fun w => A w.1 w.2) (θ,s,t,x,k)) :
    Hue c n a (fun w => run A w.1 w.2) ((θ,s,t,x,k),tx t x) :=
  have i : Edge c n (fun w => w) ((θ,s,t,x,k),tx t x) := .id
  h.pull (i.fst.fst.prod (i.fst.snd.fst.weave i.fst.snd.snd.snd.snd i.snd))
    (.of_forall (by intro; rw [weave_tx]))

lemma Hue.tap' (h : Hue c (n+1) a (fun w => A w.1 w.2) (θ,s,t,x,k)) (i : Fin 4) :
    Hue c n (a-c.p) (fun w => tap i (A w.1) w.2) (θ,s,t,x,k) :=
  (h.run'.dright_i i).pull insert_tx

lemma Hue.fault' (h : Hue c (n+1) a (fun w => A w.1 w.2) (θ,s,t,x,k))
    (hm : Hue c (n+1) a (fun w => A w.1 w.2) (θ,s,t,x,-k)) :
    Hue c n (a-c.p) (fun w => fault (A w.1) w.2) (θ,s,t,x,k) :=
  have i : Edge c n (fun w => w) (θ,s,t,x,k) := .id
  (h.tap' 0).add (((hm.tap' 0).pull (i.fst.prod (i.snd.fst.prod
    (i.snd.snd.fst.prod (i.snd.snd.snd.fst.prod i.snd.snd.snd.snd.neg))))).map barL)

lemma Hue.react' (h : Hue c (n+2) a (fun w => A w.1 w.2) (θ,s,t,x,k))
    (hl : Hue c n 0 (fun w => L w.1 w.2) (θ,tx t x)) :
    Hue c n (a-c.p-c.p) (fun w => react (L w.1) (A w.1) w.2) (θ,s,t,x,k) := by
  have i : Edge c n (fun w => w) ((θ,s,t,x,k),tx t x) := .id
  have r := h.run'.res (L := fun p : E × Args => L p.1) (hl.pull (i.fst.fst.prod i.snd))
  have v := r.pull (insert_tx (θ := θ) (s := s) (t := t) (x := x) (k := k))
  unfold run at v
  unfold react
  exact v

end

section
omit [Gait] [Tempo]
variable {l : Coeff} {s t : ℝ} {x k : V 3} {imp : Bool} {j : ℕ}

lemma load_eq :
    loaded l imp j (s,t,x,k) =
      let p := ray (met l) s (x,k) t
      coin l t p • ((badge l (s,t,p.1,k))⁻¹ *
        react l (note l imp j) (s,t,p.1,k)) := by
  simp only [loaded_eq,react,note_weave]

def repair (l : Coeff) (imp : Bool) (j : ℕ) (z : Args) : Mtx :=
  if imp then -(coin l z.1 z.2.2 • fault (note l imp j) z) else 0

lemma repair_correct :
    repair l imp j (s,s,x,k) = correct l s imp (part l s imp j) (x,k) := by
  simp only [repair,fault,tap,note_weave]
  rfl

def preload (l : Coeff) (imp : Bool) (j : ℕ) (z : Args) : Mtx :=
  repair l imp j (z.1,z.1,z.2.2) -
    (z.2.1 - z.1) • ∫ u in (0:ℝ)..1,
      loaded l imp j (z.1,Loop.line z.1 z.2.1 u,z.2.2)

lemma note_succ (z : Args) :
    note l imp (j+1) z =
      badge l z * preload l imp j (z.1,z.2.1,label l z,z.2.2.2) := by
  obtain ⟨s,t,x,k⟩ := z
  simp only [note_next, preload, Loop.line, repair_correct, mul_comm (t-s)]

end

attribute [irreducible] tap fault react preload

omit [Tempo] in
lemma Brief.line (d : Brief s t) (hu : Ev (u ∈ Icc (0:ℝ) 1)) :
    Brief s (Loop.line s t u) := by
  obtain ⟨e,de,d⟩ := d
  refine ⟨e,de,?_⟩
  filter_upwards [d,hu] with i d hu
  rw [Loop.line,add_sub_cancel_left,abs_mul,abs_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans d

/-! ## Jet induction in the transport series

Each further term costs two derivatives, for the wave residual in
the formula for `preload`. This applies both to the differentiability
order and to the exponent.
-/

def toll (c : Tint) (j : Hy ℕ) : Hy ℝ := -(2*j*c.p)

variable {j : Hy ℕ} {imp : Hy Bool}

section
open scoped Ultra.LocalTactic
variable [Scale]

def Phrase (c : Tint) (n : Hy ℕ) (L : Hy (E → Coeff)) (θ : Hy E) (s : Hy ℝ)
    (imp : Hy Bool) (j : Hy ℕ) : Prop :=
  ∀ {m : Hy ℕ} {t : Hy ℝ} {x k : Hy (V 3)},
    Ev (m + 1 + 2*j ≤ n) → Brief s t → ‖k‖ ≐[sm] 1 →
    Hue c m (toll c j) (fun w => note (L w.1) imp j w.2) (θ,s,t,x,k)

omit [Gait] [Tempo] in
lemma hue_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Hy ℝ} {f : Hy (E → F)} :
    Hue c n a f θ ↔
      (∀ j : Hy ℕ, Std YY j → Ev (j ≤ n) → Jet j c.p a f θ) ∧
      (c.gloss → Ev (ContDiffAt ℝ ∞ f θ)) :=
  ⟨fun h => ⟨fun _ => h.through, h.gloss⟩, fun h => ⟨fun {_} => h.1 _, h.2⟩⟩
omit [Tempo] in
private lemma local_phrase : Local YY (Phrase c n L θ s imp) := by
  unfold Phrase toll
  simp only [hue_iff]
  show_local

namespace Parade

variable [Fact Scale.Ok] [CompleteSpace E]
variable (h : Parade c n L θ s)
include h

lemma head (d : Brief s t) (hk : ‖k‖ ≐[sm] 1) (e : Ev (m+1 ≤ n)) :
    Hue c m 0 (fun w => note (L w.1) imp 0 w.2) (θ,s,t,x,k) := by
  have b := h.launch_edge (x := x) d hk
  have a := (h.coin_hue (p := (label (L θ) (s,t,x,k),k)) hk).pull
    (b.fst.prod (b.snd.fst.prod b.snd.snd.snd))
  have a' := a.lower (e.mono fun i => (Nat.le_succ _).trans i)
  exact ((a'.ite (p := imp) (Hue.const' (z := (1 : Hy ℂ)) (.const _))).csmul'
    (h.badge_hue d hk e)).eq (.of_forall fun _ => note_zero)

private lemma base : Phrase c n L θ s imp 0 :=
  fun e d hk => (h.head d hk (by simpa using e)).cost (by simp [toll]; exact .of_forall trivial)

section
variable (ih : Phrase c n L θ s imp j) (ord : Ev (m+1 + 2*(j+1) ≤ n))
include ih ord

omit h ih [Gait] [Tempo] [Scale] [Fact Scale.Ok] in
private lemma down : Ev (m+2+1 + 2*j ≤ n) :=
  ord.mono fun _ => by omega

omit h ih [Gait] [Tempo] [Scale] [Fact Scale.Ok] in
private lemma room_one : Ev (m+1 ≤ n) :=
  ord.mono fun _ => by omega

private lemma feed (d : Brief s t) (hk : ‖k‖ ≐[sm] 1) :
    Hue c m (toll c (j+1)) (fun w => loaded (L w.1) imp j w.2) (θ,s,t,x,k) := by
  let r : Hy Phase := ray (met (L θ)) s (x,k) t
  have hr : ‖r.2‖ ≐[sm] 1 :=
    have a := h.deck.freq (e := (x,k)) (norm_ne hk) d.soon
    ⟨a.1.trans hk.1, hk.2.trans a.2⟩
  have e : Ev (m ≤ n) := ord.mono fun _ => by omega
  have i : Edge c m (fun w => w) (θ,s,t,x,k) := .id
  have r' := (h.ray_edge (e := (x,k)) d.soon hk).lower e
  have h' := h.shift d.soon
  have a := ((h'.coin_hue (p := r) hr).lower e).pull (i.fst.prod (i.snd.snd.fst.prod r'))
  have b := (ih (x := r.1) (down ord) d hk).react'
    (A := fun w => note (L w) imp j) (L := L) (h'.tx.raw.lower e)
  have p := (h.inverse_hue d hk (room_one ord)).mmul b
  have f := a.csmul' (p.pull (i.fst.prod (i.snd.fst.prod (i.snd.snd.fst.prod
    (r'.fst.prod i.snd.snd.snd.snd)))))
  exact (f.cost (.of_forall (by intro; simp only [toll, Nat.cast_add,Nat.cast_one]; ring))).eq
    (.of_forall fun _ => load_eq)

omit [Tempo] [CompleteSpace E] in
private lemma mend (d : Brief s t) (hk : ‖k‖ ≐[sm] 1) :
    Hue c m (toll c (j+1)) (fun w => repair (L w.1) imp j w.2) (θ,s,t,x,k) := by
  have v := down ord
  have b := ((ih (x := x) v d hk).fault' (A := fun w => note (L w) imp j)
    (ih v d (by simpa only [norm_neg]))).spare
  have e : Ev (m ≤ n) := ord.mono fun _ => by omega
  have i : Edge c m (fun w => w) (θ,s,t,x,k) := .id
  have a := ((h.coin_hue (p := (x,k)) hk).lower e).pull
    (i.fst.prod (i.snd.fst.prod i.snd.snd.snd))
  unfold repair
  exact ((a.csmul' b).neg.ite .zero).cost
    (.of_forall (by intro; simp only [toll,Nat.cast_add,Nat.cast_one]; ring))

private lemma load (d : Brief s t) (hk : ‖k‖ ≐[sm] 1) :
    Hue c m (toll c (j+1)) (fun w => preload (L w.1) imp j w.2) (θ,s,t,x,k) := by
  have i : Edge c m (fun w => w) (θ,s,t,x,k) := .id
  have a := (h.mend (x := x) ih ord .refl hk).pull (i.fst.prod
    (i.snd.fst.prod (i.snd.fst.prod i.snd.snd.snd)))
  have b := (i.snd.snd.fst.sub i.snd.fst).hue (d.soon.abs.mono level_le_sub)
  unfold preload
  refine a.sub (b.smul' (Hue.integral (fun u hu => ?_)))
  have v : Edge c m (fun w => w) ((θ,s,t,x,k),u) := .id
  have e := (Loop.line_edge d.soon (unitLim hu)).pull
    (v.fst.snd.fst.prod (v.fst.snd.snd.fst.prod v.snd))
  exact (h.feed (x := x) ih ord (d.line hu) hk).pull
    (v.fst.fst.prod (v.fst.snd.fst.prod (e.prod v.fst.snd.snd.snd)))

end

private lemma successor (ih : Phrase c n L θ s imp j) :
    Phrase c n L θ s imp (j+1) := by
  intro m t x k ord d hk
  have e : Ev (m ≤ n) := (room_one ord).mono fun e => (Nat.le_succ _).trans e
  have b := h.badge_hue (x := x) d hk (room_one ord)
  exact (b.mmul ((h.load ih ord d hk).pull ((h.launch_edge d hk).lower e))).eq
    (.of_forall fun _ => note_succ _)

lemma phrase (hj : Std YY j) : Phrase c n L θ s imp j :=
  local_phrase.induction h.base (fun _ _ => h.successor) _ hj

lemma loaded_hue (hj : Std YY j) (ord : Ev (m+1 + 2*(j+1) ≤ n))
    (d : Brief s t) (hk : ‖k‖ ≐[sm] 1) :
    Hue c m (toll c (j+1)) (fun w => loaded (L w.1) imp j w.2) (θ,s,t,x,k) :=
  h.feed (h.phrase hj) ord d hk

end Parade
end

/-! ## Other frequencies -/

def reframe (r : ℝ) (z : Args) : Args :=
  (z.1,z.2.1,z.2.2.1,r • z.2.2.2)

section
omit [Gait] [Tempo]
variable [Scale] {r : Hy ℝ} {z : Hy Args}

lemma sub_ne (h : ‖k‖ ≐[sub] 1) : Ev (k ≠ 0) :=
  have a : Ev (‖k‖ ≠ 0) := by ugrow [h]
  a.mono fun g => norm_ne_zero_iff.mp g

lemma widen (h : ‖k‖ ≐[sm] 1) : ‖k‖ ≐[sub] 1 :=
  ⟨h.1.mono level_le_sub, h.2.mono level_le_sub⟩

lemma subunit (h : ‖k‖ ≐[sub] 1) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≐[sub] 1 ∧ ‖r • k‖ ≐[sm] 1 := by
  obtain ⟨r,p,u,v⟩ := normalize (sub_ne h)
  exact ⟨r,p,by ugrow [h,v.1.mono level_le_sub,v.2.mono level_le_sub],u⟩

variable [Fact Scale.Ok]

lemma reframe_edge (hr : r ≲[sub] 1) : Edge c n (reframe r) z :=
  .prod Edge.id.fst (.prod Edge.id.snd.fst (.prod Edge.id.snd.snd.fst
    (Edge.id.snd.snd.snd.scale hr)))

lemma reframe_both (hr : r ≲[sub] 1) :
    Edge c n (fun w => (w.1,reframe r w.2)) (θ,z) :=
  .prod Edge.id.fst ((reframe_edge hr).comp Edge.id.snd)

lemma Hue.scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Hy ℝ} {f : Hy (E → F)}
    (h : Hue c n a f θ) (hr : r ≲[sub] 1) :
    Hue c n a (fun w => r • f w) θ :=
  (Hue.const' hr.abs).smul' h

end

namespace Parade

variable [Scale] [Fact Scale.Ok] [CompleteSpace E]
variable (h : Parade c n L θ s) (d : Brief s t) (hk : ‖k‖ ≐[sub] 1)
include h d hk

lemma tone_sub (hx : ‖x‖ ≲[sm] 1) :
    Hue c n 0 (fun w => (tone (L w.1)).all w.2) (θ,s,t,x,k) := by
  obtain ⟨r,p,v,u⟩ := subunit hk
  have a := (h.tone_hue d u hx).pull (reframe_both (z := (s,t,x,k)) v.1)
  refine (a.scale (r := r⁻¹) (by ugrow [v])).eq (p.mono fun p _ => ?_)
  simp only [Band.all,reframe,tone_smul p,smul_eq_mul,inv_mul_cancel_left₀ p.ne']

lemma note_sub (hj : Std YY j) (ord : Ev (m+1 + 2*j ≤ n)) :
    Hue c m (toll c j) (fun w => note (L w.1) imp j w.2) (θ,s,t,x,k) := by
  obtain ⟨r,p,v,u⟩ := subunit hk
  have b : (if imp then r else 1) ≲[sub] 1 := by
    by_cases t : Ev (imp = true)
    · exact .trans (.of_ev_eq (t.mono fun g => ite_eq_left g)) v.1
    · exact .of_ev_eq ((ev_not.mpr t).mono fun g => ite_eq_right g)
  have a := (h.phrase (imp := imp) hj ord d u (x := x)).pull (reframe_both (z := (s,t,x,k)) v.1)
  refine (a.scale ((sub_powers hj v.1).mul_left b)).eq (p.mono fun p w => ?_)
  simpa only [reframe,inv_inv,inv_smul_smul₀ p.ne'] using
    (note_smul (l := L w.1) (imp := imp) (j := j) (s := w.2.1) (t := w.2.2.1)
      (x := w.2.2.2.1) (k := r • w.2.2.2.2) (inv_pos.mpr p))

lemma head_sub (e : Ev (m+1 ≤ n)) :
    Hue c m 0 (fun w => note (L w.1) imp 0 w.2) (θ,s,t,x,k) :=
  (h.note_sub d hk (.const _) (by simpa)).cost (by simp [toll]; exact .of_forall trivial)

end Parade

/-! ### Smoothness of the series -/

omit [Gait] [Tempo] in
lemma Hue.fix [Scale] [Fact Scale.Ok] {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (E × F → G)} {y : Hy F} {a : Hy ℝ}
    (h : Hue c n a f (θ,y)) :
    Hue c n a (fun w => f (θ,w)) y :=
  h.pull (.prod .const .id)

lemma Parade.ink [Scale] [Fact Scale.Ok] [CompleteSpace E]
    (h : Parade c n L θ s) (g : c.gloss) (ord : Ev (0+1 + 2*j ≤ n))
    (d : Brief s t) (hk : Ev (k ≠ 0)) : Ev (Ink (L θ) j s t k) := by
  obtain ⟨r,p,u,_⟩ := normalize hk
  suffices a : Ev (Ink (L θ) j s t (r • k)) from
    filter_all _ => by simpa only [inv_smul_smul₀ (¡p).ne'] using (¡a).smul (inv_pos.mpr ¡p)
  have hj : Std YY j := h.std.of_le (ord.mono fun i => by omega)
  have A : Ev (∀ m ≤ j, ∀ imp x,
      ContDiffAt ℝ ∞ (note (L θ) imp m) (s,t,x,r • k)) := by
    refine ev_forall.mpr fun m => ev_imp.mpr fun e => ev_forall.mpr fun imp =>
      ev_forall.mpr fun x => ?_
    have v : Ev (0+1 + 2*m ≤ n) := filter_all _ => by
      have := ¡ord; have := ¡e; omega
    exact (h.phrase (hj.of_le e) v d u).fix.gloss g
  have B : Ev (∀ m < j, ∀ imp x,
      ContDiffAt ℝ ∞ (loaded (L θ) imp m) (s,t,x,r • k)) := by
    refine ev_forall.mpr fun m => ev_imp.mpr fun e => ev_forall.mpr fun imp =>
      ev_forall.mpr fun x => ?_
    have v : Ev (0+1 + 2*(m+1) ≤ n) := filter_all _ => by
      have := ¡ord; have := ¡e; omega
    exact (h.loaded_hue (hj.of_le (e.mono fun i => i.le)) v d u).fix.gloss g
  exact filter_all _ => ⟨fun _ _ i => (¡A) _ i _ _, fun _ _ i => (¡B) _ i _ _⟩

/-! ## Finite-order truncations -/

/-- Derivative order with some margin. -/
@[upar_def] def margin : Hy ℕ := penOrd + 20

/-- A convenient cutoff for the lossless estimates. -/
@[upar_def] def paper : Hy ℕ := 4 * margin

section
omit [Gait] [Tempo]

lemma pen_std : Std YY penOrd := (std_giant (by decide)).mono (by decide)
lemma margin_std : Std YY margin := pen_std.map (· + 20)
lemma paper_std : Std YY paper := margin_std.map (4 * ·)
lemma depth_small : Ev (penDepth ≤ penOrd) :=
  (((std_giant (by decide)).map (10 * ·)).lt_giant (by decide)).mono fun h => h.le
lemma depth_std : Std YY penDepth := pen_std.of_le depth_small

lemma paper_margin : Ev (margin+1 + 2*margin ≤ paper) :=
  .of_forall (by intro; unfold paper margin; omega)

lemma le_margin : Ev (penOrd ≤ margin) :=
  .of_forall (Nat.le_add_right ..)

end

def tick (l : Coeff) (imp : Bool) (j : ℕ) (K : ℝ) (z : Args) : Mtx :=
  K⁻¹ ^ j • note l imp j z

variable {K e : Hy ℝ}

omit [Gait] [Tempo] in
lemma tune_interval [Scale] [Fact Scale.Ok]
    {i : Hy ℕ} {a : Hy ℝ} {z : Hy (E → Args)}
    (le : Ev (i ≤ m)) (size : ↑m ≲[sub] 1)
    (h : ∀ j : Hy ℕ, Ev (i < j ∧ j ≤ m) →
      Hue c n a (fun w => tick (L w) imp j K (z w)) θ) :
    Hue c n a (fun w => tune (L w) imp m K (z w) - tune (L w) imp i K (z w)) θ := by
  let s : Hy (Finset ℕ) := Finset.range (m+1) \ Finset.range (i+1)
  have v : ↑s.card ≲[sub] 1 := by
    have e : Ev ((s.card : ℝ) ≤ m+1) :=
      .of_forall (by
        intro
        have h : s.card ≤ m+1 :=
          (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
        exact_mod_cast h)
    exact .trans (.of_le (.of_forall (Nat.cast_nonneg _)) e) (size.add .rfl)
  refine (Hue.sum (f := fun j w => tick (L w) imp j K (z w)) ?_ v).eq
    (le.mono fun i w => ?_)
  · exact fun j hj => h j (hj.mono fun e => by simp [s] at e; omega)
  · unfold tune tick
    exact (Finset.sum_sdiff_eq_sub (Finset.range_mono (Nat.add_le_add_right i 1))).symm

section
variable [Scale] [Fact Scale.Ok]

lemma Parade.tick_gain [CompleteSpace E] (h : Parade c n L θ s) (d : Brief s t)
    (hk : ‖k‖ ≐[sub] 1) (g : K⁻¹ ≲[sub] hh ^ e)
    (ord : Ev (m+1 + 2*j ≤ n)) :
    Hue c m ((e - 2*c.p)*j) (fun w => tick (L w.1) imp j K w.2) (θ,s,t,x,k) := by
  have hj : Std YY j := h.std.of_le (ord.mono fun _ => by omega)
  have a := h.note_sub (x := x) (imp := imp) d hk hj ord
  have b : ‖K⁻¹ ^ j‖ ≲[sub] hh ^ (e * j) :=
    (g.pow_of_closed (sub_powers hj)).abs.trans (.of_ev_eq (scaleOk.pos.mono fun p =>
      (Real.rpow_mul_natCast p.le ..).symm))
  unfold tick
  exact ((Hue.const b).smul a).cost (.of_forall (by intro; unfold toll; ring))

end

attribute [irreducible] tick

/-- Parameterized family with lossless estimates through `paper`. -/
abbrev Dry [Scale] (L : Hy (E → Coeff)) (θ : Hy E) (s : Hy ℝ) :=
  Parade ivory paper L θ s

/-- Static family. -/
abbrev Plain [Scale] (l : Hy Coeff) (s : Hy ℝ) :=
  Dry (fun _ => l) (0 : Hy ℝ) s

/-- A symbol test (including the margin for local estimates). -/
structure Look [Scale] (s t : Hy ℝ) (x k : Hy (V 3)) : Prop where
  d : Brief s t
  here : Lim ‖x‖
  band : ‖k‖ ≐[sub] 1

omit [Tempo] in
lemma Look.ne [Scale] (p : Look s t x k) : Ev (k ≠ 0) := sub_ne p.band

omit [Tempo] in
lemma look [Scale] (p : Asking s t x k) : Look s t x k :=
  ⟨.of_span p.span,p.lim,p.sub⟩

omit [Tempo] in
lemma Look.move [Scale] {s' t' : Hy ℝ} {x' k' : Hy (V 3)}
    (p : Look s t x k) (e : Glint (s,t,x,k) (s',t',x',k')) :
    Look s' t' x' k' where
  d := p.d.move e.fst.tiny e.snd.fst.tiny
  here := by
    have h := vbAdd e.snd.snd.fst.tiny.bound p.here
    simpa only [sub_add_cancel] using h
  band := by
    have h : ‖k'-k‖ ≺[sub] 1 := e.snd.snd.snd
    vgrow! [h,p.band]

namespace Parade

omit [Gait] [Tempo] in
lemma margin_paper : Ev (margin ≤ paper) :=
  paper_margin.mono fun e => by omega

omit [Gait] [Tempo] in
lemma depth_margin : Ev (penDepth ≤ margin) :=
  filter_all _ => (¡depth_small).trans ¡le_margin

variable [Scale] [Fact Scale.Ok] [CompleteSpace E]
variable (h : Dry L θ s) (p : Look s t x k)
include h p

lemma dry_tone :
    Hue ivory margin 0 (fun w => (tone (L w.1)).all w.2) (θ,s,t,x,k) :=
  (h.tone_sub p.d p.band p.here).lower margin_paper

lemma dry_note (hj : Ev (j ≤ margin)) :
    Hue ivory margin 0 (fun w => note (L w.1) imp j w.2) (θ,s,t,x,k) :=
  have e : Ev (margin+1+2*j ≤ paper) := filter_all _ => by
    have := ¡hj; have := ¡paper_margin; omega
  (h.note_sub p.d p.band (margin_std.of_le hj) e).cost
    (by simp [toll,ivory]; exact .of_forall trivial)

lemma dry_head :
    Hue ivory margin 0 (fun w => note (L w.1) imp 0 w.2) (θ,s,t,x,k) :=
  h.dry_note p (.of_forall (Nat.zero_le _))

lemma dry_tail (g : K⁻¹ ≲[sub] hh ^ e) (he : Ev (0 ≤ e)) (hj : Ev (j ≤ margin)) :
    Hue ivory margin e (fun w =>
      tune (L w.1) imp j K w.2 - note (L w.1) imp 0 w.2) (θ,s,t,x,k) := by
  have v : Hue ivory margin e (fun w =>
      tune (L w.1) imp j K w.2 - tune (L w.1) imp 0 K w.2) (θ,s,t,x,k) := by
    refine tune_interval (L := fun w : E × Args => L w.1) (z := fun w => w.2)
      (.of_forall (Nat.zero_le _)) (Budget.PowClosed.cast (sub_powers (margin_std.of_le hj))) ?_
    intro i hi
    have v : Ev (margin+1+2*i ≤ paper) := filter_all _ => by
      have := ¡hj; have := ¡paper_margin; have := ¡hi; omega
    refine (h.tick_gain p.d p.band g v).mono ?_
    simp only [ivory, mul_zero, sub_zero]
    exact filter_all _ => le_mul_of_one_le_right ¡he (by exact_mod_cast (¡hi).1)
  simpa only [tune_zero] using v

lemma dry_tune (g : K⁻¹ ≲[sub] 1) (hj : Ev (j ≤ margin)) :
    Hue ivory margin 0 (fun w => tune (L w.1) imp j K w.2) (θ,s,t,x,k) := by
  have w := h.dry_tail (K := K) (e := 0) (imp := imp) p
    (by simpa only [Real.rpow_zero]) (.of_forall le_rfl) hj
  simpa only [sub_add_cancel] using w.add (h.dry_head (imp := imp) p)

end Parade

/-! ## Wave art for this master -/

attribute [local instance] makeMaster

lemma Room.stanza_ev (h : Room l s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (∀ᶠ w : Args in 𝓝 (s,t,x,k), Stanza l w.1 w.2.1 w.2.2.2) := by
  refine ensure_scale fun [_] [_] => ?_
  have a : Ev (∀ᶠ w : Args in 𝓝 (s,t,x,k), w.2.2.2 ≠ 0 → Stanza l w.1 w.2.1 w.2.2.2) :=
    Glint.eventually fun _ e => ev_imp.mpr
      ((h.shift e.fst.soon).stanza (d.move e.fst.tiny e.snd.fst.tiny))
  filter_upwards [a,hk] with i a k
  filter_upwards [a,continuousAt_snd.snd.snd.eventually_ne k] with w aw kw
  exact aw kw

variable {f : Hy Coeff}

lemma Room.lead_eq (h : Room (clip f) s) (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (lead f imp =ᶠ[𝓝 (s,t,x,k)] note (clip f) imp 0) :=
  (h.stanza_ev d hk).mono fun g => g.mono fun _ i => WKB.lead_eq i

namespace Room

variable (h : Room l s) (d : Brief s t) (hk : ‖k‖ ≐[sm] 1)
include h d hk

lemma tone_low (hx : Lim ‖x‖) :
    JetAt sm 6 1 (tone l).all (s,t,x,k) :=
  low_jet (fun [_] [_] => ((h.parade (θ := (0 : Hy ℝ))).tone_hue d hk hx).fix) (.const _)

lemma head_low :
    JetAt sm 5 1 (note l imp 0) (s,t,x,k) :=
  low_jet (fun [_] [_] => ((h.parade (θ := (0 : Hy ℝ))).head d hk (.of_forall le_rfl)).fix)
    (.const _)

end Room

section
variable [Scale] [Fact Scale.Ok] {o : Hy ℝ}

lemma Plain.lead_hue (h : Plain (clip f) s) (p : Look s t x k) :
    Hue ivory margin 0 (lead f imp) (s,t,x,k) :=
  (h.dry_head p).fix.congr (h.room.lead_eq p.d p.ne)

/-- The fixed-plain estimates along a log window suffice. -/
lemma art (h : ∀ s : Hy ℝ, NearTime o s → Plain (clip f) s) :
    Art o f where
  medium := by
    unfold metric
    exact medium mild scaleOk (fun _ e => (h _ e).deck)
  good e := (h _ e).deck.now.good
  clip_jet {z} e :=
    ((h _ e).palette (z := z) .refl .refl).raw.fix.through pen_std
      (filter_all _ => (¡le_margin).trans ¡Parade.margin_paper)
  gap e := by
    unfold metric
    exact (h _ e).deck.gap
  speed e := (h _ e).deck.tx_now.speed_same
  along hs ht := Deck.along_any fun u hu => (h u (hs.trans (
    (Budget.Bound.of_abs_le (hu.mono fun e => abs_sub_left_of_mem_uIcc e)).trans
      (hs.symm.trans ht)))).deck
  rad_short hs d hk := by
    unfold metric
    exact ((h _ hs).room.crisp (.of_span d) hk).mono fun h => h.rad _
  transport_short hs d hk := (h _ hs).deck.transport hk (Brief.of_span d).soon
  generates hs d hk := by
    unfold metric
    exact ((h _ hs).room.stanza (.of_span d) hk).mono fun g => g.generates
  recovery hs d hk := by
    unfold metric
    exact ((h _ hs).room.stanza (.of_span d) hk).mono fun g => g.recovery
  phase_eq hs d hk :=
    ((h _ hs).room.stanza (.of_span d) hk).mono fun g => by rw [front_eq,g.pos]; exact tone_eq
  jac hs d hk := (h _ hs).room.J (.of_span d) hk
  phase_low hs d hx hk :=
    (((h _ hs).room.tone_low (.of_span d) hk hx).of_le (.of_forall (by intro; decide))).bound
  lead_low hs d _ hk _ :=
    have p := (h _ hs).room
    (((p.head_low (.of_span d) hk).congr (p.lead_eq (.of_span d) (norm_ne hk))).of_le
      (.of_forall (by intro; decide))).bound
  phase_jet hs p := ((h _ hs).dry_tone (look p)).fix.through pen_std le_margin
  lead_jet hs p _ := ((h _ hs).lead_hue (look p)).through pen_std le_margin

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop
