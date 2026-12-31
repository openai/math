module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Index
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Pointwise joint jet calculus

In Mn and the variation estimates (also Xj) we test a construction by
smooth families in two extra real parameters. The parameters need not be
scaled when estimating: use a joint jet bound at zero with an independent
scale on spacetime. Thus the same proofs work for the nonlinear estimate and
its linearized counterpart.

The scale argument (`s`) is an absolute length, not relative; typically
a unit-scale test at `x` means passing `rad x`.

* `Solo`: scaled pointwise jets of a spacetime function.
* `Joint`: additionally allowing the pair of variation parameters.

Also bounds on sums with the number of terms as a cost.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra _root_.Filter
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {β : Budget} {A B : Hy ℝ}

abbrev Solo (β : Budget) (A s : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) :=
  AllJetAt β A (fun y => f (x + s • y)) 0

abbrev Joint (β : Budget) (A s : Hy ℝ) (u : Hy (Nil E)) (x : Hy (V 4)) :=
  AllJetAt β A (fun p : V 2 × V 4 => u p.1 (x + s • p.2)) 0

/-! ## General AllJet helpers -/

theorem all_sum {ι : Type*} [Nonempty ι] {s : Hy (Finset ι)}
    {f : Hy (ι → E → F)} {x : Hy E}
    (hf : ∀ i : Hy ι, Ev (i ∈ s) → AllJetAt β A (f i) x) :
    AllJetAt β (s.card * A) (fun y => ∑ i ∈ s, f i y) x := by
  intro k
  obtain ⟨C, hC, _, h⟩ := jetAt_uniform β (fun i => i ∈ s) (fun _ => k)
    (fun _ => A) f (fun _ => x) (fun i hi => hf i hi k)
  have hb : (s.card : ℝ) * (C * |A|) ≲[β] s.card * A := by ugrow [hC]
  apply JetAt.of_bound hb
  filter_upwards [h] with j hj
  refine ⟨ContDiffAt.sum fun i hi => (hj i hi).1, ?_⟩
  apply (jnorm_fun_sum fun i hi => (hj i hi).1).trans
  exact (Finset.sum_le_sum (fun i hi => (hj i hi).2)).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul])

theorem all_id₀ : AllJetAt β 1 (fun p : E => p) 0 :=
  .id (.const _)

theorem all_comp {f : Hy (F → G)} {x : Hy F} {y : Hy E} {g : Hy (E → F)}
    (hf : AllJetAt β A f x) (hg : AllJetAt β 1 g y) (he : Ev (g y = x)) :
    AllJetAt β A (fun z => f (g z)) y :=
  hg.comp_left (hf.congr_point (he.mono Eq.symm))

/-! ## Algebra -/

variable {s t : Hy ℝ} {x : Hy (V 4)} {u v : Hy (Nil E)}

namespace Joint

theorem mono (hu : Joint β A s u x) (h : A ≲[β] B) : Joint β B s u x :=
  AllJetAt.mono hu h

theorem mono_budget {γ : Budget} (hu : Joint β A s u x) (h : β ≤ γ) :
    Joint γ A s u x :=
  AllJetAt.mono_budget hu h

theorem congr (hu : Joint β A s u x)
    (he : Ev (∀ᶠ p in 𝓝 ((0 : V 2), x), v p.1 p.2 = u p.1 p.2)) :
    Joint β A s v x := by
  apply AllJetAt.congr hu
  filter_upwards [he] with j he
  have ht : Tendsto (fun p : V 2 × V 4 => (p.1, x + s • p.2))
      (𝓝 0) (𝓝 (0, x)) := by
    have hc : Continuous (fun p : V 2 × V 4 => (p.1, x + s • p.2)) :=
      continuous_fst.prodMk (continuous_const.add (continuous_const.fun_smul continuous_snd))
    simpa only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] using hc.tendsto 0
  exact ht.eventually he

theorem zero : Joint β A s (fun _ _ => (0 : E)) x :=
  AllJetAt.zero

theorem const {c : Hy E} (h : ‖c‖ ≲[β] A) : Joint β A s (fun _ _ => c) x :=
  AllJetAt.const h

theorem add (hu : Joint β A s u x) (hv : Joint β A s v x) :
    Joint β A s (fun t y => u t y + v t y) x :=
  AllJetAt.add hu hv

theorem sub (hu : Joint β A s u x) (hv : Joint β A s v x) :
    Joint β A s (fun t y => u t y - v t y) x :=
  AllJetAt.sub hu hv

theorem neg (hu : Joint β A s u x) : Joint β A s (fun t y => -u t y) x :=
  AllJetAt.neg hu

theorem smul {a : Hy (Nil ℝ)} (ha : Joint β A s a x) (hu : Joint β B s u x) :
    Joint β (A * B) s (fun t y => a t y • u t y) x :=
  AllJetAt.smul ha hu

theorem const_smul {c : Hy ℝ} (hu : Joint β A s u x) (hc : c ≲[β] B) :
    Joint β (B * A) s (fun t y => c • u t y) x :=
  AllJetAt.const_smul hu hc

theorem map (hu : Joint β A s u x) (L : E →L[ℝ] F) :
    Joint β A s (fun t y => L (u t y)) x :=
  AllJetAt.map L hu

theorem bilinear {w : Hy (Nil F)} (L : E →L[ℝ] F →L[ℝ] G)
    (hu : Joint β A s u x) (hw : Joint β B s w x) :
    Joint β (A * B) s (fun t y => L (u t y) (w t y)) x :=
  AllJetAt.bilinear L hu hw

theorem prodMk {w : Hy (Nil F)} (hu : Joint β A s u x) (hw : Joint β A s w x) :
    Joint β A s (fun t y => (u t y, w t y)) x :=
  AllJetAt.prodMk hu hw

theorem fst {w : Hy (Nil (E × F))} (hw : Joint β A s w x) :
    Joint β A s (fun t y => (w t y).1) x :=
  AllJetAt.fst hw

theorem snd {w : Hy (Nil (E × F))} (hw : Joint β A s w x) :
    Joint β A s (fun t y => (w t y).2) x :=
  AllJetAt.snd hw

theorem apply {ι : Type*} [Fintype ι] {w : Hy (Nil (ι → E))}
    (hw : Joint β A s w x) (i : ι) :
    Joint β A s (fun t y => w t y i) x :=
  AllJetAt.apply hw i

theorem pi {ι : Type*} [Fintype ι] {w : Hy (Nil (ι → E))}
    (hw : ∀ i, Joint β A s (fun t y => w t y i) x) : Joint β A s w x :=
  AllJetAt.pi hw

theorem sum {ι : Type*} {S : Finset ι} {w : Hy (ι → Nil E)}
    (hw : ∀ i ∈ S, Joint β A s (w i) x) :
    Joint β A s (fun t y => ∑ i ∈ S, w i t y) x :=
  AllJetAt.sum hw

theorem hsum {ι : Type*} [Nonempty ι] {S : Hy (Finset ι)} {w : Hy (ι → Nil E)}
    (hw : ∀ i : Hy ι, Ev (i ∈ S) → Joint β A s (w i) x) :
    Joint β (S.card * A) s (fun t y => ∑ i ∈ S, w i t y) x :=
  all_sum hw

/-! ## Plots -/

theorem val (hu : Joint β A s u x) : ‖u 0 x‖ ≲[β] A := by
  simpa only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] using AllJetAt.val hu

theorem then_left {g : Hy (E → F)} (hu : Joint β 1 s u x) (hg : AllJetAt β A g (u 0 x)) :
    Joint β A s (fun t y => g (u t y)) x :=
  all_comp hg hu (.of_forall (by
    intro
    simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero]))

theorem time : Joint β 1 s (fun t _ => t) x :=
  all_id₀.fst

theorem displ : Joint β s s (fun _ y => y - x) x := by
  unfold Joint
  simp only [add_sub_cancel_left]
  exact (all_id₀.snd.const_smul (.refl _)).mono (by ugrow [])

theorem plot {a : Hy (F → V 2)} {g : Hy (F → V 4)} {p : Hy F}
    (hu : Joint β A s u x) (hs : Ev (s ≠ 0))
    (ha : AllJetAt β 1 a p) (ha0 : Ev (a p = 0))
    (hg : AllJetAt β s (fun q => g q - x) p) (hg0 : Ev (g p = x)) :
    AllJetAt β A (fun q => u (a q) (g q)) p := by
  have hk : AllJetAt β 1 (fun q => s⁻¹ • (g q - x)) p :=
    (hg.const_smul (.refl _)).mono (by ugrow [])
  apply (all_comp hu (ha.prodMk hk) _).congr
  · exact hs.mono fun hn => .of_forall fun _ => by
      simp only [smul_inv_smul₀ hn, add_sub_cancel]
  · filter_upwards [ha0, hg0] with j h₁ h₂
    rw [h₁, h₂, sub_self, smul_zero]
    rfl

theorem comp {w : Hy (Nil (V 4))} {z : Hy (V 4)}
    (hu : Joint β A s u x) (hs : Ev (s ≠ 0))
    (hw : Joint β s t (fun q y => w q y - x) z)
    (he : Ev (w 0 z = x)) :
    Joint β A t (fun q y => u q (w q y)) z :=
  hu.plot (g := fun p => w p.1 (z + t • p.2)) hs all_id₀.fst (.of_forall rfl) hw (by
    simpa only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] using he)

theorem narrow (hu : Joint β A s u x) (hs : Ev (s ≠ 0)) (ht : t ≲[β] s) :
    Joint β A t u x :=
  hu.comp (w := fun _ y => y) hs (displ.mono ht) (.of_forall rfl)

theorem solo (hu : Joint β A s u x) : Solo β A s (u 0) x := by
  have h := all_comp hu (AllJetAt.zero.prodMk all_id₀) (.of_forall rfl)
  exact h

theorem axis (hu : Joint β A s u x) : AllJetAt β A (fun q => u q x) 0 := by
  simpa only [smul_zero, add_zero] using
    all_comp hu (all_id₀.prodMk AllJetAt.zero) (.of_forall rfl)

end Joint

namespace Solo

variable {f : Hy (V 4 → E)}

theorem joint (hf : Solo β A s f x) : Joint β A s (fun _ => f) x := by
  have h := all_comp hf (all_id₀ (E := V 2 × V 4)).snd (.of_forall rfl)
  exact h

theorem val (hf : Solo β A s f x) : ‖f x‖ ≲[β] A :=
  hf.joint.val

theorem plot {g : Hy (F → V 4)} {p : Hy F}
    (hf : Solo β A s f x) (hs : Ev (s ≠ 0))
    (hg : AllJetAt β s (fun q => g q - x) p) (hg0 : Ev (g p = x)) :
    AllJetAt β A (fun q => f (g q)) p :=
  hf.joint.plot (g := g) hs .zero (.of_forall rfl) hg hg0

theorem narrow (hf : Solo β A s f x) (hs : Ev (s ≠ 0)) (ht : t ≲[β] s) :
    Solo β A t f x :=
  (hf.joint.narrow hs ht).solo

end Solo

/-! ## Differentiation -/

theorem all_diff {f : Hy (E → F)} {z : Hy E} (hf : AllJetAt β A f z) :
    Ev (∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w) := by
  filter_upwards [(hf 1).cd] with j h
  rw [Nat.cast_one] at h
  exact (h.eventually (by decide)).mono fun _ h' => h'.differentiableAt (by simp)

theorem all_direction {f : Hy (E → F)} {z : Hy E} (hf : AllJetAt β A f z) (v : E) :
    AllJetAt β A (fun w => fderiv ℝ f w v) z :=
  (hf.fderiv.clm_apply_const (.const _)).mono (by ugrow [])

theorem pdLeft {n : ℕ} {f : V n × E → F} {q : V n × E}
    (hq : DifferentiableAt ℝ f q) (i : Fin n) :
    pd i (fun z => f (z, q.2)) q.1 =
      fderiv ℝ f q (Pi.single i 1, 0) := by
  rw [pd_fun_comp hq (differentiableAt_id.prodMk (differentiableAt_const q.2)),
    pd_prodMk differentiableAt_id (differentiableAt_const q.2), pd_const, ← pd_id (x := q.1)]
  rfl

theorem all_pdLeft {n : ℕ} {f : Hy (V n × E → F)} {p : Hy (V n × E)}
    (hf : AllJetAt β A f p) (i : Fin n) :
    AllJetAt β A (fun q => pd i (fun t => f (t, q.2)) q.1) p := by
  apply (all_direction hf (Pi.single i 1, 0)).congr
  filter_upwards [all_diff hf] with j h
  filter_upwards [h] with q hq
  exact pdLeft hq i

theorem pdRight {n : ℕ} {f : E × V n → F} {q : E × V n}
    (hq : DifferentiableAt ℝ f q) (i : Fin n) :
    pd i (fun z => f (q.1, z)) q.2 =
      fderiv ℝ f q (0, Pi.single i 1) := by
  rw [pd_fun_comp hq ((differentiableAt_const q.1).prodMk differentiableAt_id),
    pd_prodMk (differentiableAt_const q.1) differentiableAt_id, pd_const, ← pd_id (x := q.2)]
  rfl

theorem all_pdRight {n : ℕ} {f : Hy (E × V n → F)} {p : Hy (E × V n)}
    (hf : AllJetAt β A f p) (i : Fin n) :
    AllJetAt β A (fun q => pd i (fun y => f (q.1, y)) q.2) p := by
  apply (all_direction hf (0, Pi.single i 1)).congr
  filter_upwards [all_diff hf] with j h
  filter_upwards [h] with q hq
  exact pdRight hq i

theorem pd_scaled {n : ℕ} (i : Fin n) (f : V n → E) (x : V n) (s : ℝ) (y : V n) :
    pd i (fun z => f (x + s • z)) y = s • pd i f (x + s • y) := by
  rw [pd, fderiv_comp_smul (f := fun p => f (x + p)), fderiv_comp_add_left]
  rfl

namespace Joint

theorem pd₁ (hu : Joint β A s u x) (i : Fin 2) :
    Joint β A s (fun t y => SmoothBranching.pd i (fun q => u q y) t) x := by
  have h := all_pdLeft hu i
  exact h

protected theorem vari (hu : Joint β A s u x) (i : Fin 2) :
    Solo β A s (vari i u) x :=
  (hu.pd₁ i).solo

theorem scaled_pd (hu : Joint β A s u x) (i : Fin 4) :
    Joint β A s (fun t y => s • SmoothBranching.pd i (u t) y) x := by
  simpa only [pd_scaled] using all_pdRight hu i

protected theorem pd (hu : Joint β A s u x) (hs : Ev (s ≠ 0)) (i : Fin 4) :
    Joint β (A / s) s (fun t => SmoothBranching.pd i (u t)) x :=
  (((hu.scaled_pd i).const_smul (.refl s⁻¹)).mono (by ugrow [])).congr
    (hs.mono fun hn => .of_forall fun _ => (inv_smul_smul₀ hn _).symm)

theorem cd (hu : Joint β A s u x) (hs : Ev (s ≠ 0)) (k : ℕ) :
    Ev (ContDiffAt ℝ k (fun p : V 2 × V 4 => u p.1 p.2) (0, x)) := by
  filter_upwards [(hu k).cd, hs] with j h hn
  have ha : ContDiffAt ℝ k (fun p : V 2 × V 4 => (p.1, s⁻¹ • (p.2 - x))) (0, x) := by
    fun_prop
  rw [show (0 : V 2 × V 4) = (0, s⁻¹ • (x - x)) by rw [sub_self, smul_zero]; rfl] at h
  simpa only [Function.comp_def, smul_inv_smul₀ hn, add_sub_cancel] using
    ContDiffAt.comp (0, x) h ha

end Joint

theorem Solo.cd {f : Hy (V 4 → E)} (hf : Solo β A s f x) (hs : Ev (s ≠ 0)) (k : ℕ) :
    Ev (ContDiffAt ℝ k f x) := by
  filter_upwards [hf.joint.cd hs k] with j h
  have h₀ : ContDiffAt ℝ k (fun y => ((0 : V 2), y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hz := ContDiffAt.comp x h h₀
  exact hz

protected theorem Solo.pd {f : Hy (V 4 → E)} (hf : Solo β A s f x)
    (hs : Ev (s ≠ 0)) (i : Fin 4) :
    Solo β (A / s) s (SmoothBranching.pd i f) x :=
  (hf.joint.pd hs i).solo

theorem pdLeft_pdRight {m n : ℕ} {f : V m × V n → E} {q : V m × V n}
    (hq : ContDiffAt ℝ 2 f q) (i : Fin m) (j : Fin n) :
    pd i (fun t => pd j (fun x => f (t, x)) q.2) q.1 =
      pd j (fun x => pd i (fun t => f (t, x)) q.1) q.2 := by
  have he := (hq.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have dt := differentiableAt_id (𝕜 := ℝ) (x := q.1) |>.prodMk (differentiableAt_const q.2)
  have dx := (differentiableAt_const (𝕜 := ℝ) (x := q.2) q.1).prodMk differentiableAt_id
  have ht : (fun t => pd j (fun x => f (t, x)) q.2) =ᶠ[𝓝 q.1]
      fun t => fderiv ℝ f (t, q.2) (0, Pi.single j 1) :=
    (dt.continuousAt.eventually he).mono fun _ h => pdRight h j
  have hx : (fun x => pd i (fun t => f (t, x)) q.1) =ᶠ[𝓝 q.2]
      fun x => fderiv ℝ f (q.1, x) (Pi.single i 1, 0) :=
    (dx.continuousAt.eventually he).mono fun _ h => pdLeft h i
  have hd : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hq.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have dt' : DifferentiableAt ℝ (fun t => fderiv ℝ f (t, q.2)) q.1 := hd.comp _ dt
  have dx' : DifferentiableAt ℝ (fun x => fderiv ℝ f (q.1, x)) q.2 := hd.comp _ dx
  rw [ht.pd_eq, hx.pd_eq, pd_clm_apply dt' (differentiableAt_const _),
    pd_clm_apply dx' (differentiableAt_const _), pd_const, map_zero, add_zero,
    pd_const, map_zero, add_zero, pdLeft hd, pdRight hd]
  exact hq.isSymmSndFDerivAt (by simp) _ _

/-! ## Physical helpers -/

open SmoothBranching.Cyl

theorem vari_pd {u : Nil E} {x : V 4}
    (h : ContDiffAt ℝ 2 (fun p : V 2 × V 4 => u p.1 p.2) (0, x))
    (i : Fin 2) (j : Fin 4) :
    vari i (fun t => pd j (u t)) x = pd j (vari i u) x :=
  pdLeft_pdRight h i j

theorem vari_rpd {u : Nil E} {x : V 4}
    (h : ContDiffAt ℝ 2 (fun p : V 2 × V 4 => u p.1 p.2) (0, x))
    (i : Fin 2) (j : Fin 4) :
    vari i (fun t => rpd j (u t)) x = rpd j (vari i u) x := by
  change pd i (rad x • (fun t => pd j (u t) x)) 0 = _
  rw [pd_const_smul, rpd, ← vari_pd h]
  rfl

theorem cnorm_shift (k : ℕ) (f : V 4 → E) (x : V 4) :
    cnorm k f x = jnorm k (fun y => f (x + rad x • y)) 0 := by
  simpa only [cnorm, smul_add, rad_smul_dir, add_zero] using
    (jnorm_comp_add_left k (fun y => f (rad x • y)) (dir x) 0).symm

theorem solo_rad_iff {f : Hy (V 4 → E)} (hx : Ev (x ≠ 0)) :
    Solo β A (rad x) f x ↔
      ∀ k : ℕ, Ev (ContDiffAt ℝ k f x) ∧ cnorm k f x ≲[β] A := by
  simp only [cnorm_shift]
  refine ⟨fun hf k => ⟨hf.cd (hx.mono rad_eq_zero.not.mpr) k, (hf k).bound⟩, ?_⟩
  intro hf k
  refine ⟨?_, (hf k).2⟩
  filter_upwards [(hf k).1] with j h
  have hh : ContDiffAt ℝ k f (x + rad x • 0) := by rwa [smul_zero, add_zero]
  exact hh.comp (f := fun y => x + rad x • y) 0 (by fun_prop)

theorem solo_rad (hx : Ev (x ≠ 0)) : Solo β (rad x) (rad x) rad x := by
  have h : AllJetAt β 1 rad (dir x) :=
    .of_compact (isCompact_rad_eq 1)
      (fun y hy => contDiffAt_rad (rad_eq_zero.not.mp
        (by rw [show rad y = 1 from hy]; exact one_ne_zero)))
      (hx.mono rad_dir)
  have ht : AllJetAt β 1 (fun y => rad (dir x + y)) 0 :=
    AllJetAt.comp_add_left _ (by simpa only [add_zero] using h)
  apply ((ht.const_smul (.refl (rad x))).mono (by ugrow [])).congr
  exact .of_forall (by
    intro
    exact .of_forall fun y => by
      dsimp only
      rw [smul_eq_mul, ← abs_of_nonneg (rad_nonneg x), ← rad_smul,
        smul_add, rad_smul_dir, abs_of_nonneg (rad_nonneg _)])

theorem joint_rad (hx : Ev (x ≠ 0)) (h : s ≲[β] rad x) :
    Joint β (rad x) s (fun _ => rad) x :=
  ((solo_rad hx).narrow (hx.mono rad_eq_zero.not.mpr) h).joint

protected theorem Joint.rpd (hu : Joint β A s u x)
    (hs : Ev (s ≠ 0)) (hx : Ev (x ≠ 0)) (h : s ≲[β] rad x) (i : Fin 4) :
    Joint β (rad x * (A / s)) s (fun t => rpd i (u t)) x :=
  (joint_rad hx h).smul (hu.pd hs i)

theorem Joint.affine {f : Hy (V 4 → E)} {g : Hy (Fin 2 → V 4 → E)}
    (hf : Solo β A s f x) (hg : ∀ i, Solo β A s (g i) x) :
    Joint β A s (fun q y => f y + ∑ i, q i • g i y) x := by
  refine hf.joint.add (Joint.sum (w := fun i q y => q i • g i y) fun i _ => ?_)
  exact ((Joint.time.apply i).smul (hg i).joint).mono (by ugrow [])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
