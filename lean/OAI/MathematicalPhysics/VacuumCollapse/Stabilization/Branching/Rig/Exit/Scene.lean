module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Weights
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit

/-!
# Escape costs at one point

Mq. Comparing Hamiltonian derivatives after perturbation of the
coefficient metric. Away from vertex cores, the sole potentially
costly effect is frequency acceleration with frozen directions.

Also solves weak supply of escape data.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Damping SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.EAlg _root_.Filter _root_.Set MeasureTheory SmoothBranching.Ultra.Budget
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Topology _root_.ContDiff Interval

sb_fix_matrix

/-! ## Algebra and sizes -/

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma map_size (L : E →L[ℝ] F) (x : Hy E) : ‖L x‖ ≲ ‖x‖ := by
  vgrow [Ultra.Bound.const ‖L‖]

lemma map2_size (L : E →L[ℝ] F →L[ℝ] G) (x : Hy E) (y : Hy F) :
    ‖L x y‖ ≲ ‖x‖ * ‖y‖ := by
  vgrow [Ultra.Bound.const ‖L‖]

variable {m n p : ℕ}

lemma vec_size (A : Hy (Mat m n)) (x : Hy (V n)) :
    ‖A *ᵥ x‖ ≲ ‖A‖ * ‖x‖ := by
  have h := map2_size (mulVecB (m := Fin m) (n := Fin n)) A x
  exact h

lemma dot_size (x y : Hy (V n)) : x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  change dotProductB x y ≲ ‖x‖ * ‖y‖
  ugrow [map2_size dotProductB x y]

lemma prod_size (A : Hy (Mat m n)) (B : Hy (Mat n p)) :
    ‖A * B‖ ≲ ‖A‖ * ‖B‖ := by
  have h := map2_size (matrixMulB (m := Fin m) (n := Fin n) (p := Fin p)) A B
  exact h

lemma bil_size (A : Hy (Mat m m)) (x : Hy (V m)) (y : Hy (V m)) :
    bil A x y ≲ ‖A‖ * ‖x‖ * ‖y‖ := by
  unfold bil
  ugrow [dot_size x (A *ᵥ y), vec_size A y]

end

lemma force_size (d : Hy Grad) (v w : Hy (V 4)) :
    ‖force d v w‖ ≲ ‖d‖ * ‖v‖ * ‖w‖ := by
  have h : ‖form v w‖ ≲ ‖v‖ * ‖w‖ := by
    unfold form
    vgrow [map_size dotProductB v, map_size (mulVecB (m := Fin 4) (n := Fin 4)).flip w]
  unfold force
  vgrow [Ultra.Bound.const ‖row‖, Ultra.Bound.const ‖mat‖, h]

/-- Frequency cost tested against derivative direction z. -/
def push (d : Grad) (z v : V 4) := bil (mat (d z)) v v

lemma push_size (d : Hy Grad) (z v : Hy (V 4)) :
    push d z v ≲ ‖d‖ * ‖z‖ * ‖v‖^2 := by
  unfold push
  vgrow [bil_size (mat (d z)) v v, Ultra.Bound.const ‖mat‖]

lemma push_diff (d : Hy Grad) (z v w : Hy (V 4)) :
    push d z v - push d z w ≲ ‖d‖ * ‖z‖ * ‖v-w‖ * (‖v‖+‖w‖) := by
  have e : Ev (push d z v - push d z w =
      bil (mat (d z)) (v-w) v + bil (mat (d z)) w (v-w)) := by
    filter_upwards with _
    rw [bil_sub_left, bil_sub_right, sub_add_sub_cancel]; rfl
  vgrow [e, bil_size (mat (d z)) (v-w) v, bil_size (mat (d z)) w (v-w), Ultra.Bound.const ‖mat‖]

def aim (f : Symbol) (q : Space) := rowK (fderiv ℝ f q)

lemma push_sub (a b : Grad) (z v : V 4) :
    push (a-b) z v = push a z v - push b z v := by
  unfold push; rw [sub_apply, map_sub, sub_bil]

lemma lie_formula {g : Fabric} {x : V 4} (f : Symbol) (k : V 4) (hg : GoodAt g x) :
    lie g f (x, k) = fderiv ℝ f (x, k) ((2:ℝ) • v g x k, 0) +
      push (fderiv ℝ g x) (aim f (x, k)) (v g x k) := by
  rw [push, ← force_apply, dotProduct_comm, aim, rowK_dot, ← map_add, lie]
  simp [← H_force hg, ← H_fst]

/-! ## Point data -/

variable [Zoom] [Depth]

/-- Trial and smooth sharp adjustment leave a cheap remainder. -/
structure Cheap (u : Hy Fabric) (x : Hy (V 4)) (w : Hy ℝ) : Prop where
  diff : Ev (DifferentiableAt ℝ u x)
  val : ‖u x‖ ≺[poly] 1
  der : ‖fderiv ℝ u x‖ ≺[poly] w

structure Scene (l : ℕ) (g G h : Hy Fabric) (f : Hy Symbol)
    (x : Hy (V 4)) (w D : Hy ℝ) : Prop where
  portrait : ∃ a c, Portrait l g f a c
  loc : ‖x‖ ≐ 1
  shell : Plot subp (√b * r / D) r h x
  low : Ev (r ≤ D)
  unit : Ev (1 ≤ w)
  charge : b^(1.1:ℝ) / D ≲ w
  cheap : Cheap (G-g-h) x w

variable [Early] {l : ℕ} {g G h : Hy Fabric} {f : Hy Symbol}
  {x k : Hy (V 4)} {w D : Hy ℝ}

lemma rp : Ev (r ≠ 0) := r_pos.mono fun h => h.ne'

namespace Scene
open scoped SmoothBranching.Ultra.JGrow

variable (s : Scene l g G h f x w D)
include s

lemma lvl : spare ≤ level l ∧ level l ≤ subp :=
  let ⟨_, _, p⟩ := s.portrait
  ⟨p.low, p.high⟩

lemma scale : 1 ≲[poly] w ∧ 1 / D ≲[poly] w := by
  tempoB [s.charge, s.unit]

lemma h_der : ‖fderiv ℝ h x‖ ≲[subp] √b / D := by
  ugrow [(s.shell.der rp).value, r_pos]

lemma field : AllJetAt subp 1 g x :=
  let ⟨_, _, p⟩ := s.portrait
  (p.field_jet s.loc).mono_budget p.high

lemma sym (hk : ‖k‖ ≐[spare] 1) : AllJetAt subp 1 f (x, k) := by
  obtain ⟨_, _, p⟩ := s.portrait
  obtain ⟨_, xx, ex⟩ := Color.shadow (l := l) (x := x) (by ugrow [s.loc])
  obtain ⟨_, kk, ek⟩ := Color.shadow (l := l) (x := k) (by ugrow [hk, p.low])
  exact (p.sym xx ex kk ek).jet.mono_budget p.high

lemma aim_jet (hk : ‖k‖ ≐[spare] 1) : AllJetAt subp 1 (aim f) (x, k) :=
  (s.sym hk).fderiv.map rowK

lemma inv_jet : AllJetAt subp 1 (fun y => (met g y)⁻¹) x :=
  let ⟨_, _, p⟩ := s.portrait
  (p.g_inv_jet s.loc).mono_budget p.high

lemma vel_jet (hk : ‖k‖ ≐[spare] 1) :
    AllJetAt subp 1 (fun y : Space => v g y.1 y.2) (x, k) := by
  have hz : ‖(x, k)‖ ≲[subp] 1 := by
    vgrow [s.loc, hk, spare_mac, mac_subp]
  have m : AllJetAt subp 1 (fun y : Space => (met g y.1)⁻¹) (x, k) :=
    AllJetAt.comp_left (f := fun q : Space => q.1) (x := (x, k)) (g := fun y => (met g y)⁻¹) (by jgrow [hz]) s.inv_jet
  have vk : AllJetAt subp 1 (fun y : Space => y.2) (x, k) := by jgrow [hz]
  have j := (m.map (mulVecB (m := Fin 4) (n := Fin 4))).clm_apply vk
  simp only [one_mul] at j
  exact j

lemma vel (hk : ‖k‖ ≐[spare] 1) : ‖v g x k‖ ≲[subp] 1 := (s.vel_jet hk).val

lemma diff : Ev (DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ G x ∧ DifferentiableAt ℝ h x) := by
  filter_upwards [(s.field 1).cd, s.shell.cd_one rp, s.cheap.diff] with _ dg dh de
  have hg := dg.differentiableAt (by simp)
  have hh := dh.differentiableAt one_ne_zero
  exact ⟨hg, by simpa using (de.add hh).add hg, hh⟩

lemma small : ‖G x - g x‖ ≲[subp] √b := by
  have u := s.cheap.val
  simp only [Pi.sub_apply] at u
  vgrow! [u, s.shell.value, s.low, r_pos, b_tick, subp_poly]

lemma shadowed :
    ∃ a x₀, Hue l a g x₀ x ∧ Hue l a G x₀ x := by
  obtain ⟨_, _, p⟩ := s.portrait
  obtain ⟨_, xx, ex⟩ := Color.shadow (l := l) (x := x) (by ugrow [s.loc])
  exact ⟨_, _, p.hue xx ex, (p.hue xx ex).close (by tempoB [s.small, p.high])⟩

lemma good : Ev (GoodAt g x) ∧ Ev (GoodAt G x) :=
  let ⟨_, _, h, h'⟩ := s.shadowed
  ⟨h.good s.diff.left, h'.good s.diff.right.left⟩

lemma Ginv : ‖(met G x)⁻¹‖ ≲[subp] 1 :=
  let ⟨_, _, _, h⟩ := s.shadowed
  ((h.inv.map_const continuous_norm).bound).mono s.lvl.2

lemma Gvel (hk : ‖k‖ ≐[spare] 1) : ‖v G x k‖ ≲[subp] 1 := by
  unfold v
  tempoB [hk, s.Ginv, vec_size (met G x)⁻¹ k]

lemma vel_diff (hk : ‖k‖ ≐[spare] 1) :
    ‖v G x k - v g x k‖ ≲[subp] ‖G x - g x‖ := by
  have e : Ev (v G x k - v g x k =
      -((met G x)⁻¹ *ᵥ (mat (G x - g x) *ᵥ v g x k))) := by
    filter_upwards [s.good.1, s.good.2] with _ hg hG
    rw [map_sub]
    change _ = -((met G x)⁻¹ *ᵥ ((met G x - met g x) *ᵥ v g x k))
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det), Matrix.one_mulVec]
    unfold v
    rw [Matrix.mulVec_mulVec k, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det),
      Matrix.one_mulVec, neg_sub]
  vgrow [e, s.Ginv, s.vel hk, map_size mat (G x - g x),
    vec_size (mat (G x - g x)) (v g x k),
    vec_size (met G x)⁻¹ (mat (G x - g x) *ᵥ v g x k)]

lemma residual : ‖fderiv ℝ G x - fderiv ℝ g x - fderiv ℝ h x‖ ≺[poly] w := by
  have e : Ev (fderiv ℝ G x - fderiv ℝ g x - fderiv ℝ h x = fderiv ℝ (G-g-h) x) := by
    filter_upwards [s.diff] with _ e
    rw [fderiv_sub (e.2.1.sub e.1) e.2.2, fderiv_sub e.2.1 e.1]
  vgrow [e, s.cheap.der]

lemma G_der : ‖fderiv ℝ G x‖ ≲[poly] w := by
  vgrow! [s.residual, s.h_der, s.field.fderiv.val, s.scale, b_tick, subp_poly]

lemma H_G (hk : ‖k‖ ≐[spare] 1) : ‖H G (x, k)‖ ≲[poly] w := by
  have e : Ev (H G (x, k) = ((2:ℝ) • v G x k,
      force (fderiv ℝ G x) (v G x k) (v G x k))) :=
    s.good.2.mono fun hg => Prod.ext H_fst (H_force hg)
  vgrow [e, s.Gvel hk, force_size (fderiv ℝ G x) (v G x k) (v G x k), s.G_der, s.scale, subp_poly]

lemma lie_g (hk : ‖k‖ ≐[spare] 1) : lie g f (x, k) ≲[subp] 1 := by
  let v' : Hy (V 4) := v g x k
  let f' : Hy (V 4) := force (fderiv ℝ g x) v' v'
  have e : Ev (H g (x, k) = ((2:ℝ) • v', f')) :=
    s.good.1.mono fun hg => Prod.ext H_fst (H_force hg)
  unfold lie
  vgrow [e, force_size (fderiv ℝ g x) v' v', s.vel hk, s.field.fderiv.val, (s.sym hk).fderiv.val]

lemma far (hs : r ≺[poly] D) : ‖G x - g x‖ ≺[poly] 1 := by
  have u := s.cheap.val
  simp only [Pi.sub_apply] at u
  vgrow! [u, s.shell.value, r_pos, b_tick, subp_poly, hs]

lemma lie_error (hk : ‖k‖ ≐[spare] 1) (hs : ‖G x - g x‖ ≺[poly] 1) :
    lie G f (x, k) - lie g f (x, k) - push (fderiv ℝ h x) (aim f (x, k)) (v g x k)
      ≺[poly] w := by
  let z : Hy (V 4) := aim f (x, k)
  have e : Ev (lie G f (x, k) - lie g f (x, k) - push (fderiv ℝ h x) z (v g x k) =
      fderiv ℝ f (x, k) ((2:ℝ) • (v G x k - v g x k), 0) +
      (push (fderiv ℝ G x) z (v G x k) - push (fderiv ℝ G x) z (v g x k)) +
      push (fderiv ℝ G x - fderiv ℝ g x - fderiv ℝ h x) z (v g x k)) := by
    filter_upwards [s.good.1, s.good.2] with _ hg hG
    rw [lie_formula f k hG, lie_formula f k hg, push_sub, push_sub,
      add_sub_add_comm, ← map_sub, Prod.mk_sub_mk, sub_self, smul_sub]
    unfold z
    abel
  vgrow [e, (s.aim_jet hk).val, (s.sym hk).fderiv.val, s.G_der, s.residual, s.vel hk, s.Gvel hk,
    s.vel_diff hk, hs, s.scale, subp_poly,
    push_diff (fderiv ℝ G x) z (v G x k) (v g x k),
    push_size (fderiv ℝ G x - fderiv ℝ g x - fderiv ℝ h x) z (v g x k)]

lemma quad_diff (hk : ‖k‖ ≐[spare] 1) :
    P G x k - P g x k ≲[subp] ‖G x - g x‖ := by
  have e : Ev (P G x k - P g x k = k ⬝ᵥ (v G x k - v g x k)) :=
    .of_forall (by intro; rw [dotProduct_sub]; rfl)
  tempoB [e, s.vel_diff hk, hk, dot_size k (v G x k - v g x k)]

end Scene

variable [Slow] [Deep]

lemma cheap {base : Hy Fabric} (hp : Ev (1 ≤ w)) (hw : r*w ≲[subp] 1)
    (hc : JetAt subp 300 (r^(1.05:ℝ)*w) (fun y => (G-base-h) (x+r • y)) 0)
    (hb : AllJetAt poly r (base-g) x) :
    Cheap (G-g-h) x w := by
  have ev : Ev (DifferentiableAt ℝ (G-g-h) x ∧
      (G-g-h) x = (G-base-h) x + (base-g) x ∧
      fderiv ℝ (G-g-h) x = fderiv ℝ (G-base-h) x + fderiv ℝ (base-g) x) := by
    filter_upwards [hc.cd, (hb 1).cd, rp] with _ hc hb hr
    have h₁ := (cd_of_zoom hc hr).differentiableAt (by norm_num)
    have h₂ := hb.differentiableAt (by simp)
    rw [show G-g-h = (G-base-h)+(base-g) by abel]
    exact ⟨h₁.add h₂, rfl, fderiv_add h₁ h₂⟩
  have dh : ‖fderiv ℝ (G-base-h) x‖ ≲[subp] r^(1.05:ℝ)*w/r := by
    have e : Ev (r * ‖fderiv ℝ (G-base-h) x‖ ≤ jnorm 300 (fun y => (G-base-h) (x+r • y)) 0) := by
      filter_upwards [r_pos] with _ hr
      refine le_trans ?_ (fderiv_le_jnorm (by decide))
      rw [fderiv_comp_smul (f := fun y => (G-base-h) (x+y)) r,
        smul_zero, fderiv_comp_add_left, add_zero, norm_smul, Real.norm_of_nonneg hr.le]
    ugrow [e, hc.bound, r_pos]
  have rs : r ≺[poly] 1 := by tempo []
  have v := hc.val
  simp only [smul_zero, add_zero] at v
  exact ⟨ev.left,
    by vgrow [ev.right.left, v, hb.val, hw, rs, subp_poly, r_pos],
    by vgrow [ev.right.right, dh, hb.fderiv.val, hp, rs, subp_poly, r_pos]⟩

lemma Scene.cost (s : Scene l g G h f x w D) {base : Hy Fabric} (hw : r*w ≲[subp] 1)
    (hc : JetAt subp 300 (r^(1.05:ℝ)*w) (fun y => (G-base-h) (x+r • y)) 0) :
    ThinAt (G-base) x w := by
  have e : Ev (thin b r w = b^(0.39:ℝ) ∨ thin b r w = b^(-0.61:ℝ)*r*w) := .of_forall (min_choice ..)
  have m₁ : r^(1.05:ℝ)*w ≲[subp] thin b r w := by
    rcases ev_or.mp e with h|h <;> tempo [h, hw, s.unit]
  have m₂ : √b * r / D ≲[subp] thin b r w := by
    rcases ev_or.mp e with h|h <;> tempo [h, s.charge, s.low, s.unit]
  refine ((hc.mono m₁).add ((s.shell 300).mono m₂)).congr ?_
  filter_upwards with _
  exact .of_forall fun _ => (sub_add_cancel ..).symm

/-! ## Reduction to the local frequency correction -/

def bill (s : Tiles) (j : ℤ) (x : V 4) := 1 + s j (x 0)

/-- Global data and local fees. -/
structure Work (l : ℕ) (d : Hy Kit) (base G h : Hy Fabric) (f : Hy Symbol)
    (u : Hy Fabric) (z : Hy ℝ) (s : Hy Tiles) : Prop where
  oldEcho : Ev (Echo d.period d.g)
  baseEcho : Ev (Echo d.period base)
  echo : Ev (Echo d.period G)
  canvas : Canvas l d f
  fees (j : Hy ℤ) : Fees l d (recenter j u) z j (s j)
  shell {x : Hy (V 4)} (j : Hy ℤ) (hx : ‖x‖ ≐ 1) :
    Plot subp (√b * r / gap d j x) r (recenter j h) x
  sharp {x : Hy (V 4)} (j : Hy ℤ) (hx : ‖x‖ ≐ 1) :
    AllJetAt poly r (recenter j base - recenter j d.g) x
  cheap {x : Hy (V 4)} (j : Hy ℤ) (hx : Ev (x ∈ spotBand)) :
    JetAt subp 300 (r^(1.05:ℝ) * bill s j x)
      (fun y => (recenter j G - recenter j base - recenter j h) (x+r • y)) 0

variable {d : Hy Kit} {s : Hy Tiles} {z : Hy ℝ} {base u : Hy Fabric}

section
variable (a : Work l d base G h f u z s)
include a

omit [Deep] in
lemma Work.size (j : Hy ℤ) (x : Hy (V 4)) : r * bill s j x ≲[subp] 1 := by
  unfold bill
  tempoR [(a.fees j).size (x 0)]

lemma Work.scene (j : Hy ℤ) (hx : Ev (x ∈ spotBand)) :
    Scene l (recenter j d.g) (recenter j G) (recenter j h) (F j f) x (bill s j x) (gap d j x) := by
  have e : Ev (1 ≤ bill s j x) :=
    ((a.fees j).nn.all (x 0)).mono fun h => le_add_of_nonneg_right h
  have n := norm_spot hx
  exact ⟨a.canvas.portrait j, n, a.shell j n, gap_ge .., e, (a.fees j).shell hx,
    Exit.cheap e (a.size j x) (a.cheap j hx) (a.sharp j n)⟩

lemma Work.finish [EscapeAPI] (c : Hy Labels)
    (he : ∀ j : Hy ℤ, Ev (DegreeZero (c j)))
    (hc : ∀ (j : Hy ℤ) (x k : Hy (V 4)), Ev (x ∈ spotBand) → ‖k‖ ≐ 1 →
      Mark l (recenter j d.g) (recenter j G) (F j f) (c j) x k (bill s j x)) :
    Rough d.period base G := by
  refine a.canvas.rough a.oldEcho a.echo a.baseEcho ?_ ⟨s, c, ⟨fun j =>
    ⟨(a.fees j).toSpurt, he j, hc j _ _, fun hx =>
      (a.scene j hx).cost (a.size j _) (a.cheap j hx)⟩⟩⟩
  intro j x hx
  have q := (a.sharp j (ann_norm hx)).val
  simp only [Pi.sub_apply] at q
  tempo [q]

end

omit [Zoom] [Depth] [Early] [Slow] [Deep] in
lemma echo_add {p : Hy ℕ} (hg : Ev (Echo p g)) (hh : Ev (Echo p h)) : Ev (Echo p (g+h)) := by
  filter_upwards [hg, hh] with _ hg hh x
  rw [Pi.add_apply, hg, hh]; rfl

/-! ## Weak supply

Here even the shell is cheap, so no frequency correction is required. -/

omit [Slow] [Deep] in
lemma Scene.weak (a : Scene l g G 0 f x w D) (hk : ‖k‖ ≐ 1) :
    Mark l g G f 0 x k w := by
  constructor
  · exact AllJetAt.zero
  · simp only [Pi.zero_apply]; ugrow []
  intro _
  have e := a.cheap.val
  simp only [sub_zero, Pi.sub_apply, Pi.zero_apply] at e
  have u := a.lie_error (k := k) (by ugrow [hk]) e
  have z : Ev (lie G (0 : Symbol) (x, k) = 0 ∧ push (fderiv ℝ (0 : Fabric) x) (aim f (x, k)) (v g x k) = 0) := by
    filter_upwards with _; simp [lie, push, bil]
  tempoB [u, z, a.unit, a.lvl.2]

lemma supplyWeak [EscapeAPI] (hd : Input.Weak d) (he : Ev (Echo d.period h))
    (size : ∀ z : Hy (V 4), Ev (z ∈ X) →
      Optic.RawJet poly (r ^ (1.2 : ℝ) / d.rel r z) r h z) :
    Safe d.period d.g (d.g + h) := by
  obtain ⟨f, hf⟩ := hd.canvas
  refine ⟨hf.smooth, ?_⟩
  intro u hu eu
  obtain ⟨s, hs⟩ := weak_fees hd hu
  suffices a : Work 2 d d.g (d.g+h+u) 0 f u 0 s from
    a.finish (fun _ => 0) (fun _ => .of_forall (by intros; exact fun _ _ _ _ _ => rfl))
      (fun j _ _ hx hk => (a.scene j hx).weak hk)
  refine ⟨hd.g.echo, hd.g.echo, echo_add (echo_add hd.g.echo he) eu, hf, hs,
    fun _ _ => AllJetAt.zero, ?_, ?_⟩
  · intros; simp only [sub_self]; exact AllJetAt.zero
  intro x j hx
  let w : Hy ℝ := r^(1.05:ℝ) * bill s j x
  have nn := (hs j).nn.all (x 0)
  have jt := ((hs j).pay hx).mono (B := w) (by unfold w bill; ugrow [nn])
  have m : ‖x‖ ≐[poly] 1 := by ugrow [norm_spot hx]
  have jh : Plot poly (r^(1.2:ℝ)/gap d j x) r (recenter j h) x :=
    plot_of_raw m (size _ ((ne_of_norm m).mono (dy_mem _)))
  refine JetAt.congr ((JetAt.add ?_ jt) : JetAt subp _ w (fun y => recenter j h (x+r • y) + _) _) ?_
  · refine ⟨(jh 300).cd, ?_⟩
    unfold w bill
    tempo [(jh 300).bound, nn, (hs j).shell hx, gap_ge d j x]
  · filter_upwards with _
    exact .of_forall fun _ => by simp only [recenter_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]; abel

/-! ## Data for strong supply -/

variable [Bench] {K : Hy (ℕ → Fabric)} {Φ : Hy (ℕ → HalfPhase)}

structure Bundle (d : Hy Kit) (G h : Hy Fabric) (f : Hy Symbol) (s : Hy Tiles)
    (K : Hy (ℕ → Fabric)) (Φ : Hy (ℕ → HalfPhase)) : Prop where
  input : Input.Strong d
  canvas : ClockCanvas d f
  shell : Optic.StrongShell d h K
  outer : Refracts d h
  phase : ∀ i : Hy ℕ, Ev (i ∈ d.slots) →
    Phase.Strong (d.profile i) (d.strongAmp b i) (K i) (Φ i)
  scene (j : Hy ℤ) {x : Hy (V 4)} (hx : Ev (x ∈ spotBand)) :
    Scene 1 (recenter j d.g) (recenter j G) (recenter j h) (F j f) x
      (bill s j x) (gap d j x)
  size (j : Hy ℤ) (x : Hy (V 4)) : r * bill s j x ≲[subp] 1
  seam_low (j : Hy ℤ) (x : Hy (V 4)) {i : Hy Lift} (hm : Ev (i ∈ deck d j))
    (ht : Ev (|x 0 - hub d j i 0| ≤ r)) : b^(1.1:ℝ) ≲ r * bill s j x
  seam (j : Hy ℤ) (x : Hy (V 4)) {i : Hy Lift} (hi : Ev (d.has i)) (hm : Ev (i ∈ deck d j))
    (ht : Ev (|x 0 - hub d j i 0| ≤ r)) (n : Hy (V 3)) (hn : Ev (rad n = 1)) (y : Hy (V 4)) :
    d.strongAmp b i.1 ^ 2 * pd 0 (Profile.phi (d.profile i.1) n) y ≺[spare] r * bill s j x

def Accepted (d : Hy Kit) (G : Hy Fabric) (f : Hy Symbol) (s : Hy Tiles) : Prop :=
  ∃ c : Hy Labels, (∀ j : Hy ℤ, Ev (DegreeZero (c j))) ∧
    ∀ (j : Hy ℤ) (x k : Hy (V 4)), Ev (x ∈ spotBand) → ‖k‖ ≐ 1 →
      Mark 1 (recenter j d.g) (recenter j G) (F j f) (c j) x k (bill s j x)

lemma strong_of_accept [EscapeAPI] [Bench.Brief]
    (hd : Input.Strong d)
    (base' : Optic.Sharp d base)
    (echo : Ev (Echo d.period h))
    (shell : Optic.StrongShell d h K)
    (outer : Refracts d h)
    (phases : ∀ i : Hy ℕ, Ev (i ∈ d.slots) →
      Phase.Strong (d.profile i) (d.strongAmp b i) (K i) (Φ i))
    (make : ∀ (G : Hy Fabric) (f : Hy Symbol) (s : Hy Tiles),
      Bundle d G h f s K Φ → Accepted d G f s) :
    Safe d.period base (base+h) := by
  obtain ⟨f, hf⟩ := hd.canvas
  refine ⟨hf.toCanvas.smooth_sharp base', ?_⟩
  intro u hu eu
  obtain ⟨z, hz, ticket, s, hs⟩ := strong_fees hd hu
  have a : Work 1 d base (base+h+u) h f u z s := by
    refine ⟨hd.g.echo, base'.echo, echo_add (echo_add base'.echo echo) eu, hf.toCanvas, hs, ?_, ?_, ?_⟩
    · intro x j hx
      have n : ‖x‖ ≐[subp] 1 := by ugrow [hx]
      exact plot_of_raw n (shell.size _ ((ne_of_norm n).mono (dy_mem _)))
    · exact fun j hx => sharp_jet base' j (by ugrow [hx])
    intro x j hx
    refine (((hs j).pay hx).mono (B := r^(1.05:ℝ) * bill s j x)
      (by unfold bill; ugrow [(hs j).nn.all (x 0)])).congr ?_
    filter_upwards with _
    exact .of_forall fun _ => by simp only [recenter_apply, Pi.sub_apply, Pi.add_apply]; abel
  have bv : Bundle d (base+h+u) h f s K Φ := by
    refine ⟨hd, hf, shell, outer, phases, fun j {_} hx => a.scene j hx, a.size, ?_, ?_⟩
    · intro j x i hm ht
      unfold bill
      ugrow [hz, (hs j).seam hm ht, r_pos]
    intro j x i hi hm ht n hn y
    unfold bill
    ugrow [ticket i hi n hn y, (hs j).seam hm ht, r_pos]
  obtain ⟨c, e, m⟩ := make _ _ _ bv
  exact a.finish c e m

/-! ## Outer gain from polarization

Freeze velocity v and frequency derivative z. We bound the average of
the frequency acceleration source `dh[z](v, v)` over a short straight
segment (either orientation). For a beam there are two cases:
in near resonance v is close to the beam direction, so polarization
helps; otherwise one integrates a derivative along the segment.
-/

omit [Bench] [Slow] [Deep]

lemma Scene.coercive (a : Scene l g G h f x w D) (y : Hy (V 4)) :
    ‖y‖^2 ≲[subp] |bil (met g x) y y| + (y 0)^2 := by
  by_contra hn
  let z : Hy (V 4) := ‖y‖⁻¹ • y
  have hz : ‖z‖ ≐[level l] 1 := by
    simp only [z, norm_smul]; ugrow [hn]
  obtain ⟨z₀, zc, e⟩ := Color.shadow hz
  obtain ⟨_, _, u, _⟩ := a.shadowed
  have e0 := Color.zero (zc.map_const (continuous_apply 0)) (by
    simp only [z, Pi.smul_apply, smul_eq_mul]; ugrow [hn, a.lvl.2])
  have c : Continuous (fun q : Mat 4 4 × V 4 => bil q.1 q.2 q.2) := by
    change Continuous (fun q : Mat 4 4 × V 4 => dotProductB q.2 (mulVecB q.1 q.2))
    fun_prop
  have b0 := Color.zero ((u.matrix.prod zc).map_const c) (by
    simp only [z, bil_smul_smul]; ugrow [hn, a.lvl.2])
  apply ev_not.mp _ b0
  filter_upwards [u.slice₀, e, e0] with _ h e e0 using (h.bil_pos e0 e).ne'

omit [Zoom] [Depth] [Early] in
lemma GoodAt.vec {g : Fabric} {x : V 4} (hg : GoodAt g x) (k : V 4) :
    met g x *ᵥ v g x k = k := by
  rw [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det),
    Matrix.one_mulVec]

omit [Zoom] [Depth] [Early] in
lemma GoodAt.bil_v {g : Fabric} {x : V 4} (hg : GoodAt g x) (k : V 4) :
    bil (met g x) (v g x k) (v g x k) = P g x k := by
  rw [bil, hg.vec, dotProduct_comm]; rfl

lemma Scene.parallel (a : Scene l g G h f x w D)
    {η : Hy (V 4)} (he : ‖η‖ ≐[subp] 1) (hn : Ev (P g x η = 0))
    {y : Hy (V 4)} (hy : ‖y‖ ≲[subp] 1) (hs : bil (met g x) y y ≲[subp] b^2)
    (ht : η ⬝ᵥ y ≲[subp] b^2) :
    ∃ c : Hy ℝ, c ≲[subp] 1 ∧ ‖y - c • v g x η‖ ≲[subp] b := by
  let V₀ : Hy (V 4) := v g x η
  have e : Ev (met g x *ᵥ V₀ = η) := a.good.1.mono fun h => h.vec _
  have e0 : Ev (bil (met g x) V₀ V₀ = 0) :=
    hn.mp (a.good.1.mono fun h h0 => (h.bil_v _).trans h0)
  have m : ‖met g x‖ ≲[subp] 1 := (a.field.map mat).val
  have hv : 1 ≲[subp] V₀ 0 := by
    vgrow [e, m, he, e0, vec_size (met g x) V₀, a.coercive V₀]
  let c : Hy ℝ := y 0 / V₀ 0
  have hc : c ≲[subp] 1 := by unfold c; vgrow [hv, hy]
  refine ⟨c, hc, ?_⟩
  let z : Hy (V 4) := y - c • V₀
  have ne : Ev (V₀ 0 ≠ 0) := by ugrow [hv]
  have eq : Ev (z 0 = 0 ∧ bil (met g x) z z =
      bil (met g x) y y - c * (η ⬝ᵥ y) - c * (η ⬝ᵥ y)) := by
    unfold z
    filter_upwards [e, e0, ne] with _ e e0 ne
    constructor
    · simp [c, ne]
    · have be : bil (met g x) y V₀ = η ⬝ᵥ y := by rw [bil, e, dotProduct_comm]
      rw [bil_sub_left, bil_sub_right, bil_sub_right, bil_smul_smul, e0, mul_zero, sub_zero,
        bil_smul_left, bil_smul_right, (met_symm ..).bil_comm V₀, be]
  ugrow [eq, a.coercive z, hc, hs, ht]

section
omit [Zoom] [Depth] [Early]
open intervalIntegral

lemma interval_size {β : Budget} {A : Hy ℝ} {f : Hy Profile1}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc (0:ℝ) 1) → f t ≲[β] A) :
    (∫ t in (0:ℝ)..1, f t) ≲[β] A := by
  obtain ⟨C, c, p, e⟩ := β.uniform (fun t => t ∈ Icc 0 1) f (fun _ => A) h
  refine ⟨C, c, p, ?_⟩
  filter_upwards [e] with _ e
  simpa using (norm_integral_le_of_norm_le_const (f := f) (a := 0) (b := 1)
    (C := C * |A|) (by rw [uIoc_of_le zero_le_one]; exact fun t ht => e t ⟨ht.1.le, ht.2⟩))

def ray (x y : V 4) (a t : ℝ) := x + t • (a • y)

def avg (u : Fabric) (x y z : V 4) (a : ℝ) :=
  ∫ t in (0:ℝ)..1, push (fderiv ℝ u (ray x y a t)) z y

section
variable {u : Fabric} {x y : V 4} {a : ℝ}
  (hu : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 u (ray x y a t))
include hu

lemma int_avg (z : V 4) :
    IntervalIntegrable (fun t => push (fderiv ℝ u (ray x y a t)) z y) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have c := ((hu t ht).fderiv_right (m := 0) (by simp)).continuousAt
  exact (((form y y).comp mat).continuous.continuousAt.comp
    ((c.comp (f := ray x y a) (by unfold ray; fun_prop)).clm_apply continuousAt_const)).continuousWithinAt

lemma avg_mix (z : V 4) (p q : ℝ) :
    avg u x y (p • z - q • y) a = p * avg u x y z a - q * avg u x y y a := by
  unfold avg
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((int_avg hu z).const_mul p) ((int_avg hu y).const_mul q)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [push, map_sub, map_smul, sub_bil, smul_bil]

lemma avg_flow :
    a * avg u x y y a = bil (mat (u (ray x y a 1))) y y - bil (mat (u (ray x y a 0))) y y := by
  rw [avg, ← intervalIntegral.integral_const_mul]
  let P := (form y y).comp mat
  refine integral_eq_sub_of_hasDerivAt (f := fun t => P (u (ray x y a t))) ?_ ((int_avg hu y).const_mul a)
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have r : HasDerivAt (ray x y a) (a • y) t := by
    simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (a • y)).const_add x)
  have d := P.hasFDerivAt.comp_hasDerivAt t
    (((hu t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t r)
  rw [map_smul, map_smul] at d
  exact d

end

lemma avg_split {ι : Type*} {u : ι → Fabric} {h : Fabric} {s : Finset ι}
    {Ω : Set (V 4)} (ho : IsOpen Ω)
    (he : ∀ y ∈ Ω, h y = ∑ i ∈ s, u i y)
    (hc : ∀ i ∈ s, ∀ y ∈ Ω, ContDiffAt ℝ 1 (u i) y)
    {x y z : V 4} {a : ℝ} (hr : ∀ t ∈ Icc (0:ℝ) 1, ray x y a t ∈ Ω) :
    avg h x y z a = ∑ i ∈ s, avg (u i) x y z a := by
  unfold avg
  rw [← intervalIntegral.integral_finsetSum (fun i hi =>
    int_avg (fun t ht => hc i hi _ (hr t ht)) z)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have e : h =ᶠ[𝓝 (ray x y a t)] fun p => ∑ i ∈ s, u i p :=
    by filter_upwards [ho.mem_nhds (hr t ht)] with _ ht using he _ ht
  dsimp only
  rw [e.fderiv_eq, fderiv_fun_sum (fun i hi => (hc i hi _ (hr t ht)).differentiableAt one_ne_zero)]
  change form y y (mat ((∑ i ∈ s, fderiv ℝ (u i) _) z)) = _
  rw [sum_apply, map_sum, map_sum]
  rfl

end
section
variable {y z : Hy (V 4)} {a : Hy ℝ}

lemma ray_bound (ha : a ≐[subp] r/b^5) (hy : ‖y‖ ≲[subp] 1)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    Ev (ray x y a t ∈ Outer.neighborhood x) := by
  simp only [Outer.neighborhood, Metric.mem_ball, dist_eq_norm, ray, add_sub_cancel_left, norm_smul]
  change Ev (0 ≤ t ∧ t ≤ 1) at ht
  tempoB [ha, hy, ht, r_pos]

lemma Scene.beam (p : Scene l g G h f x w D)
    {η : Hy (V 4)} (hb : Outer.Beam (Outer.neighborhood x) (met g x) D u η)
    (ha : a ≐[subp] r/b^5) (hy : ‖y‖ ≲[subp] 1) (hz : ‖z‖ ≲[subp] 1)
    (hs : bil (met g x) y y ≲[subp] b^2)
    (hc : Ev (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 u (ray x y a t))) :
    avg u x y z a ≲[subp] b^(0.1:ℝ) * w := by
  by_cases ht : η ⬝ᵥ y ≲[subp] b^2
  · obtain ⟨c, hc, hv⟩ := p.parallel hb.freq hb.null hy hs ht
    apply interval_size
    intro t ht
    let d : Hy Grad := fderiv ℝ u (ray x y a t)
    let M : Hy (Mat 4 4) := mat (d z)
    have m := ray_bound (x := x) ha hy ht
    have bound : ‖M‖ ≲[subp] √b / D := by
      unfold M d
      vgrow [hb.bound m, hz, Ultra.Bound.const ‖mat‖]
    have pol : ‖M *ᵥ v g x η‖ ≲[subp] b^10 / D := hb.polar m hz
    change y ⬝ᵥ (M *ᵥ y) ≲[subp] _
    have e : Ev (M *ᵥ y = M *ᵥ (y - c • v g x η) + c • (M *ᵥ v g x η)) := by
      filter_upwards with _
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_add_cancel]
    vgrow [e, dot_size y (M *ᵥ y), vec_size M (y-c • v g x η),
      hc, hv, pol, bound, hy, p.charge, p.unit, p.low, r_pos, b_tick]
  let τ : Hy (V 4) := (η ⬝ᵥ y) • z - (η ⬝ᵥ z) • y
  have hv : ‖τ‖ ≲[subp] 1 := by
    unfold τ
    vgrow [hb.freq, dot_size η y, dot_size η z, hy, hz]
  have tr : avg u x y τ a ≲[subp] b^10 / D := by
    have orth : Ev (η ⬝ᵥ τ = 0) := by
      unfold τ
      filter_upwards with _
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]
      ring
    apply interval_size
    intro t ht
    unfold push
    vgrow [hb.tangent (ray_bound ha hy ht) hv orth,
      bil_size (mat (fderiv ℝ u (ray x y a t) τ)) y y, Ultra.Bound.const ‖mat‖, hy]
  have ep (t : Hy ℝ) (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
      bil (mat (u (ray x y a t))) y y ≲[subp] √b*r/D := by
    vgrow [hy, bil_size (mat (u (ray x y a t))) y y,
      hb.small (ray_bound ha hy ht), Ultra.Bound.const ‖mat‖]
  have flow : avg u x y y a ≲[subp] √b*b^5/D := by
    ugrow [hc.mono avg_flow, ha, r_pos, b_pos, ep 0 (.of_forall ⟨le_rfl, zero_le_one⟩),
      ep 1 (.of_forall ⟨zero_le_one, le_rfl⟩)]
  have mix : Ev (avg u x y τ a = (η ⬝ᵥ y)*avg u x y z a - (η ⬝ᵥ z)*avg u x y y a) :=
    hc.mono fun hc => avg_mix hc _ _ _
  ugrow [mix, ht, tr, flow, hz, dot_size η z, hb.freq, p.charge, p.unit, p.low, r_pos, b_tick]

lemma Scene.average (p : Scene l g G h f x w D)
    (o : Outer g h x D)
    (ha : a ≐[subp] r/b^5) (hy : ‖y‖ ≲[subp] 1) (hz : ‖z‖ ≲[subp] 1)
    (hs : bil (met g x) y y ≲[subp] b^2) :
    avg h x y z a ≲[subp] b^(0.1:ℝ) * w := by
  have bd : Ev (∀ t ∈ Icc (0:ℝ) 1, ray x y a t ∈ Outer.neighborhood x) :=
    ev_forall.mpr fun _ => ev_imp.mpr (ray_bound ha hy)
  obtain ⟨ι, s, u, ne, n, split, est⟩ := o
  have cd : Ev (∀ i ∈ s, ∀ q ∈ Outer.neighborhood x, ContDiffAt ℝ 1 (u i) q) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (est i hi).1
  have eq : Ev (avg h x y z a = ∑ i ∈ s, avg (u i) x y z a) := by
    filter_upwards [split, cd, bd] with _ split cd bd
    exact avg_split Metric.isOpen_ball split cd bd
  have parts (i : Hy ι) (hi : Ev (i ∈ s)) :
      avg (u i) x y z a ≲[subp] b^(0.1:ℝ)*w := by
    obtain ⟨ci, li|⟨_, be⟩⟩ := est i hi
    · apply interval_size
      intro t ht
      ugrow [li _ (ray_bound ha hy ht), push_size (fderiv ℝ (u i) (ray x y a t)) z y,
        hy, hz, p.unit]
    apply p.beam be ha hy hz hs
    filter_upwards [ci, bd] with _ ci bd t ht using ci _ (bd t ht)
  have nn : Ev (∀ i ∈ s, 0 ≤ b^(0.1:ℝ)*w) := by
    filter_upwards [p.unit, b_pos] with _ hw hb _ _
    positivity
  have h := sum_hyper (f := fun i => avg (u i) x y z a) nn parts
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  ugrow [eq, h, n]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit
