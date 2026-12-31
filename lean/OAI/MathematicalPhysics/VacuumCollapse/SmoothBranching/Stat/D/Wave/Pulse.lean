module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Focus

/-!
# Perturbative generation

For the half-wave construction, symbolic dependence on a rough
insertion by a finite recipe (`Made`). Closes under suitably scaled
differentiation; gives symbol bounds even at faster scales from
control of the coefficients at the base scale. Also, the
pulse estimates via tests on constant-direction insertions.

* `Veil` keeps track of qualitative support and periodicity.
* `speck`: a scaled derivative of one component of the insertion.
* `Generated.eval` and `.delta`: a generated symbol can be roughened
  on a fine scale, at small cost.
* `Beat` and `Generated.tail`: at a point where the derivatives of the
  insertion admit a sharper bound, approximate the change of a
  generated symbol by an instantaneous, linear expression,
  taking coefficients obtained from probe tests (`sample`).
* `Tested.response`: to apply this to control the Hermitian part of
  the generator, we test its structure (`Harmonized`) in the
  presence of constant insertions. After stripping the fast factor
  this yields extra smallness in the skew part of the response.
* `Focused`: collecting the smooth estimates on a range of budgets.
* `Twins`: helper for stability under negligible perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

@[expose] public section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Qualitative symbol restrictions -/

section

def Repeats {E : Type} (f : Sym E) : Prop :=
  ∀ ξ, TPer (fun y : T => f (y 0) (sp y, ξ))

structure Veil {E : Type} [Zero E] (c : Chart) (p : ℝ) (f : Sym E) : Prop where
  per : Repeats f
  supp : ∀ t z, f t z ≠ 0 → z.2 ∈ ann c p 8

namespace Repeats

variable {f : Sym E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem slice (hf : Repeats f) (t : ℝ) (ξ : X) :
    TPer (fun x => f t (x,ξ)) := by
  simpa only [tx_zero, sp_tx] using slicePer (hf ξ) t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem jump (hf : Repeats f) (k : Λ 4) (t : ℝ) (z : PS 3) :
    f (t + grid k 0) (z.1 + sp (grid k), z.2) = f t z := by
  simpa only [Pi.add_apply, sp_add, tx_zero, sp_tx] using hf z.2 (tx t z.1) k

protected theorem sd [FiniteDimensional ℝ E] (hf : Repeats f) (v : Phase) :
    Repeats (sd v f) := by
  intro ξ y k
  let h : Phase := (grid k 0, sp (grid k), 0)
  have e : (fun z => Function.uncurry f (h + z)) = Function.uncurry f := by
    funext z
    rw [add_comm]
    change f _ (_, z.2.2 + 0) = _
    rw [add_zero]
    exact hf.jump k _ _
  have d := (hdiff_affine v (Function.uncurry f) (y 0, sp y, ξ) h 1).symm
  simp only [one_smul, e] at d
  rw [add_comm] at d
  change hdiff _ _ (_, _, ξ+0) = _ at d
  rw [add_zero] at d
  simp only [sp_add]
  exact d

end Repeats

namespace Veil

section

variable {E F G : Type} [Zero E] [Zero G] {f : Sym E} {g : Sym F} {c : Chart} {p : ℝ}

theorem out (hf : Veil c p f) (t : ℝ) {z : PS 3} (h : z.2 ∉ ann c p 8) : f t z = 0 :=
  not_ne_iff.mp (mt (hf.supp t z) h)

theorem germ (hf : Veil c p f) (t : ℝ) {z : PS 3} (h : z.2 ∉ ann c p 8) :
    Function.uncurry f =ᶠ[𝓝 (t,z)] 0 :=
  ((continuous_snd.snd.continuousAt (x := (t,z))).eventually
    ((ann_closed c p 8).isOpen_compl.eventually_mem h)).mono fun _ h => hf.out _ h

theorem zero : Veil c p (0 : Sym E) :=
  ⟨fun _ _ _ => rfl, fun _ _ h => (h rfl).elim⟩

theorem map (L : E → G) (hL : L 0 = 0) (hf : Veil c p f) :
    Veil c p (fun t z => L (f t z)) :=
  ⟨fun ξ => (hf.per ξ).map L, fun _ _ h => hf.supp _ _ fun e => h (e ▸ hL)⟩

theorem map₂ [Zero F] (L : E → F → G) (hL : L 0 0 = 0)
    (hf : Veil c p f) (hg : Veil c p g) :
    Veil c p (fun t z => L (f t z) (g t z)) := by
  refine ⟨fun ξ => (hf.per ξ).map₂ (hg.per ξ) L, fun t z => not_imp_comm.mp fun h => ?_⟩
  rw [hf.out _ h, hg.out _ h, hL]

end

variable {c : Chart} {p : ℝ} {f g : Sym E}

omit [NormedSpace ℝ E] in
theorem add (hf : Veil c p f) (hg : Veil c p g) : Veil c p (f+g) :=
  hf.map₂ (·+·) (add_zero _) hg

omit [NormedSpace ℝ E] in
theorem sub (hf : Veil c p f) (hg : Veil c p g) : Veil c p (f-g) :=
  hf.map₂ (·-·) (sub_zero _) hg

protected theorem sd [FiniteDimensional ℝ E] (hf : Veil c p f) (v : Phase) :
    Veil c p (sd v f) := by
  refine ⟨hf.per.sd v, fun t z => not_imp_comm.mp fun h => ?_⟩
  have e : sd v f t z = sd v (0 : Sym E) t z := hdiff_congr _ (hf.germ t h)
  rw [e, map_zero]
  rfl

end Veil

end

/-! ## Narrow symbols -/

section

variable [Freq] {c : Hy Chart} {p q A R : Hy ℝ}

namespace Narrow

variable {f g : Hy (Sym E)}

theorem veil (h : Narrow c p q A f) : Ev (Veil c p f) :=
  (h.per.and h.supp).mono fun ⟨a,b⟩ => ⟨a,b⟩

theorem of (h : Ev (Veil c p f)) (hb : ∀ t : Hy ℝ, TCompactBand p q A f t) :
    Narrow c p q A f :=
  ⟨h.mono Veil.per, h.mono Veil.supp, hb⟩

theorem make [Later] (hc : Chart.Valid c) (hp : High p)
    (h : Ev (Veil c p f))
    (good : ∀ (t : Hy ℝ) (z : Hy (PS 3)), ‖z.2‖ ≐ₛ p →
      TGoodAt subpow q p q A f t z.1 z.2) :
    Narrow c p q A f := by
  refine of h (fun t => TCompactBand.make (h.mono fun h => h.per.slice) ?_
    (fun x ξ => good t (x,ξ)))
  intro x ξ hn
  have hu : Ev (ξ ∉ ann c p 8) :=
    ev_not.mpr (mt (freq_of_ann hc hp (by norm_num)) hn)
  exact (h.and hu).mono fun ⟨h,hu⟩ => h.germ t hu

theorem good (h : Narrow c p q A f) (t : Hy ℝ) (z : Hy (PS 3)) :
    TGoodAt subpow q p q A f t z.1 z.2 :=
  (h.band t).good _ _

theorem mono (h : Narrow c p q A f) (he : A ≲ₛ R) : Narrow c p q R f :=
  of h.veil fun t => (h.band t).mono he

theorem congr (h : Narrow c p q A f) (he : Ev (g = f)) :
    Narrow c p q A g :=
  of ((h.veil.and he).mono fun ⟨h,e⟩ => e.symm ▸ h)
    fun t => (h.band t).congr (he.mono Eq.symm)

theorem up (h : Narrow c p 1 A f) (hp : High p) (hq : Scale q) : Narrow c p q A f :=
  of h.veil fun t => (h.band t).rescale (hp.pos.mono ne_of_gt)
    (.of_forall one_ne_zero) (by fgrow []) hq.lower

theorem zero : Narrow c p q A (0 : Hy (Sym E)) :=
  of (.of_forall .zero) fun _ => .zero

theorem add (h : Narrow c p q A f) (g' : Narrow c p q A g) : Narrow c p q A (f+g) :=
  of ((h.veil.and g'.veil).mono fun ⟨a,b⟩ => a.add b) fun t => (h.band t).add (g'.band t)

theorem map (L : E →L[ℝ] F) (h : Narrow c p q A f) : Narrow c p q A (sMap L f) :=
  of (h.veil.mono (Veil.map L (map_zero L))) fun t => (h.band t).map L

theorem bil (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (Sym F)}
    (h : Narrow c p q A f) (g' : Narrow c p q R g) :
    Narrow c p q (A*R) (fun t z => L (f t z) (g t z)) :=
  of ((h.veil.and g'.veil).mono fun ⟨a,b⟩ => a.map₂ (fun x y => L x y) (map_zero _) b)
    fun t => (h.band t).bilinear L (g'.band t)

theorem scale (h : Narrow c p q A f) {v : Hy ℝ} (hv : v ≲ₛ R) :
    Narrow c p q (R*A) (v • f) :=
  of (h.veil.mono fun a => a.map (v • ·) (smul_zero _))
    fun t => (h.band t).const_smul (by fgrow [hv])

theorem diff (h : Narrow c p q A f) (hp : High p) (hq : Scale q) :
    Ev (Differentiable ℝ (Function.uncurry f)) := by
  have hn := hq.pos.mono ne_of_gt
  refine ev_forall.mpr fun x => ?_
  exact ((h.good x.1 x.2).cd hn (hp.pos.mono ne_of_gt) hn 1).mono
    fun h => h.differentiableAt (by simp)

end Narrow

/-- Base context for rough estimates. -/
structure Base (c : Hy Chart) (p : Hy ℝ) : Prop where
  valid : Chart.Valid c
  high : High p

variable [Later]

namespace Base

def soft (h : Base c p) (hq : Scale q) (hq' : q ≲ₛ p) (z : Hy Phase) : Spot where
  b := subpow
  z := z
  c := c
  p := p
  q := q
  r := q
  qlo := hq.lower
  sep := hq'
  nD := h.valid.dPos.mono ne_of_gt
  time := by fgrow [h.valid.dSub]

def slow (h : Base c p) (z : Hy Phase) : Spot :=
  h.soft .one h.high.lower z

end Base

namespace Narrow

variable [FiniteDimensional ℝ E] {f : Hy (Sym E)}

omit [FiniteDimensional ℝ E] in
theorem slow (b : Base c p) (h : Narrow c p 1 A f) (z : Hy Phase) :
    Size (b.slow z) A f := h.good _ _

theorem ey (b : Base c p) (h : Narrow c p 1 A f) (i : Ix) :
    Narrow c p 1 A (sd (ey i) f) :=
  make b.valid b.high (h.veil.mono fun h => h.sd _) fun t z _ =>
    ((h.slow b (t,z)).ey_cost (B := 1) (.refl _) (.refl _) i).mono (by fgrow [])

protected theorem Dξ (b : Base c p) (h : Narrow c p 1 A f) (i : Fin 3) :
    Narrow c p 1 A (Dξ p i f) :=
  make b.valid b.high (h.veil.mono fun h => (h.sd _).map (p • ·) (smul_zero _))
    fun t z _ => (h.slow b (t,z)).Dξ i

end Narrow

end

/-! ## Marks -/

section
open SmoothBranching.Extensions

def coord : Phase →L[ℝ] T :=
  (txCLE 3).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ..).prod
      ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)))

def cell (p : ℝ) (u : Mark) (w : Tensor) : T → ℝ :=
  fun y => hpds p⁻¹ u.1 w y u.2

def speck (p : ℝ) (u : Mark) (w : Tensor) : Sym ℝ :=
  fun t z => cell p u w (coord (t,z))

def nextMark (i : Ix) (u : Mark) : Mark := (i :: u.1, u.2)

variable (p : ℝ) (u : Mark) {w : Tensor}

theorem cell_diff (hw : ContDiff ℝ (u.1.length+1 : ℕ) w) :
    Differentiable ℝ (cell p u w) := by
  rw [Nat.cast_succ] at hw
  have he : hpds p⁻¹ u.1 w = (p⁻¹^u.1.length) • pds u.1 w :=
    funext fun _ => hpds_eq _ _ (hw.of_le le_self_add).contDiffAt
  unfold cell
  rw [he]
  exact (ContinuousLinearMap.proj u.2).differentiable.comp
    (((hw.pds u.1 (m := 1) (add_comm ..).le).differentiable one_ne_zero).const_smul
      (p⁻¹ ^ u.1.length))

theorem cell_next (hw : Differentiable ℝ (cell p u w)) (i : Ix) (y : T) :
    cell p (nextMark i u) w y = p⁻¹ * pd i (cell p u w) y := by
  rw [show cell p (nextMark i u) w y = hdiff (p⁻¹ • Pi.single i 1) (cell p u w) y from
    (hdiff_map _ (hpds p⁻¹ u.1 w) y (LinearMap.proj u.2)).symm, hdiff_eq _ (hw y), map_smul]
  rfl

theorem speck_diff (hw : Differentiable ℝ (cell p u w)) :
    Differentiable ℝ (Function.uncurry (speck p u w)) :=
  hw.comp coord.differentiable

theorem speck_der (hw : Differentiable ℝ (cell p u w)) (v : Phase) (t : ℝ) (z : PS 3) :
    sd v (speck p u w) t z = fderiv ℝ (cell p u w) (coord (t,z)) (coord v) := by
  rw [sd_eq (speck_diff p u hw _)]
  exact DFunLike.congr_fun ((hw _).hasFDerivAt.comp _ coord.hasFDerivAt).fderiv v

theorem speck_next (hw : Differentiable ℝ (cell p u w)) (i : Ix) :
    speck p (nextMark i u) w = p⁻¹ • sd (ey i) (speck p u w) := by
  funext t z
  simp only [Pi.smul_apply, speck_der p u hw]
  rw [show coord (ey i) = Pi.single i 1 by rw [ey_split]; exact tx_sp (Pi.single i 1 : T)]
  exact cell_next p u hw i _

theorem speck_flat (hw : Differentiable ℝ (cell p u w)) (i : Fin 3) :
    sd (eξ i) (speck p u w) = 0 := by
  funext t z
  rw [speck_der p u hw, show coord (eξ i) = 0 from map_zero coord, map_zero]
  rfl

theorem speck_per (hw : TPer w) : Repeats (speck p u w) := by
  intro ξ y k
  change cell p u w (tx ((y+grid k) 0) (sp (y+grid k))) = cell p u w (tx (y 0) (sp y))
  rw [tx_sp, tx_sp]
  have he : (fun y => w (grid k + y)) = w :=
    funext fun y => by rw [add_comm]; exact hw _ _
  have d := hpds_affine p⁻¹ u.1 w (grid k) 1 y
  simp only [one_smul, one_mul, he] at d
  rw [add_comm]
  exact congrFun d.symm u.2

theorem speck_zero : speck p u 0 = 0 :=
  funext fun _ => funext fun _ => congrFun (hpds_map _ _ (0 : Tensor) _ 0) u.2

variable {a : Tensor → Sym E}

theorem draw_eq : draw p u a w = smu (speck p u w) (a w) := rfl

theorem draw_zero : draw p u a 0 = 0 := by
  rw [draw_eq, speck_zero]
  exact funext fun _ => funext fun _ => zero_smul _ _

variable (hw : Differentiable ℝ (cell p u w)) (ha : Differentiable ℝ (Function.uncurry (a w)))

include hw ha

theorem draw_diff : Differentiable ℝ (Function.uncurry (draw p u a w)) :=
  (speck_diff p u hw).smul ha

variable [FiniteDimensional ℝ E]

theorem draw_sd (v : Phase) :
    sd v (draw p u a w) =
      smu (speck p u w) (sd v (a w)) + smu (sd v (speck p u w)) (a w) := by
  funext t z
  simp only [smu, Pi.add_apply, sd_eq (draw_diff p u hw ha _), sd_eq (ha _),
    sd_eq (speck_diff p u hw _)]
  exact DFunLike.congr_fun (fderiv_fun_smul (speck_diff p u hw _) (ha _)) v

theorem draw_D (i : Ix) :
    p⁻¹ • sd (ey i) (draw p u a w) =
      draw p u (fun w => p⁻¹ • sd (ey i) (a w)) w + draw p (nextMark i u) a w := by
  rw [draw_sd p u hw ha, smul_add, draw_eq, draw_eq, speck_next p u hw]
  exact congrArg₂ _ (funext fun _ => funext fun _ => smul_comm ..)
    (funext fun _ => funext fun _ => (smul_assoc ..).symm)

theorem draw_Dξ (i : Fin 3) :
    Dξ p i (draw p u a w) = draw p u (fun w => Dξ p i (a w)) w := by
  rw [Dξ_apply, draw_sd p u hw ha, speck_flat p u hw, draw_eq]
  funext t z
  simp only [smu, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, zero_smul, add_zero, Dξ_apply]
  exact smul_comm ..

end

/-! ## Generated symbols -/

section

variable [Freq] {c : Hy Chart} {p A B : Hy ℝ} {u v : Hy (Tensor → Sym E)}

namespace Generated

theorem of (h : Made c p A (@u)) : Generated c p A (@u) :=
  ⟨@u, 0, h, .of_forall (fun _ _ _ => rfl)⟩

theorem start {a : Hy (Sym E)} (h : Narrow c p 1 A a) :
    Generated c p A (fun _ => a) :=
  of (.start _ h)

theorem zero : Generated c p A (0 : Hy (Tensor → Sym E)) := start .zero

theorem draw' (h : Generated c p A (@u)) (m : Mark) :
    Generated c p A (draw p m u) := by
  obtain ⟨v,k,hv,e⟩ := h
  exact ⟨_, k, .draw m hv, e.mono fun h w hw hd =>
    congrArg (smu (speck p m w)) (h w hw hd)⟩

omit [Freq] in
private theorem down {k l : ℕ} {w : Tensor} (h : ContDiff ℝ k w) (le : l ≤ k) :
    ContDiff ℝ l w := h.of_le (by exact_mod_cast le)

theorem add (h : Generated c p A (@u)) (g : Generated c p A (@v)) :
    Generated c p A (u+v) := by
  obtain ⟨a,k,ha,e⟩ := h
  obtain ⟨b,l,hb,f⟩ := g
  exact ⟨_, max k l, ha.add hb, (e.and f).mono fun ⟨e,f⟩ w hw hd =>
    congrArg₂ (·+·) (e w hw (down hd (le_max_left ..))) (f w hw (down hd (le_max_right ..)))⟩

theorem agrees {k : ℕ} (h : Generated c p A (@u)) (he : Ev (Agrees k v u)) :
    Generated c p A (@v) := by
  obtain ⟨a,l,ha,f⟩ := h
  exact ⟨_, max k l, ha, (he.and f).mono fun ⟨e,f⟩ w hw hd =>
    (e w hw (down hd (le_max_left ..))).trans (f w hw (down hd (le_max_right ..)))⟩

theorem eq (h : Generated c p A (@u)) (he : ∀ [UIdx] w, v w = u w) :
    Generated c p A (@v) :=
  h.agrees (k := 0) (.of_forall fun w _ _ => he w)

/-- Transport a recipe by an operator linear on symbols at each insertion. -/
theorem through (L : Hy (Tensor → Sym E → Sym F))
    (addL : ∀ [UIdx] w x y, L w (x+y) = L w x + L w y)
    (h : Generated c p A (@u))
    (startL : ∀ a : Hy (Sym E), Narrow c p 1 A a → Generated c p B (fun w => L w a))
    (drawL : ∀ (v : Hy (Tensor → Sym E)) (m : Mark), Made c p A (@v) →
      Generated c p B (fun w => L w (v w)) →
      Generated c p B (fun w => L w (draw p m v w))) :
    Generated c p B (fun w => L w (u w)) := by
  obtain ⟨a,k,ha,e⟩ := h
  refine agrees (u := fun w => L w (a w)) (k := k) ?_
    (e.mono fun e w hw hd => congrArg (L w) (e w hw hd))
  clear e
  induction ha with
  | start a h => exact startL a h
  | add _ _ ih jh => exact (ih.add jh).eq (fun _ => addL ..)
  | draw m h ih => exact drawL _ m h ih

theorem localMap (L : Hy (Tensor → Sym (E →ₗ[ℝ] F)))
    (h : Generated c p A (@u))
    (k : ∀ a : Hy (Sym E), Narrow c p 1 A a →
      Generated c p B (fun w t z => L w t z (a t z))) :
    Generated c p B (fun w t z => L w t z (u w t z)) := by
  refine through (fun w a t z => L w t z (a t z))
    (fun w _ _ => funext fun t => funext fun z => map_add (L w t z) ..) h k ?_
  exact fun _ m _ ih => (ih.draw' m).eq
    (fun w => funext fun t => funext fun z => map_smul (L w t z) ..)

theorem mono (h : Generated c p A (@u)) (he : A ≲ₛ B) : Generated c p B (@u) :=
  h.localMap (fun _ _ _ => LinearMap.id) (fun _ h => start (h.mono he))

theorem map (L : E →L[ℝ] F) (h : Generated c p A (@u)) :
    Generated c p A (fun w => sMap L (u w)) :=
  h.localMap (fun _ _ _ => L.toLinearMap) (fun _ h => start (h.map L))

theorem scale {x : Hy ℝ} (h : Generated c p A (@u)) (hx : x ≲ₛ B) :
    Generated c p (B*A) (fun w => x • u w) :=
  h.through (fun _ a => x • a) (fun _ _ _ => smul_add ..) (fun _ h => start (h.scale hx))
    (fun _ m _ ih => (ih.draw' m).eq (fun _ => funext fun _ => funext fun _ => smul_comm x ..))

theorem bil (L : E →L[ℝ] F →L[ℝ] G) {v : Hy (Tensor → Sym F)}
    (h : Generated c p A (@u)) (g : Generated c p B (@v)) :
    Generated c p (A*B) (fun w t z => L (u w t z) (v w t z)) :=
  h.localMap (fun w t z => (L.flip (v w t z)).toLinearMap) (fun a ha =>
    g.localMap (fun _ t z => (L (a t z)).toLinearMap) fun _ hb => start (ha.bil L hb))

private theorem smooth (hp : High p) (h : Made c p A (@u)) :
    ∃ k : ℕ, Ev (∀ w, ContDiff ℝ k w → Differentiable ℝ (Function.uncurry (u w))) := by
  induction h with
  | start a h => exact ⟨0, (h.diff hp .one).mono fun h _ _ => h⟩
  | add _ _ ih jh =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := jh
    exact ⟨max k l, (hk.and hl).mono fun ⟨a,b⟩ w hd =>
      (a w (down hd (le_max_left ..))).add (b w (down hd (le_max_right ..)))⟩
  | draw m _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨max k (m.1.length+1), hk.mono fun h w hd =>
      draw_diff p m (cell_diff _ _ (down hd (le_max_right ..))) (h w (down hd (le_max_left ..)))⟩

variable [Later] [FiniteDimensional ℝ E]

theorem spatial (b : Base c p) (h : Generated c p A (@u)) (i : Ix) :
    Generated c p A (fun w => p⁻¹ • sd (ey i) (u w)) := by
  refine h.through (fun _ a => p⁻¹ • sd (ey i) a)
    (fun _ _ _ => by rw [map_add, smul_add]) ?_ ?_
  · exact fun _ ha => start (((ha.ey b i).scale (.refl p⁻¹)).mono (by fgrow [b.high.lower]))
  · intro v m hv ih
    obtain ⟨k,hk⟩ := smooth b.high hv
    exact ((ih.draw' m).add ((of hv).draw' (nextMark i m))).agrees (k := max k (m.1.length+1))
      (hk.mono fun h w _ hd => draw_D p m (cell_diff _ _ (down hd (le_max_right ..)))
        (h w (down hd (le_max_left ..))) i)

protected theorem Dξ (b : Base c p) (h : Generated c p A (@u)) (i : Fin 3) :
    Generated c p A (fun w => Dξ p i (u w)) := by
  refine h.through (fun _ => Dξ p i) (fun _ _ _ => map_add ..)
    (fun _ ha => start (ha.Dξ b i)) ?_
  intro v m hv ih
  obtain ⟨k,hk⟩ := smooth b.high hv
  exact (ih.draw' m).agrees (k := max k (m.1.length+1))
    (hk.mono fun h w _ hd => draw_Dξ p m (cell_diff _ _ (down hd (le_max_right ..)))
      (h w (down hd (le_max_left ..))) i)

end Generated

end

/-! ## Fine perturbations -/

section

variable [Freq] {c : Hy Chart} {p q A R : Hy ℝ} {u : Hy (Tensor → Sym E)} {w : Hy Tensor}

namespace Fine

theorem cd (h : Fine p q R w) (k : ℕ) : Ev (ContDiff ℝ k w) :=
  h.nice.cd (h.scale.pos.mono ne_of_gt) k

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem agrees {k : ℕ} {v : Hy (Tensor → Sym E)}
    (h : Fine p q R w) (e : Ev (Agrees k u v)) : Ev (u w = v w) := by
  filter_upwards [h.per, h.cd k, e] with _ hw hd e using e w hw hd

theorem cellD (h : Fine p q R w) (s : Mark) : Ev (Differentiable ℝ (cell p s w)) :=
  (h.cd _).mono (cell_diff p s)

theorem sep (h : Fine p q R w) : q ≲ₛ p := by fgrow [h.gap]

theorem lo (h : Fine p q R w) : R ≲ₛ 1 := by fgrow [h.sep, h.scale.lower, h.small]

variable [Later]

def spot (b : Base c p) (h : Fine p q R w) (z : Hy Phase) : Spot :=
  b.soft h.scale h.sep z

variable (b : Base c p) (h : Fine p q R w) (z : Hy Phase)

theorem embed {f : Hy (T → E)} (hf : NiceAt subpow q A f (coord z)) :
    Size (h.spot b z) A (fun t a => f (tx t a.1)) := by
  change TGoodAt subpow q p q A _ z.1 z.2.1 z.2.2
  have hj : AllJetAt subpow 1 (fun v => coord v) 0 := (AllJetAt.id (.const _)).map coord
  refine (hj.comp_left (hf.jet.congr_point (.of_forall (by simp)))).congr
    (.of_forall (.of_forall fun v => ?_))
  simp only [tx_add, tx_smul]
  rfl

theorem der [FiniteDimensional ℝ E] {a : Hy (Sym E)}
    (ha : Size (h.spot b z) A a) (i : Ix) :
    Size (h.spot b z) (A*q) (sd (ey i) a) :=
  ha.ey_cost (.refl q) (.refl q) i

theorem more {s : Mark} (hs : Size (h.spot b z) A (speck p s w)) (i : Ix) :
    Size (h.spot b z) A (speck p (nextMark i s) w) :=
  (((h.der b z hs i).smul (v := p⁻¹) (B := p⁻¹) (by fgrow [])).mono
    (show _ ≲ₛ A by fgrow [h.sep])).congr
    (.of_ev ((h.cellD s).mono fun h => speck_next p s h i))

theorem mark (s : Mark) : Size (h.spot b z) R (speck p s w) := by
  obtain ⟨s,j⟩ := s
  induction s with
  | nil => exact (h.embed b z (h.nice _)).map (ContinuousLinearMap.proj j)
  | cons _ _ ih => exact h.more b z ih _

theorem size {a : Hy (Sym E)} (ha : Narrow c p q A a) :
    Size (h.spot b z) A a := ha.good z.1 z.2

theorem lift {a : Hy (Sym E)} (ha : Narrow c p 1 A a) :
    Size (h.spot b z) A a := h.size b z (ha.up b.high h.scale)

include b h in
theorem draw_eval (hu : Narrow c p q A (u w)) (s : Mark) :
    Narrow c p q (A*R) (draw p s u w) := by
  refine Narrow.make b.valid b.high ?_ (fun t z _ =>
    ((h.mark b (t,z) s).smu (h.size b (t,z) hu)).mono (by fgrow []))
  filter_upwards [h.per, hu.veil] with _ hw hu
  refine ⟨fun ξ => ((speck_per p s hw) ξ).map₂ (hu.per ξ) (· • ·), fun t z hd =>
    hu.supp t z fun e => hd ?_⟩
  rw [draw, e, smul_zero]

end Fine

theorem Made.atZero (h : Made c p A (@u)) : Narrow c p 1 A (u 0) := by
  induction h with
  | start _ h => exact h
  | draw _ _ _ => exact .congr .zero (.of_forall (draw_zero ..))
  | add _ _ ih jh => exact ih.add jh

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Freq] in
theorem Agrees.zero {u v : Tensor → E} {k : ℕ} (h : Agrees k u v) : u 0 = v 0 :=
  h _ (fun _ _ => rfl) contDiff_const

theorem Generated.atZero (h : Generated c p A (@u)) : Narrow c p 1 A (u 0) := by
  obtain ⟨_,_,h,e⟩ := h
  exact h.atZero.congr (e.mono Agrees.zero)

variable [Later]

variable (b : Base c p) (hw : Fine p q R w)

include b hw

theorem Made.eval (h : Made c p A (@u)) : Narrow c p q A (u w) := by
  induction h with
  | start _ h => exact h.up b.high hw.scale
  | draw s h ih => exact (hw.draw_eval b ih s).mono (by fgrow [hw.lo])
  | add _ _ ih jh => exact ih.add jh

theorem Made.delta (h : Made c p A (@u)) : Narrow c p q (A*R) (u w - u 0) := by
  induction h with
  | start _ _ => exact .congr .zero (.of_forall (sub_self _))
  | draw s h _ =>
    exact (hw.draw_eval b (h.eval b hw) s).congr
      (.of_forall (by intro; simp only [draw_zero, sub_zero]))
  | add _ _ ih jh => exact (ih.add jh).congr (.of_forall (add_sub_add_comm ..))

theorem Generated.eval (h : Generated c p A (@u)) : Narrow c p q A (u w) := by
  obtain ⟨_,_,h,e⟩ := h
  exact (h.eval b hw).congr (hw.agrees e)

theorem Generated.delta (h : Generated c p A (@u)) : Narrow c p q (A*R) (u w - u 0) := by
  obtain ⟨_,_,h,e⟩ := h
  exact (h.delta b hw).congr (((hw.agrees e).and e).mono fun ⟨a,b⟩ => congrArg₂ _ a b.zero)

end

/-! ## Test probes -/

section

def probe (p : ℝ) (j : SymIx) : Tensor := fun _ => p⁻¹ • Pi.single j 1

def sample (p : ℝ) (u : Tensor → Sym E) (j : SymIx) : Sym E :=
  p • (u (probe p j) - u 0)

def leading (p : ℝ) (w : Tensor) (f : SymIx → Sym E) : Sym E :=
  ∑ j, smu (speck p ([], j) w) (f j)

def rest (p : ℝ) (u : Tensor → Sym E) (w : Tensor) : Sym E :=
  (u w - u 0) - leading p w (sample p u)

variable (p : ℝ)

theorem probe_high (i : Ix) (l : List Ix) (j k : SymIx) :
    speck p (i::l,j) (probe p k) = 0 := by
  suffices hpds p⁻¹ (i::l) (probe p k) = 0 by
    funext t z
    unfold speck cell
    simp only [this]
    rfl
  induction l generalizing i with
  | nil =>
    funext y
    simp only [hpds]
    unfold probe
    rw [hdiff_eq _ (differentiableAt_const _), fderiv_const_apply]
    rfl
  | cons a l ih =>
    rw [hpds, ih]
    exact funext fun _ => (hdiff_map _ (0 : Tensor) _ 0)

theorem smu_zero (x : Sym ℝ) : smu x (0 : Sym E) = 0 :=
  funext fun _ => funext fun _ => smul_zero _

theorem zero_smu (f : Sym E) : smu 0 f = 0 :=
  funext fun _ => funext fun _ => zero_smul _ _

theorem smu_add (x : Sym ℝ) (f g : Sym E) : smu x (f+g) = smu x f + smu x g :=
  funext fun _ => funext fun _ => smul_add ..

variable (w : Tensor) (u v : Tensor → Sym E)

theorem rest_high (i : Ix) (l : List Ix) (j : SymIx) :
    rest p (draw p (i::l,j) u) w = draw p (i::l,j) u w := by
  unfold rest leading
  simp only [sample, draw_zero, sub_zero]
  simp only [draw_eq, probe_high, zero_smu, smul_zero, smu_zero, Finset.sum_const_zero, sub_zero]

theorem rest_low (hp : p ≠ 0) (j : SymIx) :
    rest p (draw p ([],j) u) w = smu (speck p ([],j) w) (u w - u (probe p j)) := by
  have hh (k : SymIx) :
      sample p (draw p ([],j) u) k = if k = j then u (probe p j) else 0 := by
    rw [sample, draw_zero, sub_zero]
    funext t z
    rw [Pi.smul_apply, Pi.smul_apply, draw]
    simp only [hpds, probe, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split
    · subst k
      rw [ite_eq_left rfl, mul_one, smul_smul, mul_inv_cancel₀ hp, one_smul]
    · rename_i he
      rw [mul_zero, zero_smul, smul_zero, ite_eq_right (Ne.symm he)]
      rfl
  rw [rest, draw_zero, sub_zero, leading, Finset.sum_eq_single j, hh, ite_eq_left rfl]
  · exact funext fun _ => funext fun _ => (smul_sub ..).symm
  · intro k _ hk
    rw [hh, ite_eq_right hk, smu_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

theorem rest_add : rest p (u+v) w = rest p u w + rest p v w := by
  have e (j : SymIx) : sample p (u+v) j = sample p u j + sample p v j := by
    unfold sample
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, smul_add]
  unfold rest leading
  simp only [e, smu_add, Finset.sum_add_distrib, Pi.add_apply]
  rw [add_sub_add_comm, add_sub_add_comm]

theorem rest_const (a : Sym E) : rest p (fun _ => a) w = 0 := by
  unfold rest leading
  simp only [sample, sub_self, smul_zero, smu_zero, Finset.sum_const_zero]

end

/-! ## Pulse estimates -/

section

variable [Freq] {c : Hy Chart} {p q R m A : Hy ℝ} {z : Hy Phase} {w : Hy Tensor}

structure Beat (q R m : Hy ℝ) (z : Hy Phase) (w : Hy Tensor) : Prop where
  lo : 1 ≲ₛ m
  cost (i : Ix) : NiceAt subpow q (R*m) (pd i w) (coord z)

theorem Fine.probe (hp : High p) (j : SymIx) :
    Fine p 1 p⁻¹ (probe p j) := by
  refine ⟨.one, hp.large, hp.tame.inv, .refl _, Nice.const ?_, .of_forall (fun _ _ => rfl)⟩
  change ‖p⁻¹ • (Pi.single j 1 : Ten ℝ)‖ ≲ₛ p⁻¹
  simp only [norm_smul]
  fgrow []

omit [Freq] in
theorem Agrees.sample {u v : Tensor → Sym E} {k : ℕ} (h : Agrees k u v) (p : ℝ) :
    sample p u = sample p v := by
  funext j
  rw [Wave.sample, Wave.sample, h.zero, h (probe p j) (fun _ _ => rfl) contDiff_const]

variable [Later] (b : Base c p) (hw : Fine p q R w) (hm : Beat q R m z w)
  {u : Hy (Tensor → Sym E)}

include b

theorem Generated.guts (h : Generated c p A (@u)) (j : SymIx) :
    Narrow c p 1 A (sample p u j) :=
  ((h.delta b (.probe b.high j)).scale (.refl p)).mono (by fgrow [])

include hw hm

theorem Beat.low (i : Ix) (j : SymIx) :
    Size (hw.spot b z) (R*m) (sd (ey i) (speck p ([],j) w)) := by
  refine ((hw.embed b z (hm.cost i)).map (ContinuousLinearMap.proj j)).congr (.of_ev ?_)
  filter_upwards [hw.cd 1, hw.cellD ([],j)] with _ hd hc
  funext t a
  rw [speck_der _ _ hc, ey_split]
  have he := ((ContinuousLinearMap.proj j).hasFDerivAt.comp (coord (t,a))
    (hd.differentiable (by simp) _).hasFDerivAt).fderiv
  rw [show coord (((Pi.single i 1 : T) 0), sp (Pi.single i 1), 0) = Pi.single i 1 from
     tx_sp (Pi.single i 1 : T)]
  exact DFunLike.congr_fun he (Pi.single i 1)

theorem Beat.high (i : Ix) (l : List Ix) (j : SymIx) :
    Size (hw.spot b z) (p⁻¹ * (R*m)) (speck p (i::l,j) w) := by
  induction l generalizing i with
  | nil =>
    refine Size.mono ?_ (show R*m*p⁻¹ ≲ₛ p⁻¹*(R*m) by fgrow [])
    exact ((hm.low b hw i j).smul (v := p⁻¹) (B := p⁻¹) (by fgrow [])).congr
      (.of_ev ((hw.cellD ([],j)).mono fun h => speck_next p _ h i))
  | cons i' l ih => exact hw.more b z (ih i') i

theorem Made.tail (h : Made c p A (@u)) :
    Size (hw.spot b z) (p⁻¹ * (R*m) * A) (rest p u w) := by
  induction h with
  | start _ _ => exact .eq .zero (rest_const ..)
  | add _ _ ih jh => exact (ih.add jh).eq (rest_add ..)
  | @draw u s h _ =>
    obtain ⟨_|⟨i,l⟩,j⟩ := s
    · have hj := hw.lift b z (h.delta b (.probe b.high j))
      have ha := hw.size b z (h.delta b hw)
      have hd : Size (hw.spot b z) (A*p⁻¹) (u w - u (probe p j)) :=
        ((ha.mono (show _ ≲ₛ A*p⁻¹ by fgrow [hw.small])).sub hj).eq (by simp)
      exact (((hw.mark b z ([],j)).smu hd).mono (show _ ≲ₛ p⁻¹ * (R*m) * A by fgrow [hm.lo])).congr
        (.of_ev (b.high.pos.mono fun hp => rest_low p w u hp.ne' j))
    · exact ((hm.high b hw i l j).smu (hw.size b z (h.eval b hw))).eq (rest_high ..)

theorem Generated.tail (h : Generated c p A (@u)) :
    Size (hw.spot b z) (p⁻¹ * (R*m) * A) (rest p u w) := by
  obtain ⟨_,_,h,e⟩ := h
  refine (h.tail b hw hm).congr (.of_ev ?_)
  filter_upwards [e, hw.agrees e] with _ e hw
  rw [rest, rest, e.sample, e.zero, hw]

theorem Generated.by_test (h : Generated c p A (@u))
    (test : ∀ j, Size (hw.spot b z) (p⁻¹*A) (sample p u j)) :
    Size (hw.spot b z) (p⁻¹ * (R*m) * A) (u w - u 0) := by
  have hl : Size (hw.spot b z) (R*(p⁻¹*A)) (leading p w (sample p u)) :=
    .sum (fun j _ => (hw.mark b z _).smu (test j))
  exact ((h.tail b hw hm).add (hl.mono (show _ ≲ₛ _ by fgrow [hm.lo]))).eq
    (by intro; simp only [rest, sub_add_cancel])

variable [FiniteDimensional ℝ E]

theorem Beat.leading {f : Hy (Sym E)} (hf : Narrow c p 1 A f) (i : Ix) (j : SymIx) :
    Size (hw.spot b z) (A*(R*m)) (sd (ey i) (smu (speck p ([],j) w) f)) := by
  have h1 := (hw.mark b z ([],j)).smu (hw.lift b z (hf.ey b i))
  have h2 := (hm.low b hw i j).smu (hw.lift b z hf)
  refine ((h1.mono (show _ ≲ₛ A*(R*m) by fgrow [hm.lo])).add
    (h2.mono (by fgrow []))).congr (.of_ev ?_)
  filter_upwards [hw.cellD ([],j), hf.diff b.high .one] with _ hw hf
  exact draw_sd p ([],j) (a := fun _ => f) hw hf (ey i)

theorem Generated.pulse (h : Generated c p A (@u)) (i : Ix) :
    Size (hw.spot b z) (A*(R*m)) (yd i (u w - u 0)) := by
  have hl : Size (hw.spot b z) (A*(R*m)) (sd (ey i) (leading p w (sample p u))) := by
    simp only [leading, map_sum]
    exact .sum fun j _ => hm.leading b hw (h.guts b j) i j
  refine (((hw.der b z (h.tail b hw hm) i).mono (show _ ≲ₛ A*(R*m) by fgrow [hw.sep])).add
    hl).congr (.of_ev ?_)
  filter_upwards [(h.delta b hw).diff b.high hw.scale] with _ hd
  rw [← map_add, rest, sub_add_cancel]
  exact funext fun _ => funext fun _ => (sd_yd (hd _) i).symm

end

/-! ## Envelope from probe tests -/

section

def quarter : CM SymIx SymIx →L[ℝ] CM SymIx SymIx :=
  Complex.I • ContinuousLinearMap.id _ _

def packet (c : Chart) (p : ℝ) (u : Tensor → Gen) (v : Tensor → Synth) : Frame where
  F w := actual c p (u w)
  J w := sMap paint (v w)

variable [Freq] [Later] {c : Hy Chart} {p q R m : Hy ℝ}
  {u : Hy (Tensor → Gen)} {v : Hy (Tensor → Synth)}

theorem Generated.actual (b : Base c p) (h : Generated c p 1 (@u)) :
    Generated c p p (fun w => actual c p (u w)) :=
  ((h.map quarter).scale (x := c.D*p) (show _ ≲ₛ p by fgrow [b.valid.dSub])).mono (by fgrow [])

/-- Core envelope hypothesis: harmonization at zero and at probes. -/
structure Tested (b : Base c p) (u : Hy (Tensor → Gen)) : Prop where
  zero (z : Hy Phase) : ‖z.2.2‖ ≐ₛ p → ∃ h : Hy (Sym ℝ), Harmonized (b.slow z) h (u 0)
  probes (z : Hy Phase) : ‖z.2.2‖ ≐ₛ p →
    ∀ j, ∃ h : Hy (Sym ℝ), Harmonized (b.slow z) h (u (probe p j))

namespace Tested

variable {b : Base c p} (ht : Tested b (@u)) (h : Generated c p 1 (@u))

include ht h

theorem gut (j : SymIx) :
    Narrow c p 1 (p⁻¹*1) (sample p (fun w => sMap sk (u w)) j) := by
  refine .make b.valid b.high ((h.map sk).guts b j).veil ?_
  intro t a ha
  let z : Hy Phase := (t,a)
  obtain ⟨_,h0⟩ := ht.zero z ha
  obtain ⟨_,hj⟩ := ht.probes z ha j
  have he := (h.delta b (.probe b.high j)).slow b z
  have hk := (hj.sub h0).test (he.mono (show _ ≲ₛ 1/p by fgrow []))
  exact ((hk.smul (v := p) (B := p) (by fgrow [])).mono
    (show (1/p)^2*p ≲ₛ p⁻¹ * 1 by fgrow [])).eq (by intro; simp only [sample, map_sub])

variable {z : Hy Phase} {w : Hy Tensor}

theorem better (hw : Fine p q R w) (hm : Beat q R m z w) :
    Size (hw.spot b z) (R*m)
      (sMap skPlus (actual c p (u w) - actual c p (u 0))) := by
  simp only [← actual_sub, skPlus_actual, map_sub]
  exact ((h.map sk).by_test b hw hm fun j => hw.lift b z (ht.gut h j)).actual.mono
    (show p⁻¹*(R*m)*1*(c.D*p) ≲ₛ R*m by fgrow [b.valid.dSub])

end Tested

theorem Response.frame (b : Base c p) (f : Hy Frame)
    (gf : Generated c p p f.F) (gj : Generated c p 1 f.J)
    {w : Hy Tensor} (hw : Fine p q R w)
    (skew : ∀ (z : Hy Phase) (m : Hy ℝ), Beat q R m z w →
      Size (hw.spot b z) (R*m) (sMap skPlus (f.F w - f.F 0))) :
    Response c p q R w f := by
  refine ⟨gf.eval b hw, gj.eval b hw, gf.delta b hw, (gj.delta b hw).mono (by fgrow []), ?_⟩
  intro t x m hm he ξ
  have hp : Beat q R m (t,x,ξ) w := ⟨hm,he⟩
  exact ⟨fun i => gf.pulse b hw hp i, fun i => (gj.pulse b hw hp i).mono (by fgrow []), skew _ _ hp⟩

theorem Tested.response {b : Base c p} (ht : Tested b (@u)) (h : Generated c p 1 (@u))
    (g : Generated c p 1 (@v)) {w : Hy Tensor} (hw : Fine p q R w) :
    Response c p q R w (packet c p u v) :=
  .frame b _ (h.actual b) (g.map paint) hw fun _ _ => ht.better h hw

end

/-! ## Smooth estimates from `Size` at reference frequencies -/

section

def dSlice (v : PS 3) (f : Sym E) : Sym E :=
  fun t z => fderiv ℝ (f t) z v

theorem Veil.slice {f : Sym E} {c : Chart} {p : ℝ} (hf : Veil c p f) (v : PS 3) :
    Veil c p (dSlice v f) := by
  constructor
  · intro ξ y k
    let a : PS 3 := (sp (grid k), 0)
    have e : (fun z => f (y 0 + grid k 0) (z+a)) = f (y 0) := by
      funext z
      change f _ (_, z.2+0) = _
      rw [add_zero]
      exact hf.per.jump k _ _
    have ha : (sp y, ξ) + a = (sp y + sp (grid k), ξ) := Prod.ext rfl (add_zero _)
    simp only [dSlice, Pi.add_apply, sp_add]
    rw [← ha, ← fderiv_comp_add_right, e]
  · intro t z
    refine not_imp_comm.mp fun h => ?_
    have he : f t =ᶠ[𝓝 z] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hf.germ t h)
    rw [dSlice, he.fderiv_eq, fderiv_zero]
    rfl

theorem Veil.div {c : Chart} {p : ℝ} {f : Sym ℝ} (hf : Veil c p f) :
    Veil c p (divξ f) := by
  unfold divξ
  simp only [ Fin.sum_univ_three]
  have h (i : Fin 3) : Veil c p (fun t z => px i (pξ i (f t)) z) :=
    (hf.slice (0, Pi.single i 1)).slice (Pi.single i 1, 0)
  exact ((h 0).add (h 1)).add (h 2)

theorem left_lower (F : Gen) (H : Sym ℝ) :
    (fun t z => F t z + (Complex.I * H t z) • 1) = F + Complex.I • scalar H := by
  funext t z
  rw [mul_smul, Complex.coe_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, scalar_apply]

theorem strip_zero : strip 0 = 0 := by
  ext
  simp [strip]

variable [Freq] [Later] {c : Hy Chart} {p : Hy ℝ}

def Base.focal (b : Base c p) (α : Budget) (z : Hy Phase) : Spot where
  b := α
  z := z
  c := c
  p := p
  q := 1
  r := c.D
  qlo := .refl _
  sep := by fgrow [b.high.large]
  nD := b.valid.dPos.mono ne_of_gt
  time := by fgrow []

/-- Through all budgets between `α` and subpower. -/
def Focused (b : Base c p) (α : Budget) (P : Spot → Prop) : Prop :=
  ∀ (β : Budget) (z : Hy Phase), α ≤ β → β ≤ subpow → ‖z.2.2‖ ≐[β] p → P (b.focal β z)

variable {b : Base c p} {α : Budget}

theorem Focused.clean {f : Hy (Sym E)} {A : Hy ℝ}
    (h : Focused b α (fun s => Size s A f))
    (ha : α ≤ subpow) (hv : Ev (Veil c p f)) : Clean c p α A f := by
  refine ⟨.make b.valid b.high hv ?_, fun t x ξ he => h α (t,x,ξ) le_rfl ha he⟩
  intro t z he
  have hd := h subpow (t,z) ha le_rfl he
  exact TGoodAt.rescale (q := 1) hd (b.valid.dPos.mono ne_of_gt) (b.high.pos.mono ne_of_gt)
    (.of_forall one_ne_zero) b.valid.dSub.1 (.refl _) (.refl _)

theorem Focused.get {P : Spot → Prop} {f : Hy (Sym E)} {A : Hy ℝ}
    (h : Focused b α P) (ha : α ≤ subpow) (hv : Ev (Veil c p f))
    (mp : ∀ β z, P (b.focal β z) → Size (b.focal β z) A f) :
    Clean c p α A f :=
  clean (b := b) (fun _ _ i j e => mp _ _ (h _ _ i j e)) ha hv

theorem Focused.bright {v : Hy (Sym (Lift ℝ))} {j : Hy Synth}
    (h : Focused b α (fun s => CastSize s v j))
    (ha : α ≤ subpow) (hv : Ev (Veil c p v)) (hj : Ev (Veil c p j)) :
    Bright c p α v j := by
  refine ⟨h.get ha hv (fun _ _ => CastSize.prin), h.get ha hj (fun _ _ => CastSize.full),
    h.get ha ?_ (fun _ _ => CastSize.lower), h.get ha ?_ (fun _ _ => CastSize.re),
    h.get ha ?_ (fun _ _ => CastSize.im)⟩
  · exact (hv.and hj).mono fun ⟨a,b⟩ => b.sub (a.map _ oscillate_zero)
  · exact (hv.and hj).mono fun ⟨a,b⟩ =>
      ((b.map strip strip_zero).map real (map_zero _)).sub a
  · exact hj.mono fun b => (b.map strip strip_zero).map imag (map_zero _)

theorem Focused.left {H : Hy (Sym ℝ)} {f : Hy Gen}
    (h : Focused b α (fun s => LeftSize s H f))
    (ha : α ≤ subpow) (hv : Ev (Veil c p H)) (hf : Ev (Veil c p f)) :
    Left c p α H f := by
  refine ⟨h.get ha hv (fun _ _ => LeftSize.ham), h.get ha hf (fun _ _ => LeftSize.full), ?_,
    h.get ha (hf.mono (Veil.map real (map_zero _))) (fun _ _ => LeftSize.re),
    h.get ha ?_ (fun _ _ => LeftSize.sym), h.get ha ?_ (fun _ _ => LeftSize.im)⟩
  · exact Eq.mpr (congrArg (Clean c p α c.D) (funext fun [_] => left_lower f H)) <|
      h.get ha ((hv.and hf).mono fun ⟨a,b⟩ =>
        b.add ((a.map scalarL (map_zero _)).map (Complex.I • ·) (smul_zero _)))
        (fun _ _ => LeftSize.lower)
  · exact (hv.and hf).mono fun ⟨a,b⟩ =>
      ((b.add (b.map tr (map_zero _))).map real (map_zero _)).add
        (a.div.map idMat (map_zero _))
  · exact (hv.and hf).mono fun ⟨a,b⟩ =>
      (b.map imag (map_zero _)).add (a.map idMat (map_zero _))

end

/-! ## Negligible perturbations -/

section

variable [Freq]

/-- Jointly of moderate size and agreeing up to negligible error. -/
structure Twins {E : Type} [NormedAddCommGroup E] (x y : Hy E) : Prop where
  fst : ‖x‖ ≲[poly] 1
  near : Tiny (dist x y)

section
omit [NormedSpace ℝ E]

omit [Freq] in
theorem plusBound (x y : Hy E) : ‖x+y‖ ≲ ‖x‖ + ‖y‖ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))

namespace Twins

variable {x y z : Hy E}

theorem refl (h : ‖x‖ ≲[poly] 1) : Twins x x :=
  ⟨h, .of_zero (.of_forall (dist_self _))⟩

theorem std (a : E) : Twins (fun [_] => a) a := refl (.const _)

theorem diff (h : Twins x y) : Tiny ‖x-y‖ := by simpa only [dist_eq_norm] using h.near

theorem snd (h : Twins x y) : ‖y‖ ≲[poly] 1 := by
  have : ‖x+(y-x)‖ ≲[poly] 1 := by
    have hm : Tiny ‖y-x‖ := h.diff.of_eq (.of_forall (norm_sub_rev ..))
    fgrow [h.fst, hm, plusBound x (y-x)]
  simpa using this

theorem symm (h : Twins x y) : Twins y x :=
  ⟨h.snd, h.near.of_eq (.of_forall (dist_comm ..))⟩

theorem add {w : Hy E} (h : Twins x y) (g : Twins z w) :
    Twins (x+z) (y+w) := by
  refine ⟨by fgrow [h.fst, g.fst, plusBound x z], ?_⟩
  simp only [dist_eq_norm, add_sub_add_comm]
  fgrow [h.diff, g.diff, plusBound (x-y) (z-w)]

theorem trans (h : Twins x y) (g : Twins y z) : Twins x z := by
  refine ⟨h.fst, ?_⟩
  have d : Tiny ‖(x-y)+(y-z)‖ := by fgrow [h.diff, g.diff, plusBound (x-y) (y-z)]
  simpa only [dist_eq_norm, sub_add_sub_cancel] using d

theorem congr {x' y' : Hy E} (h : Twins x y) (e : Ev (x' = x)) (f : Ev (y' = y)) :
    Twins x' y' := by
  have hx : Ev (‖x'‖ = ‖x‖) := e.mono (congrArg _)
  exact ⟨by fgrow [hx, h.fst], h.near.of_eq ((e.and f).mono fun ⟨a,b⟩ => by rw [a,b])⟩

end Twins
end

omit [Freq] in
theorem evalBound (L : Hy (E →L[ℝ] F)) (x : Hy E) : ‖L x‖ ≲ ‖L‖ * ‖x‖ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _))

namespace Twins

variable {x y : Hy E}

theorem eval {L R : Hy (E →L[ℝ] F)} (g : Twins L R) (h : Twins x y) :
    Twins (L x) (R y) := by
  refine ⟨by fgrow [evalBound L x, g.fst, h.fst], ?_⟩
  have d : Tiny ‖(L-R) x + R (x-y)‖ := by
    fgrow [evalBound (L-R) x, evalBound R (x-y), g.diff, h.diff, g.snd, h.fst,
      plusBound ((L-R) x) (R (x-y))]
  simpa [dist_eq_norm] using d

theorem map (L : E →L[ℝ] F) (h : Twins x y) : Twins (L x) (L y) :=
  (std L).eval h

theorem bil {z w : Hy F} (L : E →L[ℝ] F →L[ℝ] G) (h : Twins x y) (g : Twins z w) :
    Twins (L x z) (L y w) := (h.map L).eval g

theorem smul {a b : Hy ℝ} (h : Twins a b) (g : Twins x y) :
    Twins (a • x) (b • y) := h.bil (ContinuousLinearMap.lsmul ℝ ℝ) g

end Twins

/-- Interpolation: negligible global differences can be differentiated. -/
theorem twinDer {f g : Hy (E → F)}
    (hf : ∀ x : Hy E, AllJetAt poly 1 f x)
    (hg : ∀ x : Hy E, AllJetAt poly 1 g x)
    (he : f ≋ g) (x : Hy E) : Twins (fderiv ℝ f x) (fderiv ℝ g x) := by
  obtain ⟨a,ha,hp,h⟩ := poly.uniform_little (fun _ => True) (fun y => ‖(f-g) y‖) (fun _ => 1)
    (fun y _ => (he.norm_sub y).little)
  have hd : Tiny ‖fderiv ℝ (f-g) x‖ := by
    simp only [← norm_iteratedFDeriv_one]
    refine iter_small_halo ha hp (fun y _ => (hf y).sub (hg y)) (fun y _ => ?_) 1
    simp only [abs_norm, abs_one, mul_one] at h
    exact .of_le (.of_forall (norm_nonneg _)) (h.mono fun h => h y trivial)
  refine ⟨(hf x).fderiv.val, hd.of_eq ?_⟩
  filter_upwards [(hf x 1).cd, (hg x 1).cd] with _ h g
  rw [dist_eq_norm, fderiv_sub (h.differentiableAt (by simp)) (g.differentiableAt (by simp))]

theorem allJet_of_tgood {n : ℕ} {a : Hy (ℝ → PS n → E)} {p q : Hy ℝ}
    {z : Hy (ℝ × PS n)} (hp : Scale p) (hq : Scale q)
    (h : TGoodAt subpow q p q 1 a z.1 z.2.1 z.2.2) :
    AllJetAt poly 1 (Function.uncurry a) z := by
  have h1 : TGoodAt poly 1 1 1 1 a z.1 z.2.1 z.2.2 :=
    (h.mono_budget subpow_le_poly).rescale (hq.pos.mono ne_of_gt) (hp.pos.mono ne_of_gt)
      (hq.pos.mono ne_of_gt) hq.tame.1 hp.tame.2 hq.tame.1
  apply NiceAt.one_iff.mp
  unfold NiceAt
  simpa only [Prod.mk.eta, dil_apply, inv_one, one_mul, one_smul] using h1.jet'

def Blur {E : Type} [NormedAddCommGroup E] (a g : Hy (Sym E)) : Prop :=
  ∀ (t : Hy ℝ) (z : Hy (PS 3)), Twins (a t z) (g t z)

namespace Blur

variable {a a' : Hy (Sym E)}

omit [NormedSpace ℝ E] in
theorem fuzz (h : Blur a a') (t : Hy ℝ) : a t ≋ a' t :=
  fun z => (h t z).near

omit [NormedSpace ℝ E] in
theorem add {b b' : Hy (Sym E)} (h : Blur a a') (g : Blur b b') : Blur (a+b) (a'+b') :=
  fun t z => (h t z).add (g t z)

theorem map (L : E →L[ℝ] F) (h : Blur a a') : Blur (sMap L a) (sMap L a') :=
  fun t z => (h t z).map L

theorem bil (L : E →L[ℝ] F →L[ℝ] G) {b b' : Hy (Sym F)} (h : Blur a a') (g : Blur b b') :
    Blur (fun t z => L (a t z) (b t z)) (fun t z => L (a' t z) (b' t z)) :=
  fun t z => (h t z).bil L (g t z)

theorem scale {r r' : Hy ℝ} (h : Blur a a') (hr : Twins r r') : Blur (r • a) (r' • a') :=
  fun t z => hr.smul (h t z)

protected theorem sd [FiniteDimensional ℝ E] (v : Phase) (h : Blur a a')
    (ha : ∀ x : Hy Phase, AllJetAt poly 1 (Function.uncurry a) x)
    (ha' : ∀ x : Hy Phase, AllJetAt poly 1 (Function.uncurry a') x) :
    Blur (sd v a) (sd v a') := by
  intro t z
  have d := twinDer ha ha' (fun x => h.fuzz x.1 x.2) (t,z)
  exact (d.eval (.std v)).congr
    ((ha (t,z) 1).cd.mono fun hd => sd_eq (hd.differentiableAt (by simp)) v)
    ((ha' (t,z) 1).cd.mono fun hd => sd_eq (hd.differentiableAt (by simp)) v)

end Blur

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
