module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.PressPillar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Calendar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Offset shifts for the station and the core

For the vacuum iteration of V.D12 we want to be able to change
the offset. We must still be able to bound the defect: the new term
is the model applied to the offset. But recall that we have the
oscillatory coefficient correction (V.D). Since we can pay an extra
derivative on the offset, we have direct estimates on this correction
and so need only check the model at one input.

Here we give the estimates, with some lemmas for the related analysis
of the core iteration as well. As elsewhere in the contraction solve
we take simultaneous size and difference bounds to handle the
Lipschitz estimates. We again use scaled norms and smooth companions
as for the defect.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Render.ModuleShortcut
open Cyl Set Filter

open scoped FastInstances.Normed Topology ContDiff
open Stat.D.Defect
open Matrix EAlg Render.Gravity

local notation "N" => Freq.N
local notation "G" => Ten ℝ
local notation "∇" => Fin 4 → Ten ℝ
local notation "det?" g:arg => det (mat g) ≠ 0
open WJ

namespace Alto

/-! ## A bilinear coefficient for the first derivatives -/

def top (g : G) : Hess G →L[ℝ] G :=
  (fderiv ℝ (ein 0) ((g,0),0)).comp (.inr ..)

def rotate (g : G) (v : ∇) : ∇ →L[ℝ] G :=
  (fderiv ℝ (ein 0) ((g,v),0)).comp
    ((ContinuousLinearMap.inl ..).comp (.inr ..))

def hum (g : G) : ∇ →L[ℝ] ∇ →L[ℝ] G := fderiv ℝ (rotate g) 0

attribute [irreducible] top rotate hum

private theorem cd {j : Jet2 G} (h : det? j.1.1) :
    ContDiffAt ℝ ∞ (fderiv ℝ (ein 0)) j :=
  (ein_cd (n := ∞) contDiffAt_const contDiffAt_id h).fderiv_right (by decide)

variable {g : G}

theorem top_cd (hg : det? g) : ContDiffAt ℝ ∞ top g := by
  unfold top
  apply ContDiffAt.clm_comp _ contDiffAt_const
  exact ContDiffAt.comp (f := fun x : G => ((x,0),0)) g (cd hg)
    ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)

theorem top_apply (hg : det? g) (w : Hess G) : top g w = prin g w := by
  rw [top]; exact fderiv_ein_hess 0 ((g,0),0) hg w

private theorem rotate_cd (hg : det? g) :
    ContDiffAt ℝ ∞ (Function.uncurry rotate) (g,0) := by
  unfold Function.uncurry rotate
  apply ContDiffAt.clm_comp _ contDiffAt_const
  exact ContDiffAt.comp (f := fun x : Jet1 G => (x,0)) (g,0) (cd hg)
    (contDiffAt_id.prodMk contDiffAt_const)

theorem hum_cd (hg : det? g) : ContDiffAt ℝ ∞ hum g := by
  unfold hum
  exact ContDiffAt.fderiv (f := rotate) (g := fun _ => 0)
    (rotate_cd hg) contDiffAt_const (by decide)

variable [Gravity.API]

private theorem rotate_apply (hg : det? g) (v u : ∇) :
    rotate g v u = -(∑ i, einB (g,v) i *ᵥ u i) := by
  unfold rotate
  change fderiv ℝ (ein 0) ((g,v),0) ((0,u),0) = _
  rw [Gravity.API.ein_expand (g := ((g,v),0)) hg]
  simp [prin]

-- As in the first-order coefficient bounds (compare `Pitch`'s nib_eq),
-- differentiate homogeneity.

theorem hum_eq (hg : det? g) (v : ∇) : hum g v = rotate g v := by
  have hd : ContDiffAt ℝ ∞ (rotate g) 0 :=
    ContDiffAt.comp (f := Prod.mk g) (g := Function.uncurry rotate)
      0 (rotate_cd hg) (contDiffAt_const.prodMk contDiffAt_id)
  have he (r : ℝ) : rotate g (r • v) = r • rotate g v := by
    refine ContinuousLinearMap.ext fun u => ?_
    have hh : einB (g,r • v) = r • einB (g,v) :=
      Gravity.API.einB_scale (g := (g,v)) r hg
    simp only [_root_.smul_apply, rotate_apply hg, hh, Pi.smul_apply,
      smul_mulVec, ← Finset.smul_sum, smul_neg]
  have h : HasDerivAt (fun r : ℝ => rotate g (r • v)) (hum g v) 0 := by
    unfold hum
    have hv : HasDerivAt (fun r : ℝ => r • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    exact (hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hv (zero_smul ..).symm
  simp only [he] at h
  exact h.unique (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (rotate g v))

theorem hum_apply (hg : det? g) (v u : ∇) :
    hum g v u = -(∑ i, einB (g,v) i *ᵥ u i) := by
  rw [hum_eq hg, rotate_apply hg]

theorem ein_stanza (hg : det? g) (v : ∇) (w : Hess G) :
    ein 0 ((g,v),w) = top g w + (2 : ℝ)⁻¹ • hum g v v := by
  let j : Jet2 G := ((g,v),0)
  have hv : HasDerivAt (fun r : ℝ => ((g,r • v),0) : ℝ → Jet2 G) ((0,v),0) 1 := by
    simpa using (((hasDerivAt_const _ g).prodMk
      ((hasDerivAt_id' (1 : ℝ)).smul_const v)).prodMk (hasDerivAt_const _ (0 : Hess G)))
  have h : HasDerivAt (fun r : ℝ => ein 0 ((g,r • v),0)) (hum g v v) 1 := by
    rw [hum_eq hg, rotate]
    exact (ein_diff (g := j) hg).hasFDerivAt.comp_hasDerivAt_of_eq
      1 hv (by simp [j])
  have he (r : ℝ) : ein 0 ((g,r • v),0) = r^2 • ein 0 j := by
    rw [← ein_scale_zero]
    simp [j, scaleJet2]
    rfl
  simp only [he] at h
  have hEq : hum g v v = (2 : ℝ) • ein 0 j :=
    h.unique (by simpa using (hasDerivAt_pow 2 (1 : ℝ)).smul_const (ein 0 j))
  rw [hEq, inv_smul_smul₀ (by norm_num), top_apply hg, add_comm,
    prin, ein_hess, sub_eq_add_neg]

theorem dFlat (hg : det? g) (j : Jet2 G) :
    fderiv ℝ (ein 0) ((g,0),0) j = top g j.2 := by
  have hb := Gravity.API.einB_scale (g := (g,0)) 0 hg
  have hc := Gravity.API.einC_scale (g := ((g,0),0)) 0 hg
  simp [scaleJet1, scaleJet2] at hb hc
  rw [top_apply hg, Gravity.API.ein_expand (g := ((g,0),0)) hg]
  simp [hb, hc]

end Alto

namespace Alto

/-! ## Some more operations on scaled estimates

Recall: a bath `b` specifies orders, roughness ratio and gap scale.
`Wash` controls a field and a smooth companion, with a gain (the
ratio) in Sobolev for their difference. `Dip` additionally measures
an increment (jump), with estimates scaled by the gap scale.
-/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k j : ℕ} {b : Bath} {A B e : Hy ℝ}

def deeper (b : Bath) : Bath := { b with
  k := b.k+1
  j := b.j+1
  enough := by have := b.enough; omega
  big := by omega
  high := Nat.succ_le_succ b.high }

variable [Freq]

section

variable {u v : Hy (V 4 → E)}

theorem lowerWash (h : Wash (k+1) (j+1) e A u v) : Wash k j e A u v :=
  ⟨h.actual.lower (by omega), h.base.lower (by omega), h.smooth.lower (by omega),
    h.err.lower (by omega)⟩

theorem zeroWash : Wash (E := E) k j e A 0 0 := .rough .zero .zero

theorem negWash (h : Wash k j e A u v) : Wash k j e A (-u) (-v) :=
  ⟨scC_evValid.neg h.actual, scC_evValid.neg h.base,
   scC_evValid.neg h.smooth,
   (twoG_evValid.neg h.err).congr (.of_forall (neg_sub' ..))⟩

end

section
variable {u v u' v' : Hy (Duo E)}

theorem shallower (h : Dip (deeper b) A u v) : Dip b A u v :=
  ⟨fun i => lowerWash (h.endpt i), lowerWash h.gap⟩

theorem negDip (h : Dip b A u v) : Dip b A (-u) (-v) :=
  ⟨fun i => negWash (h.endpt i),
   (negWash h.gap).congr (.of_forall (neg_sub' ..)) (.of_forall (neg_sub' ..))⟩

theorem subDip (h : Dip b A u v) (h' : Dip b A u' v') : Dip b A (u-u') (v-v') :=
  (h.add (negDip h')).congr (fun _ => .of_forall (sub_eq_add_neg ..).symm)
    (fun _ => .of_forall (sub_eq_add_neg ..).symm)

/-- Companion zero, i.e. purely rough. -/
abbrev Tint (b : Bath) (A : Hy ℝ) (u : Hy (Duo E)) := Dip b A u 0

theorem Tint.congr (h : Tint b A u) (e : ∀ i, Ev (u i = u' i)) :
    Tint b A u' :=
  Dip.congr h e (fun _ => .of_forall rfl)

theorem Tint.trans (h : Tint b A u) (s : A ≲ₛ B) : Tint b B u :=
  Dip.trans h s

theorem Tint.add (h : Tint b A u) (h' : Tint b A u') : Tint b A (u+u') :=
  (Dip.add h h').congr (fun _ => .of_forall rfl) (fun _ => .of_forall (add_zero _))

theorem Tint.smul (h : Tint b A u) (a : Hy ℝ) : Tint b (a*A) (a • u) :=
  (Dip.smul h a).congr (fun _ => .of_forall rfl) (fun _ => .of_forall (by intro; rw [smul_zero]))

theorem fixedDip {f m : Hy (V 4 → E)} (b : Bath)
    (h : Wash b.k b.j b.e A f m) :
    Dip b A (fun _ => f) (fun _ => m) :=
  ⟨fun _ => h, zeroWash.congr (.of_forall (sub_self ..).symm) (.of_forall (sub_self ..).symm)⟩

theorem fstDiff (h : Dip b A u v) (i) :
    Ev (IsCd 1 (u i)) := (h.endpt i).actual.first b.big

theorem sndDiff (h : Dip b A u v) (i) :
    Ev (IsCd 1 (v i)) := (h.endpt i).base.first b.big

variable [DilationAPI]

theorem rpdDip (h : Dip (deeper b) A u v) (l : Fin 4) :
    Dip b (N * A) (fun i => rpd l (u i)) (fun i => rpd l (v i)) :=
  ⟨fun i => Wash.deriv (h.endpt i) l,
    ((Wash.deriv h.gap l).congr
      (((fstDiff h true).and (fstDiff h false)).mono fun e => rpd_sub _ e.1 e.2)
      (((sndDiff h true).and (sndDiff h false)).mono fun e => rpd_sub _ e.1 e.2)).trans
        (.of_ev_eq (.of_forall (mul_left_comm ..)))⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem appDip {f g : Hy (Duo (E →L[ℝ] F))}
    (hf : Dip b A f g) (h : Dip b B u v) :
    Dip b (A * B) (fun i x => f i x (u i x)) (fun i x => g i x (v i x)) :=
  hf.bi (.id ℝ _) h

theorem Tint.applied {f g : Hy (Duo (E →L[ℝ] F))}
    (hf : Dip b A f g) (h : Tint b B u) :
    Tint b (A * B) (fun i x => f i x (u i x)) :=
  (appDip hf h).congr (fun _ => .of_forall rfl)
    (fun _ => .of_forall (funext fun _ => map_zero _))

theorem Tint.app {f : Hy (Duo (E →L[ℝ] F))}
    (hf : Tint b A f) (h : Dip b B u v) :
    Tint b (A * B) (fun i x => f i x (u i x)) :=
  appDip hf h

theorem scaleDip {f g : Hy (Duo ℝ)} (hf : Dip b A f g) (h : Dip b B u v) :
    Dip b (A * B) (f • u) (g • v) :=
  hf.bi (ContinuousLinearMap.lsmul ℝ ℝ) h

theorem Tint.scale {f g : Hy (Duo ℝ)} (hf : Dip b A f g) (h : Tint b B u) :
    Tint b (A * B) (f • u) :=
  (scaleDip hf h).congr (fun _ => .of_forall rfl)
    (fun _ => .of_forall (by intro; rw [smul_zero]))

end

section
variable {ι : Type} [Fintype ι]

theorem piWash {u v : Hy (V 4 → ι → E)}
    (h : ∀ l, Wash k j e A (fun x => u x l) (fun x => v x l)) :
    Wash k j e A u v :=
  ⟨.pi (fun l => (h l).actual), .pi (fun l => (h l).base),
    .pi (fun l => (h l).smooth), .pi (fun l => (h l).err)⟩

theorem piDip {u v : Hy (Duo (ι → E))}
    (h : ∀ l, Dip b A (fun i x => u i x l) (fun i x => v i x l)) :
    Dip b A u v :=
  ⟨fun i => piWash fun l => (h l).endpt i,
    piWash fun l => (h l).gap⟩

end

def rgrad (u : V 4 → E) (x : V 4) : Fin 4 → E := (rj1 u x).2

def rhess (u : V 4 → E) (x : V 4) : Hess E := (rj2 u x).2

variable {f : Hy (V 4 → E)}

theorem turn (l : Fin 4) : C k 1 (fun x => dir x l) :=
  .of_cd ((cnice_dir.apply l).cdGauge k)

theorem stay [Later] (h : CNice sharp 1 1 f) : C k 1 f :=
  .of_cd ((h.mono_budget sharp_le).cdGauge k)

section
variable [DilationAPI] {u v : Hy (Duo E)}

theorem gradDip (h : Dip (deeper b) A u v) :
    Dip b (N * A) (fun i => rgrad (u i)) (fun i => rgrad (v i)) :=
  piDip fun i => rpdDip h i

variable [FiniteDimensional ℝ E]

theorem hessDip (h : Dip (deeper (deeper b)) A u v) :
    Dip b (N^2 * A) (fun i => rhess (u i)) (fun i => rhess (v i)) := by
  apply piDip
  intro i
  apply piDip
  intro j
  have hr := rpdDip h j
  have hl := scaleDip (Dip.fixed b (turn i)) (shallower hr)
  have ht : (2 : ℕ∞ω) ≤ ((deeper (deeper b)).j : ℕ∞ω) := by
    exact_mod_cast Nat.le_add_left 2 b.j
  refine ((subDip (rpdDip hr i) (hl.trans (by fgrow [freq_hints]))).trans
    (by fgrow [])).congr (fun t => ?_) (fun t => ?_)
  · exact (h.endpt t).actual.isCd.mono fun hd => funext fun x => by
      rw [rhess, rj2_eq (hd.of_le ht)]; rfl
  · exact (h.endpt t).base.isCd.mono fun hd => funext fun x => by
      rw [rhess, rj2_eq (hd.of_le ht)]; rfl

omit [FiniteDimensional ℝ E] in
theorem Tint.gradient (h : Tint (deeper b) A u) :
    Tint b (N * A) (fun i => rgrad (u i)) :=
  (gradDip h).congr (fun _ => .of_forall rfl)
    (fun _ => .of_forall (funext fun x => by
      rw [rgrad, Pi.zero_apply, rj1_linear.zero]; rfl))

theorem Tint.hessian (h : Tint (deeper (deeper b)) A u) :
    Tint b (N^2 * A) (fun i => rhess (u i)) :=
  (hessDip h).congr (fun _ => .of_forall rfl)
    (fun _ => .of_forall (funext fun x => by
      rw [rhess, Pi.zero_apply, rj2_linear.zero]; rfl))

end

/-! ### Updating coefficients -/

abbrev zone := { g | Sliced (mat g) }

variable {d : Hy Core}

def floor (hd : Background d) : Ground zone := ⟨d.g, fun h => hd.metric h⟩

theorem base (hd : Background d) :
    Side (floor hd) (fun _ => d.g) (fun _ => d.g) :=
  ⟨fun _ => (floor hd).at_ref, fun _ => (floor hd).at_ref⟩

theorem regular [Later] {hd : Background d} {g : Hy Tensor} (h : At (floor hd) g) :
    Ev (∀ x, x ≠ 0 → det? (g x)) :=
  h.ev (fun _ hg => mem_of_superset (Wave.open_metric.mem_nhds hg)
    (fun _ hv => Sliced.toLorentz hv |>.det_ne))

section
variable [Later] [DilationAPI] {u v : Hy (Duo G)}

theorem update (hd : Background d) (h : Dip b A u v) (ha : A ≺ₛ 1) :
    Dip b A (fun i => post top (d.g + u i) - post top d.g)
            (fun i => post top (d.g + v i) - post top d.g) :=
  (Dip.fixed b (stay hd.g)).echo (base hd) h ha
    (fun _ hz => top_cd (Sliced.toLorentz hz |>.det_ne))

theorem voice {hd : Background d} (h : Dip b 1 u v) (hs : Side (floor hd) u v) :
    Dip b 1 (fun i => post hum (u i)) (fun i => post hum (v i)) :=
  h.compose hs (fun _ hz => hum_cd (Sliced.toLorentz hz |>.det_ne))

end

def misted (hi : 0 < k) (τ : Hy ℝ) : Bath where
  k := k
  j := k/2 + 1
  e := N ^ (-1 - sExp)
  τ := τ
  enough := by omega
  big := by omega
  high := by omega

theorem plus (hi : 0 < k) (h : H k A f) (s : N ^ sExp * A ≲ₛ B) :
    f ≲g[subpow, plusG N k] B := by
  refine (gbound_twoG_raise Freq.huge.pos h
    (.of_forall (by norm_num [sExp])) (.of_forall (sExp_le hi))).trans ?_
  simpa only [sub_zero] using s

theorem force {f : Hy Tensor} {α : Hy ℝ}
    (h : f ≲g[subpow, plusG N k] B) :
    (f, 0) ≲g[subpow, forceG N α k] B :=
  gbound_forceG.mpr ⟨h, .of_forall Cap.zero, twoG_evValid.zero⟩

theorem Tint.use {τ : Hy ℝ} {u : Hy (Duo E)} {hi : 0 < k}
    (h : Tint (misted hi τ) A u)
    (ha : A ≲ₛ N * B) :
    (u false ≲g[subpow, plusG N k] B) ∧
    (jump u ≲g[subpow, plusG N k] (τ * B)) := by
  refine ⟨plus hi (h.end_H false) ?_, plus hi h.gap_H ?_⟩ <;>
    dsimp only [misted] <;> fgrow [ha, freq_hints]

end Alto

/-! ## Controlling the oscillatory correction -/

namespace Vacuum.Plumb

open Alto

def tone (g : Tensor) : V 4 → (∇ →L[ℝ] G) := fun x =>
  post hum g x (rgrad g x)

theorem rewrite_delta [Gravity.API] (d : Core) (h a w : Tensor)
    (h₁ : ∀ x, x ≠ 0 → det? ((d.g+h) x))
    (h₂ : ∀ x, x ≠ 0 → det? ((d.g+a) x))
    (h₃ : ∀ x, x ≠ 0 → det? (d.g x)) :
    (fun x => (post Alto.top (d.g+h) - post Alto.top d.g) x (Alto.rhess w x)) +
    (fun x => (tone (d.g+a) - tone d.g) x (rgrad w x)) =
    deltaOp d h a w := by
  funext x
  rw [deltaOp, Pi.add_apply]
  simp only [Pi.sub_apply, _root_.sub_apply, tone, post, gravPrin]
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  simp only [puncture_eq _ hx]
  rw [top_apply (h₁ x hx), top_apply (h₃ x hx),
      hum_apply (h₂ x hx), hum_apply (h₃ x hx)]
  simp only [sub_mulVec, Finset.sum_sub_distrib]
  rw [← neg_sub', ← sub_eq_add_neg]
  simp only [Alto.rhess, rgrad, rj1_eq]

variable [Freq]

-- One fewer power of N than the naive second-order cost.
-- For the top-order part it's the small increment of the coefficient.
-- For the first-order part both coefficients are of bounded cost.

theorem delta [Later] [DilationAPI] [Gravity.API] {b : Bath} {A : Hy ℝ}
    {d : Hy Core} {a h h' : Hy (Duo G)} {w : Hy (Duo G)}
    (hd : Background d)
    (hh : Dip b N⁻¹ h h') (ha : Dip (deeper b) N⁻¹ a a)
    (hw : Tint (deeper (deeper b)) A w) :
    Tint b (N * A) (fun i => deltaOp d (h i) (a i) (w i)) := by
  have tiny : N⁻¹ ≺ₛ 1 := by fgrow [freq_hints]
  have head := Tint.applied (update hd hh tiny) hw.hessian
  have ha' := shallower ha
  have hs := (base hd).plus ha' tiny
  have hg := Dip.fixed b (stay hd.g)
  have gd := Dip.fixed b (C.pi (f := rgrad d.g) fun l =>
    stay (by simpa only [one_mul, rgrad, rj1_eq] using hd.g.rpd .rfl l))
  have bg := appDip (voice hg (base hd)) gd
  have ga : Dip b 1 (fun i => rgrad (d.g + a i)) (fun i => rgrad (d.g + a i)) := by
    refine (gd.add ((gradDip ha).trans (by fgrow [freq_hints]))).congr ?_ ?_ <;>
      intro i <;>
      exact ((fstDiff hg i).and (fstDiff ha i)).mono fun p => funext fun x => by
        rw [rgrad, rj1_linear.add p.1 p.2]; rfl
  have ba := appDip (voice (hg.add (ha'.trans tiny.bound)) hs) ga
  have hw₁ : Tint (deeper b) A w := shallower hw
  have rem := Tint.applied (subDip ba bg) hw₁.gradient
  refine ((head.trans (by fgrow [freq_hints])).add (rem.trans (by fgrow []))).congr fun i => ?_
  filter_upwards [regular (((base hd).plus hh tiny).main i),
    regular (hs.main i), regular ((base hd).main i)] with _ rh ra rg
  exact rewrite_delta _ _ _ _ rh ra rg

end Vacuum.Plumb

namespace Alto

/-- Sampling at two points. -/
def tap {Y : Type} [Add Y] [SMul ℝ Y] (τ : ℝ) (y z : Y) : Bool → Y
  | false => y
  | true => y + τ • z

theorem tapDip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Freq]
    {b : Bath} {A : Hy ℝ} {y z u v : Hy (V 4 → E)}
    (hy : Wash b.k b.j b.e A y u) (hz : Wash b.k b.j b.e A z v) (hτ : b.τ ≲ 1) :
    Dip b A (tap b.τ y z) (tap b.τ u v) where
  endpt
    | false => hy
    | true => hy.add ((hz.smul _).trans (by fgrow [hτ]))
  gap := (hz.smul _).congr (.of_forall (add_sub_cancel_left ..).symm)
    (.of_forall (add_sub_cancel_left ..).symm)

end Alto

namespace Vacuum.Plumb

open Alto Stat.D.Page

variable [Freq]
variable {c : Hy Calendar} {t : Tune} {p : Hy Proposal} {pipe : Hy Pipe}
    {D : Hy Page} {f : Hy Form} {i : ℕ} {y z w : Hy Y} {τ : Hy ℝ}

local notation "S" => stipend N t

theorem wash (hi : 0 < i) (ht : t.Good) {u : Hy Tensor}
    (hu : Cushioned t i u 1) :
    ∃ v : Hy Tensor,
      Wash i (i/2+1) (N ^ (-1-sExp)) N⁻¹ u v := by
  obtain ⟨l, hl, hc, he⟩ := hu
  have hm : i/2+1 ≤ i := (misted hi 1).high
  have hl := C.lower hl (show i ≤ 30+i by omega)
  rw [← Nat.cast_add_one] at he
  refine ⟨l, Wash.trans
    ⟨?_, hl.lower hm, hl, H.lower he (Nat.le_succ i)⟩ (by dgrow [ht.powers])⟩
  exact ((C.lower hc (by unfold midLevel; omega)).add
    (hl.lower hm)).congr (.of_forall (sub_add_cancel ..))

theorem offset (hi : 0 < i) (hw : w ≲g[subpow, yG N c t.beta D.d (i+1)] S) (τ : Hy ℝ) :
    Tint (deeper (deeper (misted hi τ))) S (fun _ => w.w) := by
  obtain ⟨hc, -, he⟩ := (gbound_wG Freq.huge.pos).mp (gbound_yG.mp hw).2.1
  rw [← Nat.cast_add_one] at he
  exact fixedDip _ (.rough
    (C.lower hc (by simp [deeper, misted, midLevel]; omega)) he)

variable [Later] [DilationAPI] [Gravity.API]

def curl (g : Form) (d : Page) (w z : Y) : Force :=
    (deltaOp d.d (g.tint z + d.X z) (d.X z) w.w, 0)

theorem step (h : Page.Good c t p pipe D f i)
    (hw : w ≲g[subpow, yG N c t.beta D.d (i+1)] S)
    (hy : BudgetY c t D.d i y) (hz : BudgetY c t D.d i z) (hτ : τ ≲ 1) :
    (curl f D w y ≲g[subpow, forceG N c.α i] S) ∧
    (curl f D w (y + τ • z) - curl f D w y ≲g[subpow, forceG N c.α i] (τ * S)) := by
  let b := misted h.level.pos τ
  let a : Hy (Duo G) := fun j => D.X (tap τ y z j)
  have hi := h.level
  have ha : Dip (deeper b) N⁻¹ a a := by
    refine .clear (fun j => (h.ansatz hi le_rfl ?_).hard.scC wide _) ?_
    · cases j
      · exact hy
      · exact hy.step hz hτ
    · exact ((h.ready.nice_diff (hy.bot hi) (hz.bot hi) hτ).scC wide _).trans
        (.of_ev_eq (.of_forall (mul_comm ..)))
  obtain ⟨u,hu⟩ := wash hi.pos h.tune (h.tint hi le_rfl hy)
  obtain ⟨v,hv⟩ := wash hi.pos h.tune (h.tint hi le_rfl hz)
  have hr : Dip b N⁻¹ (fun j => f.tint (tap τ y z j)) (tap τ u v) := by
    refine (tapDip (b := b) hu hv hτ).congr ?_ (fun _ => .of_forall rfl)
    rintro (_|_)
    · exact .of_forall rfl
    · exact .of_forall (by intro; simp [tap, b, misted])
  have hd := h.cal.bg h.mem
  obtain ⟨hs,hl⟩ := (delta hd (hr.add (shallower ha)) ha (offset hi.pos hw τ)).use .rfl
  refine ⟨force hs, (force hl).congr ?_⟩
  exact .of_forall (Prod.ext rfl (sub_zero _).symm)

-- Pay for the offset. We're given that the model at y is affordable
-- on w. Subtracting the oscillatory part thus also gives us a bound
-- on the fixed linear part. Now the new defect is afforded:
-- this fixed contribution from w and its oscillatory correction
-- at an arbitrary input.

theorem seat
    (h : Page.Good c t p pipe D (slide f 0) i)
    (hy : BudgetY c t D.d i y) (_ : i < t.k)
    (hw : w ≲g[subpow, yG N c t.beta D.d (i+1)] S)
    (hm : f.matrix D y w ≲g[subpow, forceG N c.α i] S) :
    Page.Good c t p pipe D (slide f w) i := by
  have lin : f.lin D.d w.ctrl ≲g[subpow, forceG N c.α i] S :=
    (forceG_evValid.sub hm (step h hw hy hy .rfl).1).congr (.of_forall (by
      intro
      rw [Form.matrix, modelWith]; exact add_sub_cancel_right ..))
  have down {j : ℕ} (hj : 0 < j) (hl : j ≤ i+1) :
      w ≲g[subpow, yG N c t.beta D.d j] S :=
    hw.map (Freq.huge.pos.mono fun hp _ => yG_mono hp hj hl)
  have oneUp {j : ℕ} (hl : j ≤ i) := down (Nat.succ_pos j) (Nat.succ_le_succ hl)
  have e {j : ℕ} {z : Hy Y} (hj : RunLevel t j) (hl : j ≤ i)
      (hz : BudgetY c t D.d j z) :
      Ev ((slide f w).defect D z = (slide f 0).defect D z +
        (f.lin D.d w.ctrl + curl (slide f 0) D w z)) :=
    (defect_slide f (h.weaken hj hl) hz (down hj.pos (by omega)).mem).mono fun e => by
      rw [e, Form.matrix, modelWith]; rfl
  refine { h with
    offset := down h.level.pos (Nat.le_succ i)
    small := ?_
    lip := ?_ }
  · intro j z hj hl hz
    have hc := (step (h.weaken hj hl) (oneUp hl) hz hz .rfl).1
    have hl' : f.lin D.d w.ctrl ≲g[subpow, forceG N c.α j] S :=
      lin.map (Freq.huge.pos.mono fun hp _ => forceG_mono hp hj.pos hl)
    exact (forceG_evValid.add (h.small hj hl hz) (forceG_evValid.add hl' hc)).congr
      ((e hj hl hz).mono Eq.symm)
  · intro j z u τ hj hl hz hu hp hb
    refine (forceG_evValid.add (h.lip hj hl hz hu hp hb)
      (step (h.weaken hj hl) (oneUp hl) hz hu hb).2).congr ?_
    filter_upwards [e hj hl hz, e hj hl (hz.step hu hb)] with _ e e'
    rw [e,e',add_sub_add_comm, add_sub_add_left_eq_sub]

end Vacuum.Plumb

theorem providePillar [DilationAPI] [Gravity.API] : Vacuum.PillarAPI where
  seat := Vacuum.Plumb.seat

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.providePillar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
