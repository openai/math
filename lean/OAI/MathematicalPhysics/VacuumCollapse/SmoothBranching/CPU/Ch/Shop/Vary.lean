module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop.Mural
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumLease
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local

/-!
# Perturbations of short waves

We use the estimates of `Mural` on families, especially short line
segments (or 2-planes for linearity). Only large finite orders are
needed here, so parameter directions merely have to satisfy the
corresponding finite-order estimates.

* `Dew`: fresh coefficient with enough orders for these arguments.
* `Dye`: possible direction, at some scale.
* `Still`: test functional on the space of coefficients. Its
  restriction to each family has good estimates. Thus we control
  differences and Taylor errors under small perturbations, with
  exact linearity of the first variation.
* `shade`: the phase derivative. We also relate it to action.
* `art_near`: comparison of the leading functions of two
  parametrices.
* `matching`: the local comparison with quadratic error.

We also fix the step size `makeGait` using the vault, and prepare
some estimates for use with the stored bounds, clipping, etc.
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

open WJ _root_.Filter _root_.Set WJ.LC WKB
open scoped _root_.ContDiff Topology
local notation "sm" => Budget.level YY

section

/-! ## Perturbing a fresh coefficient -/

def Tangent (x : LC SymIx ℝ) : Prop :=
  x.a.IsSymm ∧ x.a 0 0 = 0

namespace Tangent

variable {x y : LC SymIx ℝ}

lemma smul (h : Tangent x) (r : ℝ) : Tangent (r • x) :=
  ⟨h.1.smul r, by change r • x.a 0 0 = _; rw [h.2, smul_zero]⟩

lemma add (h : Tangent x) (h' : Tangent y) : Tangent (x+y) :=
  ⟨h.1.add h'.1, by change x.a 0 0 + y.a 0 0 = _; rw [h.2,h'.2,add_zero]⟩

lemma sub (h : Tangent x) (h' : Tangent y) : Tangent (x-y) :=
  ⟨h.1.sub h'.1, by change x.a 0 0 - y.a 0 0 = _; rw [h.2,h'.2,sub_zero]⟩

lemma zero : Tangent (0 : LC SymIx ℝ) := ⟨Matrix.isSymm_zero, rfl⟩

lemma of_diff (h : GoodA x.a) (h' : GoodA y.a) : Tangent (x-y) :=
  ⟨h.1.isSymm.sub h'.1.isSymm,
    by change x.a 0 0 - y.a 0 0 = _; rw [h.2,h'.2,sub_self]⟩

end Tangent

lemma Safe.add {C : Pool} {l d : Coeff} {z : V 4} {δ : ℝ} (h : Safe C δ l z)
    (ht : Tangent (d z)) (cd : ContDiffAt ℝ 7 d z) :
    Safe C (δ + jnorm 7 d z) (l+d) z where
  symm := h.symm.add ht.1
  normalized := by
    change (l z).a 0 0 + (d z).a 0 0 = _
    rw [ht.2, add_zero, h.normalized]
  cd := h.cd.add cd
  close := by
    obtain ⟨a,u,v⟩ := h.close
    refine ⟨a,u,?_⟩
    change ‖(l z).a + (d z).a - a‖ ≤ _
    rw [add_sub_right_comm]
    exact (norm_add_le ..).trans (add_le_add v
      ((le_max_left ..).trans (norm_le_jnorm _ d _)))
  bound := by
    rw [← add_assoc]
    exact (jnorm_add h.cd cd).trans (add_le_add_left h.bound _)

variable {C : Hy Pool} {l l' d d' : Hy Coeff} {s t a b : Hy ℝ}

lemma Fresh.add {z : Hy (V 4)} (h : Fresh C l z)
    (ht : Ev (Tangent (d z))) (cd : Ev (ContDiffAt ℝ 7 d z))
    (tiny : jnorm 7 d z ≺[sm] 1) :
    Fresh C (l+d) z := by
  obtain ⟨_,u,v⟩ := h
  exact ⟨_, by ugrow [u,tiny], filter_all _ => (¡v).add ¡ht ¡cd⟩

/-! ## Directions and small parameters -/

variable [Scale]

/-- A positive standard cost. -/
structure Rate (a : Hy ℝ) : Prop where
  std : Std YY a
  pos : Ev (0 < a)

omit [Scale] in
lemma Rate.nn (r : Rate a) : Ev (0 ≤ a) := r.pos.mono le_of_lt

lemma Rate.strict [Fact Scale.Ok] (r : Rate a) : hh ^ a ≺[sub] 1 :=
  scaleOk.strict_rpow r.std r.pos

omit [Scale] in
lemma Rate.twice (r : Rate a) : Rate (2*a) :=
  ⟨r.std.map _, r.pos.mono fun h => mul_pos (by norm_num) h⟩

/-- Envelope for coefficients on the slab. -/
structure Dew (C : Hy Pool) (l : Hy Coeff) (s : Hy ℝ) : Prop where
  fresh {z : Hy (V 4)} : Soon s (z 0) → Fresh C l z
  hue {z : Hy (V 4)} : Soon s (z 0) → Hue ivory (paper+1) 0 l z

/-- Direction with controlled size. -/
structure Dye (d : Hy Coeff) (s a : Hy ℝ) : Prop where
  tan {z : Hy (V 4)} : Soon s (z 0) → Ev (Tangent (d z))
  hue {z : Hy (V 4)} : Soon s (z 0) → Hue ivory (paper+1) a d z

lemma Dew.eq (h : Dew C l s) (e : Ev (l = l')) : Dew C l' s := by
  refine ⟨fun h' => ?_, fun h' => (h.hue h').eq (e.mono fun e _ => by rw [e])⟩
  obtain ⟨_,u,v⟩ := h.fresh h'
  exact ⟨_,u,filter_all _ => by dsimp only; rw [← ¡e]; exact ¡v⟩

namespace Dye

variable (h : Dye d s a)
include h

lemma eq (e : Ev (d = d')) : Dye d' s a :=
  ⟨fun k => filter_all _ => by rw [← ¡e]; exact ¡(h.tan k),
    fun k => (h.hue k).eq (e.mono fun e _ => by rw [e])⟩

lemma cost (e : Ev (a = b)) : Dye d s b :=
  ⟨h.tan, fun k => (h.hue k).cost e⟩

lemma jnorm {z : Hy (V 4)} (k : Soon s (z 0)) :
    JetAt sub 7 (hh ^ a) d z :=
  Jet.zero_iff.mp ((h.hue k).through (.const _) (.of_forall (by intro; unfold paper margin; omega)))

variable [Fact Scale.Ok]

lemma add (h' : Dye d' s a) : Dye (d+d') s a :=
  ⟨fun k => filter_all _ => (¡(h.tan k)).add ¡(h'.tan k), fun k => (h.hue k).add (h'.hue k)⟩

protected lemma sub (h' : Dye d' s a) : Dye (d-d') s a :=
  ⟨fun k => filter_all _ => (¡(h.tan k)).sub ¡(h'.tan k), fun k => (h.hue k).sub (h'.hue k)⟩

lemma smul {r : Hy ℝ} (e : r ≲[sub] hh ^ b) : Dye (r • d) s (b+a) :=
  ⟨fun k => filter_all _ => (¡(h.tan k)).smul _, fun k =>
    (Hue.const (show ‖r‖ ≲[sub] hh ^ b by ugrow [e])).smul (h.hue k)⟩

lemma scale {r : Hy ℝ} (e : r ≲[sub] 1) : Dye (r • d) s a := by
  simpa only [zero_add] using h.smul (b := 0) (r := r) (by simpa only [Real.rpow_zero])

lemma mono (e : Ev (b ≤ a)) : Dye d s b :=
  ⟨h.tan, fun k => (h.hue k).mono e⟩

lemma peel : ∃ d' : Hy Coeff, Dye d' s 0 ∧ Ev (hh ^ a • d' = d) := by
  refine ⟨(hh ^ a)⁻¹ • d, (h.smul (b := -a) ?_).cost (.of_forall (neg_add_cancel _)),
    (scaleOk.rpow_pos a).mono (fun p => smul_inv_smul₀ p.ne' _)⟩
  exact .of_ev_eq (scaleOk.pos.mono fun p => (Real.rpow_neg p.le _).symm)

end Dye

variable [Fact Scale.Ok]

lemma Dew.spritz (h : Dew C l s) (i : Dye d s 0) {r : Hy ℝ} (u : r ≺[sub] 1) :
    Dew C (l + r • d) s where
  hue k := (h.hue k).add ((i.scale u.bound).hue k)
  fresh {z} k := by
    have hd := i.scale u.bound
    apply (h.fresh k).add (hd.tan k) (hd.jnorm k).cd
    have j := i.jnorm k
    have eq : Ev (jnorm 7 (r • d) z = ‖r‖ * jnorm 7 d z) :=
      j.cd.mono (jnorm_const_smul _)
    intro bad
    apply u
    have w := j.bound
    simp only [Real.rpow_zero] at w
    ugrow [w,eq,bad.mono level_le_sub]

lemma Dew.add (h : Dew C l s) (i : Dye d s a) (r : Rate a) :
    Dew C (l+d) s := by
  obtain ⟨_,v,e⟩ := i.peel
  exact (h.spritz v r.strict).eq (e.mono (congrArg (_ + ·)))

/-! ## Families -/

variable [Gait]

namespace Dew

variable (g : Gate C)
include g

private lemma family
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Hy (E → Coeff)} {θ : Hy E}
    (dew : ∀ p : Hy E, Glint θ p → Dew C (L p) s)
    (joint : ∀ (p : Hy E) (z : Hy (V 4)), Glint θ p → Soon s (z 0) →
      Hue ivory (paper+1) 0 (fun w => L w.1 w.2) (p,z)) :
    Dry L θ s where
  std := paper_std
  pos := .of_forall (by intro; unfold paper margin; omega)
  palette r k :=
    Palette.ivory_plain (((dew _ r).fresh k).first g.ok) (joint _ _ r k)
  rooms r := g.room (fun _ => (dew _ r).fresh)

end Dew

omit [Fact Scale.Ok] [Gait] in
lemma Glint.zero_norm {E : Type} [NormedAddCommGroup E] {p : Hy E}
    (h : Glint 0 p) : ‖p‖ ≺[sub] 1 := by
  simpa only [Glint, sub_zero] using h

omit [Fact Scale.Ok] [Gait] in
lemma glint_zero {r : Hy ℝ} : Glint 0 r ↔ r ≺[sub] 1 := by
  simp only [Glint, sub_zero]
  constructor <;> intro h <;> ugrow [h]

namespace Dew

variable (h : Dew C l s) (g : Gate C)
include h g

lemma plain : Plain l s :=
  family g (fun _ _ => h) fun _ _ _ k => (h.hue k).pull Edge.id.snd

lemma line (i : Dye d s 0) : Dry (bend l d) 0 s :=
  family g (fun _ e => h.spritz i (glint_zero.mp e))
    fun p z e k =>
      have a : Edge ivory (paper+1) (fun w => w) (p,z) := .id
      ((h.hue k).pull a.snd).add ((a.fst.hue e.zero_norm.bound).smul' ((i.hue k).pull a.snd))

lemma plane (i : Dye d s 0) (j : Dye d' s 0) : Dry (duo l d d') 0 s :=
  family g (fun _ e => ((h.spritz i (glint_zero.mp e.fst)).spritz j
      (glint_zero.mp e.snd)).eq (.of_forall (add_assoc ..)))
    fun p z e k =>
      have a : Edge ivory (paper+1) (fun w => w) (p,z) := .id
      ((h.hue k).pull a.snd).add
        (((a.fst.fst.hue e.fst.zero_norm.bound).smul' ((i.hue k).pull a.snd)).add
         ((a.fst.snd.hue e.snd.zero_norm.bound).smul' ((j.hue k).pull a.snd)))

end Dew

/-! ## Still: testing perturbations -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function (of the coefficient and the test arguments)
with good regularity testing on Dry families. -/
def Still (s : Hy ℝ) (q : Hy Args) (f : Hy (Coeff → Args → F)) : Prop :=
  ∀ ⦃E : Type⦄ [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : Hy (E → Coeff)} {p : Hy E}, Dry L p s →
    Hue ivory margin 0 (fun w => f (L w.1) w.2) (p,q)

namespace Still

variable {q : Hy Args} {f : Hy (Coeff → Args → F)}
  (w : Still s q f) (g : Gate C) (h : Dew C l s)
include w g h

lemma base : Hue ivory margin 0 (f l) q :=
  (w (h.plain g)).fix

private lemma var_zero (i : Dye d s 0) :
    Hue ivory penOrd 0 (fun z => variation l d (fun u => f u z)) q :=
  ((w (h.line g i)).lower (.of_forall (by intro; unfold margin; omega))).prime'.fix

lemma var (i : Dye d s a) :
    Hue ivory penOrd a (fun z => variation l d (fun u => f u z)) q := by
  obtain ⟨d',i',e⟩ := i.peel
  refine (((Hue.const (a := a) (z := hh ^ a) ?_).smul (w.var_zero g h i')).cost
    (.of_forall (add_zero _))).eq ?_
  · ugrow []
  · exact filter_all _ => fun z => by rw [← ¡e,variation_smul]

lemma linear (i : Dye d s 0) (j : Dye d' s 0) (r : Hy ℝ) :
    Ev (∀ᶠ z in 𝓝 q, variation l (r • d + d') (fun u => f u z) =
      r • variation l d (fun u => f u z) + variation l d' (fun u => f u z)) := by
  have v := (w (h.plane g i j)).through (.const 1)
    (.of_forall (by intro; unfold margin; omega))
  filter_upwards [v.cd] with _ e
  have ht : Tendsto (fun z => ((0 : ℝ × ℝ), z)) (𝓝 q) (𝓝 (0,q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (e.eventually (by decide))] with z ez
  have m : DifferentiableAt ℝ (fun x => f (duo l d d' x) z) 0 :=
    (ez.differentiableAt (by decide)).comp (f := fun x => (x,z)) 0
      (differentiableAt_id.prodMk (differentiableAt_const _))
  simpa only [one_smul] using variation_duo m r 1

variable [CompleteSpace F]

lemma second (r : Rate a) (i : Dye d s a) :
    Hue ivory penOrd (2*a)
      (fun z => f (l+d) z - f l z - variation l d (fun u => f u z)) q := by
  obtain ⟨d',i',e⟩ := i.peel
  have hr := Hue.second (k := penOrd) (a := 0)
    (f := fun z => f (bend l d' z.1) z.2) (x := q) r.strict.bound
    (Budget.Bound.refl (hh ^ a))
  refine ((hr ?_).cost (.of_forall (by intro; rw [add_zero,two_mul]))).eq ?_
  · intro u hu
    have m : Glint 0 (hh ^ a * u) :=
      glint_zero.mpr (by ugrow [r.strict,(unitLim hu).mono level_le_sub])
    exact (w ((h.line g i').move m)).lower (.of_forall (by intro; unfold margin; omega))
  · filter_upwards [e] with _ e z
    rw [← e,variation_smul]
    unfold bend
    rw [zero_smul,add_zero]
    rfl

lemma difference (r : Rate a) (i : Dye (l'-l) s a) :
    Hue ivory penOrd a (fun z => f l' z - f l z) q := by
  simpa only [sub_add_cancel,add_sub_cancel] using
    ((w.second g h r i).mono (r.nn.mono (fun p => by rw [two_mul]; exact le_add_of_nonneg_right p))).add
      (w.var g h i)

lemma predict (r : Rate a) (i : Dye d s a)
    (e : Dye (l'-l-d) s (2*a)) :
    Hue ivory penOrd (2*a)
      (fun z => f l' z - f l z - variation l d (fun u => f u z)) q := by
  have e' : Dye (l'-(l+d)) s (2*a) := by simpa only [← sub_add_eq_sub_sub] using e
  exact ((w.difference g (h.add i r) r.twice e').add (w.second g h r i)).eq
    (.of_forall fun _ => by rw [← add_sub_assoc, sub_add_sub_cancel])

end Still

/-! ## Phases and amplitudes -/

variable [Tempo] {K : Hy ℝ} {x k : Hy (V 3)} {imp : Hy Bool}

namespace Look

variable (p : Look s t x k)
include p

lemma tones : Still s (s,t,x,k) (fun u => (tone u).all) :=
  fun ⦃_⦄ _ _ _ _ _ h => h.dry_tone p

lemma heads : Still s (s,t,x,k) (fun u => note u imp 0) :=
  fun ⦃_⦄ _ _ _ _ _ h => h.dry_head p

lemma tunes (v : K⁻¹ ≲[sub] 1) :
    Still s (s,t,x,k) (fun u => tune u imp penDepth K) :=
  fun ⦃_⦄ _ _ _ _ _ h => h.dry_tune p v Parade.depth_margin

variable (g : Gate C) (h : Dew C l s)
include g h

lemma shades (i : Dye d s a) :
    Hue ivory penOrd a (shade l d) (s,t,x,k) := by
  unfold shade
  exact p.tones.var g h i

lemma strokes (i : Dye d s a) (v : K⁻¹ ≲[sub] 1) :
    Hue ivory penOrd a (stroke l d imp penDepth K) (s,t,x,k) := by
  unfold stroke
  exact (p.tunes v).var g h i

lemma dial_affine (i : Dye d s 0) (j : Dye d' s 0)
    (v : K⁻¹ ≲[sub] 1) (r : Hy ℝ) :
    Ev (dial l (r • d + d') imp penDepth K =ᶠ[𝓝 (s,t,x,k)]
      r • (dial l d imp penDepth K - dial l 0 imp penDepth K) +
      dial l d' imp penDepth K) := by
  filter_upwards [p.tones.linear g h i j r, (p.tunes (imp := imp) v).linear g h i j r] with _ e e'
  filter_upwards [e,e'] with z a b
  rw [dial_zero]
  simp only [dial,shade,stroke,a,b,smul_eq_mul,Pi.add_apply,Pi.smul_apply,Pi.sub_apply]
  generalize (Complex.I • tune l imp penDepth K z) = Y
  module

end Look

/-! ## Recovery by action -/

omit [Gait] [Tempo] [Fact Scale.Ok] in
lemma Glint.time {z w : Hy (V 4)} (h : Glint z w) : Soon (z 0) (w 0) :=
  Budget.Bound.trans (.of_abs_le (.of_forall (by
    intro; exact (norm_le_pi_norm (w-z) 0).trans (le_abs_self _)))) h.tiny.bound

namespace Parade

variable {L : Hy (ℝ → Coeff)} (h : Dry L 0 s)
include h

omit [Tempo] [Fact Scale.Ok] in
lemma family {z : Hy (V 4)} (hz : Soon s (z 0)) :
    Ev (FamilyAt 2 (fun u => met (L u)) (0,z)) := by
  have sn : Ev (∀ᶠ w in 𝓝 (0,z), Sliced (met (L w.1) w.2)) :=
    Glint.eventually fun _ e =>
      ((h.palette e.fst (hz.trans e.snd.time)).first.good).mono Core.sliced
  have p := h.palette .refl hz
  filter_upwards [p.lc.cd paper_std,p.first.good,sn] with _ cd g sn
  refine ⟨?_,sn⟩
  have c : ContDiffAt ℝ 2 (fun w => L w.1 w.2) (0,z) :=
    cd.of_le (by exact_mod_cast (show (2 : ℕ) ≤ paper by unfold paper margin; omega))
  exact c.fst.matrix_inv g.1.det_ne

lemma label_diff (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (DifferentiableAt ℝ (fun u => label (L u) (s,t,x,k)) 0) := by
  obtain ⟨r,pos,v,_⟩ := normalize hk
  have e := h.label_edge (x := x) d v
  filter_upwards [pos,e.cd paper_std,h.pos] with _ p c j
  have m : DifferentiableAt ℝ (fun u => label (L u) (s,t,x,r • k)) 0 :=
    (c.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt j)).comp
      (f := fun u => (u,s,t,x,r • k)) 0
      (differentiableAt_id.prodMk (differentiableAt_const _))
  simpa only [label_smul p] using m

lemma mark (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (deriv (fun u => tone (L u) s t x k) 0 =
      -action (met (L 0)) (varMet (fun u => met (L u)) 0 1)
        s (label (L 0) (s,t,x,k),k) t) := by
  have c : Ev (∀ᶠ u in 𝓝 0, Clear (L u) s t k) :=
    Glint.eventually fun _ e => (h.rooms e).clear d hk
  have f : Ev (∀ z : V 4, z 0 ∈ uIcc s t → FamilyAt 2 (fun u => met (L u)) (0,z)) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => h.family
      (Budget.Bound.trans (.of_abs_le (hz.mono fun g => abs_sub_left_of_mem_uIcc g)) d.soon)
  exact filter_all _ =>
    sensitivity ¡c ¡(h.label_diff d hk) (fun _ hu => (¡f) _ (by simpa [event] using hu))

end Parade

lemma Dew.mark (h : Dew C l s) (g : Gate C) (i : Dye d s 0)
    (hd : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (shade l d (s,t,x,k) =
      -action (met l) (varMet (fun u => met (bend l d u)) 0 1)
        s (label l (s,t,x,k),k) t) :=
  ((h.line g i).mark hd hk).mono fun e => by
    rw [show bend l d 0 = l by simp [bend]] at e
    unfold shade
    exact e

/-! ## Perturbing rays -/

omit [Tempo] in
lemma still_ray (u : Soon s t) (v : ‖k‖ ≐[sm] 1) :
    Still s (s,t,x,k) (fun l (s,t,x,k) => ray (met l) s (x,k) t - (x,k)) := by
  intro E _ _ _ L p h
  have he : Ev ((x,k).2 ≠ 0) := norm_ne v
  have a : ‖(ray (met (L p)) s (x,k) t).2‖ ≲[sm] 1 := (h.deck.freq he u).1.trans v.1
  exact (((h.ray_edge (e := (x,k)) u v).sub Edge.id.snd.snd.snd).hue
    ((vbPair ((h.deck.move_fst he u).trans u) (vbSub a v.1)).mono level_le_sub)).lower
    Parade.margin_paper

section
omit [Tempo]

lemma still_cov (v : ‖k‖ ≐[sm] 1) :
    Still s (s,t,x,k) (fun l (s,_,x,k) => cov (met l) s (x,k)) := by
  intro E _ _ _ L p h
  have he : Ev ((x,k).2 ≠ 0) := norm_ne v
  have c := (h.tx.cov' (e := (x,k)) v).hue
    (((h.deck.norm_cov he).1.trans v.1).mono level_le_sub)
  exact (c.pull (Edge.id.fst.prod (Edge.id.snd.fst.prod Edge.id.snd.snd.snd))).lower
    Parade.margin_paper

namespace Dew

variable (h : Dew C l s) (g : Gate C) (r : Rate a) (i : Dye (l'-l) s a)
  {e : Hy Phase} (he : Ev (e.2 ≠ 0))
include h g r i he

lemma ray_diff (u : Soon s t) :
    phaseErr ‖e.2‖ (ray (met l') s e t) (ray (met l) s e t) ≲[sub] hh ^ a := by
  have p := he.mono fun h => norm_pos_iff.mpr h
  obtain ⟨c,pos,v,w⟩ := normalize he
  apply ((Deck.phaseErr_same p w).1.mono level_le_sub).trans
  have b := ((still_ray (x := e.1) u v).difference g h r i).val
  simp only [sub_sub_sub_cancel_right] at b
  refine Budget.Bound.trans (.of_ev_eq ?_) b
  exact pos.mono fun cp => by rw [← ray_rescale cp, ← ray_rescale cp]; rfl

lemma cov_diff :
    ‖cov (met l') s e - cov (met l) s e‖ / ‖e.2‖ ≲[sub] hh ^ a := by
  obtain ⟨c,pos,v,w⟩ := normalize he
  have b := ((still_cov (x := e.1) (t := s) v).difference g h r i).val
  change ‖cov (met l') s (rescale c e) - cov (met l) s (rescale c e)‖ ≲[sub] hh ^ a at b
  vgrow [b,w.2.mono level_le_sub,
    show Ev (cov (met l') s (rescale c e) - cov (met l) s (rescale c e) =
        c • (cov (met l') s e - cov (met l) s e)) from
      pos.mono fun p => by rw [Deck.cv_rescale p, Deck.cv_rescale p, smul_sub]]

end Dew
end

/-! ## Nearby art -/

attribute [local instance] makeMaster

lemma art_near {o : Hy ℝ} {f f' : Hy Coeff} (g : Gate C) (r : Rate a)
    (h : ∀ s : Hy ℝ, NearTime o s → Dew C (clip f) s)
    (i : ∀ s : Hy ℝ, NearTime o s → Dye (clip f' - clip f) s a) :
    ArtNear o f' f a where
  medium := by
    unfold metric
    exact ⟨fun hs => (h _ hs).cov_diff g r (i _ hs),
      fun hs ht he => (h _ hs).ray_diff g r (i _ hs) he ht⟩
  phase hs p := ((look p).tones.difference g (h _ hs) r (i _ hs)).jet pen_std
  lead hs p imp := by
    have q := look p
    have j := (q.heads (imp := imp)).difference g (h _ hs) r (i _ hs)
    have h' := (h _ hs).add (i _ hs) r
    simp only [add_sub_cancel] at h'
    apply (j.jet pen_std).congr
    exact filter_all _ => (¡((h'.plain g).room.lead_eq q.d q.ne)).sub
      ¡(((h _ hs).plain g).room.lead_eq q.d q.ne)

/-! ## Matching oscillators

In comparing nearby parametrices we can replace the phase and
incorporate a factor cis of the phase difference into the amplitude.
This new amplitude can then be compared to `dial`. We arrange this
comparison through jets with a quadratic error. Note that there may
be a third base for the phase (in applications: actual unperturbed
versus clean phase), provided the discrepancy is high enough order.
-/

open Micro (cis)
local notation "ⅈ" => Complex.I

namespace Hue

omit [Gait] [Tempo]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Tint} {m : Hy ℕ} {u v : Hy (E → ℝ)} {z : Hy E}

lemma amplify {K : Hy ℝ} {f : Hy (E → F)}
    (h : Hue c m a f z) (v : K ≲[sub] hh ^ (-b)) :
    Hue c m (a-b) (fun y => K • f y) z :=
  ((Hue.const (z := K) (show ‖K‖ ≲[sub] hh ^ (-b) by ugrow [v])).smul h).cost
    (.of_forall (by intro; ring))

omit [Scale] [Fact Scale.Ok] in
private lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma cis_cost (h : Hue c m a u z) (r : Rate a) :
    Hue c m a (fun y => cis (u y) - 1) z where
  through sk e := by
    rw [← cis_zero]
    refine Taylor.diff Jet.zero (.of_lim (Budget.Bound.const _)) sk r.std r.pos ?_ (.const _)
      (.of_forall fun _ _ => cd_cis.contDiffAt)
    simpa only [sub_zero] using h.through sk e
  gloss g := (h.gloss g).mono fun c =>
    (cd_cis.comp_contDiffAt _ c).sub contDiffAt_const

lemma cis_small (h : Hue c m a u z) (r : Rate a) :
    Hue c m 0 (fun y => cis (u y)) z := by
  simpa only [sub_add_cancel] using ((h.cis_cost r).mono r.nn).add
    (Hue.const' (z := (1 : Hy ℂ)) (.const _))

omit [Scale] [Fact Scale.Ok] in
private lemma cis_first (x : ℝ) : fderiv ℝ cis 0 x = x • ⅈ := by
  calc
    _ = x • fderiv ℝ cis 0 1 := by rw [← map_smul,smul_eq_mul,mul_one]
    _ = _ := by rw [fderiv_apply_one_eq_deriv,(d_cis 0).deriv,cis_zero,one_mul]

lemma cis_second (h : Hue ivory m a u z) (r : Rate a)
    (e : Hue ivory m (2*a) (fun y => u y - v y) z) :
    Hue ivory m (2*a) (fun y => cis (u y) - 1 - v y • ⅈ) z := by
  refine ⟨?_,fun g => False.elim g⟩
  intro k sk ke
  simp only [← cis_zero, ← cis_first]
  refine Taylor.second Jet.zero (.of_lim (Budget.Bound.const _)) sk r.std r.pos ?_ (.const _)
    (.of_forall fun _ _ => cd_cis.contDiffAt) ?_ (.of_forall (two_mul _).le)
  · simpa only [sub_zero] using h.through sk ke
  · simpa only [sub_zero] using e.through sk ke

lemma quarter {f : Hy (E → Mtx)} (h : Hue c m a f z) :
    Hue c m a (fun y => ⅈ • f y) z :=
  (Hue.const' (.const _)).csmul' h

lemma iota (h : Hue c m a u z) :
    Hue c m a (fun y => u y • ⅈ) z :=
  (h.smul (Hue.const' (.const _))).cost (.of_forall (add_zero _))

private lemma match_film {f g d : Hy (E → Mtx)} (r : Rate a)
    (base : Hue ivory m 0 f z)
    (phase : Hue ivory m a u z) (move : Hue ivory m a (fun y => g y - f y) z)
    (angle : Hue ivory m (2*a) (fun y => u y - v y) z)
    (shift : Hue ivory m (2*a) (fun y => g y - f y - d y) z) :
    Hue ivory m (2*a)
      (fun y => cis (u y) • g y - (f y + d y + v y • ⅈ • f y)) z := by
  have A := ((phase.cis_second r angle).csmul base).cost (.of_forall (add_zero _))
  have B := ((phase.cis_cost r).csmul move).cost (.of_forall (two_mul _).symm)
  apply ((A.add B).add shift).eq
  refine .of_forall fun y => ?_
  rw [sub_smul,sub_smul,sub_smul,one_smul,one_smul,smul_assoc,smul_sub]
  abel

end Hue

/-- Beat between two phases. -/
def beat (K : ℝ) (l ref : Coeff) (z : Args) : ℝ :=
  K * ((tone l).all z - (tone ref).all z)

namespace Look

variable (p : Look s t x k) (g : Gate C) (h : Dew C l s)
include p g h

lemma beat_cost (r : Rate a) (i : Dye (l'-l) s a) (v : K ≲[sub] hh ^ (-b)) :
    Hue ivory penOrd (a-b) (beat K l' l) (s,t,x,k) :=
  (p.tones.difference g h r i).amplify v

lemma matching {ref : Hy Coeff} (r : Rate a) (v : K ≲[sub] hh ^ (-b)) (w : K⁻¹ ≲[sub] 1)
    (bn : Ev (0 ≤ b)) (small : Rate (a-b))
    (pert : Dye (l'-l) s a)
    (err : Dye (l'-l-d) s (2*a)) (ref_err : Dye (ref-l) s (2*a))
    {actual : Hy (Args → Mtx)}
    (trail : Hue ivory penOrd (2*a)
      (fun z => actual z - tune l' imp penDepth K z) (s,t,x,k)) :
    Hue ivory penOrd (2*(a-b))
      (fun z => cis (beat K l' ref z) • actual z - dial l d imp penDepth K z)
      (s,t,x,k) := by
  have aa : Ev (a ≤ 2*a) := r.nn.mono fun x => by linarith
  have ab : Ev (a-b ≤ a) := bn.mono fun x => sub_le_self _ x
  have twice : Ev (2*(a-b) ≤ 2*a) :=
    ab.mono fun x => mul_le_mul_of_nonneg_left x (by norm_num)
  have i : Dye d s a := by
    simpa only [sub_sub_cancel] using pert.sub (err.mono aa)
  have Ref := p.tones.difference g h r.twice ref_err
  have phase : Hue ivory penOrd (a-b) (beat K l' ref) (s,t,x,k) := by
    have q := (p.tones.difference g h r pert).sub (Ref.mono aa)
    simp only [sub_sub_sub_cancel_right] at q
    exact q.amplify v
  have angle : Hue ivory penOrd (2*(a-b))
      (fun z => beat K l' ref z - K * shade l d z) (s,t,x,k) := by
    have q := ((p.tones.predict g h r i err).sub Ref).amplify v
    apply (q.mono (bn.mono (fun x => by linarith))).eq
    exact .of_forall fun z => by
      rw [beat,shade,smul_eq_mul,← mul_sub]; congr 1; abel
  unfold dial stroke
  let ts := p.tunes (imp := imp) w
  refine Hue.match_film small ((ts.base g h).lower le_margin) phase ?_ angle ?_
  · simpa only [sub_add_sub_cancel] using
      ((trail.mono aa).add (ts.difference g h r pert)).mono ab
  · simpa only [← add_sub_assoc,sub_add_cancel] using
      ((trail.add (ts.predict g h r i err)).mono twice)

/-! ### Leading behavior of dial -/

variable {r : Hy ℝ} (pos : Ev (0 < r)) (v : r ≲[sub] hh ^ a) (n : Ev (0 ≤ a))
include pos v n

lemma leading_dial (i : Dye d s 0) :
    Hue ivory penOrd a
      (fun z =>
        dial l (r • d) imp penDepth r⁻¹ z -
        (1 + ⅈ * ↑(shade l d z)) • note l imp 0 z) (s,t,x,k) := by
  have de : Dye (r • d) s a := by simpa only [add_zero] using i.smul v
  have ks : r⁻¹⁻¹ ≲[sub] hh ^ a := by simpa only [inv_inv]
  have w : r⁻¹⁻¹ ≲[sub] 1 := by simpa only [Real.rpow_zero] using ks.trans (scaleOk.rpow_le n)
  have A := ((h.plain g).dry_tail (imp := imp) p ks n Parade.depth_margin).fix.lower le_margin
  have B := p.strokes (imp := imp) g h de w
  have D := (p.shades g h i).smul' A.quarter
  apply ((A.add B).add D).eq
  refine pos.mono fun pr z => ?_
  have e : r⁻¹ * shade l (r • d) z = shade l d z := by
    rw [shade,variation_smul,smul_eq_mul,inv_mul_cancel_left₀ pr.ne',shade]
  rw [dial,e,add_smul,one_smul,mul_comm, mul_smul,Complex.coe_smul,
    smul_sub,smul_sub]
  abel

lemma dial_bound (i : Dye d s 0) :
    Hue ivory penOrd 0
      (dial l (r • d) imp penDepth r⁻¹) (s,t,x,k) := by
  have A := (p.leading_dial (imp := imp) g h pos v n i).mono n
  have B := ((h.plain g).dry_head (imp := imp) p).fix.lower le_margin
  apply (A.add (B.add ((p.shades g h i).smul' B.quarter))).eq
  exact .of_forall fun z => by
    rw [add_smul,one_smul,mul_comm,mul_smul,Complex.coe_smul,sub_add_cancel]

end Look

end

/-! ## Periodic clipping and vault gate

The vault bounds are for the raw coefficient; we pass to a new
bound on low derivatives after clipping, using only compactness and
smoothness. This fixes the pool and thus the gate before specifying
a particular drum.
-/

variable {l : Hy Coeff} {z : Hy (V 4)}

lemma spot_time (z : V 4) : spot z 0 = z 0 := by rw [spot,tx_zero]

section
variable [Scale] [Fact Scale.Ok] {c : Tint} {n : Hy ℕ}

open PDE in
private lemma clipRad_edge {x : Hy (V 3)} :
    Edge c n (clipRad 0.1327 0.1328) x := by
  let f := clipRad 0.1327 0.1328
  have w := Warm.of_lim (x := reduce x) (Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_reduce_le _))) (.const _))
  have cd : ContDiff ℝ ∞ f := contDiff_clipRad (by norm_num) (by norm_num) (by norm_num)
  have e : Edge c n f (reduce x) := .of_smooth
    (w.typed (.const f) (.of_forall fun _ _ => cd.contDiffAt))
    (fun _ => .of_forall cd.contDiffAt)
  obtain ⟨i,he⟩ := ev_exists.mp (.of_forall (exists_reduce x))
  exact (e.pull (Edge.id.add (Edge.const (z := latt i))) he).eq
    (.of_forall fun _ => (isPeriodic_clipRad _ _ _ _).symm)

lemma spot_edge : Edge c n spot z := by
  unfold spot
  exact (Edge.id.map (.proj 0)).tx (clipRad_edge.pull (Edge.id.map (spCLM 3)))

lemma Hue.clip' {a : Hy ℝ} (h : Hue c n a l (spot z)) : Hue c n a (clip l) z := by
  unfold clip
  exact h.comp spot_edge

end

def Cap (d b : ℝ) : Prop :=
  ∀ (l : Coeff) (z : V 4), ContDiffAt ℝ 7 l (spot z) → jnorm 11 l (spot z) ≤ d →
    jnorm 7 (clip l) z ≤ b

def bigger (d : ℝ) := Classical.epsilon (Cap d)

private lemma cap {d : Hy ℝ} (h : Std YY d) : Ev (Cap d (bigger d)) := by
  obtain ⟨b,hb⟩ := (sm).proper
  suffices e : Ev (Cap d |b|) from e.mono fun e => Classical.epsilon_spec ⟨_,e⟩
  refine ev_forall.mpr fun l => ev_forall.mpr fun z =>
    ev_imp.mpr fun cd => ev_imp.mpr fun v => ?_
  have r : JetAt sm 7 1 l (spot z) :=
    JetAt.of_bound h.level_bound (filter_all _ =>
      ⟨¡cd,(jnorm_mono (by decide)).trans ¡v⟩)
  have a := (low_jet (fun [_] [_] => (Hue.of_low r).clip') (.const _)).bound
  ugrow [a,hb]

variable [Attic]

def lot : Hy Pool :=
  ⟨vault.symbols, bigger vault.bound⟩

@[instance_reducible] def makeGait : Gait := ⟨radius lot⟩

attribute [local instance] makeGait

variable [VaultOK]

lemma lot_ok : Pool.Ok lot where
  std := VaultOK.std.map (fun v => Pool.mk v.symbols (bigger v.bound))
  compact := VaultOK.secure.mono (·.symbols)
  good := VaultOK.secure.mono (·.good)

lemma gate : Gate lot :=
  ⟨lot_ok, lot_ok.shot, lot_ok.std.map radius⟩

theorem makeTempo : Tempo := gate.tempo

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeGait SmoothBranching.CPU.Ch.Shop.makeTempo

/-- We don't care which state is stored. -/
def Saved : Hy (Coeff → V 4 → Prop) :=
  fun l z => ∃ state, vault.Stored state l z

lemma saved_good (h : Ev (Saved l z)) : Ev (GoodA (l z).a) :=
  filter_all _ => (¡VaultOK.secure).good _ (¡h).choose_spec.symbol

lemma fresh_clip (h : Ev (Saved l (spot z)))
    (cd : Ev (ContDiffAt ℝ 7 l (spot z))) : Fresh lot (clip l) z := by
  have c : Ev (ContDiffAt ℝ 7 spot z) :=
    ensure_scale fun [_] [_] => spot_edge (c := ivory) (n := 7) |>.cd (.const _)
  refine ⟨0,by ugrow [], ?_⟩
  filter_upwards [h,saved_good h,cd,c,cap (VaultOK.std.map Vault.bound)] with _ h g cd c v
  obtain ⟨_,h⟩ := h
  refine ⟨?_,?_,⟨_,h.symbol,?_⟩,?_,?_⟩
  · rw [clip]; exact g.1.isSymm
  · rw [clip]; exact g.2
  · simp [clip]
  · unfold clip; exact cd.comp _ c
  · rw [add_zero]; exact v _ _ cd h.bound

lemma dew_clip [Scale] [Fact Scale.Ok] {s : Hy ℝ}
    (h : ∀ z : Hy (V 4), Soon s (z 0) → Ev (rad (sp z) ≤ 0.1329) →
      Ev (Saved l z) ∧ Jet (paper+1) 0 0 l z) :
    Dew lot (clip l) s := by
  have H (z : Hy (V 4)) (k : Soon s (z 0)) :=
    h (spot z) (by simpa only [spot_time]) (.of_forall ((spot_lt _).le.trans (by norm_num)))
  exact ⟨fun k => fresh_clip (H _ k).1
    (((H _ k).2.of_le (j := 7) (.of_forall (by intro; unfold paper margin; omega))).cd),
    fun k => (Hue.plain (H _ k).2).clip'⟩

/-! ## Recess via stored outflow -/

omit [Attic] [VaultOK] in
private lemma barrier {f : ℝ → ℝ} {R s t : ℝ} (p : t ≤ s)
    (h : ∀ r ∈ Icc t s, ContinuousAt f r)
    (d : ∀ r ∈ Icc t s, f r = R → ∃ a : ℝ, 0 < a ∧ HasDerivAt f a r)
    (le : f s ≤ R) : f t ≤ R := by
  have c : ContinuousOn f (Icc t s) := fun r e => (h r e).continuousWithinAt
  have j : IsClosed ({r | f r ≤ R} ∩ Icc t s) := by
    rw [inter_comm]
    exact c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  refine j.Icc_subset_of_forall_exists_lt le ?_ (left_mem_Icc.mpr p)
  rintro x ⟨hx : f x ≤ R, k⟩ y hy
  have k' := Ioc_subset_Icc_self k
  have w : ∀ᶠ z in 𝓝[<] x, f z < R := by
    rcases hx.lt_or_eq with e|e
    · exact nhdsWithin_le_nhds ((h x k').eventually (gt_mem_nhds e))
    obtain ⟨a,p,d⟩ := d x k' e
    filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp d).1.eventually
      (lt_mem_nhds p), self_mem_nhdsWithin] with z (w : 0 < _root_.slope f x z) (hz : z < x)
    rwa [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hz), zero_mul,e,sub_neg] at w
  obtain ⟨z,a,b⟩ := (w.and (Ico_mem_nhdsLT hy)).exists
  exact ⟨_,a.le,b⟩

def Sill (g : Met) (z : V 4) : Prop :=
  rad (sp z) ∈ Icc (0.112:ℝ) 0.1327 →
    (Cone.ofSlice (g z)).temporal (grad (fun y => rad (sp y)) z)

omit [Attic] [VaultOK] in
lemma inward {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t)
    (k : ∀ z : V 4, z 0 ∈ uIcc s t → Sill g z)
    (p : t ≤ s) (u : rad e.1 ≤ 0.13265) :
    rad (ray g s e t).1 ≤ max 0.12 (rad e.1) := by
  rw [show rad (ray g s e t).1 = rad (sp (event g s e t)) by simp [event]]
  rw [uIcc_of_ge p] at k
  have l (r) (a : r ∈ Icc t s) := h.sub (show r ∈ uIcc s t by rwa [uIcc_of_ge p])
  apply barrier (f := fun r => rad (sp (event g s e r))) p
  · intro r a
    exact continuous_rad.continuousAt.comp (l r a).base_deriv.continuousAt.sp
  · intro r a hr
    have i : rad (sp (event g s e r)) ∈ Icc (0.112:ℝ) 0.1327 := by
      rw [hr]
      exact ⟨le_max_of_le_left (by norm_num), max_le (by norm_num) (u.trans (by norm_num))⟩
    have m : sp (event g s e r) ≠ 0 := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) i.1)
    have d : DifferentiableAt ℝ (fun y => rad (sp y)) (event g s e r) :=
      (differentiableAt_rad m).comp _ differentiableAt_id.sp
    refine ⟨_, ?_, d.hasFDerivAt.comp_hasDerivAt r (l r a).base_deriv⟩
    obtain ⟨z,b⟩ := (l r a).finish
    rw [← grad_dot]
    refine k _ a i _ (tang_causal z.sliced b) ?_
    intro he; simpa using congrFun he 0
  · simp [event]

lemma saved_sill (h : Ev (rad (sp z) ≤ 0.1329 → Saved l z)) :
    Ev (Sill (metric l) z) := by
  filter_upwards [h,VaultOK.secure] with _ h v i
  obtain ⟨_,c⟩ := h (i.2.trans (by norm_num))
  rw [metric_eq l i.2]
  exact (v.outflow z _ (c.rim i.1)).2

lemma recess [Scale] {o : Hy ℝ} (m : Medium o (metric l))
    (h : ∀ z : Hy (V 4), NearTime o (z 0) → Ev (rad (sp z) ≤ 0.1329) →
      Ev (Saved l z)) :
    Recess o (metric l) := by
  intro s t e hs ht p ne u
  have k : Ev (∀ z : V 4, z 0 ∈ uIcc s t → Sill (metric l) z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      saved_sill (ev_imp.mpr (h _ (hs.trans
        (Budget.Bound.trans (.of_abs_le (hz.mono fun i => abs_sub_left_of_mem_uIcc i))
          (hs.symm.trans ht)))))
  exact filter_all _ => inward ¡(m.lives hs ht ne) ¡k ¡p ¡u

/-! ## Cropping directions for perturbation arguments -/

omit [Attic] [VaultOK]

def clipL : Coeff →ₗ[ℝ] Coeff where
  toFun := clip
  map_add' _ _ := by unfold clip; rfl
  map_smul' _ _ := by unfold clip; rfl

lemma clip_sub (l d : Coeff) : clip (l-d) = clip l - clip d :=
  map_sub clipL _ _

/-- Radius cut prior to clipping. -/
def crop (r1 r2 : ℝ) : Coeff →ₗ[ℝ] Coeff where
  toFun d z := PDE.cutRad r1 r2 (sp z) • d z
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' r d := funext fun z => smul_comm _ r (d z)

lemma clipMark_eq (d : Coeff) :
    clipMark d = clip (crop 0.1303 0.1308 d) := by rw [clipMark]; rfl

def markL : Coeff →ₗ[ℝ] Coeff :=
  clipL.comp (crop 0.1303 0.1308)

lemma clipMark_lin (d : Coeff) : clipMark d = markL d := clipMark_eq d

lemma clipMark_disk {z : V 4} (h : rad (sp z) ≤ 0.1303) (d : Coeff) :
    clipMark d z = d z := by
  rw [clipMark,clip_eq _ (h.trans (by norm_num)), PDE.cutRad_one (by norm_num) (by norm_num) h,
    one_smul]

variable [Scale] [Fact Scale.Ok] {d : Hy Coeff} {r1 r2 s a : Hy ℝ}
  {c : Tint} {m : Hy ℕ}

lemma dye_clip (h : ∀ z : Hy (V 4), Soon s (z 0) → Ev (rad (sp z) ≤ 0.1329) →
      Ev (Tangent (d z)) ∧ Hue ivory (paper+1) a d z) :
    Dye (clip d) s a := by
  have H (z : Hy (V 4)) (k : Soon s (z 0)) :=
    h (spot z) (by simpa only [spot_time]) (.of_forall ((spot_lt _).le.trans (by norm_num)))
  exact ⟨fun k => by unfold clip; exact (H _ k).1, fun k => (H _ k).2.clip'⟩

lemma cut_hue (a : Std YY r1) (b : Std YY r2) {x : Hy (V 3)}
    (h : Lim ‖x‖) :
    Hue c m 0 (PDE.cutRad r1 r2) x := by
  have w := Warm.of_lim h
  exact (Edge.id.hue (Budget.Bound.mono h level_le_sub)).smooth
    (w.typed (a.map₂ b PDE.cutRad)
      (.of_forall fun _ _ => (PDE.contDiff_cutRad _ _).contDiffAt))
    (fun _ => .of_forall (PDE.contDiff_cutRad _ _).contDiffAt)

lemma crop_hue (b : Border r1 r2) (h : Ev (rad (sp z) ≤ r2) → Hue c m a d z) :
    Hue c m a (crop r1 r2 d) z := by
  by_cases i : Ev (rad (sp z) ≤ r2)
  · have v : ‖sp z‖ ≲[sm] r2 := Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (i.mono fun p => (norm_le_rad _).trans p)
    exact ((cut_hue b.std1 b.std2 (v.trans b.std2.level_bound)).pull
      (Edge.id.map (spCLM 3))).smul' (h i)
  · apply Hue.zero.congr
    filter_upwards [ev_not.mpr i,b.range] with _ j b
    filter_upwards [(continuous_rad.comp continuous_id.sp).continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge j))] with y y'
    exact smul_eq_zero_of_left (PDE.cutRad_zero ((by norm_num : (0:ℝ) ≤ 0.12).trans b.1.le)
      b.2.1 y'.le) _

lemma dye_crop (b : Border r1 r2)
    (h : ∀ z : Hy (V 4), Soon s (z 0) → Ev (rad (sp z) ≤ r2) →
      Ev (Tangent (d z)) ∧ Hue ivory (paper+1) a d z) :
    Dye (clip (crop r1 r2 d)) s a := by
  refine dye_clip fun z k _ => ⟨?_,crop_hue b (fun i => (h _ k i).2)⟩
  change Ev (Tangent (PDE.cutRad r1 r2 (sp z) • d z))
  by_cases i : Ev (rad (sp z) ≤ r2)
  · exact (h _ k i).1.mono fun t => t.smul _
  · filter_upwards [ev_not.mpr i,b.range] with _ j b
    rw [PDE.cutRad_zero ((by norm_num : (0:ℝ) ≤ 0.12).trans b.1.le)
      b.2.1 (lt_of_not_ge j).le, zero_smul]
    exact Tangent.zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop
