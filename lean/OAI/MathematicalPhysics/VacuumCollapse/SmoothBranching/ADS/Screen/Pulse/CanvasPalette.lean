module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasFoundation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Palette calculus

We continue the glyph proofs with the singular radial coefficients and
then differentiation and radial calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

public section
noncomputable section

section
open ZoomCalc Wave Echo
open Echo.Rays (Dir)
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {Q : KMat 3 3} {w : ℝ} {σ : Dir}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : Rail A}

variable [Channel.Theory]

theorem glyphAlgebra [KmanTheory] [ArcTheory] [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory] :
    GlyphAPI.Algebra where
  coord_iff := Foundation.coord
  add := Foundation.add
  mul := Foundation.mul
  const := Foundation.const
  q := Foundation.q
  closed := Foundation.closed
  affine hf _ := Foundation.affine hf
  translate := Foundation.translate
  antipode hf ho :=
    Foundation.antipode hf ho (fun q hq => (hf.color q hq).antipode ho.ready_aux)
  pivot := Foundation.pivot

/-! ## Radial factors -/

namespace Paint
open scoped KArith

lemma radial {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    (ho : GlyphOK P Q w) {g : K → A}
    (hl : LiftsOn g {x | Afloat x})
    {p : ℝ} (hp : ∀ x, Afloat x → Price p (g x))
    (hh : ∀ r, Hol g {x | Afloat x ∧ ExactPrice r (rho x)})
    (hb : Neck.Both neckGap (fun X => g (angle (neckWidth * X)))) :
    Glyph P Q w σ (fun _ _ x _ => g x) := by
  refine Foundation.static (hl.comp LiftsOn.id.fst (fun _ hz => lane_afloat ho.w0 hz.1))
    (fun x hx _ => hp x (lane_afloat ho.w0 hx)) ?_ (fun _ => hb) ?_
  · have ha := fun x hx => lane_afloat ho.w0 (ho.far_sub (a:=x) hx)
    refine Channel.Color.of_radius ho.ready_aux (hl.mono (fun x => ha x)) (fun x hx => ?_)
    obtain ⟨r,hr⟩ := exists_exact (ha x hx).pos.ne'
    refine hh r ((Arc.const _).add ((Arc.const _).mul Arc.id)) (fun t ht => ?_)
    let b := Channel.band P σ (reach P) x
    have H s (hs : High 0 s) : Afloat (x + b*s) :=
      ha _ (ho.ready_aux.window_band σ hx ⟨s,hs,rfl⟩)
    refine ⟨H t ht, ?_⟩
    have hp₁ : x / 2 < x + b*t := by
      karith [(H (2*t) (by zprice [mem_delta.mp ht])).pos]
    have hp₂ : x + b*t < 2*x := by
      karith [(H (-t) (by zprice [mem_delta.mp ht])).pos]
    change ExactPrice r (rho (x + b*t))
    zprice +sign [(ha x hx).pos,hp₁,hp₂,hr,val_rho (H t ht).sector]
  · intro x hx _
    obtain ⟨r,hr⟩ := exists_exact (lane_afloat ho.w0 (ho.near_sub hx)).pos.ne'
    refine (hh r).comp (.fst .id) (fun z hz => ?_)
    have ha := lane_afloat ho.w0 (ho.near_sub (near_stay ho.w0 hx hz.1))
    exact ⟨ha, by zprice [mem_relBall.mp hz.1,hr,ho.w0,val_rho ha.sector]⟩

variable [ArcTheory] [ElemTheory]

section
variable [Neck.ExpansionTheory]

lemma rho_inv (ho : GlyphOK P Q w) :
    Glyph P Q w σ (fun _ _ x _ => (rho x)⁻¹) := by
  refine radial ho ((lifts_rho.mono (fun _ h => h.sector)).inv (fun _ h => h.rho_pos.ne')) (p:=-(s 800 : ℝ))
    (fun x h => by zprice [h.low,val_rho h.sector]) (fun _ =>
    (hol_rho.mono (fun _ h => h.1.sector)).inv (fun _ h => h.2)) ?_
  simp only [rho_angle,mul_inv]
  exact (Neck.Both.inv_id neckGap_ok neckGap_pos.ne').const_smul _

lemma log_rho [Neck.TateTheory] (ho : GlyphOK P Q w) :
    Glyph P Q w σ (fun _ _ x _ => K.log (rho x)) := by
  refine radial ho ((lifts_rho.mono (fun _ h => h.sector)).log (fun _ h => h.rho_pos.ne'))
    (fun _ _ => Price.log _) (fun r _ ha m =>
      (hol_rho ha (fun _ ht => (m ht).1.sector)).log
        (m zero_mem_delta).2.low (fun _ ht => (m ht).2.price.sub (m zero_mem_delta).2.price)) ?_
  refine ((Neck.Both.const neckGap_ok (K.log neckWidth)).add
    (Neck.Both.log neckGap_ok)).congr (fun x hx => ?_)
  rw [rho_angle, K.log_mul neckWidth_pos.ne' hx.1.ne']

end

omit [Loom] [ArcTheory] [ElemTheory] [Channel.Theory] in
lemma exact_lapse {x : K} (h : Afloat x) : ExactPrice 0 (1 - 2 / bodyR x) := by
  have hp : 0 < bodyR x := by karith [h.safe]
  have : 1/5 < 1 - 2 / bodyR x := lt_sub_comm.mp
    ((div_lt_iff₀ hp).mpr (by karith [h.safe]))
  zprice +sign [this,h.safe]

lemma lapse_inv [Neck.NeckTheory] (ho : GlyphOK P Q w) :
    Glyph P Q w σ (fun _ _ x _ => (1 - 2 / bodyR x)⁻¹) := by
  have hm : ExactPrice (s 800) massUnit := by zprice []
  have hl : LiftsOn bodyR {x | Afloat x} :=
    (lifts_rho.mono (fun _ h => h.sector)).div (.const _) (fun _ _ => hm.ne_zero)
  refine radial ho ((LiftsOn.const 1).sub ((LiftsOn.const 2).div hl
    (fun _ h => div_ne_zero h.rho_pos.ne' hm.ne_zero)) |>.inv (fun _ h => (exact_lapse h).ne_zero))
    (fun _ h => (exact_lapse h).inv.price)
    (fun _ => ((Hol.const 1).sub ((Hol.const 2).div
      ((hol_rho.mono (fun _ h => h.1.sector)).div (.const _) (fun _ _ => hm))
      (fun _ h => h.2.div hm))).inv (fun _ h => exact_lapse h.1)) ?_
  have he (t : K) (ht : t ∈ delta) : ExactPrice 0 (1 - 2/burner*t) := by
    unfold burner; zprice [mem_delta.mp ht]
  have hb := Foundation.both_of_arc
    (((Arc.const 1).sub ((Arc.const (2/burner)).mul Arc.id)).inv
      (fun _ ht => (he _ ht).price) (he _ zero_mem_delta).low)
    ⟨_,fun _ ht => (he _ ht).inv.price⟩
  refine (hb.reflect neckGap_pos).congr (fun x hx => ?_)
  rw [neckGap,bodyR,rho_angle]
  field_simp [burner_pos.ne',hx.1.ne',hm.ne_zero,neckWidth_pos.ne']

lemma rho_color (ho : GlyphOK P Q w) :
    Channel.Color P σ (Channel.halo P (c 180)) (fun _ x _ => rho x) := by
  have sub : (Channel.halo P (c 180)).dom ⊆ sector := kThick_anti (by zprice [])
  have hr := ho.wide180.ready
  exact Channel.Color.of_radius hr (lifts_rho.mono sub) (fun x hx =>
    hol_rho ((Arc.const _).add ((Arc.const _).mul Arc.id)) (fun t ht =>
      sub (hr.window_band σ hx ⟨t,ht,rfl⟩)))

end Paint

variable [ArcTheory] [ElemTheory] [KmanTheory] [GlyphAPI.Algebra]

theorem glyphGround [Neck.NeckTheory] [Neck.TateTheory] [Neck.ExpansionTheory] : GlyphAPI.Ground where
  of_cool ho := Foundation.cool ho
  edge := Foundation.edge
  core := Foundation.core
  buried := Foundation.buried
  rho_val ho := Foundation.cool ho (Paint.rho_color ho)
  rho_inv := Paint.rho_inv
  log_rho := Paint.log_rho
  lapse_inv := Paint.lapse_inv
  x_inv {P Q w σ} ho := by
    have h := Foundation.cool ho ((Paint.rho_color (σ:=σ) ho).peel ho.wide180.broad
      (.inl (ho.wide.center_of_price .zero)) (fun _ _ _ => rho_zero))
    refine (h.mul (Paint.rho_inv ho) ho).congr ho (fun _ _ _ x hx _ => ?_)
    have ha := lane_afloat ho.w0 hx
    rw [Channel.peel,ite_eq_right ha.pos.ne',sub_zero,smul_eq_mul,mul_inv_cancel_right₀ ha.rho_pos.ne']
  sin_inv {P Q w σ} ho := by
    have h := Foundation.cool ho ((Paint.rho_color (σ:=σ) ho).peelSin ho.wide180.broad
      (fun _ _ _ => rho_zero))
    refine (h.mul (Paint.rho_inv ho) ho).congr ho (fun _ _ _ x hx _ => ?_)
    have ha := lane_afloat ho.w0 hx
    rw [Channel.peelSin,ite_eq_right ha.pos.ne',smul_eq_mul,mul_inv_cancel_right₀ ha.rho_pos.ne']

end

section
open ZoomCalc

/-- Supply raw instances temporarily when proving statements not depending
on the choice of such instances. -/
lemma withRaw [Zoom] (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {P : Prop}
    (h : ∀ (R : Type) [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R], P) : P := by
  let : Reps A (Cart.Index A → ℝ) := {
    Reads := fun a x => Reads (Cart.coord a) x
    exists_reads := fun a => Reps.exists_reads _
    unique := fun h k => Cart.coord.injective (Reps.unique h k)
    congr := fun h => Reps.congr h
  }
  let : RepsCart A (Cart.Index A → ℝ) :=
    ⟨LinearEquiv.refl .., Iff.rfl⟩
  exact h (Cart.Index A → ℝ)

variable [Zoom] [ArcTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

lemma lifts_coeffs {X T : Type} [Reps X T] {s : Set X} {f : X → K → A} {p : ℝ}
    (ha : ∀ x ∈ s, Arc (f x))
    (hb : ∀ x ∈ s, ∀ t ∈ delta, Price p (f x t))
    (hl : ∀ t ∈ delta, LiftsOn (fun x => f x t) s)
    (k) : LiftsOn (fun x => coeffZ (f x) k) s := by
  refine LiftsOn.limit (fun v => ?_)
  obtain ⟨_,u,c,hu,_,he⟩ := arc_interp_coeffZ
    (f := fun i : s => f i) (fun i => ha i i.2)
    (fun _ ht => ⟨_,fun i => hb i i.2 _ ht⟩) zero_lt_one v k
  exact ⟨_, LiftsOn.sum (s:=Finset.univ) (fun i _ =>
    (LiftsOn.const (c i)).smul (hl _ ((hu i).high zero_lt_one))), fun x hx => by
      simpa only [neg_sub] using (he ⟨x,hx⟩).neg⟩

end

section
open ZoomCalc

namespace Spin
variable [Zoom] (i : Fin 3) (b : ℝ)

@[expose] def move (t : K) (n : KS2) := n.1 + t • mon b • kRframe i n

/-- The motion used to differentiate on the sphere. -/
@[expose] def turn (t : K) (n : KS2) := KSph.toSph (move i b t n)

variable [KmanTheory]

lemma in_ball t (ht : t ∈ delta) n : move i b t n ∈ kBall b n.1 := by
  have h : Price (0+0) (kRframe i n) :=
    Price.kcross3 (price_pi_iff.mpr (fun _ => by
      rw [Pi.single_apply]; split <;> zprice [])) (exactPrice_ksph_val n).price
  rw [kBall_eq_disc,mem_disc]; unfold move; rw [add_sub_cancel_left]
  zprice [h,mem_delta.mp ht]

variable {b} (hb : 0 ≤ b)
include hb

lemma thick t (ht : t ∈ delta) n : move i b t n ∈ kThick 0 {z | ExactPrice 0 z} :=
  ⟨_,exactPrice_ksph_val n,kBall_anti hb (in_ball i b t ht n)⟩

lemma near t (ht : t ∈ delta) n : turn i b t n ∈ kBall b n := by
  simpa only [turn, KSph.toSph_val_self] using
    (tightZ_toSph 2).mapsTo hb _ (exactPrice_ksph_val n) (in_ball i b t ht n)

lemma arc n : Arc (fun t => turn i b t n) :=
  (tightZ_toSph 2).hol (.line _ _) (fun t ht => thick i hb t ht n)

lemma lifts t (ht : t ∈ delta) : Lifts (turn i b t) :=
  (tightZ_toSph 2).lifts.comp
    (((tightZ_ksph_val 2).lifts.mono subset_kThick).add
      ((LiftsOn.const t).smul
        ((LiftsOn.const _).smul ((tightZ_kRframe i).lifts.mono subset_kThick))))
    (fun _ _ => thick i hb _ ht _)

lemma map_arc t (ht : t ∈ delta) {n : K → KS2} (hn : Arc n) :
    Arc (fun s => turn i b t (n s)) := by
  exact (tightZ_toSph 2).hol (hn.ksph_val.add ((Arc.const t).smul
    ((Arc.const _).smul ((tightZ_kRframe i).hol hn (fun _ _ => subset_kThick trivial)))))
    (fun _ _ => thick i hb _ ht _)

end Spin

variable {A X : Type}

section
variable [Zoom] [ArcTheory]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma hol_coeff_one [Arcs X] {s : Set X} {f : X → K → A}
    (ha : ∀ x ∈ s, Arc (f x)) (hf : ∀ t ∈ delta, Hol (fun x => f x t) s) :
    Hol (fun x => coeffZ (f x) 1) s := by
  intro g hg m
  simp only [coeffZ_one]
  refine arc_difZ ?_ ?_
  · simpa only [smul_eq_mul,mul_one,zero_add] using fun _ ht => ha _ (m ht)
  · simpa only [smul_eq_mul,mul_one,zero_add] using fun _ ht => hf _ ht hg m

omit [ArcTheory] in
lemma both_coeff_one [Neck.FamilyTheory] {e : K} {f : K → K → A}
    (ha : ∀ x ∈ Neck.belt e, Arc (f x))
    (hf : ∀ t ∈ delta, Neck.Both e (fun x => f x t)) :
    Neck.Both e (fun x => coeffZ (f x) 1) := by
  simp only [coeffZ_one]
  refine Neck.both_difZ (f:=fun t x => f x t) ?_ ?_
  · simpa only [smul_eq_mul,mul_one,zero_add]
  · simpa only [smul_eq_mul,mul_one,zero_add]

lemma difZ_coeff_one [AddCommGroup X] [Module K X] {f : X → A} {x v} {c : K}
    (hc : c ≠ 0) (ha : Arc (fun t => f (x + t • c • v))) :
    difZ f x v = c⁻¹ • coeffZ (fun t => f (x + t • c • v)) 1 := by
  have h := ((hasDifZ_of_arc ha).dir_smul c⁻¹).difZ
  rw [inv_smul_smul₀ hc] at h
  rw [coeffZ_one,difZ_line,h]

end

/-! ## Differentiation -/

open Wave Echo
open Echo.Rays (Dir)
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {Q : KMat 3 3} {w : ℝ} {σ : Dir}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : Rail A}

namespace Paint

variable [ArcTheory]

omit [Loom] [ArcTheory] in
lemma qball {q t : K} (hq : Price 0 q) (ht : t ∈ kBall 0 q) : Price 0 t := by
  zprice [hq,(show High _ _ from ht)]

/-- Coefficient argument for spatial derivatives; differentiated
membership in `Color` and the neck is handled separately. -/
lemma spatial {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (ho : GlyphOK P Q w)
    {u : K → Rail A} {p : ℝ} {c : K}
    (ha : ∀ q, Price 0 q → ∀ θ, ∀ x ∈ lane w, ∀ n, Arc (fun t => u t q θ x n))
    (he : ∀ q, Price 0 q → ∀ θ, ∀ x ∈ lane w, ∀ n,
      f q θ x n = c • coeffZ (fun t => u t q θ x n) 1)
    (hp : ∀ t ∈ delta, Due (lane w) p (u t))
    (hl : ∀ t ∈ delta, LiftsOn (u t).eval (onboard (lane w)))
    (hq : ∀ t ∈ delta, ∀ q, Price 0 q → ∀ θ, ∀ x ∈ lane w, ∀ n,
      Hol (fun y => u t y θ x n) (kBall 0 q))
    (hn : ∀ t ∈ delta, ∀ q, Price 0 q → ∀ θ θ', ∀ x ∈ near w, ∀ n,
      u t q θ x n = u t q θ' x n)
    (hy : ∀ t ∈ delta, ∀ q, Price 0 q → ∀ θ, ∀ x ∈ near w, ∀ n,
      Hol (fun z => u t q θ z.1 (yaw Q z.2.1 z.2.2))
        (relBall w x ×ˢ kBall P.p 0 ×ˢ kBall w n))
    (hc : ∀ q, Price 0 q → Channel.Color P σ (reach P) (f q))
    (hb : ∀ q, Price 0 q → ∀ θ n, Neck.Both neckGap (fun X => f q θ (angle (neckWidth * X)) n)) :
    Glyph P Q w σ f where
  bound := by
    obtain ⟨r,hr⟩ := exists_price c
    refine ⟨r+p,fun q h θ x hx n => ?_⟩
    rw [he q h θ x hx n]
    exact hr.smul ((ha q h θ x hx n).price_coeffZ (fun _ ht => hp _ ht q h θ x hx n) 1)
  lifts_coord := LiftsOn.coord_iff.mp (((LiftsOn.const c).smul (lifts_coeffs
    (fun _ hz => ha _ hz.1 _ _ hz.2 _) (fun _ hz _ ht => (hp _ ht).eval hz)
    hl 1)).congr (fun _ hz => (he _ hz.1 _ _ hz.2 _).symm))
  qhol q h θ x hx n :=
    ((Hol.const c).smul (hol_coeff_one
      (fun _ hm => ha _ (qball h hm) θ x hx n)
      (fun _ ht => hq _ ht q h θ x hx n))).congr
      (fun _ hm => (he _ (qball h hm) θ x hx n).symm)
  color := hc
  both := hb
  neutral q h θ θ' x hx n := by
    rw [he q h θ x (ho.near_sub hx), he q h θ' x (ho.near_sub hx)]
    refine congrArg (c • ·) (coeffZ_congr ?_ 1)
    filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)] with t ht
    exact hn t ht q h θ θ' x hx n
  near_hol q h θ x hx n :=
    ((Hol.const c).smul (hol_coeff_one
      (fun z hz => ha q h θ _ (ho.near_sub (near_stay ho.w0 hx hz.1)) (yaw Q z.2.1 z.2.2))
      (fun _ ht => hy _ ht q h θ x hx n))).congr
      (fun _ hz => (he q h θ _ (ho.near_sub (near_stay ho.w0 hx hz.1)) _).symm)

section
variable [GlyphAPI.Algebra] [GlyphAPI.Families]

omit [ArcTheory] in
lemma dq (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) :
    Glyph P Q w σ f.dq := by
  obtain ⟨_,h⟩ := hf.bound
  refine (Glyph.coeff ho (f:=fun t q => f (q + t • 1)) ?_
    (fun _ ht _ hq => h _ (by zprice [hq,mem_delta.mp ht]))
    (fun q hq θ x hx n => hf.qhol q hq θ x hx n (Arc.line q 1) (fun _ ht => by
      rw [kBall_eq_disc,mem_disc,add_sub_cancel_left,smul_eq_mul,mul_one]; exact ht)) 1).congr ho
      (fun _ _ θ x _ n => by
        rw [Rail.dq,coeffZ_one]
        exact difZ_line (f:=fun q => f q θ x n))
  intro t ht
  simp only [smul_eq_mul,mul_one,add_comm _ t]
  exact hf.offset ho (mem_delta.mp ht).price

lemma phase [TorusAPI.SpaceTheory] [GlyphAPI.Geometry] [GlyphAPI.Regularity]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (v : Phase) :
    Glyph P Q w σ (f.dθ v) := by
  obtain ⟨_,h⟩ := hf.bound
  obtain ⟨r,hr⟩ := exists_price v
  have ha q (hq : Price 0 q) θ x (hx : x ∈ lane w) n :
      Arc (fun t => f q (θ + t • mon (-r) • v) x n) := by
    refine (hf.vista ho).phase q hq θ x hx n
      (Phase.arc_iff.mpr fun i => .line (θ i) ((mon (-r) • v : Phase) i)) (fun t ht => ?_)
    rw [kBall_eq_disc,mem_disc,add_sub_cancel_left]
    zprice [mem_delta.mp ht,hr]
  exact ((Glyph.const ho (mon (-r))⁻¹).smul
    (Glyph.coeff ho (fun t _ => hf.translate ho (t • mon (-r) • v))
      (fun _ _ q hq _ => h q hq _) ha 1) ho).congr ho
      (fun q hq θ x hx n => (difZ_coeff_one (f:=fun θ => f q θ x n)
        (mon_pos _).ne' (ha q hq θ x hx n)).symm)

end

/-! Changing to the neck coordinate. -/

section
omit [Loom]

def jac (x : K) : K := neckWidth * (1 + (neckWidth*x*2⁻¹)^2)⁻¹

omit [ArcTheory] in
lemma jac_ne (x : K) : jac x ≠ 0 :=
  mul_ne_zero neckWidth_pos.ne' (inv_ne_zero (by positivity))

lemma jac_both [Neck.NeckTheory] :
    Neck.Both neckGap jac ∧ Neck.Both neckGap (fun x => (jac x)⁻¹) := by
  have he (x : K) (hx : x ∈ delta) : ExactPrice 0 (1 + (neckWidth*x*2⁻¹)^2) := by
    unfold neckWidth
    zprice [mem_delta.mp hx]
  have ha : Arc jac :=
    (Arc.const _).mul (((Arc.const 1).add
      ((((Arc.const _).mul Arc.id).mul (Arc.const _)).pow 2)).inv
      (fun _ ht => (he _ ht).price) (he _ zero_mem_delta).low)
  have hp x (hx : x ∈ delta) : ExactPrice (c 185) (jac x) := by
    have : ExactPrice (c 185) neckWidth := by unfold neckWidth; zprice []
    unfold jac
    zprice [this,he _ hx]
  exact ⟨Foundation.both_of_arc ha ⟨_,fun _ h => (hp _ h).price⟩,
    Foundation.both_of_arc (ha.inv (fun _ h => (hp _ h).price) (hp _ zero_mem_delta).low)
      ⟨_,fun _ h => (hp _ h).inv.price⟩⟩

variable [ElemTheory]

lemma hasDifZ_neck {g : K → A} {x} (h : HolAt g (angle (neckWidth*x))) :
    HasDifZ (fun t => g (angle (neckWidth*t))) x 1
      (jac x • difZ g (angle (neckWidth*x)) 1) := by
  rw [← h.difZ_eq_smul]
  refine HasDifZ.comp ?_ h
  refine ((HasDifZ.id.const_smul neckWidth).comp ⟨_, hol_angle _⟩).congr_value ?_
  rw [(hasDifZ_angle _ _).difZ, smul_eq_mul, mul_one, jac]
  simp only [smul_eq_mul, div_eq_mul_inv]

lemma both_dx [Neck.NeckTheory] [Neck.ExpansionTheory]
    {g : K → A} (h : ∀ x ∈ Neck.belt neckGap, HolAt g (angle (neckWidth*x)))
    (hg : Neck.Both neckGap (fun x => g (angle (neckWidth*x)))) :
    Neck.Both neckGap (fun x => difZ g (angle (neckWidth*x)) 1) := by
  refine (jac_both.2.smul (hg.both_prime neckGap_pos.ne')).congr (fun x hx => ?_)
  beta_reduce
  rw [Neck.prime, (hasDifZ_neck (h x hx)).difZ, inv_smul_smul₀ (jac_ne x)]

end

omit [ArcTheory] in
lemma bounded (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) {q} (hq : Price 0 q) :
    Channel.Bounded (reach P).dom (f q) :=
  let ⟨_,h⟩ := hf.bound
  ⟨_,h.restrict ho.far_sub q hq⟩

variable [GlyphAPI.Geometry] [GlyphAPI.Regularity]

omit [ArcTheory] in
lemma radial_at (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    (q) (hq : Price 0 q) (θ x) (hx : x ∈ lane w) (n) :
    HolAt (fun y => f q θ y n) x :=
  let ⟨_,h⟩ := exists_exact (lane_afloat ho.w0 hx).pos.ne'
  ⟨_, (relBall_eq_kBall _ h) ▸ (hf.vista ho).radial q hq θ x hx n⟩

lemma dx [ElemTheory] [Channel.Theory] [Neck.ExpansionTheory] [Neck.NeckTheory]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) :
    Glyph P Q w σ f.dx := by
  apply withRaw A
  intro R _ _ _ _
  let b := max w (c 180 : ℝ)
  let v := mon (b + (s 800 : ℝ)) • (1 : K)
  have hb : w ≤ b := le_max_left ..
  have hv (t) (ht : t ∈ delta) (x) (hx : x ∈ lane w) : High b (t • v / x) := by
    unfold v
    zprice [mem_delta.mp ht,(lane_afloat ho.w0 hx).low]
  have hr t (ht : t ∈ delta) x (hx : x ∈ lane w) : x + t • v ∈ relBall b x := by
    rw [mem_relBall,add_sub_cancel_left]; exact hv t ht x hx
  have m t (ht : t ∈ delta) x (hx : x ∈ lane w) := (hf.vista ho).stay x hx (hr t ht x hx)
  have ha q hq θ x hx n := (hf.vista ho).radial q hq θ x hx n (.line x v) (fun _ ht => hr _ ht x hx)
  obtain ⟨_,h⟩ := hf.bound
  refine spatial ho (u:=fun t q θ x => f q θ (x+t • v)) ha
    (fun q hq θ x hx n => difZ_coeff_one (f:=fun y => f q θ y n)
      (mon_pos _).ne' (ha q hq θ x hx n))
    (fun _ ht q hq θ _ hx => h q hq θ _ (m _ ht _ hx))
    (fun _ ht => hf.lifts.comp
      (.pair (.fst .id) (.pair (.fst (.snd .id))
        (.pair (LiftsOn.id.snd.snd.fst.add (.const _)) LiftsOn.id.snd.snd.snd)))
      (fun _ hz => ⟨hz.1,m _ ht _ hz.2⟩))
    (fun _ ht q hq θ _ hx => hf.qhol q hq θ _ (m _ ht _ hx))
    (fun _ ht q hq θ θ' x hx => hf.neutral q hq θ θ' _
      (near_stay ho.w0 hx (relBall_anti hb (hr _ ht _ (ho.near_sub hx)))))
    ?_
    (fun q hq => (hf.color q hq).radialDeriv ho.broad (bounded hf ho hq))
    (fun q hq θ n => both_dx
      (fun _ hz => radial_at hf ho q hq θ _ (ho.far_sub (far_closed (neck_interval hz))) n)
      (hf.both q hq θ n))
  intro t ht q hq θ x hx n
  refine (hf.near_hol q hq θ x hx n).comp
    (.pair (.add (.fst .id) (.const _)) (.snd .id)) (fun z hz => ⟨?_,hz.2⟩)
  rw [mem_relBall,add_sub_right_comm,add_div]
  exact (mem_relBall.mp hz.1).add ((hv _ ht _ (ho.near_sub hx)).mono hb)

variable [ElemTheory] [KmanTheory]

omit [ArcTheory] [KmanTheory] [GlyphAPI.Geometry] [GlyphAPI.Regularity] in
lemma yaw_arc (ho : GlyphOK P Q w)
    {φ : K → K} (hφ : Arc φ) (hm : ∀ t ∈ delta, φ t ∈ kBall P.p 0)
    {l : K → KS2} (hl : Arc l) :
    Arc (fun t => yaw Q (φ t) (l t)) :=
  Yaw.arc ho.ortho hφ (fun _ ht =>
    ((show High _ _ from kBall_trans (hm _ ht) (kBall_symm (hm _ zero_mem_delta))).mono
      ho.nonneg).price) hl

omit [ArcTheory] in
lemma untwist (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    {q} (hq : Price 0 q) {x} (hx : x ∈ near w)
    {p : K → K} (hp : Arc p) {θ} (hθ : Arc θ)
    {y} (hy : Arc y) {φ} (hφ : Arc φ) {l} (hl : Arc l)
    {n} (hm : ∀ t ∈ delta, p t ∈ kBall 0 q ∧ y t ∈ relBall w x ∧
      φ t ∈ kBall P.p 0 ∧ l t ∈ kBall w (yaw Q (φ t) n)) :
    Arc (fun t => f (p t) (θ t) (y t) (l t)) := by
  have ha : Arc (fun t => yaw Q (-φ t) (l t)) :=
    yaw_arc ho hφ.neg (fun t ht => by
      simpa only [kBall_eq_disc,mem_disc,sub_zero] using
        (show High _ _ from (hm t ht).2.2.1).neg) hl
  have h := hf.hol_yaw ho q hq x hx n
    (hp.pair (hθ.pair (hy.pair (hφ.pair ha)))) (fun t ht =>
      ⟨(hm t ht).1,trivial,(hm t ht).2.1,(hm t ht).2.2.1, by
        simpa only [← yaw_add ho.ortho, neg_add_cancel, yaw_zero ho.ortho] using
          Yaw.move ho.ortho (hm t ht).2.2.2 (-φ t)⟩)
  simpa only [← yaw_add ho.ortho, add_neg_cancel, yaw_zero ho.ortho] using h

lemma rot [Channel.Theory] [Neck.ExpansionTheory] [Neck.FamilyTheory]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (i) :
    Glyph P Q w σ (f.rot i) := by
  apply withRaw A
  intro R _ _ _ _
  let b := max w (2*P.p)
  have hb : w ≤ b := le_max_left ..
  have hb' := ho.w0.trans hb
  let turn := Spin.turn i b
  have tm := Spin.near i hb'
  let u (t : K) : Rail A := fun q θ x n => f q θ x (turn t n)
  have ha q (hq : Price 0 q) θ x (hx : x ∈ lane w) n : Arc (fun t => u t q θ x n) :=
    (hf.vista ho).angular q hq θ x hx n
      (Spin.arc i hb' n)
      (fun t ht => tm t ht n)
  have he q (hq : Price 0 q) θ x (hx : x ∈ lane w) n :
      f.rot i q θ x n = (mon b)⁻¹ • coeffZ (fun t => u t q θ x n) 1 :=
    difZ_coeff_one (f:=fun z => f q θ x (KSph.toSph z))
      (mon_pos _).ne' (ha q hq θ x hx n)
  obtain ⟨_,h⟩ := hf.bound
  refine spatial ho (u:=u) ha he (fun _ _ q hq θ x hx _ => h q hq θ x hx _) ?_
    (fun _ _ q hq θ x hx _ => hf.qhol q hq θ x hx _)
    (fun _ _ q hq θ θ' x hx _ => hf.neutral q hq θ θ' x hx _) ?_
    (fun q hq => (hf.color q hq).kRderiv ho.ready (bounded hf ho hq) i) ?_
  · intro t ht
    have hl : Lifts (turn t) := Spin.lifts i hb' t ht
    exact hf.lifts.comp (.pair LiftsOn.id.fst (.pair LiftsOn.id.snd.fst
      (.pair LiftsOn.id.snd.snd.fst (hl.comp LiftsOn.id.snd.snd.snd (fun _ _ => trivial)))))
      (fun _ hz => ⟨hz.1,hz.2⟩)
  · intro t ht q hq θ x hx n z hz m
    have hn := yaw_arc ho hz.snd.fst (fun _ hs => (m hs).2.1) hz.snd.snd
    refine untwist hf ho hq hx (.const q) (.const θ) hz.fst hz.snd.fst (n:=n)
      (l:=fun s => turn t (yaw Q (z s).2.1 (z s).2.2)) ?_
      (fun s hs => ⟨mem_kBall, (m hs).1, (m hs).2.1, kBall_trans (kBall_anti hb (tm t ht _))
        (Yaw.move ho.ortho (m hs).2.2 _)⟩)
    exact Spin.map_arc i hb' t ht hn
  · intro q hq θ n
    have hx X (hX : X ∈ Neck.belt neckGap) := ho.far_sub (far_closed (neck_interval hX))
    exact ((both_coeff_one
      (f:=fun X t => u t q θ (angle (neckWidth * X)) n)
      (fun X hX => ha q hq θ _ (hx X hX) n) (fun _ _ => hf.both q hq θ _)).const_smul _).congr
      (fun X hX => (he q hq θ _ (hx X hX) n).symm)

end Paint

theorem glyphDerivatives [GlyphAPI.Geometry] [GlyphAPI.Regularity] [GlyphAPI.Algebra]
    [GlyphAPI.Families] [TorusAPI.SpaceTheory] [Channel.Theory] [ArcTheory] [ElemTheory]
    [KmanTheory] [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory] :
    GlyphAPI.Derivatives :=
  ⟨Paint.dq, Paint.phase, Paint.dx, Paint.rot⟩

end

section
open ZoomCalc

variable {A R : Type}

/-! ## Integrals on a leg -/

section
variable [Zoom] {S : Set K} {a b x : K}

lemma boxMap_formula (a b x : K) : Cart.boxMap a b x = a + (b - a) * x := rfl

lemma box_set_sub (hs : S.OrdConnected) (ha : a ∈ S) (hb : b ∈ S) :
    (boxZ a b).set ⊆ S := by rw [boxZ_set_k]; exact hs.uIcc_subset ha hb

variable [IntegrationTheory]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

lemma prim_split (hs : S.OrdConnected) {g : K → A} (hg : LiftsOn g S)
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) :
    (∫ᶻ y in a..x, g y) = (∫ᶻ y in a..b, g y) + (∫ᶻ y in b..x, g y) :=
  (boxZ_add_k (hg.mono (Set.union_subset (hs.uIcc_subset ha hb) (hs.uIcc_subset hb hx)))).symm

lemma prim_arc {g : K → K → A}
    (hl : ∀ t ∈ delta, LiftsOn (g t) S)
    (hh : ∀ x ∈ S, Arc (fun t => g t x))
    (hs : S.OrdConnected) (ha : a ∈ S) (hb : b ∈ S) :
    Arc (fun t => ∫ᶻ y in a..b, g t y) := by
  have d := box_set_sub hs ha hb
  exact arc_boxZ (.const a) (.const b) (fun _ h => (hl _ h).mono d)
    (fun _ h => hh _ (d (Cart.mapsTo_boxMap _ _ h)))

lemma prim_hol {g : K → A} (hl : LiftsOn g S) (hs : S.OrdConnected) (ha : a ∈ S)
    {r} (m : kBall r x ⊆ S) (hh : Hol g (kBall r x)) :
    Hol (fun t => ∫ᶻ y in a..t, g y) (kBall r x) := by
  intro b hb d
  have h : Arc (fun t => ∫ᶻ y in x..(b t), g y) := by
    refine arc_boxZ (.const _) hb (fun _ ht =>
      hl.mono (box_set_sub hs (m mem_kBall) (m (d ht)))) (fun z hz => hh ?_ ?_)
    · simp only [boxMap_formula]
      exact (Arc.const x).add ((hb.sub (Arc.const x)).mul (Arc.const z))
    intro t ht
    rw [unitZ_set_k] at hz
    have : Price 0 z := by zprice +sign [hz.1,hz.2]
    beta_reduce
    rw [boxMap_formula,kBall_eq_disc,mem_disc,add_sub_cancel_left]
    zprice [this,(show High _ _ from d ht)]
  exact ((Arc.const _).add h).congr
    (fun _ ht => (prim_split hs hl ha (m mem_kBall) (m (d ht))).symm)

end

open Wave Echo
open Echo.Rays (Dir)

variable [Request] [Design] [Block]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma neck_of_primitive [ArcTheory] [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]
    [Neck.FamilyTheory] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {S : Set K} (m : ∀ x ∈ Neck.belt neckGap, angle (neckWidth*x) ∈ S)
    {g h : K → A} (hl : LiftsOn g S) (ha : ∀ x ∈ S, HolAt g x)
    (hd : ∀ x ∈ S, difZ g x 1 = h x)
    (hh : Neck.Both neckGap (fun x => h (angle (neckWidth*x)))) :
    Neck.Both neckGap (fun x => g (angle (neckWidth*x))) := by
  refine Neck.both_of_euler
    (hl.comp (lifts_angle.comp ((LiftsOn.const _).mul .id) (fun _ _ => trivial))
      (fun _ hx => m _ hx)) ?_
    ((Neck.Both.id neckGap_ok).smul (Paint.jac_both.1.smul hh))
  intro x hx
  simpa only [hd _ (m x hx), smul_eq_mul, mul_one] using
    (Paint.hasDifZ_neck (ha _ (m x hx))).dir_smul x

variable [Loom] {P : Plan} {Q : KMat 3 3} {w : ℝ} {σ : Dir} {f : Rail A}

namespace Paint

lemma integral [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [Channel.Theory] [GlyphAPI.Geometry] [GlyphAPI.Regularity]
    [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) :
    Glyph P Q w σ f.prim := by
  apply withRaw A
  intro T _ _ _ _
  have hs := lane_ord ho.w0
  have ha := lane_wall ho.w0
  have hl : LiftsOn f.prim.eval (onboard (lane w)) :=
    liftsOn_boxZ (f := fun z y => f z.1 z.2.1 y z.2.2.2)
      (.const wallAngle) LiftsOn.id.snd.snd.fst
      (hf.lifts.comp
        (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.fst.snd.fst
          (.pair LiftsOn.id.snd LiftsOn.id.fst.snd.snd.snd)))
        (fun _ hz => ⟨hz.1.1,box_set_sub hs ha hz.1.2 hz.2⟩))
  have hc q (hq : Price 0 q) : Channel.Color P σ (reach P) (f.prim q) :=
    (hf.color q hq).prim ho.bridge _ far_wall (Channel.edge_wall P).not_middle
  let b := bodyAngle burner
  have hb : b ∈ near w := near_burn ho.w0
  have e q (hq : Price 0 q) θ x (hx : x ∈ near w) n :
      f.prim q θ x n = f.prim q θ b n + ∫ᶻ y in b..x, f q θ y n :=
    prim_split hs (hf.lifts_radial q hq θ n) ha (ho.near_sub hb) (ho.near_sub hx)
  have radial q (hq : Price 0 q) θ n x r (hx : x ∈ lane w)
      (m : relBall r x ⊆ lane w)
      (hh : Hol (fun y => f q θ y n) (relBall r x)) :
      Hol (fun y => f.prim q θ y n) (relBall r x) := by
    obtain ⟨_,hx⟩ := exists_exact (lane_afloat ho.w0 hx).pos.ne'
    rw [relBall_eq_kBall _ hx] at m hh ⊢
    exact prim_hol (hf.lifts_radial q hq θ n) hs ha m hh
  have hnb := near_ord ho.w0
  have hm := ho.burn_center.not_middle
  obtain ⟨_,hh⟩ := hf.bound
  refine ⟨⟨_,hf.due_prim ho hh⟩,LiftsOn.coord_iff.mp hl,?_,hc,?_,?_,?_⟩
  · intro q hq θ x hx n t ht d
    exact prim_arc
      (fun _ hm => hf.lifts_radial _ (qball hq (d hm)) θ n)
      (fun y hy => hf.qhol q hq θ y hy n ht d) hs ha hx
  · intro q hq θ n
    refine neck_of_primitive (fun _ hz => ho.far_sub (far_closed (neck_interval hz)))
      (hl.comp (.pair (.const q) (.pair (.const θ) (.pair .id (.const n))))
        (fun _ hz => ⟨hq,hz⟩)) (fun x hx => ?_)
      (fun x hx => (hf.hasDifZ_prim ho q hq θ x hx n).difZ) (hf.both q hq θ n)
    have h := radial q hq θ n x _ hx ((hf.vista ho).stay _ hx)
      ((hf.vista ho).radial q hq θ x hx n)
    obtain ⟨_,hx⟩ := exists_exact (lane_afloat ho.w0 hx).pos.ne'
    rw [relBall_eq_kBall _ hx] at h
    exact ⟨_,h⟩
  · intro q hq θ θ' x hx n
    rw [e q hq θ x hx, e q hq θ' x hx, (hc q hq).neutral b far_burn hm θ θ' n]
    exact congrArg (_ + ·) (integralZ_congr (fun y hy =>
      hf.neutral q hq θ θ' y (box_set_sub hnb hb hx hy) n))
  · intro q hq θ x hx n
    refine hol_prod ?_ (fun z _ =>
      radial q hq θ (yaw Q z.1 z.2) x _ (ho.near_sub hx) ((near_stay ho.w0 hx).trans ho.near_sub)
        ((hf.vista_near ho).radial q hq θ x hx _))
    intro y hy z hz d
    have hd := near_stay ho.w0 hx hy
    have har := yaw_arc ho hz.fst (fun _ ht => (d ht).1) hz.snd
    refine (((hc q hq).hol_end ho.ready b far_burn hm n
        ((Arc.const θ).pair ((Arc.const b).pair har)) ?_).add
      (prim_arc
        (fun t _ => (hf.lifts_radial q hq θ (yaw Q (z t).1 (z t).2)).mono ho.near_sub)
        (fun u hu => hf.near_hol q hq θ u hu n ((Arc.const u).pair hz)
          (fun _ ht => ⟨self_relBall,d ht⟩)) hnb hb hd)).congr
        (fun _ _ => (e q hq θ y hd _).symm)
    intro t ht
    refine ⟨trivial, ⟨0,zero_mem_delta, by simp⟩, ?_⟩
    simpa only [yaw_zero ho.ortho] using yaw_ball ho.ortho ho.nonneg
      (d ht).1 (kBall_anti ho.lt.le (d ht).2)

/-! ## Wall division -/

section
variable [IntegrationTheory] [GlyphAPI.Geometry] [GlyphAPI.Regularity] [ArcTheory]
variable [GlyphAPI.Derivatives]
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

lemma peel_lifts (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (hz : WallZero f) :
    LiftsOn f.peelWall.eval (onboard (lane w)) := by
  have hs := lane_ord ho.w0
  have ha := lane_wall ho.w0
  have hd := hf.radialDeriv ho
  let g (z : K × Phase × K × KS2) (t : K) :=
    f.dx z.1 z.2.1 (Cart.boxMap wallAngle z.2.2.1 t) z.2.2.2
  have hl : LiftsOn (fun z => ∫ᶻ t, g z t ∂unitZ) (onboard (lane w)) := by
    refine liftsOn_boxZ (f:=g) (.const _) (.const _) ?_
    refine hd.lifts.comp (f:=fun z : (K × Phase × K × KS2) × K =>
        (z.1.1,z.1.2.1,Cart.boxMap wallAngle z.1.2.2.1 z.2,z.1.2.2.2)) ?_
      (fun _ h => ⟨h.1.1, box_set_sub hs ha h.1.2 (Cart.mapsTo_boxMap _ _ h.2)⟩)
    simp only [boxMap_formula]
    exact .pair LiftsOn.id.fst.fst (.pair LiftsOn.id.fst.snd.fst
      (.pair (.add (.const _) (.mul (.sub LiftsOn.id.fst.snd.snd.fst (.const _))
        LiftsOn.id.snd)) LiftsOn.id.fst.snd.snd.snd))
  refine hl.congr ?_
  rintro ⟨q,θ,x,n⟩ ⟨hq,hx⟩
  change x ∈ lane w at hx
  change Price 0 q at hq
  change (∫ᶻ t, f.dx q θ (Cart.boxMap wallAngle x t) n ∂unitZ) = f.peelWall q θ x n
  rw [Rail.peelWall,Channel.peel]
  rcases eq_or_ne x wallAngle with rfl|hne
  · simp only [boxMap_formula,sub_self,zero_mul,add_zero,integralZ_const,unitZ_mass,one_smul,
      Rail.dx,ite_eq_left]
  have hsub := hs.uIcc_subset ha hx
  have hdl := hd.lifts_radial q hq θ n
  have h := integralZ_eq_sub ((hf.lifts_radial q hq θ n).mono hsub)
    (hdl.mono hsub) (fun y hy => (radial_at hf ho q hq θ y
      (hsub (Set.uIoo_subset_uIcc_self hy)) n).hasDifZ 1)
  rw [boxZ_eq_unitZ (hdl.mono (box_set_sub hs ha hx)), Cart.content_k, hz q hq, sub_zero] at h
  rw [ite_eq_right hne, ← h, inv_smul_smul₀ (sub_ne_zero.mpr hne)]

end

variable [IntegrationTheory] [GlyphAPI.Geometry] [GlyphAPI.Regularity] [ArcTheory]
variable [GlyphAPI.Derivatives] [ElemTheory] [Channel.Theory] [Neck.NeckTheory]

lemma peel (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (hz : WallZero f) :
    Glyph P Q w σ f.peelWall := by
  have hn {x} (hx : x ∈ near w) : ExactPrice 0 (x-wallAngle) := by
    zprice [near_price ho.w0 hx, exactPrice_wallAngle]
  have e q θ x n (h : ExactPrice 0 (x-wallAngle)) :
      (x-wallAngle)⁻¹ • f q θ x n = f.peelWall q θ x n := by
    rw [Rail.peelWall, Channel.peel, ite_eq_right (sub_ne_zero.mp h.ne_zero)]
  obtain ⟨_,h⟩ := hf.bound
  constructor
  · exact ⟨_,hf.due_peelWall ho hz h⟩
  · exact withRaw A (fun _ => LiftsOn.coord_iff.mp (peel_lifts hf ho hz))
  · intro q hq θ x hx n
    rcases eq_or_ne x wallAngle with rfl|hne
    · simp only [Rail.peelWall, Channel.peel, ite_eq_left]
      exact (hf.radialDeriv ho).qhol q hq θ _ hx n
    · simp only [Rail.peelWall, Channel.peel, ite_eq_right hne]
      exact (Hol.const _).smul (hf.qhol q hq θ x hx n)
  · intro q hq
    exact (hf.color q hq).peel ho.broad (.inr (Channel.edge_wall P)) (fun _ => hz q hq)
  · intro q hq θ n
    have hp t (ht : t ∈ delta) : ExactPrice 0 (angle (neckWidth*t)-wallAngle) := by
      zprice [mem_disc.mp (Foundation.neck_small ht), exactPrice_wallAngle]
    exact ((Foundation.both_of_arc
      ((Foundation.neck_arc.sub (Arc.const _)).inv (fun _ ht => (hp _ ht).price)
        (hp _ zero_mem_delta).low)
      ⟨_,fun _ ht => (hp _ ht).inv.price⟩).smul (hf.both q hq θ n)).congr
      (fun _ ht => e _ _ _ _ (hp _ ht.2.1))
  · intro q hq θ θ' x hx n
    rw [← e _ _ _ _ (hn hx), ← e _ _ _ _ (hn hx), hf.neutral q hq θ θ' x hx n]
  · intro q hq θ x hx n
    exact (((Hol.id.fst.sub (Hol.const wallAngle)).inv
      (fun _ hy => hn (near_stay ho.w0 hx hy.1))).smul (hf.near_hol q hq θ x hx n)).congr
      (fun _ hy => e _ _ _ _ (hn (near_stay ho.w0 hx hy.1)))

lemma peelCos [GlyphAPI.Algebra] [GlyphAPI.Ground]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (hz : WallZero f) :
    Glyph P Q w σ f.peelCos := by
  have hr := ho.wide180.ready
  have h := (Channel.Color.radius σ hr).sub (Channel.Color.const σ hr wallAngle) hr
  refine ((Glyph.of_cool ho (h.peelCos ho.wide180.broad (fun _ _ _ => sub_self _))).smul
    (peel hf ho hz) ho).congr ho (fun q _ θ x _ n => ?_)
  unfold Rail.peelCos Rail.peelWall Channel.peelCos Channel.peel
  beta_reduce
  rcases eq_or_ne x wallAngle with rfl|hne
  · rw [ite_eq_left (show wallAngle = K.pi/2 from rfl), ite_eq_left rfl,
      ite_eq_left (show wallAngle = K.pi/2 from rfl), (HasDifZ.id.sub (HasDifZ.const _)).difZ,
      sub_zero, neg_one_smul]
  · rw [ite_eq_right (show x ≠ K.pi/2 from hne), ite_eq_right hne, ite_eq_right (show x ≠ K.pi/2 from hne),
      smul_eq_mul, smul_smul, mul_inv_cancel_right₀ (sub_ne_zero.mpr hne)]

end Paint

variable [ArcTheory] [ElemTheory] [Channel.Theory] [Neck.NeckTheory]
variable [GlyphAPI.Geometry] [GlyphAPI.Regularity]

theorem glyphIntegrals [GenericTheory] [IntegrationTheory]
    [Neck.ExpansionTheory] [Neck.FamilyTheory] : GlyphAPI.Integrals :=
  ⟨Paint.integral⟩

theorem glyphDivision [IntegrationTheory] [GlyphAPI.Derivatives]
    [GlyphAPI.Algebra] [GlyphAPI.Ground] : GlyphAPI.Division :=
  ⟨Paint.peel, Paint.peelCos⟩

end

/-!
## Movement

The subtlety in pulling back by a pose is preservation in the far
region, which overlaps the moving frame. Here we use Taylor expansion
in homogeneous coordinates. A directional derivative of the
degree `-k` homogeneous extension is a linear combination (coefficients
the input direction) of extensions of degree `-k-1`, formed from
rotation derivatives and multiplication by angular coefficients.
This makes every Taylor term an actual Glyph when evaluated in a Glyph
displacement, even though convergence to the pulled back field is
required and used only in the far region.
-/

section

open ZoomCalc Wave Echo
open Echo.Rays (Dir)

namespace Movement

variable {A : Type}

section
variable [Zoom] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [KmanTheory] [ArcTheory]

def ext (k : ℕ) (f : KS2 → A) (x : KV 3) :=
  ((krad x)⁻¹ ^ k) • f (KSph.toSph x)

def step (k : ℕ) (f : KS2 → A) (v : KV 3) (n : KS2) :=
  (-(k : K) * (n.1 ⬝ᵥ v)) • f n + ∑ i, cross3 n.1 v i • kRderiv i f n

lemma ext_deriv (k : ℕ) {x : K → KV 3} {t v}
    (hx : HasDifZ x t 1 v) (hne : x t ≠ 0)
    {r : ℝ} {f : KS2 → A} (hf : Hol f (kBall r (KSph.toSph (x t)))) :
    difZ (fun u => ext k f (x u)) t 1 =
      ext (k+1) (step k f v) (x t) := by
  have hr := ((hx.comp (holAt_krad hne)).congr_value (hasDifZ_krad hne v).difZ)
  have hn := ((hx.comp (holAt_toSph hne)).congr_value (hasDifZ_toSph hne v).difZ)
  have d := hf.hasDifZ_comp_ks2 (g:=fun u => KSph.toSph (x u)) hn
  unfold ext
  rw [(((hr.inv (krad_nonzero hne)).pow k).smul d).difZ, step, smul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [smul_smul]
    refine congrArg (· • _) ?_
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow, pow_succ, pow_succ]
      ring
  · rw [kcross3_smul,kcross3_sub,kcross3_smul,kcross3_self,smul_zero,sub_zero]
    simp only [Finset.smul_sum,smul_smul,Pi.smul_apply,smul_eq_mul,pow_succ,mul_assoc]

omit [KmanTheory] [ArcTheory] [Arcs A] [Cart A] in
lemma ext_step (k : ℕ) (f : KS2 → A) (v : KV 3) (x : KV 3) :
    ext (k+1) (step k f v) x =
      ∑ i, v i • ext (k+1) (step k f (Pi.single i 1)) x := by
  let L : KV 3 →ₗ[K] A := {
    toFun := fun w => ext (k+1) (step k f w) x
    map_add' := by
      intro u w
      unfold ext
      rw [← smul_add]
      congr 1
      unfold step
      rw [kcross3_add,dotProduct_add,mul_add,add_smul,add_add_add_comm]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro a w
      rw [RingHom.id_apply]
      unfold ext
      rw [smul_comm a]
      congr 1
      unfold step
      rw [kcross3_smul, dotProduct_smul, smul_eq_mul, mul_left_comm _ a]
      simp only [smul_add, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul]
  }
  have h : v = ∑ i, v i • (Pi.single i 1 : KV 3) := by
    ext; simp [Finset.sum_apply, Pi.single_apply]
  exact (congrArg L h).trans (by rw [map_sum]; simp only [map_smul]; rfl)

lemma recurrence (k : ℕ) {x : K → KV 3} {v}
    (hx : ∀ t ∈ delta, HasDifZ x t 1 v) (hne : ∀ t ∈ delta, x t ≠ 0)
    {r : ℝ} {f : KS2 → A} (hf : ∀ t ∈ delta, Hol f (kBall r (KSph.toSph (x t))))
    (ha : ∀ i, Arc (fun t => ext (k+1) (step k f (Pi.single i 1)) (x t)))
    (j) :
    coeffZ (fun t => ext k f (x t)) (j+1) =
      ((j+1 : ℕ) : K)⁻¹ • ∑ i, v i •
        coeffZ (fun t => ext (k+1) (step k f (Pi.single i 1)) (x t)) j := by
  have suc (g : K → A) : coeffZ g (j+1) =
      ((j+1 : ℕ) : K)⁻¹ • coeffZ (fun t => difZ g t 1) j := by
    rw [coeffZ, coeffZ, iterZ_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul]
  let h (t : K) i := ext (k+1) (step k f (Pi.single i 1)) (x t)
  have e t (ht : t ∈ delta) :
      difZ (fun u => ext k f (x u)) t 1 = ∑ i, v i • h t i :=
    (ext_deriv k (hx t ht) (hne t ht) (hf t ht)).trans (ext_step ..)
  rw [suc]
  congr 1
  refine Eq.trans (b:=coeffZ (fun t => ∑ i, v i • h t i) j) (coeffZ_congr ?_ j) ?_
  · filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)] with t ht using e t ht
  rw [coeffZ_sum]
  · exact Finset.sum_congr rfl (fun i _ => (ha i).coeffZ_const_smul _ _)
  · exact fun i _ => (Arc.const _).smul (ha i)

variable {r : ℝ} {v : KV 3}

omit [ArcTheory] in
lemma line_exact (hv : Price 0 v) (n : KS2) {t} (ht : t ∈ delta) :
    ExactPrice 0 (n.1 + t • v) := by
  zprice [exactPrice_ksph_val n, mem_delta.mp ht, hv]

lemma line_arc (hr : 0 ≤ r) (hv : Price r v) (n : KS2)
    (k : ℕ) {f : KS2 → A} (hf : Hol f (kBall r n)) :
    Arc (fun t => ext k f (n.1 + t • v)) := by
  have he t (ht : t ∈ delta) : ExactPrice 0 (krad (n.1 + t • v)) := by
    exact (line_exact (hv.mono hr) n ht).krad
  have hx := Arc.line n.1 v
  refine (((hx.krad (fun _ ht => line_exact (hv.mono hr) n ht)).inv
    (fun _ ht => (he _ ht).price) (he _ zero_mem_delta).low).pow k).smul
    (hf (hx.toSph (fun _ ht => line_exact (hv.mono hr) n ht)) (fun t ht => ?_))
  have m := (tightZ_toSph 2).mapsTo hr _ (exactPrice_ksph_val n)
  rw [KSph.toSph_val_self] at m
  apply m
  rw [kBall_eq_disc,mem_disc,add_sub_cancel_left]
  zprice [hv, mem_delta.mp ht]

end

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {Q : KMat 3 3} {w : ℝ} {σ : Dir}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : Rail A}

variable [GlyphAPI.Algebra] [GlyphAPI.Ground] [GlyphAPI.Derivatives] [Channel.Theory]

lemma glyph_step (ho : GlyphOK P Q w) (hf : Glyph P Q w σ f) (k : ℕ) (v) :
    Glyph P Q w σ (fun q θ x => step k (f q θ x) v) := by
  let L : KV 3 →ₗ[K] K := {
    toFun := fun u => u ⬝ᵥ v
    map_add' := fun _ _ => add_dotProduct ..
    map_smul' := fun _ _ => smul_dotProduct ..
  }
  let M : KV 3 →ₗ[K] KV 3 := {
    toFun := fun u => cross3 u v
    map_add' := fun _ _ => add_kcross3 ..
    map_smul' := fun _ _ => smul_kcross3 ..
  }
  have hd := Glyph.dir (σ:=σ) ho
  exact (((Glyph.const ho (-(k : K))).mul (hd.linear ho L) ho).smul hf ho).add
    (Glyph.sum ho (fun i _ => ((hd.linear ho M).apply i).smul (hf.kRderiv ho i) ho)) ho

variable [GlyphAPI.Regularity] [KmanTheory] [ArcTheory]
variable {v : Rail (KV 3)}

lemma Taylor (ho : GlyphOK P Q w) (hv : Glyph P Q w σ v)
    (hp : Due (far P) (2*P.p) v)
    (j k : ℕ) (hf : Glyph P Q w σ f) :
    ∃ g : Rail A, Glyph P Q w σ g ∧
      ∀ q, Price 0 q → ∀ θ, ∀ x ∈ far P, ∀ n : KS2,
      coeffZ (fun t => ext k (f q θ x) (n.1 + t • v q θ x n)) j = g q θ x n := by
  have hr : 0 ≤ 2*P.p := by zprice [ho.nonneg]
  induction j generalizing k f with
  | zero =>
    exact ⟨f, hf, fun _ _ _ _ _ _ => by
      rw [coeffZ_zero,zero_smul,add_zero,ext,KSph.krad_val,KSph.toSph_val_self,
        inv_one,one_pow,one_smul]⟩
  | succ j ih =>
    have hs i := glyph_step ho hf k (Pi.single i 1)
    choose g hg he using fun i => ih (k+1) (hs i)
    refine ⟨_, (Glyph.const ho (((j+1 : ℕ) : K))⁻¹).smul
      (Glyph.sum (s:=Finset.univ) ho (fun i _ => (hv.apply i).smul (hg i) ho)) ho,
      fun q hq θ x hx n => ?_⟩
    have d := hp q hq θ x hx n
    refine (recurrence k (v:=v q θ x n)
      (fun _ _ => ((HasDifZ.const _).add (HasDifZ.id.smul (HasDifZ.const _))).congr_value
        (by rw [smul_zero,add_zero,zero_add,one_smul]))
      (fun _ ht => (line_exact (d.mono hr) n ht).ne_zero)
      (fun _ _ => (hf.vista_far ho).angular q hq θ x hx _)
      (fun i => line_arc hr d n _ (((hs i).vista_far ho).angular q hq θ x hx n)) j).trans ?_
    exact congrArg (_ • ·) (Finset.sum_congr rfl
      (fun i _ => congrArg (_ • ·) (he i q hq θ x hx n)))

variable {ψ : Rail KS2}

lemma far_approx (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (hs : Pose P Q w σ ψ)
    (r : ℝ) :
    ∃ g, Glyph P Q w σ g ∧ Due (far P) r
      (fun q θ x n => f q θ x (ψ q θ x n) - g q θ x n) := by
  let d := mon 1
  let u : Rail (KV 3) := fun q θ x n => d⁻¹ • ((ψ q θ x n).1 - n.1)
  have hd : ExactPrice 1 d := by unfold d; zprice []
  have hu : Glyph P Q w σ u :=
    (Glyph.const ho _).smul (hs.glyph.sub (Glyph.dir ho) ho) ho
  have hp : Due (far P) (2*P.p) u := by
    intro q hq θ x hx n
    unfold u
    zprice [hd, hs.outer q hq θ x hx n, ho.tier.2]
  choose g hg he using fun j => Taylor ho hu hp j 0 hf
  obtain ⟨b,hb⟩ := hf.bound
  obtain ⟨k,hk⟩ := exists_nat_gt (r-b)
  refine ⟨_, Glyph.sum (s:=Finset.range k) ho
    (fun j _ => (Glyph.const ho (d^j)).smul (hg j) ho), fun q hq θ x hx n => ?_⟩
  let G (t : K) := ext 0 (f q θ x) (n.1 + t • u q θ x n)
  have ha : Arc G :=
    line_arc (by zprice [ho.nonneg]) (hp q hq θ x hx n) n 0
      ((hf.vista_far ho).angular q hq θ x hx n)
  have gd : G d = f q θ x (ψ q θ x n) := by
    unfold G ext u
    rw [smul_inv_smul₀ hd.ne_zero, add_sub_cancel, KSph.toSph_val_self, pow_zero, one_smul]
  have ge j : coeffZ G j = _ := he j q hq θ x hx n
  have gj t : Price b (G t) := by
    unfold G ext
    rw [pow_zero,one_smul]
    exact hb q hq θ x (ho.far_sub hx) _
  simpa only [gd,ge] using (ha.price_sub_sum_range (fun _ _ => gj _) zero_lt_one hd.price k).mono
    (show r ≤ b+k*(1 : ℝ) from by rw [mul_one]; linarith)

lemma pose [GlyphAPI.Geometry] [ElemTheory] [Neck.NeckTheory]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (hs : Pose P Q w σ ψ) :
    Glyph P Q w σ (fun q θ x n => f q θ x (ψ q θ x n)) := by
  obtain ⟨_,hb⟩ := hf.bound
  have hp : Due (lane w) _ (fun q θ x n => f q θ x (ψ q θ x n)) :=
    fun q hq θ x hx n => hb q hq θ x hx _
  have h := Foundation.far_closed ho ⟨_,hp.restrict ho.far_sub⟩ (far_approx hf ho hs)
  refine ⟨⟨_,hp⟩,?_,?_,fun _ hq => (h _ hq).1,fun _ hq => (h _ hq).2,?_,?_⟩
  · have hl : LiftsOn ψ.eval (onboard (lane w)) :=
      (liftsOn_toSph.comp hs.glyph.lifts
        (fun _ _ => (exactPrice_ksph_val _).ne_zero)).congr
        (fun _ _ => KSph.toSph_val_self _)
    intro i
    exact (hf.lifts_coord i).comp
      (.pair (.fst .id) (.pair (.fst (.snd .id)) (.pair LiftsOn.id.snd.snd.fst hl)))
      (fun _ hd => ⟨hd.1,hd.2⟩)
  · intro q hq θ x hx n p ha m
    have ar : Arc (fun t => ψ (p t) θ x n) :=
      KSph.arc_iff.mpr (hs.glyph.qhol q hq θ x hx n ha m)
    have hh := ha.pair ((Arc.const θ).pair ((Arc.const x).pair ar))
    rcases far_or_near P hx with hf'|hn
    · exact hf.hol_far ho q hq θ x hf' n hh (fun _ ht =>
        ⟨m ht,mem_kBall,self_relBall,(hs.outer _ (Paint.qball hq (m ht)) θ x hf' n).high
          (by zprice [ho.tier.2])⟩)
    · refine (hf.vista_near ho).hol q hq θ x hn (ψ q θ x n) hh (fun t ht =>
        ⟨m ht,mem_kBall,self_relBall,?_⟩)
      have g := hs.equivariant q hq (p t) (Paint.qball hq (m ht)) θ θ x hn 0 n
      simp only [yaw_zero ho.ortho] at g
      exact g.high ho.width.2
  · intro q hq θ θ' x hx n
    rw [hf.neutral q hq θ θ' x hx]
    exact congrArg _ (Subtype.ext (hs.glyph.neutral q hq θ θ' x hx n))
  · intro q hq θ x hx n z hz m
    let l (t : K) := ψ q θ (z t).1 (yaw Q (z t).2.1 (z t).2.2)
    refine Paint.untwist hf ho hq hx (.const q) (.const θ) hz.fst hz.snd.fst
      (l:=l) (KSph.arc_iff.mpr (hs.glyph.near_hol q hq θ x hx n hz m)) (n:=ψ q θ x n)
      (fun t ht => ⟨mem_kBall,(m ht).1,(m ht).2.1,?_⟩)
    exact kBall_trans
      (hs.stays q hq θ x hx _ _ (m ht).1 _ (Yaw.move ho.ortho (m ht).2.2 _))
      ((hs.equivariant q hq q hq θ θ x hx _ n).high ho.width.2)

end Movement

/-! ## Providers -/

variable [Request] [Design] [Block] [Loom]

theorem glyphMovement [ArcTheory] [ElemTheory] [Channel.Theory] [KmanTheory] [Neck.NeckTheory]
    [GlyphAPI.Geometry] [GlyphAPI.Regularity] [GlyphAPI.Algebra] [GlyphAPI.Ground]
    [GlyphAPI.Derivatives] : GlyphAPI.Movement :=
  ⟨fun hf ho => Movement.pose hf ho⟩

theorem glyphTheory
    [GlyphAPI.Geometry] [GlyphAPI.Regularity] [GlyphAPI.Algebra] [GlyphAPI.Ground]
    [GlyphAPI.Families] [GlyphAPI.Derivatives] [GlyphAPI.Integrals] [GlyphAPI.Division]
    [GlyphAPI.Movement] : GlyphTheory := by
  constructor <;> infer_instance

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Pulse.glyphAlgebra
  SmoothBranching.ADS.Screen.Pulse.glyphGround
  SmoothBranching.ADS.Screen.Pulse.glyphDerivatives
  SmoothBranching.ADS.Screen.Pulse.glyphIntegrals
  SmoothBranching.ADS.Screen.Pulse.glyphDivision
  SmoothBranching.ADS.Screen.Pulse.glyphMovement
  SmoothBranching.ADS.Screen.Pulse.glyphTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
