module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Negative
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionRescale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drain

/-!
# The compact page

Return from physical Einstein density to compact covariant conventions.
The resulting price account and field are used per slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction

open Bill Ax Cal Ultra Filter Topology MeasureTheory ZoomCalc
open scoped ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Shutter WAction EE.Spot

/-! ## Conversion identities -/

/-- Compact metric and covariant forcing in the centered body frame. -/
structure Page where
  a : Rim
  δ : ℝ
  g : Field4
  f : Field4

def raiseC (μ : ℝ) (u h : M4) := (2*μ) • EE.raise u h

/-- Zeroth-order part from varying the conversion of covariant compact error. -/
def off (μ : ℝ) (u h e : M4) : M4 :=
  (2*μ) • (EE.linInv u h * e * u + u * e * EE.linInv u h) +
    raiseC (EE.linVol μ u h) u e

def ticket (g f : Field4) (x : X4) : M4 :=
  - (((omegaR x)^2)⁻¹ • raiseC (vol g x) (g x)⁻¹ (f x))

namespace Page

def cell (p : Page) : Cell :=
  ⟨p.a,p.δ,p.g,ticket p.g p.f⟩

def defect (p : Page) := WAction.B omegaR p.g

def drain (p : Page) := resDiv omegaR p.g p.f

def remaining (p : Page) (k : TensorField) (x : X4) :=
  p.f x + dB omegaR p.g (p.cell.printField k) x

end Page

theorem grow (μ : ℝ) (u h f : M4) :
    raiseC μ u (h+f) = raiseC μ u h + raiseC μ u f := by
  rw [raiseC,EE.raise_add,smul_add]
  rfl

theorem undo {μ : ℝ} {g : M4} (hm : μ ≠ 0) (hg : g.det ≠ 0) (e : M4) :
    (2*μ)⁻¹ • EE.raise g (raiseC μ g⁻¹ e) = e := by
  rw [raiseC,EE.raise_smul,inv_smul_smul₀ (mul_ne_zero (by norm_num) hm),
    EE.raise,EE.raise, ← mul_assoc, ← mul_assoc,Matrix.mul_nonsing_inv _ hg.isUnit,one_mul,
    mul_assoc,Matrix.nonsing_inv_mul _ hg.isUnit,mul_one]

theorem ticket_zero {g f : Field4} {x : X4} (h : f x = 0) :
    ticket g f x = 0 := by simp [ticket,raiseC,h,EE.raise]

theorem ticket_symm {g f : Field4} {x : X4} (hg : (g x).IsSymm) (hf : (f x).IsSymm) :
    (ticket g f x).IsSymm := by
  have : (EE.raise (g x)⁻¹ (f x)).IsSymm := by
    rw [Matrix.IsSymm,EE.raise,Matrix.transpose_mul,Matrix.transpose_mul,hg.inv,hf,mul_assoc]
  exact ((this.smul _).smul _).neg

theorem physical_vol (g : Field4) :
    physVol omegaR (vol g) = vol (uncomp g) := by
  funext x
  rw [physVol,smul_eq_mul]
  refine Eq.trans ?_ (vol_smul (g := g) (by simp) (x := x) (fun _x => ((omegaR _x)^2)⁻¹)).symm
  rw [inv_pow, ← pow_mul]

theorem physical_inv {x : X4} (hn : omegaR x ≠ 0) (g : Field4) :
    (uncomp g x)⁻¹ = ((omegaR x)^2) • (g x)⁻¹ := by
  rw [uncomp, inv_smul (inv_ne_zero (pow_ne_zero _ hn)), inv_inv]

theorem ticket_phys (g f : Field4) :
    ticket g f = fun x => (-2 : ℝ) •
      (vol (uncomp g) x • EE.raise (uncomp g x)⁻¹ (uncomp f x)) := by
  rw [← physical_vol]
  funext x
  by_cases h : omegaR x = 0
  · simp [h,ticket,physVol]
  rw [physical_inv h,ticket,raiseC,uncomp,physVol,smul_eq_mul,
    EE.raise_smul,EE.raise,EE.raise,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    ← neg_smul]
  simp only [smul_smul]
  congr 1
  field_simp

private theorem spill_raw (g h : WAction.Raw.MJ (Fin 4) ℝ) (u : M4) (hu : u.IsSymm)
    (μ : ℝ) :
    WAction.Raw.dS (g,u,μ) h =
      raiseC μ u (WAction.Raw.dB (g,u,0) h) + off μ u h.1 (WAction.Raw.B (g,u,0)) := by
  rw [Raw.dS_eq _ _ hu, Raw.dB_eq, EE.linDensity, EE.linRaise, add_assoc
    (EE.raise _ _) (_ * _ * _), smul_add, add_assoc]
  rfl

theorem spill (g h : Field4) (x : X4) (hg : (g x).IsSymm) :
    dS omegaR (vol g) g h x =
      raiseC (vol g x) (g x)⁻¹ (dB omegaR g h x) +
      off (vol g x) (g x)⁻¹ (h x) (WAction.B omegaR g x) :=
  spill_raw (wjet omegaR g x) (wjet omegaR h x) _ hg.inv _

namespace Page

structure Interior (p : Page) (x : X4) : Prop where
  nice : Cal.nice omegaR x
  ne : omegaR x ≠ 0
  metric : IsMetricAt p.g x

namespace Interior

variable {p : Page} {x : X4} (i : p.Interior x)
include i

theorem nhds : ∀ᶠ y in 𝓝 x, p.Interior y :=
  ((i.nice.eventually.and (i.nice.eventually_ne i.ne)).and i.metric.eventually).mono
    fun _ e => ⟨e.1.1,e.1.2,e.2⟩

theorem uncomp_nice {h : Field4} (hh : niceM h x) : niceM (uncomp h) x :=
  hh.smul ((i.nice.pow 2).inv (pow_ne_zero _ i.ne))

variable [WAction.Theory]

theorem facts : WAction.Interior omegaR p.g x :=
  WAction.Theory.interior (by simp) i.nice i.metric i.ne

theorem physical : IsMetricAt (uncomp p.g) x := i.facts.phys_metric

theorem record :
    densityB p.cell.body x = ((omegaR x)^2)⁻¹ •
      raiseC (vol p.g x) (p.g x)⁻¹ (p.defect x) := by
  have e := i.facts.phys_S (vol p.g)
  rw [physical_vol] at e
  have w := pow_ne_zero 2 i.ne
  exact (inv_smul_smul₀ w _).symm.trans (congrArg (_ • ·) e.symm)

theorem divergence [EE.Theory] (hf : niceM p.f x) (hs : (p.f x).IsSymm) :
    divDen p.cell.body p.cell.F x =
      (-2 * ((omegaR x)^3)⁻¹ * vol p.g x) • ((p.g x)⁻¹ *ᵥ p.drain x) := by
  let g := uncomp p.g
  let f := uncomp p.f
  have e : p.drain x = omegaR x • divCov g f x :=
    divC_phys (by simp) i.nice i.ne i.metric hf hs
  have hz : niceM (fun y => vol g y • EE.raise (g y)⁻¹ (f y)) x :=
    let n := i.physical.nice.inv i.physical.det_ne
    ((n.mul (i.uncomp_nice hf)).mul n).smul i.physical.nice_vol
  change divDen (uncomp p.g) (ticket p.g p.f) x = _
  rw [ticket_phys, (divDen_linear _).smul _ hz,
    i.physical.divDen_raise i.physical.isVolumeAt (i.uncomp_nice hf)]
  rw [physical_inv i.ne, ← physical_vol, physVol,smul_eq_mul,e,
    Matrix.smul_mulVec, Matrix.mulVec_smul]
  simp only [smul_smul,g,f]
  congr 1
  have := i.ne
  field_simp

theorem residual {k : TensorField} (hh : niceM (p.cell.printField k) x) :
    (omegaR x)^2 • p.cell.error k x =
      raiseC (vol p.g x) (p.g x)⁻¹ (p.remaining k x) +
      off (vol p.g x) (p.g x)⁻¹ (p.cell.printField k x) (p.defect x) := by
  have e : uncomp (p.cell.printField k) =ᶠ[𝓝 x] p.cell.avg k :=
    i.nhds.mono fun _ t => inv_smul_smul₀ (pow_ne_zero _ t.ne) _
  have z : dS omegaR (vol p.g) p.g (p.cell.printField k) x =
      (omegaR x)^2 • linB p.cell.body (p.cell.avg k) x := by
    rw [i.facts.phys_dS _ hh,physical_vol]
    exact congrArg (_ • ·) ((linDensity_linear _ _ _).congr (i.uncomp_nice hh) e)
  rw [Cell.error,smul_sub,← z,spill _ _ _ i.metric.isSymm,remaining,grow,
    show p.cell.F = ticket p.g p.f from rfl,ticket,smul_neg,
    smul_inv_smul₀ (pow_ne_zero _ i.ne), sub_neg_eq_add,add_assoc (raiseC _ _ (p.f x))]
  exact add_comm ..

end Interior
end Page

/-! ## Prices for going from compact error to physical density -/

variable [Zoom] {x : Hy X4} {a b : Hy ℝ}

theorem Lens.raise {k : ℕ∞} {u h : Hy Field4} (hu : Lens k 1 u x) (hh : Lens k a h x) :
    Lens k a (fun y => EE.raise (u y) (h y)) x :=
  (hu.mm₁ hh).mm₂ hu

theorem Lens.grow {k : ℕ∞} {g h : Hy Field4}
    (hg : Lens k 1 g x) (hl : 1 ≲[thin] (g x).det) (hh : Lens k a h x) :
    Lens k a (fun y => raiseC (vol g y) (g y)⁻¹ (h y)) x :=
  ((Lens.fixed _).mul₁ (hg.det.root hl)).smul₁ ((hg.inv_matrix hl).raise hh)

theorem Lens.spill {k : ℕ∞} {μ : Hy (X4 → ℝ)} {u h e : Hy Field4}
    (hm : Lens k 1 μ x) (hu : Lens k 1 u x) (hh : Lens k a h x) (he : Lens k b e x) :
    Lens k (a*b) (fun y => off (μ y) (u y) (h y) (e y)) x := by
  have j : Lens k a (fun y => EE.linInv (u y) (h y)) x :=
    ((hu.mm₁ hh).mm₂ hu).neg
  have p : Lens k a (fun y => EE.pair (u y) (h y)) x :=
    (hu.bilinear pairing hh).mono (by aprice [])
  have v : Lens k a (fun y => EE.linVol (μ y) (u y) (h y)) x :=
    ((Lens.fixed _).mul₁ hm).mul₁ p
  exact (((Lens.fixed _).mul₁ hm).smul₁
    (((j.mm he).mm₂ hu).add (((hu.mm₁ he).mm j).mono (by aprice [])))).add
    (((Lens.fixed _).mul₁ v).smul (hu.raise he))

theorem off_price {μ : Hy ℝ} {u h e : Hy M4}
    (hm : μ ≲[thin] 1) (hu : ‖u‖ ≲[thin] 1)
    (hh : ‖h‖ ≲[thin] a) (he : ‖e‖ ≲[thin] b) :
    ‖off μ u h e‖ ≲[thin] a*b :=
  (Lens.spill (k := 0) (x := 0) (.constR hm) (.const hu) (.const hh) (.const he)).val

theorem undo_price {g : Hy Field4} {e : Hy M4}
    (hg : ‖g x‖ ≲[thin] 1) (hl : 1 ≲[thin] (g x).det)
    (h : ‖raiseC (vol g x) (g x)⁻¹ e‖ ≲[thin] a) :
    ‖e‖ ≲[thin] a := by
  have p := vol_high hl
  have i : (2*vol g x)⁻¹ ≲[thin] 1 := by aprice [p]
  have t := (Lens.constR (k := 0) (x := x) i).smul₁ ((Lens.const hg).raise (.const h))
  refine Budget.Bound.trans (.of_ev_eq ?_) t.val
  have ne : Ev (vol g x ≠ 0 ∧ (g x).det ≠ 0) := by aprice [p,hl]
  exact ne.mono fun n => congrArg norm (undo n.1 n.2 e).symm

theorem Shutter.Safe.factor {ε : Hy ℝ} (s : Safe x)
    (hd : Ev (depth x ≠ 0)) (he : ε ≲[thin] depth x) :
    Lens ⊤ ((depth x ^ 2)⁻¹) (blow ε x (fun v => ((omegaR v)^2)⁻¹)) 0 := by
  have w := s.omega_price
  have j : Lens ⊤ (depth x) (blow ε x omegaR) 0 := by
    have h : ε ≲[thin] 1 := he.trans s.deep.real
    exact (((s.omega.motion h).mono he).add (.constR w.1)).eq
      (.of_forall fun _ => (sub_add_cancel _ _).symm)
  have a : Lens ⊤ (depth x^2) (blow ε x (fun v => (omegaR v)^2)) 0 := by
    simp only [sq]
    exact j.mul j
  have e : blow ε x (fun v => (omegaR v)^2) 0 ≐[thin] depth x ^ 2 := by
    simp only [blow,smul_zero,add_zero]; aprice [w]
  exact (a.inv (by aprice [e,hd]) e.2).mono (by aprice [e])

/-- A glance at the compact data. Costs: input forcing `f`, background
error `τ`, drained price `q'`. We permit a wall cutoff in thin-price sense. -/
structure Glance (p : Hy Page) (f τ q' : ℝ) (x : Hy X4) : Prop where
  metric : Lens 3 1 p.g x
  low : 1 ≲[thin] (p.g x).det
  fast : Rapid p.δ 1 p.g x
  source : Rapid p.δ (stepR f) p.f x
  error : Lens 1 (stepR τ) p.defect x
  either : Ev (p.f =ᶠ[𝓝 x] 0) ∨
    (p.δ ≲[thin] depth x ∧ ‖p.drain x‖ ≲[thin] stepR q')

structure Sheet (p : Hy Page) (r f τ q : ℝ) : Prop extends Foundation p.cell r where
  sym : Ev (∀ x, (p.g x).IsSymm ∧ (p.f x).IsSymm)
  contents {y v : Hy X4} (hy : Ev (p.cell.Within y)) (hv : ‖v‖ ≺[thin] 1) :
    Glance p f τ (q+3*r) (p.a.seat v y)
  blank {y v : Hy X4} (hy : Ev (p.cell.Within y)) (hv : ‖v‖ ≺[thin] 1)
    (ht : Ev (p.a.m * y 0 < -92)) : Ev (p.f (p.a.seat v y) = 0)

variable {p : Hy Page} {r f τ q : ℝ}

namespace Sheet

variable (s : Sheet p r f τ q)
include s

theorem width : p.δ ≐[thin] stepR r := s.rate

theorem count : Ev (p.δ ≠ 0) := s.ne

omit s [Zoom] in
theorem ticket_germ (hz : Ev (p.f =ᶠ[𝓝 x] 0)) :
    Ev (p.cell.F =ᶠ[𝓝 x] 0) :=
  hz.mono fun h => h.mono fun _ e => ticket_zero e

section

variable (g : Glance p f τ (q+3*r) x)
include g

theorem metric : Ev (IsMetricAt p.g x) := by
  have h : Ev ((p.g x).det ≠ 0) := by aprice [g.low]
  filter_upwards [g.metric.smooth,s.sym,h] with _ t u v
  exact ⟨niceM_real.mpr t,.of_forall fun _ => (u _).1,v⟩

variable (hx : Safe x)
include hx

theorem force : Rapid p.δ (stepR (f-2*r)) p.cell.F x := by
  rcases g.either with h | ⟨l,_⟩
  · have z : Rapid p.δ (stepR (f-2*r)) (fun _ => (0 : M4)) x := Lens.zero
    exact z.blow_congr (ticket_germ h)
  · have j : Lens ⊤ (stepR f)
        (blow p.δ x (fun y => raiseC (vol p.g y) (p.g y)⁻¹ (p.f y))) 0 :=
      g.fast.grow (by simpa [blow] using g.low) g.source
    have d : Ev (depth x ≠ 0) := by aprice [l,s.count]
    exact ((hx.factor d l).smul j).neg.mono (by eprice [l,s.width])

variable (hd : Ev (0 < depth x))
include hd

theorem interior : Ev (p.Interior x) := by
  filter_upwards [hx.omega.smooth,hx.omega_ne hd,s.metric g]
    with _ a b c
  exact ⟨a,b,c⟩

variable [WAction.Theory]

theorem density : Lens 1 (stepR τ / depth x^2)
    (blow (depth x) x (densityB p.cell.body)) 0 := by
  have v := s.interior g hx hd
  have m : Lens 1 (stepR τ)
      (fun y => raiseC (vol p.g y) (p.g y)⁻¹ (p.defect y)) x :=
    (g.metric.low (by decide)).grow g.low g.error
  have i := hx.factor (hd.mono fun h => h.ne') (.refl _)
  have w : Lens 1 (stepR τ / depth x^2)
      (blow (depth x) x (fun y => ((omegaR y)^2)⁻¹ •
        raiseC (vol p.g y) (p.g y)⁻¹ (p.defect y))) 0 :=
    ((i.low le_top).smul (m.magnify hx.deep.real)).mono (by aprice [])
  exact w.blow_congr (v.mono fun t => t.nhds.mono fun _ e => e.record)

theorem cost [EE.Theory] : CostHere p.cell x τ q := by
  refine ⟨g.low,s.density g hx hd,?_⟩
  rcases g.either with h | ⟨l,d⟩
  · have e : Ev (‖divDen p.cell.body p.cell.F x‖ = 0) := by
      filter_upwards [ticket_germ h] with _ t
      rw [← (divDen_linear _).congr (h := fun _ => 0) (fun _ _ => nice_const _) t.symm,
        (divDen_linear _).zero,norm_zero]
    aprice [e]
  · have e := (((s.interior g hx hd).and (g.source.smoothNear s.count)).and s.sym).mono
      fun w => congrArg norm (w.1.1.divergence (niceM_real.mpr w.1.2) (w.2 x).2)
    simp only [norm_smul] at e
    have v : vol p.g x ≲[thin] 1 := (g.metric.det.root g.low).real
    eprice [v,(g.metric.inv_matrix g.low).val,d,hx.omega_price,l,s.width,e,
      applyMat_price (p.g x)⁻¹ (p.drain x)]

end

theorem ledger : Ledger p.cell r (stepR (f - 2*r)) where
  toFoundation := s.toFoundation
  sym := s.sym.mono fun h x => ⟨(h x).1,ticket_symm (h x).1 (h x).2⟩
  atSeat _ _ hy hv :=
    let g := s.contents hy hv
    ⟨g.metric,g.fast,s.force g (s.seated hy hv).safeAt⟩
  start _ _ hy hv ht := (s.blank hy hv ht).mono ticket_zero

theorem sleeve [EE.Theory] [WAction.Theory] :
    Sleeve p.cell r (f - 2*r) τ q :=
  ⟨s.ledger,fun h => s.cost (s.contents h.hood h.small) h.safe h.deep⟩

theorem reveal (h : Focus p.cell r x) :
    Ev (p.Interior x) ∧ Lens 3 1 p.g x ∧ (1 ≲[thin] (p.g x).det) ∧
    Lens 1 (stepR τ) p.defect x := by
  obtain ⟨y,t,e⟩ := h.cover
  have w := s.contents t.hood t.small
  have i := s.interior w t.safe t.deep
  refine ⟨?_,w.metric.point (e.mono fun h => h.symm),?_,w.error.point (e.mono fun h => h.symm)⟩
  · filter_upwards [i,e] with _ v eqn
    rw [eqn]
    exact v
  · have l : 1 ≲[thin] (p.g (p.cell.send 0 y)).det := w.low
    aprice [l,e.mono fun h => congrArg (fun v => (p.g v).det) h]

end Sheet

/-! ## Compact solution -/

structure Discount (r f τ q : ℝ) : Prop where
  width : 0 ≤ r
  recovery : q ≤ τ + (f - 2*r) - 2*r

structure ProofSheet (p : Hy Page) (k : Hy TensorField) (r f τ q : ℝ) :
    Prop extends Sheet p r f τ q where
  discount : Discount r f τ q
  grant : Grant p.cell k (stepR (f - 2*r - r)) (stepR q)

namespace ProofSheet

variable {k : Hy TensorField} (s : ProofSheet p k r f τ q)
include s

section

variable (h : Focus p.cell r x)
include h

theorem relative :
    Span (f - 7*r)
      (fun u => let y := (p.cell.box x).U u; (depth y)⁻¹ • p.cell.printField k y) :=
  fun _ hu => (s.grant.relative h hu).mono (by eprice [h.rate])

theorem nice : Ev (niceM (p.cell.printField k) x) := by
  filter_upwards [s.grant.reading h,h.screen.center,h.safe.omega.smooth]
    with _ b e w
  have t := b.smooth (pupil_disc zero_pupil)
  rw [e] at t
  exact (niceM_real.mpr t).smul ((show Cal.nice omegaR x from w).pow 2)

theorem price : ‖p.cell.printField k x‖ ≲[thin] stepR (f - 7*r) := by
  have e : Ev ((p.cell.box x).U 0 = x) := h.screen.center
  eprice [e.mono fun h => congrArg (fun y => ‖p.cell.printField k y‖) h,
    (s.grant.printed h tiny_zero).val,h.rate,h.safe.deep.real]

end

theorem residual [EE.Theory] [WAction.Theory] (h : Window p.cell r x) :
    ‖p.remaining k x‖ ≲[thin] stepR (q - 5*r - 5) := by
  obtain ⟨i,g,l,d⟩ := s.reveal h.toFocus
  have v : vol p.g x ≲[thin] 1 := (g.det.root l).real
  have u := off_price v (g.inv_matrix l).val (s.price h.toFocus) d.val
  have e := (i.and (s.nice h.toFocus)).mono fun w =>
    (congrArg norm (eq_sub_of_add_eq (w.1.residual w.2).symm)).le.trans (norm_sub_le ..)
  simp only [norm_smul] at e
  apply undo_price g.val l
  eprice [e,u,s.discount.width,s.discount.recovery,
    s.sleeve.error_price h s.grant,h.safe.omega_price,h.safe.deep.real]

end ProofSheet

/-- Price guarantees for reading off the raw output sheet. Relative
estimates on body boxes; Einstein estimate in the original coordinates. -/
structure Edition (p : Hy Page) (h : Hy Field4) (r f q : ℝ) (x : Hy X4) : Prop where
  smooth : Ev (SmoothNear h x)
  sym : Ev ((h x).IsSymm)
  early : Ev (x 0 ≤ -94) → Ev (h x = 0)
  relative : Span (f - 7*r)
    (fun u => let y := (p.cell.box x).U u; (depth y)⁻¹ • h y)
  residual : ‖p.f x + dB omegaR p.g h x‖ ≲[thin] stepR (q - 5*r - 5)

/-- Calibrated machine for this air constant. -/
structure Machine (C : ℝ) where
  ops : Ops
  η : ℝ
  pen : ℝ
  k : ℝ
  hη : 0 < η
  hk : 0 < k
  valid : Valid ops
  anchor : Calibrated ops C η pen k

omit [Zoom] in
theorem exists_machine [EE.Theory] [Seal] [Bill.Theory] (C : ℝ) :
    Nonempty (Machine C) := by
  obtain ⟨o,v⟩ := Bill.Theory.ops
  obtain ⟨η,d,k,t,_,h,g⟩ := exists_calibrated v C
  exact ⟨⟨o,η,d,k,t,h,v,g⟩⟩

namespace Machine

variable {C : ℝ} (m : Machine C)

def slab (r f q : ℝ) : Hy (Page → TensorField) :=
  fun p => slabField m.ops p.cell.data m.pen (stepR (q - (f - 2*r) + 2*r)) (stepR q)

def printOn (r f q : ℝ) : Hy (Page → Field4) :=
  fun p => p.cell.printField (m.slab r f q p)

theorem edition [EE.Theory] [WAction.Theory] (s : Sheet p r f τ q)
    (d : Discount r f τ q)
    {seed : Hy (Seed ℝ)} {e : Hy ℝ} (a : Agreement p.cell C m.η seed e)
    (h : Window p.cell r x) :
    Edition p (m.printOn r f q p) r f q x := by
  have z : ProofSheet p (m.slab r f q p) r f τ q :=
    ⟨s,d,s.sleeve.grant m.valid m.anchor m.hk a d.recovery⟩
  exact ⟨(z.nice h.toFocus).mono niceM_real.mp,
    z.grant.print_symm h.toFocus,z.grant.print_early h.toFocus,
    z.relative h.toFocus,z.residual h⟩

end Machine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
