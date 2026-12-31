module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DDivisionCue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DFormation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.LP

/-!
# Taking the linearized equation of the normal form

Here we construct the primitive on a Stage. The linearized equation of
this primitive recovers the projected stress up to cheap errors.
This gives the diagonal division. Summing stages gives the local bilinear
division as well. We establish `LocalAPI`.

Also contains the principal symbols for jets and the linearized equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Micro EAlg Matrix Angular Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open ExchangeProof (Deposit Principal)

section

/-- Normalized jets, in local coordinates. -/
def raw (ε : ℝ) (f : PortField) (y : V 4) : Jets ℂ :=
  (jham 1 f y).scale ε

abbrev leaf (ε : ℝ) (z : PS 4) := page (ε • z.2)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Freq]
variable {p ε A B : Hy ℝ}

theorem Paint.position [PacketAPI] [HardAPI] {m : Hy (V 4 → Matrix J I ℂ)}
    (h : Paint m A) (hp : High p) :
    Principal False p (fun f y => m y *ᵥ f y) (fun z => m z.1) A :=
  .position hp h.tame h.nice h.per

namespace Page

variable [PacketAPI] [HardAPI]

theorem constant (hp : High p) (M : Matrix J I ℂ) :
    Principal False p (fun f y => M *ᵥ f y) (fun _ => M) 1 :=
  .position hp .one (.const (.const _)) (.of_forall (.const _))

theorem part (hp : High p) (d : DiffSlot) :
    Principal False p (pds d.list) (fun z => d.monom (ifreq z.2) • (1 : Osc)) (p^d.order) := by
  cases d with
  | val =>
    simpa [DiffSlot.monom, DiffSlot.list, DiffSlot.order] using! constant hp (1 : Osc)
  | grad i =>
    simpa [DiffSlot.order,DiffSlot.list] using! Principal.pd (ι:=SymIx) hp i
  | hess i j =>
    simpa only [DiffSlot.order,DiffSlot.list,sq,Matrix.smul_mul,smul_smul,Matrix.one_mul,false_or,
      List.length_cons,List.length_nil,Nat.reduceAdd] using!
      (Principal.pd (ι:=SymIx) hp i).comp (Principal.pd hp j)

def slot (d : DiffSlot) : Beam :=
  of fun i j => if d = i.1 then (1 : Osc) i.2 j else 0

theorem place (hp : High p) (he : ε ≲ₛ p⁻¹) (d : DiffSlot) :
    Principal False p (fun f y => slot d *ᵥ ((raw ε f y).part d))
      (fun z => d.monom (ifreq (ε • z.2)) • slot d) 1 := by
  have h := (part hp d).smul
    (by simpa [abs_pow] using he.abs.pow d.order : ‖(ε:ℂ)^d.order‖ ≲ₛ p⁻¹ ^ d.order)
    (hp.tame.inv.pow d.order)
  simp only [inv_pow] at h
  refine ((((constant hp (slot d)).comp h).focus Or.inl).price ?_).symbol ?_ |>.congr ?_

  · fgrow [(hp.tame.pow d.order).nz]
  · refine .of_forall (funext fun z => ?_)
    rw [map_smul,← Complex.coe_smul,DiffSlot.monom_smul,Pi.smul_apply,
      smul_smul,Matrix.mul_smul,Matrix.mul_one]
  · exact fun hf => (hf.reg.cd 2).mono (fun h => funext fun _ => by
      simp only [Nat.cast_ofNat] at h
      rw [raw,Jets.part_scale,jham_eq _ h.contDiffAt,one_pow,one_smul,
        Pi.smul_apply, ← Complex.ofReal_pow, Complex.coe_smul])

theorem full (hp : High p) (he : ε ≲ₛ p⁻¹) :
    Principal False p (raw ε) (leaf ε) 1 := by
  refine (Principal.sum (s:=Finset.univ) hp .one (fun d _ => place hp he d)).symbol ?_ |>.congr ?_
  · refine .of_forall (funext fun z => ?_)
    ext i j
    simp [slot,leaf,page,Matrix.sum_apply]
  · intro f _
    refine .of_forall (funext fun y => funext fun i => ?_)
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i.1]
    · simp [slot, mulVec,dotProduct,Matrix.one_apply]; rfl
    · intro d _ h
      simp [slot,mulVec,dotProduct,h]
    · simp

end Page

namespace Line

abbrev Mixer := Matrix SymIx JetIx ℂ

def read : C1 →L[ℝ] Mixer :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => of fun i j => ↑(c j i)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp [Complex.real_smul] }

abbrev part (F : Form) (ε : ℝ) (y : V 4) :=
  read (weight₁ ε (F.coeffL y))

section
omit [Freq]

theorem read_vec (c : C1) (u : Jets ℂ) :
    read c *ᵥ u = act₁ c u := by
  rw [act₁_eq_sum]
  funext i; rw [Finset.sum_apply]
  change (∑ j, (c j i : ℂ) * u j) = _
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem scale_I (c : C1) (u : Jets ℂ) :
    act₁ (weight₁ 0 c) (u.scale Complex.I) = - act₁ (weight₁ 0 c) u := by
  simp only [act₁_eq_sum,Jets.scale,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.1.order = 2
  · simp [h]
  · simp [weight₁, Nat.sub_ne_zero_of_lt (lt_of_le_of_ne j.1.order_le h)]

theorem wave (s : Setting) (ν : ℝ) (ξ : V 4) (u : Ten ℝ) :
    act₁ (weight₁ 0 (s.lin ν)) (page ξ *ᵥ injectVec ℂ u) =
      cm (s.ell ν ξ) *ᵥ injectVec ℂ u := by
  rw [page_mulVec]
  change act₁ _ (Jets.plane (Complex.I • injectVec ℂ ξ) _) = _
  rw [← Jets.scale_plane, scale_I, ← injectVec_plane, ← injectVec_act₁, Setting.sym_plane,
    Setting.matrix_mulVec,map_neg,neg_neg,cm_vec]
  unfold Setting.ell Setting.symbol; rfl

theorem reading (F : Form) (p : ℝ) (z : PS 4) :
    part F 0 z.1 * leaf p⁻¹ z = ell F p z := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have e : injectVec ℂ (Pi.single i (1:ℝ)) = Pi.single i (1:ℂ) := by
    ext j; simp [injectVec_apply, Pi.single_apply]
  rw [←e,←mulVec_mulVec,part,read_vec,Form.coeffL_eq,Form.wrap_apply,
    weight₁_smul,smul_act₁,leaf,wave,ell,paint_eq, Matrix.smul_mulVec]

end
end Line

private theorem weigh {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Hy (V 4 → Y)} (h : Nice subpow 1 1 f) (he : ε ≲ₛ 1) (n : ℕ) :
    Nice subpow 1 ε (fun y => ε ^ n • f y - (0 : ℝ) ^ n • f y) := by
  cases n with
  | zero => simp only [pow_zero,sub_self]; exact .const (by simp; exact .zero)
  | succ n =>
    simp only [zero_pow (Nat.succ_ne_zero _), zero_smul, sub_zero]
    have g : ε^(n+1) ≲ₛ ε := by
      simp only [pow_succ]; fgrow [he.pow n]
    simpa only [mul_one] using h.const_smul g

namespace Line

variable [PacketAPI] [HardAPI] [Later] {F : Hy Form}

theorem mix (h : Form.Good F) (hp : High p) :
    Principal False p (fun f y => part F p⁻¹ y *ᵥ f y) (fun z => part F 0 z.1) 1 := by
  have he : p⁻¹ ≲ₛ 1 := by fgrow [hp.large]
  refine (Principal.position hp .one ((h.coeffL.weight₁ he).map read)
      (.of_forall (F.per_coeffL.map fun c => read (weight₁ p⁻¹ c)))).set ?_
  simp only [one_div]
  have d : Nice subpow 1 p⁻¹ (fun y => part F p⁻¹ y - part F 0 y) := by
    simp only [part,←map_sub]
    apply Nice.map
    exact .pi fun i => weigh (h.coeffL.apply i) he _
  exact d.band_position (.of_forall (F.per_coeffL.map fun c =>
    read (weight₁ p⁻¹ c)-read (weight₁ 0 c))) hp.tame.inv

/-- Normalized linearized equation. -/
def line (F : Form) (p : ℝ) : PortField →ₗ[ℂ] PortField :=
  p⁻¹^2 • F.lhsL ℂ

omit [Freq] [PacketAPI] [HardAPI] [Later] in
theorem line_apply (F : Form) (p : ℝ) (f : PortField) :
    line F p f = p⁻¹^2 • F.lhs f := rfl

theorem principal (h : Form.Good F) (hp : High p) :
    Principal False p (line F p) (ell F p) 1 := by
  have k := (mix h hp).comp (Page.full hp .rfl)
  simp only [reading, one_mul, or_self] at k
  refine k.congr fun _ => .of_forall (funext fun y => ?_)
  rw [part,read_vec,raw,act₁_weight,line_apply,Pi.smul_apply,Form.lhs_apply]

end Line

namespace Terrain

section
omit [Freq]

def shiftPage (s : Setting) (ν : ℝ) : Matrix JetIx JetIx ℂ :=
  cm (of (s.entry ν 0))

theorem shift_vec (s : Setting) (ν : ℝ) (u : Jets ℂ) :
    shiftPage s ν *ᵥ u = s.convert ν 0 u := by
  funext i
  simp [shiftPage,mulVec,dotProduct,cm_apply,Setting.convert_apply,Complex.real_smul]

def turn (t : Terrain) := t.middle.wrap fun s => shiftPage s t.middle.rate

/-- Leading jets in physical coordinates, on the middle mask. -/
def ink (t : Terrain) (r : ℝ) (f : PortField) (y : V 4) :=
  t.turn y *ᵥ raw (r⁻¹) f y

theorem shift_page (s : Setting) (ν c : ℝ) (k : V 4) :
    shiftPage s ν * page (c • k) = page (Frozen.z s ν c k) := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [←mulVec_mulVec,page_mulVec,page_mulVec,shift_vec,Setting.convert_plane_map]
  suffices cm (s.matrix ν) *ᵥ ifreq (c • k) = ifreq (Frozen.z s ν c k) by
    exact congrArg (fun z => Jets.plane z _) this
  change _ *ᵥ (Complex.I • _) = Complex.I • _
  rw [mulVec_smul, ←cm_vec,mulVec_smul,Setting.matrix_mulVec,Frozen.z]

theorem turning (t : Terrain) (r p : ℝ) (hp : p ≠ 0) (z : PS 4) :
    turn t z.1 * leaf r⁻¹ z = t.sheet p (p/r) z := by
  rw [turn,Form.wrap_apply,leaf,show r⁻¹ = p/r * p⁻¹ by field_simp,mul_smul,
    Matrix.smul_mul,shift_page,sheet,paint_eq]

def water (t : Terrain) (e : ℝ) (y : V 4) := weight₂ e (t.inner.coeffQ y)

theorem water_raw (t : Terrain) (e : ℝ) (f g : PortField) (y : V 4) :
    act₂ (water t e y) (raw e f y) (raw e g y) =
      e^2 • t.inner.quadOp f g y := by
  rw [water,raw,raw,(t.inner.coeffQ_graded y).act_weight,Form.quadOp_apply]

theorem Valid.water_zero {t : Terrain} (h : Valid t)
    (r : ℝ) (f g : PortField) (y : V 4) :
    act₂ (water t 0 y) (raw r⁻¹ f y) (raw r⁻¹ g y) =
      act₂ (t.top y) (ink t r f y) (ink t r g y) := by
  have weight₂_smul (r : ℝ) (c : C2) : weight₂ 0 (r • c) = r • weight₂ 0 c :=
    funext fun _ => funext fun _ => by simp only [weight₂,Pi.smul_apply]; exact smul_comm ..
  rw [water,Form.coeffQ_eq,Form.wrap_apply,weight₂_smul,smul_act₂,Setting.act_weight_quad,
    weight_quad_zero,top_eq,smul_act₂]
  by_cases e : t.inner.cut (Cyl.wrap y) = 0
  · have e' : t.m₀ (Cyl.wrap y) = 0 := e
    rw [e,e',zero_smul,zero_smul]
  · have c : t.middle.cut (Cyl.wrap y) = 1 :=
      (h.n₀ _ (subset_tsupport _ e)).self_of_nhds
    rw [ink,ink,turn,Form.wrap_apply,c,one_smul,shift_vec,shift_vec]
    rfl

end

namespace Region

variable [Later] {t : Hy Terrain} (h : Region subpow t)
include h

theorem water (he : ε ≲ₛ 1) : Paint (t.water ε) 1 :=
  ⟨.of_forall (t.inner.per_coeffQ.map (weight₂ _)),
    h.good.inner.coeffQ.weight₂ he,.one⟩

theorem water_sub (he : ε ≲ₛ 1) (te : Tame ε) : Paint (t.water ε - t.water 0) ε :=
  ⟨.of_forall (t.inner.per_coeffQ.map fun c => weight₂ ε c - weight₂ 0 c),
    .pi fun i => .pi fun j => weigh ((h.good.inner.coeffQ.apply i).apply j) he _,te⟩

theorem turn : Paint t.turn 1 := by
  refine ⟨.of_forall (t.middle.per_wrap _),h.mid.good.of_natural
    (h.mid.good.wrap_natural (p:=shiftPage) ?_),.one⟩
  intro s _ ν _
  refine (cm (I:=JetIx) (J:=JetIx)).toContinuousLinearMap.contDiff.comp_contDiffAt (s,ν)
    (f:=fun z => of (z.1.entry z.2 0)) (contDiffAt_matrix.mpr ?_)
  exact fun i j => Setting.entry_cd i j contDiffAt_fst contDiffAt_snd contDiffAt_const

theorem ink [PacketAPI] [HardAPI] {r : Hy ℝ} (hp : High p)
    (he : r⁻¹ ≲ₛ p⁻¹) : Principal False p (t.ink r) (t.sheet p (p/r)) 1 := by
  have a := (h.turn.position hp).comp (Page.full hp he)
  simp only [or_self,one_mul] at a
  exact a.symbol (hp.pos.mono fun e => funext (turning _ _ _ e.ne'))

end Region
end Terrain

open Setting (P)

def bandpass (p : ℝ) (z : PS 4) : Osc := P (p⁻¹ • z.2) • 1

theorem pass_compact (hp : High p) :
    CompactBand p 1 1 (bandpass p) := by
  unfold bandpass
  refine ⟨.of_forall (fun _ _ _ => rfl),fun x k => ?_,?_⟩
  · have v := Var.id (X:= PS 4) (b:=subpow) (x:=0)
    exact smulJ (Setting.Patch.P_spot (((v.snd.grow p).const_add k).normalize)).jet (constJ _)
  · intro x k e
    have s := e.mono (fun g => Setting.P_support (fun z => g (by rw [z,zero_smul])))
    simp only [Set.mem_Icc,norm_smul,Real.norm_eq_abs] at s
    fgrow [hp.pos,s.mono And.left,s.mono And.right]

theorem passing [HardAPI] (hp : High p) : Principal True p (tLP p) (bandpass p) 1 := by
  have hl : Ev (2*p ≤ capFreq) := by dgrow [hp.cap,hp.pos,freq_hints] unfolding [capFreq]
  refine (Principal.compact hp .one (pass_compact hp) 0).congr ?_
  intro f _
  filter_upwards [hl,hp.pos,hp.ne_one_tLP] with _ hl hp e
  funext y
  unfold bandpass
  rw [tLP_vector,act_apply,op_freq capFreq 0 (fun ξ => P (p⁻¹ • ξ) • (1 : Osc))]
  apply congrArg (fun z => vsynth z y)
  funext ⟨k,i⟩
  rw [lpBand_apply]
  rw [←vecAt_apply k (mmulOp _ _),vecAt_mmulOp]
  rw [← Setting.lpBand_P _ e]
  split
  · rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,Complex.real_smul]
    rfl
  · rename_i g
    have z : lpBandSym p (freq k) = 0 := not_ne_iff.mp fun h =>
      g ((norm_le_eucl _).trans ((lpBandSym_support hp h).1.le.trans hl))
    simp [z]

omit [Freq] in
theorem delta_pendulum (t : Terrain) (p : ℝ) (hp : p ≠ 0) (σ : Bool) (z : PS 4) :
    pendulum (t.clock p σ) z = (p • t.delta p σ z) • 1 := by
  rw [t.delta_scale _ _ hp,sub_smul]
  rfl

namespace Stage

section
omit [Freq]

abbrev lantern (s : Stage) (K : ℝ) :=
  act K 0 (s.t.slow s.r)

abbrev torch (s : Stage) (K : ℝ) (ρ : Bool) :=
  Complex.I • act K 0 (s.t.lift s.r ρ)

abbrev record (s : Stage) (K : ℝ) (ρ : Bool) :=
  act K 0 (s.t.res s.r ρ)

abbrev eqn (s : Stage) :=
  Line.line s.t.form s.r

/-- The primitive on a joint source. -/
def joint (s : Stage) (K : ℝ) : Wire →ₗ[ℂ] PortField :=
  s.r⁻¹^2 • (s.lantern K).comp (s.stress K) +
    ∑ ρ : Bool, s.r⁻¹ • (s.torch K ρ).comp (s.launch ρ)

theorem joint_eq (s : Stage) (K : ℝ) (x : Wire) :
    s.joint K x = s.r⁻¹^2 • s.lantern K (s.stress K x) +
      ∑ ρ, s.r⁻¹ • s.torch K ρ (s.launch ρ x) := by
  rw [joint,LinearMap.add_apply,LinearMap.sum_apply]; rfl

attribute [irreducible] joint

def cloak (s : Stage) (f : PortField) : PortField :=
  fun y => (s.t.mask y • (1 : Osc)) *ᵥ f y

/-- Residual operators: from the stress splitting ... -/
def blur (s : Stage) (K : ℝ) (f : PortField) :=
  tLP s.r (s.cloak f) - (s.eqn (s.lantern K f) +
    ∑ ρ, s.record K ρ (frame K 1 (s.pull ρ) f))

/-- ... and from converting evolution to equation. -/
def haze (s : Stage) (K : ℝ) (ρ : Bool) (f : PortField) :=
  s.record K ρ (s.liftOff K ρ f) - (s.r:ℂ) • s.eqn (s.torch K ρ f)

theorem rejoin (s : Stage) (K : ℝ) (x : Wire) (v : s.t.Valid) (hr : s.r ≠ 0) :
    s.blur K (s.stress K x) +
      ∑ ρ, (s.haze K ρ (s.launch ρ x) + s.record K ρ (s.hum K ρ x)) =
    tLP s.r (s.stress K x) - s.t.form.lhs (s.joint K x) := by
  have e : s.cloak (s.stress K x) = s.stress K x := by
    funext y
    rw [cloak,Terrain.mask]
    by_cases h : s.t.m₀ (Cyl.wrap y) = 0
    · rw [stress_zero _ _ _ _ h,mulVec_zero]
    rw [v.n₀.eq_one (subset_tsupport _ h),one_smul,one_mulVec]
  change _ = _ - s.t.form.lhsL ℝ _
  rw [joint_eq,map_add,map_sum,blur,e]
  simp only [map_smul,haze,hum,map_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    eqn,Line.line_apply,Complex.coe_smul,smul_smul,sq, mul_inv_cancel_left₀ hr]
  unfold Form.lhsL
  abel

end

namespace Sound

variable {s : Hy Stage} {σ τ : Bool} (h : Sound subpow σ τ s) (ρ : Bool)
variable [HardAPI]
local notation "D" => capFreq
include h

theorem lamp : Principal True s.r (s.lantern D) (s.t.slow s.r) 1 :=
  .compact h.hr .one (h.land.slow _) _

theorem recording : Principal True s.r (s.record D ρ) (s.t.res s.r ρ) 1 :=
  .compact h.hr .one (h.land.res _ _) _

variable [PacketAPI]

theorem flame : Principal True s.r (s.torch D ρ) (Complex.I • s.t.lift s.r ρ) 1 :=
  ((Principal.compact h.hr .one (h.land.lift _ _) 0).smul (.const _) .one).price
    (by simp only [one_mul]; exact ⟨.rfl,.rfl⟩)

theorem cloak : Principal False s.r s.cloak (fun z => s.t.mask z.1 • (1 : Osc)) 1 :=
  .position h.hr .one
    (fun _ => NiceAt.one_iff.mpr (h.land.mid.wrapJ .id (fun _ _ => (1 : Osc)) (fun _ _ => constJ _)))
    (.of_forall (s.t.middle.per_wrap fun _ => (1 : Osc)))

variable [Later]

theorem eqn : Principal False s.r s.eqn (ell s.t.form s.r) 1 :=
  Line.principal h.land.good.form h.hr

theorem blur : ∃ a : Hy (PS 4 → Osc), Principal True s.r (s.blur D) a (1 / s.r) := by
  have a := (passing h.hr).comp h.cloak
  have b := h.eqn.comp h.lamp
  have c := Principal.sum (s:=Finset.univ) h.hr (Tame.one.mul .one)
    (fun ρ _ => (h.recording ρ).comp (h.drag ρ))
  simp only [one_mul, true_or, or_true] at a b c
  refine (a.sub (b.add c)).cancel ?_
  refine h.land.good.valid.mono fun v => sub_eq_zero.mpr (funext fun z => ?_)
  rw [Pi.add_apply,Finset.sum_apply,bandpass,Matrix.mul_smul,Matrix.mul_one]
  exact (v.split ..).symm

theorem haze : ∃ a : Hy (PS 4 → Osc), Principal True s.r (s.haze D ρ) a 1 := by
  have a := (h.recording ρ).comp (h.fly ρ)
  have b := (h.eqn.comp (h.flame ρ)).smul
    (by simp; fgrow [] :
      ‖(s.r:ℂ)‖ ≲ₛ s.r) h.hr.tame
  simp only [one_mul,mul_one,true_or,or_true] at a b
  refine Exists.imp (fun _ k => Principal.price k (by fgrow [h.hr.pos])) ((a.sub b).cancel ?_)
  refine (h.land.good.valid.and h.hr.pos).mono fun ⟨v,p⟩ => sub_eq_zero.mpr (funext fun z => ?_)
  rw [Pi.smul_apply,Pi.smul_apply,Matrix.mul_smul,v.emits,
    delta_pendulum _ _ p.ne',Matrix.mul_smul,Matrix.mul_one,Complex.coe_smul,smul_assoc]

end Sound
end Stage

variable {r : Hy ℝ} {α : Hy Type}

/-- Cost of a primitive and error, for a given source. -/
structure Return (t : Hy Terrain) (k : Two α) (r : Hy ℝ)
    (s b : Family (α → PortField)) (A : Hy ℝ) : Prop where
  cost : Deposit k.strong r b (A/r)
  error : Deposit k.weak r (fun i => s i - t.form.lhs (b i)) A

local notation "D" => capFreq

namespace Stage.Sound

variable {s : Hy Stage} {σ τ : Bool} (h : Sound subpow σ τ s)
variable {k : Two α} {x : Family (α → Wire)} (d : Feed s k x A)
variable [PacketAPI] [HardAPI] [SymbolAPI]
include h d

theorem raw : Deposit k.strong s.r (fun i => tLP s.r (s.stress D (x i))) A := by
  simpa only [one_mul] using (passing h.hr).apply trivial k.strong_valid d.range

variable [Testable α] [Later] [ModalAPI]

omit d [PacketAPI] [HardAPI] [SymbolAPI] [Later] [ModalAPI] in
theorem least : s.r⁻¹ ≲ₛ s.wage := by
  dgrow [h.hq.pos,h.hr.pos] unfolding [Stage.wage,Stage.gain]

theorem returns : Return s.t k s.r (fun i => tLP s.r (s.stress D (x i)))
    (fun i => s.joint D (x i)) (A*s.wage) := by
  have wa := d.tame.mul h.wage
  constructor
  · have w := wa.div h.hr.tame
    simp only [joint_eq]
    refine Deposit.add ?_ (.sum k.strong_valid h.hr w fun ρ _ => ?_)

    · exact ((h.lamp.apply trivial k.strong_valid d.range).smul _ .rfl
        (h.hr.tame.inv.pow 2)).mono (by fgrow [h.least]) w
    · exact (((h.flame ρ).apply trivial k.strong_valid (h.launch_range ρ d)).smul _ .rfl
        h.hr.tame.inv).price (by fgrow [])
  · obtain ⟨_,e⟩ := h.blur
    refine Deposit.congr ?_ ((h.land.good.valid.and h.hr.pos).mono fun ⟨v,p⟩ =>
      funext fun _ => rejoin _ _ _ v p.ne')
    refine Deposit.add ?_ (.sum k.weak_valid h.hr wa fun ρ _ => ?_)
    · exact ((e.apply trivial k.strong_valid d.range).mono (by fgrow [h.least]) wa).relax
        k.relax k.weak_valid
    · obtain ⟨_,f⟩ := h.haze ρ
      simpa only [one_mul] using!
        ((f.apply trivial k.strong_valid (h.launch_range ρ d)).relax k.relax k.weak_valid).add
          ((h.recording ρ).apply trivial k.weak_valid (h.hum_range ρ d))

end Stage.Sound

/-! ## Diagonal division -/

namespace Mirror

theorem slip [PacketAPI] {f : Hy PortField} (h : Deposit seats r (fun _ => f) A) :
    Slip True r f A :=
  ⟨h.high.scale,h.tame,⟨h.low (),fun _ _ => h.packet ()⟩,
    (Tariff.slices_basic.mp ((Tariff.sliced_field _).mp h.field).2).2 ()⟩

def diag (N : ℝ) : DiagOp :=
  fun t s r T => (t.diagPair s N r).joint (N^100) (wire T)

local notation "N" => Freq.N

theorem diagonal [PacketAPI] [HardAPI] [SymbolAPI] [ModalAPI] [ExchangeAPI] [Later] :
    DiagGood (diag Freq.N) := by
  intro t s r T A ht hs hr c
  let v : Hy Stage := t.diagPair s N r
  have h := ht.diag_sound hs hr
  have d := feed (r:=r) h.hp.scale ht.region c
  have e : Ev (tLP v.r (v.stress D (wire T)) = tLP r (s.stress D t T)) :=
    c.capped.mono (fun a => congrArg (tLP r) (stress_wire _ _ _ _ _ _ fun x => (a x).inp))
  have w := h.returns d
  refine ⟨(slip (h.raw d)).congr e,slip (w.cost.price ?_),
    (slip (w.error.price ?_)).congr (e.mono (congrArg (· - _)))⟩
  · change _ * (1/min N r) / r ≐ₛ _
    fgrow []
  · change _ * (1/min N r) ≐ₛ _
    fgrow []

end Mirror

/-! ## Stability and frequency support -/

theorem fuzz_smul {K X E : Type} [NormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    {f g : Hy (X → E)} {c : Hy K} (hc : ‖c‖ ≲[poly] 1) (h : f ≋ g) :
    c • f ≋ c • g := by
  intro x
  simp only [Pi.smul_apply, dist_smul₀]
  fgrow [hc,h x]

theorem Terrain.Near.refl (t : Hy Terrain) : Near t t :=
  let e (F : Hy Form) : Form.Near F F :=
    ⟨.of_forall rfl, .of_forall rfl,fun _ => .of_zero (.of_forall (dist_self _))⟩
  ⟨e _,e _,e _,e _⟩

namespace Stage

local notation "H" => Freq.N ^ 10

/-- Basic regularity of a wire and its stress, without costing. -/
structure Fits (s : Hy Stage) (x : Hy Wire) : Prop where
  sounds : Sounding x
  low : Low s.p (s.stress capFreq x)

namespace Sound

variable [PacketAPI] {σ τ : Bool} {s : Hy Stage} (h : Sound subpow σ τ s)
include h

theorem fits {f g : Hy PortField} (hf : Low s.p f) (hg : Low s.q g)
    [HardAPI] : Fits s (splice f g) :=
  let u := (h.tunedU.markJ.principal h.hp .one 0).low_q h.hp.scale hf
  let v := (h.tunedV.markJ.principal h.hq .one 0).low_q h.hq.scale hg
  ⟨sounding_splice (hf.mono h.hp.upper) (hg.mono h.hq.upper),
   (h.land.paint.source_low h.hp.scale u (v.mono (by fgrow [h.hq.pos,h.order]))).congr
     (.of_forall (funext fun _ => (stress_splice ..).symm))⟩

variable [HardAPI] [ModalAPI]
variable {x : Hy Wire} (hx : Fits s x)
include hx

theorem packet : Packet s.r (s.joint D x) := by
  have branch (ρ : Bool) :=
    ((h.flame ρ).packet trivial (h.low_launch ρ hx.sounds)).const_smul h.hr.tame.inv.1
  simp only [joint_eq,Fintype.sum_bool]
  exact ((h.lamp.packet trivial (hx.low.mono h.hp.upper)).const_smul (h.hr.tame.inv.pow 2).1).add
    ((branch true).add (branch false))

theorem tiny (hl : s.p ≺ₛ s.r) : s.joint D x ≋ 0 := by
  have low : Low s.p (s.joint D x) := by
    refine ((h.lamp.low_q h.hp.scale hx.low).const_smul (h.hr.tame.inv.pow 2).1).congr ?_
    have z (ρ : Bool) : Ev (s.launch ρ x = 0) := by
      refine (h.normal_zero ρ hl).mono fun e => ?_
      have : s.normal ρ x = 0 := funext fun _ => by simp [normal,run_apply,e]
      simp [launch,this]
    filter_upwards [z true,z false] with _ u v
    simp [joint_eq,u,v]
  exact low.reg.fuzz_iff.mpr fun k a => hl (((h.packet hx).spect a).2.trans (low.spect a))

end Sound
end Stage

variable [PacketAPI] [HardAPI]

theorem fuzzy_act {a b : Hy (MSym 4 I J)} {f g : Hy (V 4 → I → ℂ)}
    (hp : High p) (ha : CompactBand p 1 1 a) (hb : CompactBand p 1 1 b)
    (hf : TReg f) (hg : TReg g) (e : a ≋ b) (d : f ≋ g) :
    act D 0 a f ≋ act D 0 b g := by
  have m := (ha.band hp.scale .one .one).reg
  exact (m.act_fuzz .one _ hf hg d).trans <|
    m.act_fuzz_near (hb.band hp.scale .one .one).reg .one _ hg fun _ _ x ξ _ _ =>
      by simpa only [dist_eq_norm] using e (x,ξ)

variable [ModalAPI]

theorem Stage.Aligned.joint {σ τ : Bool} {s s' : Hy Stage}
    (h : Sound subpow σ τ s) (k : Sound subpow σ τ s') (a : Aligned s s')
    (w : Terrain.Near s.t s'.t) (same : (fun [UIdx] => s.r) = (fun [UIdx] => s'.r))
    {x y : Hy Wire} (hx : Fits s x) (hy : Fits s' y) (e : InSync x y) :
    s.joint D x ≋ s'.joint D y := by
  have eq : ∀ [UIdx], s'.r = s.r := fun [_] => congrFun same.symm _
  simp only [joint_eq,lantern,torch,eq,Fintype.sum_bool,LinearMap.smul_apply]
  have inv : ‖s.r⁻¹‖ ≲[poly] 1 := by
    simp only [Real.norm_eq_abs]; fgrow [h.hr.tame]
  refine Fuzz.add (fuzz_smul (by simpa using inv.pow 2) ?_) ?_
  · exact fuzzy_act h.hr (h.land.slow _) (k.land.slow _) hx.low.reg hy.low.reg
      (w.slow h.land _) (a.stress h k hx.sounds hy.sounds e)
  · apply Fuzz.add <;> exact fuzz_smul inv (fuzz_smul (.const _) <|
      fuzzy_act h.hr (h.land.lift _ _) (k.land.lift _ _) (h.low_launch _ hx.sounds).reg
      (k.low_launch _ hy.sounds).reg (w.lift _ h.land _) (a.launched h k _ hx.sounds hy.sounds e))

/-! ## Symbol on short tests -/

omit [PacketAPI] [HardAPI] [ModalAPI]

namespace Stage

section
omit [Freq]

def hits (s : Stage) (y ξ η : V 4) : Grid :=
  of fun k ij => s.strike y (sp ξ) (sp η) ij.1 ij.2 k

/-- Principal response to a pair of waves, given as a matrix acting
on pairs of amplitudes. -/
def response (s : Stage) (τ : Bool) (δ : ℝ) (y ξ η : V 4) : Grid :=
  s.r⁻¹^2 • (s.t.slow s.r (y,ξ+η) * s.hits y ξ η) +
    ∑ ρ, s.r⁻¹ • (s.t.lift s.r ρ (y,ξ+η) *
      (Complex.I • s.rotor τ ρ δ y (sp ξ) (sp η)))

variable {s : Stage} {τ : Bool} {δ : ℝ} {y ξ η : V 4}

theorem response_zero (h : P (s.r⁻¹ • (ξ+η)) = 0) : s.response τ δ y ξ η = 0 := by
  rw [response,Terrain.slow_zero (z:=(y,ξ+η)) _ _ h,Matrix.zero_mul,smul_zero,zero_add]
  exact Finset.sum_eq_zero fun ρ _ => by
    rw [Terrain.lift_zero (z:=(y,ξ+η)) _ _ _ h, Matrix.zero_mul, smul_zero]

omit [Fintype J] in
theorem mul_vec (M : Matrix J I ℂ) (u : I → ℂ) :
    M *ᵥ u = ∑ i, u i • M.col i :=
  funext fun _ => by rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..
/-- Hits against input amplitudes. -/
theorem hits_mul (u v : Ten ℂ) :
    s.hits y ξ η *ᵥ Splice.dyad u v = s.impulse y ξ η u v := by
  rw [impulse, ←duet_eq]
  simp only [mul_vec,Fintype.sum_prod_type,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_

  rw [Splice.dyad_apply,mul_smul,smul_comm,duet_eq]
  exact congrArg (fun z => v i • u j • z) (strike_eq s y (sp ξ) (sp η) j i)

theorem response_mul (u v : Ten ℂ) :
    s.response τ δ y ξ η *ᵥ Splice.dyad u v =
      s.r⁻¹^2 • (s.t.slow s.r (y,ξ+η) *ᵥ s.impulse y ξ η u v) +
      ∑ ρ, s.r⁻¹ • Complex.I • (s.t.lift s.r ρ (y,ξ+η) *ᵥ s.spin τ ρ δ y ξ η u v) := by
  simp only [response,add_mulVec,smul_mulVec,←mulVec_mulVec,hits_mul,
    sum_mulVec,mulVec_smul,spin]

end

end Stage

open scoped ComplexConjugate

def Pearl (M : Matrix I J ℂ) : Prop :=
  ∀ i j, conj (M i j) = M i j

namespace Pearl

omit [Freq] [Fintype I] [Fintype J] [Fintype K]

variable {u v : Matrix I J ℂ}

theorem cm (M : Matrix I J ℝ) : Pearl (cm M) := fun _ _ => Complex.conj_ofReal _

theorem add (e : Pearl u) (g : Pearl v) : Pearl (u+v) :=
  fun i j => by rw [Matrix.add_apply,map_add,e,g]

theorem smul (e : Pearl u) (r : ℝ) : Pearl (r • u) :=
  fun i j => by rw [Matrix.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,e]

end Pearl
namespace Pearl
variable {u : Matrix I J ℂ}
omit [Freq] [Fintype I] [Fintype K]
theorem mul (e : Pearl u) {v : Matrix J K ℂ} (g : Pearl v) : Pearl (u*v) :=
  fun i j => by unfold Pearl at e g; simp only [Matrix.mul_apply,map_sum,map_mul,e,g]

end Pearl

namespace Stage

section
omit [Freq]

theorem Regular.response {s : Stage} {σ τ : Bool}
    (h : ∀ ρ, Regular σ τ ρ s) (δ : ℝ) (y ξ η : V 4) :
    Pearl (s.response τ δ y ξ η) := by
  have hit : Pearl (s.hits y ξ η) := fun i j => congrFun ((h false).strike_star y (sp ξ) (sp η) ..) i
  have slow : Pearl (s.t.slow s.r (y,ξ+η)) := by
    rw [Terrain.slow,paint_eq]; exact .smul (.cm _) _
  have lift (ρ) : Pearl (s.t.lift s.r ρ (y,ξ+η)) := by
    rw [Terrain.lift,paint_eq]; exact .smul (.cm _) _
  have rot (ρ) : Pearl (Complex.I • s.rotor τ ρ δ y (sp ξ) (sp η)) := by
    intro i j
    rw [rotor,shaft,axle,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,
      Complex.real_smul,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,
      (h ρ).core_imaginary,mul_neg,neg_mul_neg]
  rw [Stage.response,Fintype.sum_bool]
  exact .add (.smul (slow.mul hit) _) (.add (.smul ((lift true).mul (rot true)) _)
    (.smul ((lift false).mul (rot false)) _))

end

end Stage

theorem MatchUp.mm {u v : Hy (Matrix I J ℂ)} {w z : Hy (Matrix J K ℂ)}
    (h : MatchUp u v) (g : MatchUp w z) : MatchUp (u*w) (v*z) :=
  MatchUp.pi fun i => .pi fun k => .sum fun j =>
    ((h.apply i).apply j).mul ((g.apply j).apply k)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : Hy X} {b : Budget}

omit [Freq] in
theorem mulJet {f : Hy (X → Matrix I J ℂ)} {g : Hy (X → Matrix J K ℂ)}
    (h : AllJetAt b A f x) (k : AllJetAt b B g x) :
    AllJetAt b (A*B) (fun z => f z * g z) x :=
  .pi fun i => .pi fun j => .sum fun l _ =>
    ((h.apply i).apply l).mul ((k.apply l).apply j)

/-- A joint variation in three frequency slots. -/
structure Course (b : Budget) (p q r : Hy ℝ) (x : Hy X) (ξ η : Hy (X → V 4)) : Prop where
  u : Var b p ξ x
  v : Var b q η x
  w : Var b r (fun z => ξ z + η z) x
  turn :
    (Var b (Splice.aperture*p) ξ x ∧ Var b (Splice.aperture*q) η x ∧
      Var b (Splice.aperture*r) (fun z => ξ z + η z) x) ∨
    ∃ S : Motion b X x, S.Drives (fun z => sp (ξ z)) ∧ S.Drives (fun z => sp (η z)) ∧
      S.Drives (fun z => sp (ξ z + η z))

namespace Stage
open scoped Ultra.Grow

variable {s s' : Hy Stage} {σ τ : Bool} {y ξ η : Hy (X → V 4)}

theorem Sound.response [ModalAPI] [FiniteDimensional ℝ X]
    (h : Sound b σ τ s) (w : Snug s) (hy : Var b 1 y x)
    (e : Course b s.p s.q s.r x ξ η) :
    AllJetAt b (s.wage/s.r) (fun z => s.response τ Splice.aperture (y z) (ξ z) (η z)) x := by
  simp only [Stage.response]
  refine .add ?_ (.sum fun ρ _ => ?_)
  · have hit : Jt b (fun z => s.hits (y z) (ξ z) (η z)) x :=
      .pi fun i => .pi fun j => (h.strikeJ hy e.u.sp e.v.sp j.1 j.2).apply i
    have l : Jt b (fun z => s.t.slow s.r (y z,ξ z + η z)) x :=
      by simpa only [Terrain.slow,Ink.paint] using! ((Dry.E.lm cm).coat h.land.mid hy e.w).jet
    exact ((mmJ l hit).const_smul (Budget.Bound.refl (fun [UIdx] => s.r⁻¹^2))).mono
      (by dgrow [h.hr.pos,h.hq.pos] unfolding [Stage.wage,Stage.gain])
  · have rot : AllJetAt b s.wage
        (fun z => s.rotor τ ρ Splice.aperture (y z) (sp (ξ z)) (sp (η z))) x :=
      match e.turn with
      | .inl ⟨_,a,d⟩ => h.rotor_jet ρ w hy a.sp d.sp
      | .inr ⟨_,_,a,d⟩ => h.rotor_motion ρ w hy e.v.sp e.w.sp a d
    have l : Jt b (fun z => s.t.lift s.r ρ (y z,ξ z + η z)) x :=
      by simpa only [Terrain.lift,Ink.paint] using! (((Dry.lift ρ).lm cm).coat h.land.mid hy e.w).jet

    have k : AllJetAt b s.wage
        (fun z => Complex.I • s.rotor τ ρ Splice.aperture (y z) (sp (ξ z)) (sp (η z))) x :=
      lmJ (Complex.I • LinearMap.id : Grid →ₗ[ℝ] Grid) rot
    exact ((mulJet l k).const_smul (Budget.Bound.refl (fun [UIdx] => s.r⁻¹))).mono (by ugrow [])

theorem Aligned.response (h : Sound subpow σ τ s)
    (a : Aligned s s') (w : Terrain.Near s.t s'.t)
    (same : (fun [UIdx] => s.r) = (fun [UIdx] => s'.r)) (δ : Hy ℝ) (y ξ η : Hy (V 4)) :
    MatchUp (s.response τ δ y ξ η) (s'.response τ δ y ξ η) := by
  have eq : ∀ [UIdx], s'.r = s.r := congrFun same.symm _
  simp only [Stage.response,eq]
  refine .add (.smul (.refl ?_) (.mm ?_ ?_)) (.sum fun ρ => .smul (.refl ?_) (.mm ?_ ?_))
  · simp only [Real.norm_eq_abs]; fgrow [h.hr.tame]
  · exact ⟨((h.land.slow s.r).good _ _).val.mono subpow_le_poly,w.slow h.land _ _⟩
  · exact MatchUp.pi fun i => MatchUp.pi fun j => (a.strike _ _ _ j.1 j.2).apply i
  · simp only [Real.norm_eq_abs]; fgrow [h.hr.tame]
  · exact ⟨((h.land.lift _ s.r).good _ _).val.mono subpow_le_poly,w.lift _ h.land _ _⟩
  · exact (a.rotor ..).linear (Complex.I • LinearMap.id : Grid →ₗ[ℝ] Grid)

attribute [irreducible] response

end Stage

theorem Allowance.residual {R : Hy ℝ} (h : Allowance R) :
    Allowance (Splice.residual R) := by
  constructor
  · dgrow [h.tame,freq_hints,Freq.tame] unfolding [Splice.residual,Splice.noise,Splice.spread]
  · dgrow [freq_hints] unfolding [Splice.residual,Splice.noise,Splice.spread]

theorem le_residual (R : Hy ℝ) : R ≲ₛ Splice.residual R := by
  dgrow [freq_hints] unfolding [Splice.residual,Splice.noise,Splice.spread]

theorem Tracks.money {n : ℕ} {f : Hy (V n → I → ℂ)}
    {t : Family (Tape n α)} {u : Family (α → I → ℂ)}
    [Testable α] {R : Hy ℝ} (h : Tracks t f u A R) (c : Hy ℝ) :
    Tracks t (c • f) (c • u) (A*c) R := by
  have e : ‖(c:ℂ)‖ ≲ₛ c := by simp; fgrow []
  simpa using h.smul e

namespace Stage.Sound

variable {s : Hy Stage} {σ τ : Bool}
variable {β : Hy Type} [Testable α] [Testable β] [Testable (fun [UIdx] => α × β)]
variable {f g : Hy PortField} {y : Hy (V 4)}
variable {t : Family (Tape 4 α)} {u : Family (Tape 4 β)}
variable {v : Family (α → Ten ℂ)} {w : Family (β → Ten ℂ)} {R : Hy ℝ}

theorem forecast [PacketAPI] [SymbolAPI] [ModalAPI] [HardAPI]
    (h : Sound subpow σ τ s) (z : Snug s)
    (lf : Low s.p f) (lg : Low s.q g)
    (hf : Splice.Signal y t f v R) (hg : Splice.Signal y u g w R)
    (hr : Allowance R) (he : R ≲ₛ 1) :
    Tracks (t.join u) (fun d => s.joint D (splice f g) (y+d))
      (fun i => s.response τ Splice.aperture y (t.k i.1) (u.k i.2) *ᵥ
        Splice.dyad (v i.1) (w i.2))
      (s.wage/s.r) (Splice.residual R) := by

  have e := h.fits lf lg
  have slow := (h.impulse z hf hg hr he).action .one (e.low.mono h.hp.upper)
    (hf.run.join hg.run) hr (h.land.slow _) h.hr.scale z.r.fast .one
  have k (ρ : Bool) :=
    ((((h.spin z hf hg hr ρ).action h.wage (h.low_launch ρ e.sounds)
      (hf.run.join hg.run) hr.residual (h.land.lift ρ _) h.hr.scale z.r.fast .one).smul
      (.const ‖Complex.I‖)).money (fun [UIdx] => s.r⁻¹)).mono
      (B:=fun [UIdx] => s.wage/s.r) (by fgrow []) .rfl
  simp only [joint_eq, response_mul,Fintype.sum_bool]
  exact ((slow.money (fun [UIdx] => s.r⁻¹^2)).mono (by fgrow [h.least]) (le_residual R)).add
    ((k true).add (k false))

end Stage.Sound

end

section

/-! ## Wave extraction

To supply product wires to the joint lemma, we extract solutions of
the evolution from the wave inputs. We shall do this on each
dyadic frequency pair.
-/

namespace Terrain

/-- Extraction symbol. -/
def sound (t : Terrain) (p : ℝ) (σ : Bool) (z : PS 4) :=
  (t.res p σ z)ᵀ

def catchWave (t : Terrain) (K p : ℝ) (σ : Bool) : PortField →ₗ[ℂ] PortField :=
  act K 0 (t.sound p σ)

def folded (t : Terrain) (K p r : ℝ) (f : PortField) : V 4 → Jets ℂ :=
  ∑ σ, frame K 0 (t.beam p σ (p/r)) (t.catchWave K p σ f)

variable [Freq] {t : Hy Terrain} {p r : Hy ℝ} (σ : Bool)

namespace Region

variable (h : Region subpow t)
include h

theorem sound : CompactBand p 1 1 (t.sound p σ) :=
  (h.res σ p).map (transposeLinearEquiv _ _ ℝ ℂ).toLinearMap.toContinuousLinearMap

local notation "D" => capFreq
variable [HardAPI] (hp : High p)
include hp

theorem caught : Principal True p (t.catchWave D p σ) (t.sound p σ) 1 :=
  Principal.compact hp .one (h.sound σ) _

variable [PacketAPI]

theorem folded (he : r⁻¹ ≲ₛ p⁻¹) :
    Principal True p (t.folded D p r)
      (∑ σ, fun z => asJoint (t.beam p σ (p/r)) z * t.sound p σ z) 1 := by
  refine Principal.sum hp .one fun σ _ => ?_
  have c := (h.beam σ (high_bound hp)
    (by fgrow [he] : p/r ≲ₛ 1)).principal hp .one 0
  simpa only [or_true,one_mul] using c.comp (h.caught σ hp)

end Region
end Terrain

variable [Freq] {t : Hy Terrain} {p r A B : Hy ℝ} {α : Hy Type}

/-- One priced wave. -/
structure Speaker (t : Hy Terrain) (i : Two α) (p : Hy ℝ) (f : Family (α → PortField))
    (A : Hy ℝ) : Prop where
  land : Terrain.Region subpow t
  strong : Deposit i.strong p f A
  weak : i.weak.Field (fun x => t.form.lhs (f x)) (A*p)

namespace Speaker

variable {i : Two α} {f : Family (α → PortField)} (h : Speaker t i p f A)
include h

theorem tune (hr : High r) (he : p ≐ₛ r) : Speaker t i r f A :=
  ⟨h.land,h.strong.tune hr he,i.weak_valid.field_mono h.weak (h.strong.tame.mul hr.tame)
    (.mul .rfl he.1)⟩

theorem muted : Deposit i.weak p f A :=
  h.strong.relax i.relax i.weak_valid

local notation "D" => capFreq

variable [PacketAPI] [HardAPI] [SymbolAPI] [Testable α]

theorem catchWave (σ : Bool) :
    Deposit i.strong p (fun x => t.catchWave D p σ (f x)) A := by
  simpa only [one_mul] using (h.land.caught σ h.strong.high).push h.strong

theorem folded (he : r⁻¹ ≲ₛ p⁻¹) :
    Deposit i.strong p (fun x => t.folded D p r (f x)) A := by
  simpa only [one_mul] using (h.land.folded h.strong.high he).push h.strong

variable [Later]

theorem source :
    Deposit i.weak p (fun x => Line.line t.form p (f x)) (A/p) := by
  have hp := h.strong.high
  have d := (Line.principal h.land.good.form hp).push h.muted
  refine (show Deposit _ _ _ (fun [UIdx] => p⁻¹^2*(A*p)) from
    ⟨d.valid,hp,d.packet,?_⟩).price (by fgrow [hp.pos])
  have e : ‖((p⁻¹^2:ℝ):ℂ)‖ ≲ₛ p⁻¹^2 := by rw [show
    (fun [UIdx] => ‖((p⁻¹^2:ℝ):ℂ)‖) = (fun [UIdx] => |p⁻¹^2|) from
      funext fun _ => Complex.norm_real _]; fgrow []
  simpa only [Complex.coe_smul,Line.line_apply] using! d.valid.field_smul h.weak (hp.tame.inv.pow 2) e

theorem listen {I : Type} [Fintype I]
    {a b : Hy (MSym 4 SymIx I)} {U V : Hy (PortField → V 4 → I → ℂ)}
    (u : Principal True p U a B) (v : Principal True p V b B)
    (z : Ev (a = fun z => b z * ell t.form p z)) :
    Deposit i.weak p (fun x => U (f x)) (B*(A/p)) := by
  have v' := v.comp (Line.principal h.land.good.form h.strong.high)
  simp only [true_or,mul_one] at v'
  obtain ⟨_,e⟩ := (u.sub v').cancel (z.mono fun g => sub_eq_zero.mpr g)
  exact (((e.push h.muted).price (by fgrow [])).add (v.push h.source)).congr
    (.of_forall (funext fun _ => sub_add_cancel ..))

theorem error (he : r⁻¹ ≲ₛ p⁻¹) :
    Deposit i.weak p (fun x => t.ink r (tLP p (f x)) - t.folded D p r (f x)) (A/p) := by
  have u := (h.land.ink h.strong.high he).comp (passing h.strong.high)
  simp only [one_mul,or_true] at u
  have k := Principal.compact h.strong.high .one
    (h.land.sheetE p (by fgrow [he] : p/r ≲ₛ 1)) 0
  refine (h.listen (u.sub (h.land.folded h.strong.high he)) k ?_).price (by fgrow [])
  refine h.land.good.valid.mono fun v => funext fun z => ?_
  rw [Pi.sub_apply,Finset.sum_apply,bandpass,Matrix.mul_smul,Matrix.mul_one]
  exact sub_eq_of_eq_add (v.reconstruct ..).symm

theorem evolve (σ : Bool) :
    Deposit i.weak p (fun x => roll D 0 (t.clock p σ) (t.catchWave D p σ (f x))) A := by
  have hp := h.strong.high
  have u := ((h.land.clock σ (high_bound hp)).roll hp 0).comp (h.land.caught σ hp)
  have m : CompactBand p 1 1 (fun z => (t.lift p σ z)ᵀ) :=
    (h.land.lift σ p).map (transposeLinearEquiv _ _ ℝ ℂ).toLinearMap.toContinuousLinearMap
  have v := (Principal.compact hp .one m 0).smul
    (by simp; fgrow [] : ‖(p:ℂ) * Complex.I‖ ≲ₛ p) hp.tame
  simp only [or_true] at u
  refine (h.listen u v ?_).price (by fgrow [hp.pos])
  refine (hp.pos.and h.land.good.valid).mono fun ⟨e,w⟩ => funext fun z => ?_
  rw [Pi.smul_apply,delta_pendulum t p e.ne',Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_mul,mul_smul,w.read,Complex.coe_smul,← smul_assoc]
  rfl

end Speaker

/-! ## Return price calculus -/

variable {k : Two α}

namespace Return

variable {s b s' b' : Family (α → PortField)}
variable (h : Return t k r s b A)
include h

theorem congr (e : Ev (s = s')) (d : Ev (b = b')) : Return t k r s' b' A :=
  ⟨h.cost.congr d,h.error.congr ((e.and d).mono fun ⟨u,v⟩ => by rw [u,v])⟩

theorem mono (le : A ≲ₛ B) (hb : Tame B) : Return t k r s b B :=
  ⟨h.cost.mono (by fgrow [le]) (hb.div h.cost.high.tame), h.error.mono le hb⟩

theorem price (e : A ≐ₛ B) : Return t k r s b B :=
  ⟨h.cost.price (by fgrow [e]), h.error.price e⟩

theorem replace (d : Deposit k.weak r (s'-s) A) : Return t k r s' b A :=
  ⟨h.cost,(d.add h.error).congr (.of_forall (funext fun _ => sub_add_sub_cancel ..))⟩

theorem add (g : Return t k r s' b' A) : Return t k r (s+s') (b+b') A :=
  ⟨h.cost.add g.cost,(h.error.add g.error).congr (.of_forall (funext fun _ => by
    simp only [Pi.add_apply,Form.lhs_add]; abel))⟩

theorem scale (c : Hy ℝ) (le : c ≲ₛ B) (hb : Tame B) : Return t k r (c • s) (c • b) (B*A) :=
  ⟨(h.cost.smul _ le hb).price (by fgrow []), (h.error.smul _ le hb).congr
    (.of_forall (funext fun _ => by simp only [Pi.smul_apply,smul_sub,Form.lhs_smul]))⟩

omit h

theorem hsum {β : Hy Type} [Testable β] {v : Family (Finset β)}
    {s b : Family (β → α → PortField)}
    (hr : High r) (ha : Tame A) (e : (fun [UIdx] => (v.card : ℝ)) ≲ₛ 1)
    (h : ∀ j : Family β, Ev (j ∈ v) → Return t k r (s j) (b j) A) :
    Return t k r (fun i => ∑ j ∈ v, s j i) (fun i => ∑ j ∈ v, b j i) A :=
  ⟨.hsum k.strong_valid hr (ha.div hr.tame) e (fun j m => (h j m).cost),
    (Deposit.hsum k.weak_valid hr ha e (fun j m => (h j m).error)).congr
      (.of_forall (funext fun _ => by
        change _ = _ - t.form.lhsL ℂ _
        rw [map_sum,Finset.sum_sub_distrib]))⟩

theorem both {s b : Family (Bool → α → PortField)}
    (h : ∀ σ : Bool, Return t k r (s σ) (b σ) A) :
    Return t k r (fun i => ∑ σ, s σ i) (fun i => ∑ σ, b σ i) A := by
  simp only [Fintype.sum_bool]; exact (h true).add (h false)

end Return

end

/-!
# The local bilinear division
-/

namespace Terrain

abbrev Duet := PortField →ₗ[ℂ] PortField →ₗ[ℂ] PortField

def couple (t : Terrain) (K p q r : ℝ) (σ τ : Bool) : Duet :=
  LinearMap.mk₂ ℂ (fun f g => (t.bandPair p q r σ τ).joint K
    (splice (t.catchWave K p σ f) (t.catchWave K q τ g)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def beat (t : Terrain) (K p q r : ℝ) : Duet :=
  p^2 • ∑ σ, ∑ τ, t.couple K p q r σ τ

theorem beat_eq (t : Terrain) (K p q r : ℝ) (f g : PortField) :
    t.beat K p q r f g = p^2 • ∑ σ, ∑ τ,
      (t.bandPair p q r σ τ).joint K
        (splice (t.catchWave K p σ f) (t.catchWave K q τ g)) := by
  simp only [beat,LinearMap.sum_apply,LinearMap.smul_apply]; rfl

attribute [irreducible] beat

def cue (t : Terrain) (p q r : ℝ) (f g : PortField) :=
  tLP r (t.inner.quadOp (tLP p f) (tLP q g))

end Terrain

/-- Filtered quadratic contraction. -/
def chip (r : ℝ) (c : V 4 → C2) (u v : V 4 → Jets ℂ) :=
  tLP r (fun y => act₂ (c y) (u y) (v y))

theorem chip_gap (r : ℝ) (c : V 4 → C2) (u v a b : V 4 → Jets ℂ) :
    chip r c (u-a) v + chip r c a (v-b) = chip r c u v - chip r c a b := by
  rw [chip,chip,chip,chip,←map_add,←map_sub]
  exact congrArg _ (funext fun y => by
    simp only [Pi.add_apply,Pi.sub_apply,←duet_eq,map_sub, LinearMap.sub_apply]
    abel)

theorem chip_sub (r : ℝ) (c d : V 4 → C2) (u v : V 4 → Jets ℂ) :
    chip r (c-d) u v = chip r c u v - chip r d u v := by
  rw [chip,chip,chip,←map_sub]
  exact congrArg _ (funext fun y => by
    rw [Pi.sub_apply,Pi.sub_apply,eq_sub_iff_add_eq,←add_act₂,sub_add_cancel])

namespace Terrain

theorem chip_echo {t : Terrain} (h : Valid t) (p r : ℝ) (f g : PortField) :
    chip r (t.water 0) (raw p⁻¹ f) (raw p⁻¹ g) =
      chip r t.top (t.ink p f) (t.ink p g) :=
  congrArg _ (funext fun _ => h.water_zero ..)

theorem raw_source {p : ℝ} (hp : p ≠ 0) (t : Terrain) (f g : PortField) :
    p^2 • (fun y => act₂ (t.water p⁻¹ y) (raw p⁻¹ f y) (raw p⁻¹ g y)) =
      t.inner.quadOp f g := by
  funext y
  rw [Pi.smul_apply,water_raw,inv_pow,smul_inv_smul₀ (pow_ne_zero _ hp)]

theorem folded_chip (t : Terrain) (K p q r : ℝ) (f g : PortField) :
    (∑ σ, ∑ τ, tLP r ((t.bandPair p q r σ τ).stress K
      (splice (t.catchWave K p σ f) (t.catchWave K q τ g)))) =
      chip r t.top (t.folded K p p f) (t.folded K q p g) := by
  simp only [chip,← map_sum,folded]
  exact congrArg _ (funext fun y => by
    simp only [Finset.sum_apply,stress_splice, ←duet_eq]
    rw [map_sum (duet _),LinearMap.sum_apply]; simp only [map_sum]; rfl)

end Terrain

variable [Freq] {t : Hy Terrain} {p q r A B C : Hy ℝ}
variable {α β γ : Hy Type} {i : Two α} {j : Two β} {k : Two γ}
variable {l : Family (γ → α)} {u : Family (γ → β)}
variable {f : Family (α → PortField)} {g : Family (β → PortField)}

section

variable [PacketAPI] [HardAPI] [SymbolAPI] [Testable α]

theorem Speaker.lp (h : Speaker t i p f A) :
    Deposit i.strong p (fun x => tLP p (f x)) A := by
  simpa only [one_mul] using (passing h.strong.high).push h.strong

variable [VertexAPI] [Testable β]

theorem Paint.chip {m : Rate α} {n : Rate β} {z : Rate γ} {c : Hy (V 4 → C2)}
    {v : Family (α → V 4 → Jets ℂ)} {w : Family (β → V 4 → Jets ℂ)} {P : Hy ℝ}
    (h : Paint c P) (hr : High r)
    (mix : Rate.Pairs p q r m n z l u C) (valid : z.Valid)
    (hf : Deposit m p v A) (hg : Deposit n q w B) :
    Deposit z r (fun x => chip r c (v (l x)) (w (u x))) (P*C*A*B) := by
  simpa only [one_mul] using! (passing hr).apply trivial valid (h.source hf hg mix valid hr.scale)

variable [Later]

local notation "D" => capFreq

theorem Mix.beat [Testable γ] [ModalAPI]
    (mix : Mix p q r i j k l u C)
    (hf : Speaker t i p f A) (hg : Speaker t j q g B) (hr : High r) (ho : Ev (q ≤ p)) :
    Return t k r
      (fun x => t.cue p q r (f (l x)) (g (u x)))
      (fun x => t.beat D p q r (f (l x)) (g (u x))) (C*A*B*p^2/min q r) := by
  have hp := hf.strong.high
  have hq := hg.strong.high
  have st := hf.land.band_sound le_rfl hp hq hr ho
  have each (σ τ : Bool) := (st σ τ).returns <|
    (st σ τ).feed mix (hf.catchWave σ) (hg.catchWave τ)
      (hf.evolve σ).field (hg.evolve τ).field
  simp only [Stage.wage,Stage.gain,Terrain.bandPair] at each
  have first := Return.both fun σ => Return.both (each σ)
  simp only [Terrain.folded_chip] at first
  have bill := first.error.tame
  have e : p⁻¹ ≲ₛ q⁻¹ := by fgrow [ho,hq.pos]
  have err₁ := hf.land.paint.chip hr mix.left k.weak_valid (hf.error .rfl)
    ((hg.land.ink hq e).push hg.lp)
  have err₂ := hf.land.paint.chip hr mix.right k.weak_valid (hf.folded .rfl) (hg.error e)
  have w : min q r ≲ₛ q :=
    .of_le ((hq.pos.and hr.pos).mono fun e => (lt_min e.1 e.2).le) (.of_forall (min_le_left ..))
  have wp : Ev (0 < min q r) := (hq.pos.and hr.pos).mono fun e => lt_min e.1 e.2
  have second := first.replace
    (((err₁.mono (by fgrow [ho,hq.pos,hr.pos,w,wp]) bill).add
      (err₂.mono (by fgrow [hq.pos,hr.pos,w,wp]) bill)).congr
      (.of_forall (funext fun _ => chip_gap ..)))
  have err₃ := ((hf.land.water_sub (by fgrow [hp.large]) hp.tame.inv).chip hr mix.strong
    k.strong_valid ((Page.full hp .rfl).push hf.lp) ((Page.full hq e).push hg.lp)).relax
      k.relax k.weak_valid
  have third := second.replace
    (s' := fun x => chip r (t.water p⁻¹) (raw p⁻¹ (tLP p (f (l x)))) (raw p⁻¹ (tLP q (g (u x)))))
    ((err₃.mono (by fgrow [ho,hq.pos,hr.pos,w,wp]) bill).congr (hf.land.good.valid.mono fun v =>
      funext fun _ => by rw [chip_sub,Terrain.chip_echo v]; rfl))
  simp only [Terrain.beat_eq]
  refine ((third.scale (fun [UIdx] => p^2) .rfl (hp.tame.pow 2)).price (by fgrow [])).congr
    (hp.pos.mono fun a => funext fun _ => ?_) (.of_forall rfl)
  rw [Pi.smul_apply,chip,←map_smul,Terrain.raw_source a.ne']; rfl

end

theorem high_max (hp : High p) (hq : High q) : High (max p q) :=
  ⟨hp.pos.mono (fun h => h.trans_le (le_max_left ..)),
   by dgrow [hp.large,hp.pos,hq.pos],
   by dgrow [hp.upper,hq.upper,hp.pos,hq.pos]⟩

section
variable [PacketAPI] [Later] [HardAPI] [SymbolAPI] [VertexAPI]
variable [Testable α] [Testable β]

theorem raw_range {m : Rate α} {n : Rate β} {z : Rate γ}
    (land : Terrain.Region subpow t) (hr : Scale r) (mix : Rate.Pairs p q r m n z l u C)
    (hf : Deposit m p f A) (hg : Deposit n q g B) (valid : z.Valid) :
    z.Range r (fun x => (max p q)⁻¹^2 • t.inner.quadOp (f (l x)) (g (u x))) (C*A*B) := by
  have hp := hf.high
  have hq := hg.high
  have w := high_max hp hq
  have e : (max p q)⁻¹ ≲ₛ 1 := by fgrow [w.large]
  have v := (land.water e).source
    ((Page.full (ε:=fun [UIdx] => (max p q)⁻¹) hp (by dgrow [hp.pos,hq.pos])).push hf)
    ((Page.full (ε:=fun [UIdx] => (max p q)⁻¹) hq (by dgrow [hp.pos,hq.pos])).push hg) mix valid hr
  simpa only [Terrain.water_raw,one_mul] using! v

theorem Mix.raw (mix : Mix p q r i j k l u C)
    (hf : Speaker t i p f A) (hg : Speaker t j q g B) (hr : High r) :
    Deposit k.strong r (fun x => tLP r (t.inner.quadOp (f (l x)) (g (u x))))
      (C*A*B*max p q^2) := by
  have w := high_max hf.strong.high hg.strong.high
  have d := (passing hr).apply trivial k.strong_valid
    (raw_range hf.land hr.scale mix.strong hf.strong hg.strong k.strong_valid)
  refine ((d.smul _ .rfl (w.tame.pow 2)).price (by fgrow [])).congr ?_
  exact w.pos.mono fun a => funext fun _ => by
    rw [Pi.smul_apply,map_smul,inv_pow,smul_inv_smul₀ (pow_ne_zero _ a.ne')]

end

/-! ## Stability, including when a filter misses -/

local notation "H" => (Freq.N^10)
local notation "D" => capFreq

namespace Terrain

structure Plays (t : Hy Terrain) (p : Hy ℝ) (f : Hy PortField) : Prop where
  land : Region subpow t
  high : High p
  low : Low (Freq.N^10) f

structure Like (t t' : Hy Terrain) (p : Hy ℝ) (f f' : Hy PortField) : Prop where
  near : Near t t'
  first : Plays t p f
  second : Plays t' p f'
  pass : tLP p f ≋ tLP p f'
  caught (σ : Bool) : t.catchWave capFreq p σ f ≋ t'.catchWave capFreq p σ f'

variable {t' : Hy Terrain} {v v' w w' : Hy PortField}

theorem Plays.refl (h : Plays t p v) : Like t t p v v :=
  ⟨.refl _,h,h,.refl _,fun _ => .refl _⟩

variable [PacketAPI] [HardAPI]

theorem Plays.packet (h : Plays t p v) (σ : Bool) : Packet p (t.catchWave D p σ v) :=
  (h.land.caught σ h.high).packet trivial h.low

omit [HardAPI] in
theorem Plays.reg' (h : Plays t p v) : TReg (tLP p v) :=
  h.low.reg.tLP _

theorem Plays.like (h : Plays t p v) (g : Plays t' p v') (n : Near t t') (e : v ≋ v') :
    Like t t' p v v' where
  near := n
  first := h
  second := g
  pass := e.tLP h.low.reg g.low.reg h.high.pos
  caught σ := fuzzy_act h.high (h.land.sound σ) (g.land.sound σ) h.low.reg g.low.reg (by
    intro z
    exact (MatchUp.tr ⟨((h.land.res σ p).good _ _).val.mono subpow_le_poly,n.res σ h.land p z⟩).near) e

theorem Plays.off (h : Plays t p v) (hq : High q) (e : Packet q v) (ne : ¬p ≐ₛ q) :
    Like t t p v 0 := by
  have aux {T : Hy (PortField → PortField)} {m : Hy (PS 4 → Osc)}
      (u : Principal True p T m 1) : T v ≋ 0 :=
    let g := u.packet trivial h.low
    g.reg.fuzz_iff.mpr fun k s => ne (by fgrow [g.spect s,(u.packet_q hq e).spect s])
  refine ⟨.refl _,h,⟨h.land,h.high,.zero⟩,?_, fun σ => ?_⟩
  · simpa only [map_zero] using! aux (passing h.high)
  · simpa only [map_zero] using! aux (h.land.caught σ h.high)

variable [Later]

omit [HardAPI] in
theorem Plays.reg (hf : Plays t p v) (hg : Plays t q w) : TReg (t.cue p q r v w) :=
  (hf.land.good.inner.quadOp_reg hf.reg' hg.reg').tLP _

omit [HardAPI] in
theorem Like.cue (hf : Like t t' p v v') (hg : Like t t' q w w') (hr : High r) :
    t.cue p q r v w ≋ t'.cue p q r v' w' :=
  (hf.near.inner.quadOp hf.first.land.good.inner hf.pass hg.pass hf.first.reg'.mod
    hf.second.reg'.mod hg.first.reg'.mod hg.second.reg'.mod).tLP
    (hf.first.land.good.inner.quadOp_reg hf.first.reg' hg.first.reg')
    (hf.second.land.good.inner.quadOp_reg hf.second.reg' hg.second.reg') hr.pos

omit [Later]

theorem Plays.fits (hf : Plays t p v) (hg : Plays t q w)
    (hr : High r) (ho : Ev (q ≤ p)) (σ τ : Bool) :
    Stage.Fits (t.bandPair p q r σ τ)
      (splice (t.catchWave D p σ v) (t.catchWave D q τ w)) :=
  (hf.land.band_sound le_rfl hf.high hg.high hr ho σ τ).fits
    (hf.packet σ).low (hg.packet τ).low

variable [ModalAPI]

theorem Like.beat (hf : Like t t' p v v') (hg : Like t t' q w w')
    (hr : High r) (ho : Ev (q ≤ p)) :
    t.beat D p q r v w ≋ t'.beat D p q r v' w' := by
  have e (σ τ : Bool) := (hf.near.aligned hf.first.land σ hf.first.high τ hg.first.high hr ho).joint
    (hf.first.land.band_sound le_rfl hf.first.high hg.first.high hr ho σ τ)
    (hf.second.land.band_sound le_rfl hf.second.high hg.second.high hr ho σ τ) hf.near rfl
    (hf.first.fits hg.first hr ho σ τ) (hf.second.fits hg.second hr ho σ τ)
    (InSync.splice (hf.first.packet σ).reg (hf.second.packet σ).reg
      (hg.first.packet τ).reg (hg.second.packet τ).reg (hf.caught σ) (hg.caught τ))
  simp only [beat_eq,Fintype.sum_bool]
  exact fuzz_smul (by simp; fgrow [hf.first.high.tame])
    (((e _ _).add (e _ _)).add ((e _ _).add (e _ _)))

variable (hf : Plays t p v) (hg : Plays t q w) (hr : High r) (ho : Ev (q ≤ p))
include hf hg hr ho

theorem Plays.beat : Packet r (t.beat D p q r v w) := by
  have e (σ τ : Bool) : Packet r _ :=
    (hf.land.band_sound le_rfl hf.high hg.high hr ho σ τ).packet (hf.fits hg hr ho σ τ)
  simp only [beat_eq,Fintype.sum_bool]
  exact (((e _ _).add (e _ _)).add ((e _ _).add (e _ _))).const_smul (hf.high.tame.pow 2).1

theorem Plays.tiny (hl : p ≺ₛ r) : t.beat D p q r v w ≋ 0 := by
  have e (σ τ : Bool) :=
    (hf.land.band_sound le_rfl hf.high hg.high hr ho σ τ).tiny (hf.fits hg hr ho σ τ) hl
  have g := fuzz_smul (by simp; fgrow [hf.high.tame] : ‖p^2‖ ≲[poly] 1)
    (((e true true).add (e true false)).add ((e false true).add (e false false)))
  simpa only [beat_eq,Fintype.sum_bool,add_zero,smul_zero] using g

end Terrain

/-! ## Unordered frequencies -/

def gain (p q r : ℝ) := min p (min q r)

theorem Mix.swap (h : Mix p q r i j k l u C) : Mix q p r j i k u l C :=
  ⟨h.strong.swap,h.right.swap,h.left.swap⟩

/-- An ordered term, chosen by a bit. -/
def Terrain.choose (t : Terrain) (K p q r : ℝ) : Bool → Duet
  | true => t.beat K p q r
  | false => (t.beat K q p r).flip

def Order (p q : Hy ℝ) : Bool → Prop
  | true => Ev (q ≤ p)
  | false => Ev (p ≤ q)

def kept (p q : ℝ) := decide (q ≤ p)

def Terrain.cell (t : Terrain) (K p q r : ℝ) := t.choose K p q r (kept p q)

omit [Freq] in
theorem kept_split (p q : Hy ℝ) : ∃ b : Bool, Ev (kept p q = b) ∧ Order p q b := by
  by_cases e : Ev (q ≤ p)
  · exact ⟨true,e.mono (fun a => by simp [kept,a]),e⟩
  · have h : Ev (¬q ≤ p) := Ultrafilter.eventually_not.mpr e
    exact ⟨false,h.mono (fun a => by simp [kept,a]), h.mono fun a => le_of_not_ge a⟩

theorem high_min (hp : High p) (hq : High q) : High (min p q) := by
  constructor <;> dgrow [hp.pos,hp.large,hp.upper,hq.pos,hq.large,hq.upper]

theorem high_gain (hp : High p) (hq : High q) (hr : High r) : High (gain p q r) :=
  high_min hp (high_min hq hr)

variable [PacketAPI] [HardAPI] [ModalAPI]

namespace Terrain

variable {t' : Hy Terrain} {v v' w w' : Hy PortField}

theorem Like.cell (hf : Like t t' p v v') (hg : Like t t' q w w') (hr : High r) :
    t.cell D p q r v w ≋ t'.cell D p q r v' w' := by
  obtain ⟨b,e,o⟩ := kept_split p q
  refine (Fuzz.of_eq (e.mono fun h => congrArg (fun b => t.choose D p q r b v w) h)).trans
    (Fuzz.trans ?_ (Fuzz.of_eq (e.mono fun h => congrArg (fun b => t'.choose D p q r b v' w') h.symm)))
  cases b
  · exact hg.beat hf hr o
  · exact hf.beat hg hr o

theorem Plays.cell (hf : Plays t p v) (hg : Plays t q w) (hr : High r) :
    Packet r (t.cell D p q r v w) := by
  obtain ⟨b,e,o⟩ := kept_split p q
  refine Packed.congr ?_ (e.mono fun h => congrArg (fun b => t.choose D p q r b v w) h.symm)
  cases b
  · exact hg.beat hf hr o
  · exact hf.beat hg hr o

theorem Plays.cell_tiny (hf : Plays t p v) (hg : Plays t q w) (hr : High r)
    (hl : max p q ≺ₛ r) : t.cell D p q r v w ≋ 0 := by
  obtain ⟨b,e,o⟩ := kept_split p q
  refine (Fuzz.of_eq (e.mono fun h => congrArg (fun b => t.choose D p q r b v w) h)).trans ?_
  cases b
  · exact hg.tiny hf hr o (by dgrow [hl,hg.high.pos,hf.high.pos])
  · exact hf.tiny hg hr o (by dgrow [hl,hg.high.pos,hf.high.pos])

variable [Later]

theorem Plays.silent (hf : Plays t p v) (hg : Plays t q w) (hr : High r)
    (e : Like t t p v 0 ∨ Like t t q w 0) :
    t.cell D p q r v w ≋ 0 ∧ t.cue p q r v w ≋ 0 := by
  rcases e with h|h

  · refine ⟨by simpa using h.cell hg.refl hr,(h.cue hg.refl hr).trans (Fuzz.of_eq (.of_forall ?_))⟩
    intro
    change tLP r (t.inner.quadOpL ℂ (tLP p 0) _) = _
    simp
  · refine ⟨by simpa using hf.refl.cell h hr,(hf.refl.cue h hr).trans (Fuzz.of_eq (.of_forall ?_))⟩
    intro
    change tLP r (t.inner.quadOpL ℂ _ (tLP q 0)) = _
    simp

end Terrain

section
variable [Later] [SymbolAPI] [VertexAPI] [Testable α] [Testable β] [Testable γ]

theorem Mix.sorted (mix : Mix p q r i j k l u C)
    (hf : Speaker t i p f A) (hg : Speaker t j q g B) (hr : High r) :
    Return t k r (fun x => t.cue p q r (f (l x)) (g (u x)))
      (fun x => t.cell D p q r (f (l x)) (g (u x))) (C*A*B*max p q^2/gain p q r) := by
  have hp := hf.strong.high.pos
  have hq := hg.strong.high.pos
  obtain ⟨b,e,o⟩ := kept_split p q
  refine Return.congr ?_ (.of_forall rfl)
    (e.mono fun v => funext fun x => congrArg (fun b => t.choose D p q r b _ _) v.symm)
  cases b
  · change Ev (p ≤ q) at o
    exact ((mix.swap.beat hg hf hr o).price (by dgrow [hp,hq,hr.pos,o] unfolding [gain])).congr
      (.of_forall (funext fun _ => congrArg _ (Form.quadOp_comm ..))) (.of_forall rfl)

  · change Ev (q ≤ p) at o
    exact (mix.beat hf hg hr o).price (by dgrow [hp,hq,hr.pos,o] unfolding [gain])
end

variable [Later] {a b : Hy ℝ}

/-- If an input misses its frequency, both answers are negligible.
If the output frequency is too high, so is the primitive. -/
theorem lost (land : Terrain.Region subpow t) (hp : High p) (hq : High q)
    {f g : Hy PortField} (hf : Packet p f) (hg : Packet q g)
    (ha : High a) (hb : High b) (hr : High r) (e : ¬(p ≐ₛ a ∧ q ≐ₛ b)) :
    t.cell D a b r f g ≋ 0 ∧ t.cue a b r f g ≋ 0 := by
  have u : Terrain.Plays t a f := ⟨land,ha,hf.low.mono hp.upper⟩
  have v : Terrain.Plays t b g := ⟨land,hb,hg.low.mono hq.upper⟩
  refine u.silent v hr ?_
  rcases not_and_or.mp e with e|e
  · exact .inl (u.off hp hf fun h => e h.symm)
  · exact .inr (v.off hq hg fun h => e h.symm)

theorem gone (land : Terrain.Region subpow t) (hp : High p) (hq : High q)
    {f g : Hy PortField} (hf : Packet p f) (hg : Packet q g)
    (ha : High a) (hb : High b) (hr : High r) (hl : max p q ≺ₛ r) :
    t.cell D a b r f g ≋ 0 := by
  by_cases e : p ≐ₛ a ∧ q ≐ₛ b
  · exact Terrain.Plays.cell_tiny ⟨land,ha,hf.low.mono hp.upper⟩ ⟨land,hb,hg.low.mono hq.upper⟩
      hr (by dgrow [hl,e,hp.pos,hq.pos,ha.pos,hb.pos])
  · exact (lost land hp hq hf hg ha hb hr e).1

omit [HardAPI] [ModalAPI] in
theorem Return.dust {s b : Family (γ → PortField)} (land : Terrain.Region subpow t)
    (hr : High r) (ha : Tame A)
    (hs : ∀ x : Family γ, TReg (s x)) (hb : ∀ x : Family γ, TReg (b x))
    (e : ∀ x : Family γ, b x ≋ 0 ∧ s x ≋ 0) :
    Return t k r s b A := by
  refine ⟨.tiny k.strong_valid hr (ha.div hr.tame) hb (fun x => (e x).1),
    .tiny k.weak_valid hr ha (fun x => (hs x).sub (land.good.form.lhs_reg (hb x))) (fun x => ?_)⟩
  simpa only [show ∀ (F : Form), F.lhs (0 : PortField) = 0 from fun F => map_zero (F.lhsL ℂ),
    sub_zero] using (e x).2.sub ((Terrain.Near.refl t).form.lhs land.good.form
    (e x).1 (hb x).mod TReg.zero.mod)

section
variable [SymbolAPI] [VertexAPI] [Testable α] [Testable β] [Testable γ]

theorem Mix.cell (m : Mix p q r i j k l u C)
    (hf : Speaker t i p f A) (hg : Speaker t j q g B)
    (ha : High a) (hb : High b) (hr : High r) :
    Return t k r (fun x => t.cue a b r (f (l x)) (g (u x)))
      (fun x => t.cell D a b r (f (l x)) (g (u x))) (C*A*B*max p q^2/gain p q r) := by
  have hp := hf.strong.high
  have hq := hg.strong.high
  by_cases e : p ≐ₛ a ∧ q ≐ₛ b
  · have h : Mix a b r i j k l u C :=
      ⟨m.strong.narrow hp.scale hq.scale hr.scale ha.scale hb.scale e.1.2 e.2.2,
        m.left.narrow hp.scale hq.scale hr.scale ha.scale hb.scale e.1.2 e.2.2,
        m.right.narrow hp.scale hq.scale hr.scale ha.scale hb.scale e.1.2 e.2.2⟩
    exact (h.sorted (hf.tune ha e.1) (hg.tune hb e.2) hr).price
      (by dgrow [hp.pos,hq.pos,ha.pos,hb.pos,hr.pos,e] unfolding [gain])
  · have v (x : Family α) : Terrain.Plays t a (f x) := ⟨hf.land,ha,hf.strong.top x⟩
    have w (x : Family β) : Terrain.Plays t b (g x) := ⟨hg.land,hb,hg.strong.top x⟩

    exact Return.dust hf.land hr
      ((((m.strong.tame.mul hf.strong.tame).mul hg.strong.tame).mul
        ((high_max hp hq).tame.pow 2)).div (high_gain hp hq hr).tame)
      (fun x => (v _).reg (w _)) (fun x => ((v _).cell (w _) hr).reg)
      (fun x => lost hf.land hp hq (hf.strong.packet _) (hg.strong.packet _) ha hb hr e)
end

/-! ## Summation -/

def cuts (N p : ℝ) : Finset ℕ :=
  (blocks N).filter fun i => p * N ^ (-gap) ≤ dyFreq i ∧ dyFreq i ≤ p * N ^ gap

local notation "N" => Freq.N

section

omit [PacketAPI] [HardAPI] [ModalAPI] [Later]

theorem cut_sub (p : Hy ℝ) : Ev (cuts N p ⊆ blocks N) :=
  .of_forall (fun hi => (Finset.mem_filter.mp hi).1)

theorem count (p : Hy ℝ) : (fun [UIdx] => ((cuts N p).card:ℝ)) ≲ₛ 1 :=
  blocks_subset_card (cut_sub p)

theorem cut_high (hp : Strong p) {m : Hy ℕ} (h : Ev (m ∈ cuts N p)) :
    High (dyFreq m) := by
  have e := h.mono fun v => (Finset.mem_filter.mp v).2
  constructor <;> dgrow [hp.pos,hp.lower,hp.upper,e.mono And.left,e.mono And.right,
    freq_hints] unfolding [gap]

theorem cut_tight {m : Hy ℕ} (h : Ev (m ∈ cuts N N)) : Tight (dyFreq m) := by
  have e := h.mono fun v => (Finset.mem_filter.mp v).2
  constructor <;> dgrow [e.mono And.left,e.mono And.right,freq_hints] unfolding [gap]

end

def replay (R p : ℝ) (v : PortField) := ∑ i ∈ cuts R p, tLP (dyFreq i) v

omit [HardAPI] [ModalAPI] [Later] in
theorem recover (hp : Strong p) {v : Hy PortField} (h : Packet p v) :
    TReg (replay N p v) ∧ replay N p v ≋ v := by
  have m : Bundle True p v := ⟨h.low,fun _ _ => h⟩

  refine ⟨(m.sum_tLP (cut_sub p)).low.reg,
    m.reconstruct hp.scale (by dgrow [hp.upper,freq_hints]) (cut_sub p) ?_⟩
  intro i hi a b
  have pos : Ev (0 < (2:ℝ)^i) := .of_forall (pow_pos (by norm_num) _)
  have l : Ev (p*N^(-gap) ≤ (2:ℝ)^i) := by dgrow [b trivial,hp.pos,pos,freq_hints] unfolding [gap]
  have r : Ev ((2:ℝ)^i ≤ p*N^gap) := by dgrow [a,hp.pos,pos,freq_hints] unfolding [gap]
  exact (hi.and (l.and r)).mono fun e => Finset.mem_filter.mpr e

def Terrain.piece (t : Terrain) (R p q r : ℝ) : Duet :=
  ∑ i ∈ cuts R p, ∑ j ∈ cuts R q, t.cell (R^100) (dyFreq i) (dyFreq j) r

omit [PacketAPI] [HardAPI] [ModalAPI] [Later] [Freq] in
theorem Terrain.piece_eq (t : Terrain) (R p q r : ℝ) (v w : PortField) :
    t.piece R p q r v w = ∑ i ∈ cuts R p, ∑ j ∈ cuts R q,
      t.cell (R^100) (dyFreq i) (dyFreq j) r v w := by
  simp only [piece,LinearMap.sum_apply]

omit [PacketAPI] [HardAPI] [ModalAPI] [Later] [Freq] in
theorem Terrain.sum_cue (t : Terrain) (R p q r : ℝ) (v w : PortField) :
    (∑ i ∈ cuts R p, ∑ j ∈ cuts R q, t.cue (dyFreq i) (dyFreq j) r v w) =
      tLP r (t.inner.quadOp (replay R p v) (replay R q w)) := by
  change _ = tLP _ (t.inner.quadOpL ℂ _ _)
  rw [replay,map_sum (t.inner.quadOpL ℂ),LinearMap.sum_apply]
  simp only [replay,map_sum]; rfl

omit [HardAPI] [ModalAPI] [Later] in
theorem Return.fuzz {s s' b : Family (γ → PortField)}
    (h : Return t k r s b A)
    (hs : ∀ x : Family γ, TReg (s' x - t.form.lhs (b x)))
    (e : ∀ x : Family γ, s x ≋ s' x) :
    Return t k r s' b A :=
  ⟨h.cost,h.error.fuzz hs (fun x => (e x).sub (.refl _))⟩

section
variable [SymbolAPI] [VertexAPI] [Testable α] [Testable β] [Testable γ]

theorem Mix.piece (m : Mix p q r i j k l u C)
    (hf : Speaker t i p f A) (hg : Speaker t j q g B)
    (hp : Strong p) (hq : Strong q) (hr : High r) :
    Return t k r (fun x => tLP r (t.inner.quadOp (f (l x)) (g (u x))))
      (fun x => t.piece N p q r (f (l x)) (g (u x))) (C*A*B*max p q^2/gain p q r) := by
  have price := ((m.raw hf hg hr).tame).div (high_gain hp.high hq.high hr).tame
  have first : Return t k r
      (fun x => tLP r (t.inner.quadOp (replay N p (f (l x))) (replay N q (g (u x)))))
      (fun x => t.piece N p q r (f (l x)) (g (u x))) (C*A*B*max p q^2/gain p q r) := by
    simp only [Terrain.piece_eq, ← Terrain.sum_cue]
    refine Return.hsum hr price (count p) (fun i hi => ?_)
    refine Return.hsum hr price (count q) (fun j hj => ?_)
    exact m.cell hf hg (cut_high hp hi) (cut_high hq hj) hr

  have form := hf.land.good
  refine first.fuzz (fun x =>
    ((form.inner.quadOp_reg (hf.strong.reg _) (hg.strong.reg _)).tLP _).sub
      (form.form.lhs_reg (first.cost.reg x))) fun x => ?_
  obtain ⟨v,e⟩ := recover hp (hf.strong.packet (l x))
  obtain ⟨w,d⟩ := recover hq (hg.strong.packet (u x))
  exact ((Terrain.Near.refl t).inner.quadOp form.inner e d v.mod (hf.strong.reg _).mod
    w.mod (hg.strong.reg _).mod).tLP (form.inner.quadOp_reg v w)
      (form.inner.quadOp_reg (hf.strong.reg _) (hg.strong.reg _)) hr.pos

end

/-! ## Real output -/

section
omit [Freq] [PacketAPI] [HardAPI] [ModalAPI] [Later]

def back : Ten ℂ →L[ℝ] Ten ℝ := .pi fun i => Complex.reCLM.comp (.proj i)
def forward : Ten ℝ →L[ℝ] Ten ℂ := (injectVec ℂ).toContinuousLinearMap

def realPart : PortField →ₗ[ℝ] Tensor :=
  back.toLinearMap.compLeft _

def pencil (R : ℝ) : LocalOp :=
  fun t p q r => LinearMap.mk₂ ℝ
    (fun v w => realPart (t.piece R p q r (injectField ℂ v) (injectField ℂ w)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem return_trip (v : Tensor) : realPart (injectField ℂ v) = v := rfl

theorem re_sum (v : PortField) :
    injectField ℂ (realPart v) = (2:ℂ)⁻¹ • (v + star v) := by
  funext y i
  change ((v y i).re:ℂ) = _
  rw [Complex.re_eq_add_conj,div_eq_inv_mul]; rfl

theorem re_line (F : Form) (v : PortField) :
    realPart (F.lhs v) = F.lhs (realPart v) := by
  have e : injectField ℂ (realPart (F.lhs v)) = injectField ℂ (F.lhs (realPart v)) := by
    rw [re_sum,F.injectField_lhs ℂ,re_sum,F.lhs_smul,F.lhs_add,F.star_lhs]
  exact congrArg realPart e

theorem re_source (F : Form) (r : ℝ) (v w : Tensor) :
    realPart (tLP r (F.quadOp (injectField ℂ v) (injectField ℂ w))) = tLP r (F.quadOp v w) := by
  rw [←F.injectField_quadOp ℂ]
  exact congrArg realPart (tLP_map _ (injectVec ℂ) _)

end

section
omit [PacketAPI] [HardAPI] [ModalAPI] [Later]

variable {v v' : Family (α → Tensor)} {m : Rate α}

theorem priced (h : Deposit m p f A) (r : m.IsReal) :
    Priced m p (fun x => realPart (f x)) A :=
  ⟨fun x => (h.packet x).map back,(h.real r).field⟩

theorem priced' (h : Deposit m p f A) (r : m.IsReal)
    (e : Ev ((fun x => realPart (f x)) = v)) : Priced m p v A :=
  let g := priced h r
  ⟨fun x => (g.packet x).congr (e.mono (congrFun · _)),
    h.valid.field_congr g.field (e.mono fun u => by rw [←u])⟩

theorem deposit_in (g : Priced m p v A) (hp : High p) (a : m.Valid) :
    Deposit m p (fun x => injectField ℂ (v x)) A :=
  ⟨a,hp,fun x => (g.packet x).map forward,g.field⟩

end

variable [SymbolAPI] [VertexAPI]

theorem local_good : LocalGood (pencil Freq.N) := by
  intro t p q r A B C _ _ _ _ _ _ i j k l u v w land hp hq hr mix strong weak hv hw a b
  have hf : Speaker t i p (fun x => injectField ℂ (v x)) A :=
    ⟨land.region,deposit_in hv hp.high i.strong_valid,
     by simpa only [Form.injectField_lhs] using a⟩

  have hg : Speaker t j q (fun x => injectField ℂ (w x)) B :=
    ⟨land.region,deposit_in hw hq.high j.strong_valid,
     by simpa only [Form.injectField_lhs] using b⟩
  have s := mix.piece hf hg hp hq hr
  refine ⟨priced' (mix.raw hf hg hr) strong (.of_forall (funext fun _ => re_source ..)),
    priced (s.cost.price (by dgrow [] unfolding [gain])) strong,
    priced' s.error weak (.of_forall (funext fun _ => by
      rw [map_sub,re_source,re_line]; rfl))⟩

omit [Freq] [Later] in
theorem local_provider [ExchangeAPI] : LocalAPI where
  bilinear := ⟨_,local_good⟩
  diagonal := ⟨_,Mirror.diagonal⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Division.local_provider

omit [SymbolAPI] [VertexAPI]

namespace Terrain

variable {t' : Hy Terrain} {v v' w w' : Hy PortField}
variable (h : Region subpow t) (hp : Strong p) (hq : Strong q) (hr : High r)
variable (vv : Packet p v) (ww : Packet q w)
include h hp hq hr vv ww

omit [Later]

theorem Region.piece : Packet r (t.piece N p q r v w) := by
  simp only [piece_eq]
  exact .hsum ((count _).mono subpow_le_poly) fun i hi =>
    .hsum ((count _).mono subpow_le_poly) fun j hj =>
      Plays.cell ⟨h,cut_high hp hi,vv.low.mono hp.high.upper⟩
        ⟨h,cut_high hq hj,ww.low.mono hq.high.upper⟩ hr

theorem Near.piece (n : Near t t') (h' : Region subpow t')
    (vv' : Packet p v') (ww' : Packet q w') (e : v ≋ v') (d : w ≋ w') :
    t.piece N p q r v w ≋ t'.piece N p q r v' w' := by
  simp only [piece_eq]
  exact .hsum ((count _).mono subpow_le_poly) fun i hi =>
    .hsum ((count _).mono subpow_le_poly) fun j hj =>
      Like.cell
        (Plays.like ⟨h,cut_high hp hi,vv.low.mono hp.high.upper⟩
          ⟨h',cut_high hp hi,vv'.low.mono hp.high.upper⟩ n e)
        (Plays.like ⟨h,cut_high hq hj,ww.low.mono hq.high.upper⟩
          ⟨h',cut_high hq hj,ww'.low.mono hq.high.upper⟩ n d) hr

theorem Region.tiny [Later] (hl : max p q ≺ₛ r) : t.piece N p q r v w ≋ 0 := by
  simp only [piece_eq]

  refine Fuzz.trans (g := fun [UIdx] => ∑ _ ∈ cuts N p, ∑ _ ∈ cuts N q, (0 : PortField)) ?_
    (by simp only [Finset.sum_const_zero]; exact .refl _)
  exact .hsum ((count _).mono subpow_le_poly) fun i hi =>
    .hsum ((count _).mono subpow_le_poly) fun j hj =>
      gone h hp.high hq.high vv ww (cut_high hp hi) (cut_high hq hj) hr hl

end Terrain

omit [PacketAPI] [HardAPI] [ModalAPI] [Later] in
theorem fuzz_linear {E F X : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {u v : Hy (X → E)}
    (L : E →L[ℝ] F) (h : u ≋ v) : (fun x => L (u x)) ≋ (fun x => L (v x)) := by
  intro x
  have b : dist (L (u x)) (L (v x)) ≲[poly] ‖L‖ * dist (u x) (v x) :=
    .of_le (.of_forall dist_nonneg) (.of_forall (L.lipschitzWith.dist_le_mul ..))
  fgrow [b,h x]

namespace Terrain

variable {t' : Hy Terrain} {v v' w w' : Hy Tensor}
variable (h : Good t) (hp : Strong p) (hq : Strong q) (hr : High r)
variable (vv : Packet p v) (ww : Packet q w)
include h hp hq hr vv ww

theorem Good.pencil : Packet r (pencil N t p q r v w) :=
  (h.region.piece hp hq hr (vv.map forward) (ww.map forward)).map back

theorem Near.pencil (n : Near t t') (h' : Good t')
    (vv' : Packet p v') (ww' : Packet q w') (e : v ≋ v') (d : w ≋ w') :
    pencil N t p q r v w ≋ pencil N t' p q r v' w' :=
  fuzz_linear back (n.piece h.region hp hq hr (vv.map forward) (ww.map forward)
    h'.region (vv'.map forward) (ww'.map forward) (fuzz_linear forward e) (fuzz_linear forward d))

theorem Good.pencil_tiny (hl : max p q ≺ₛ r) :
    Division.pencil N t p q r v w ≋ 0 :=
  (fuzz_linear back (h.region.tiny hp hq hr (vv.map forward) (ww.map forward) hl)).trans
    (.of_eq (.of_forall (funext fun _ => map_zero back)))

end Terrain

/-! ## Arbitrary output scale, for slice tariffs -/

omit [ModalAPI]

omit [Later] [HardAPI] in
theorem listen_low [Testable α] [LPAPI]
    {m : Tariff subpow α} (v : m.sliced.Valid)
    (h : m.sliced.Range p f A) (hp : Scale p) :
    m.sliced.Field (fun x => tLP p (f x)) A := by
  obtain ⟨g,low,c,e⟩ := h.mimic (fun [UIdx] => 2*p) (by fgrow [])
  have a := ((m.sliced_field.mp c).2.tLP (fun x => (low x).reg) hp h.tame)
  refine v.field_fuzz (m.sliced_field.mpr ⟨h.tame,a⟩)
    (fun x => (low x).reg.tLP _) (fun x => (h.low x).reg.tLP _) ?_
  intro x
  apply Fuzz.sub_zero_iff.mp
  simp only [←map_sub]
  apply ((low x).reg.sub (h.low x).reg |>.tLP _).fuzz_iff.mpr
  intro k hk
  have u := e x k (hk.of_tLP hp.pos)
  exact (hp.pos.and ((hk.tLP_ne hp.pos).and u)).exists.elim fun _ ⟨a,b,c⟩ =>
    (not_lt.mpr ((norm_le_eucl _).trans (lpBandSym_support a b).1.le)) c

/-- Variant of `Priced` with packet localization only for high `p`. -/
structure Heard (m : Rate α) (p : Hy ℝ) (f : Family (α → Tensor)) (A : Hy ℝ) : Prop where
  bundle (x : Family α) : Bundle True p (f x)
  field : m.Field (fun x => injectField ℂ (f x)) A

omit [Later] [HardAPI] [PacketAPI] in
theorem Priced.heard {m : Rate α} {f : Family (α → Tensor)}
    (h : Priced m p f A) : Heard m p f A :=
  ⟨fun x => ⟨(h.packet x).low,fun _ _ => h.packet x⟩,h.field⟩

theorem heard_raw [Testable α] [Testable β] [Testable γ]
    [LPAPI] [SymbolAPI] [VertexAPI]
    {m : Rate α} {n : Rate β} {z : Tariff subpow γ}
    {f : Family (α → Tensor)} {g : Family (β → Tensor)}
    (land : Terrain.Good t)
    (hp : Strong p) (hq : Strong q) (hr : Scale r)
    (mix : Rate.Pairs p q r m n z.sliced l u C)
    (valid : z.sliced.Valid)
    (hf : Priced m p f A) (hg : Priced n q g B) (vm : m.Valid) (vn : n.Valid) :
    Heard z.sliced r (fun x => tLP r (t.inner.quadOp (f (l x)) (g (u x))))
      (C*A*B*max p q^2) := by
  refine ⟨fun x => (land.inner.quadOp_reg (hf.packet _).reg (hg.packet _).reg).bundle_tLP hr,?_⟩
  have w := high_max hp.high hq.high
  have d := listen_low valid (raw_range land.region hr mix
    (deposit_in hf hp.high vm) (deposit_in hg hq.high vn) valid) hr
  rw [show (fun [UIdx] => C*A*B*max p q^2) = (fun [UIdx] => max p q^2*(C*A*B))
    from funext fun _ => mul_comm ..]
  refine valid.field_congr (valid.field_smul d (w.tame.pow 2)
    (by simp; fgrow [] : ‖((max p q^2 : ℝ):ℂ)‖ ≲ₛ max p q^2)) (w.pos.mono fun a =>
      funext fun _ => ?_)
  rw [Pi.smul_apply,Complex.coe_smul,map_smul,inv_pow,smul_inv_smul₀ (pow_ne_zero _ a.ne'),
    ←Form.injectField_quadOp ℂ]
  exact tLP_map _ (injectVec ℂ) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division
