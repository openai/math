module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Spine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortLoft

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Spine of the primary cell

Reflecting proof. (ADS hcell.) Primary poses put into cell coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Spine facts

The pose canopy and base chart.
-/

section
open ZoomCalc

open Pack

open WGeo WGeo.Pose WGeo.PoseTheory
variable [Request] [Design] [Book] [Block] [Loom] [UniformPair] [PoseTheory]

namespace spine

omit [Loom] [UniformPair] [PoseTheory] in
theorem radius (e) : |beta e| = Pose.R e.1 := by
  have h : 0 < Pose.R e.1 := by simpa [Pose.R] using K.real_strictMono (book_good.R_pos e.1)
  unfold beta
  split <;> simp [abs_of_pos h]

variable (p : Pose) (V : KS2 → K) (ν : Word)
local notation "s" => spine p V ν
local notation "x" => Seat.base s

theorem board : (s).board = p.can := by
  unfold Seat.board Menu.can Pose.can
  congr 1
  · funext i
    change |color beta i| = _
    by_cases h : i ∈ Set.range clr
    · obtain ⟨e,rfl⟩ := h
      rw [color_clr,color_clr,radius]
    · rw [color_off _ _ h,color_off _ _ h,abs_zero]
  · funext i ψ
    rw [show (x).f i = fun _ _ => color Pose.f i from rfl]
    by_cases h : i ∈ Set.range clr
    · obtain ⟨e,rfl⟩ := h
      rw [color_clr,color_clr,add_self_div_two]
      rfl
    · rw [color_off _ _ h,color_off _ _ h,add_self_div_two,zero_div]

theorem wave (e h ψ) : (x).u (clr e) h ψ = UniformPair.u e := by
  simp only [spine,clr_injective.eq_iff]
  simp

theorem aligned : Aligned s p where
  board := board ..
  energy := by
    funext i
    simp [Vars.energy,spine,circleZ_const]
    ring
  m _ _ _ := congrArg (· / 2) (color_clr _ _)
  f _ _ _ := color_clr _ _
  u := wave p V ν
  bowl e h := by simp [Menu.bowl,spine,Pose.can,poseBowl,color_clr]
  line e := by simp [Menu.line,spine,Pose.can,poseLine,color_clr]
  g e h := by funext ψ; simp [Menu.g,spine,poseStamp,color_clr]
  wind := by
    funext i
    unfold Menu.wind Menu.g
    simp only [spine,circleZ_const,Pose.wind]
    by_cases h : i ∈ Set.range clr
    · obtain ⟨e,rfl⟩ := h
      rw [color_clr,color_clr,color_clr,mul_div_assoc,f_eq]
    · rw [color_off beta _ h,zero_mul,zero_div,color_off omega _ h]
  rest := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => ⟨rfl,rfl⟩, rfl⟩

theorem dark {i} (hi : i ∉ Set.range clr) :
    (x).m i = 0 ∧ (x).f i = 0 ∧ (x).u i = 0 := by
  refine ⟨?_,?_,?_⟩ <;> funext j ψ
  · simp [spine,ears,color_off _ _ hi]
  · exact color_off _ _ hi
  · exact Finset.sum_eq_zero (fun _ _ => ite_eq_right (fun e => hi ⟨_,e.symm⟩))

local notation "r" => (1-a₀)
local notation "v" => Seat.venue s r r r

theorem cost_u [GenericTheory] : Price 0 (x).u := by
  intro i
  by_cases hi : i ∈ Set.range clr
  · obtain ⟨e,rfl⟩ := hi
    intro j ψ
    rw [wave]
    intro y
    have h := (UniformPair.tame e).bound 0 0 y 0 (fun i => Fin.elim0 i)
    apply Cart.price_size.mp
    rw [price_iff_kbound,mon_zero]
    simpa using h.mono (Ultra.Budget.base_le _)
  · rw [(dark p V ν hi).2.2]
    exact Price.zero

omit [PoseTheory] in
theorem widths (i) : (v).pc i = r ∧ (v).ec i = r := by
  simp [Venue.pc,Venue.ec,Venue.pw,Venue.ew,Seat.venue]

theorem shape (k : ∀ i, p.can.flag i = 0 → ν i = 0) : (v).Shape x where
  m _ := ⟨fun _ => .const _, fun _ _ => rfl⟩
  f _ := ⟨fun _ => .const _, fun _ _ => rfl⟩
  u i := by
    by_cases hi : i ∈ Set.range clr
    · obtain ⟨e,rfl⟩ := hi
      rw [show (x).u (clr e) = fun _ _ => UniformPair.u e from
        funext fun _ => funext fun _ => wave ..]
      rw [(widths p V ν _).1,(widths p V ν _).2]
      refine ⟨fun _ => ?_, fun _ _ y =>
        (UniformPair.radial e (Twin.orth y y)).trans (one_smul _ _).symm⟩
      rw [sub_self]
      exact .const (UniformPair.tame e).band
    · rw [(dark p V ν hi).2.2]
      exact .zero
  off {i} hi := by
    have d := dark p V ν (mt (active p i).mpr hi)
    exact ⟨d.1,d.2.1,d.2.2,k i (not_not.mp hi)⟩
  geo _ := rfl
  shot nz := (nz rfl).elim
  harm _ := .zero
  lifts _ := .const 0

omit [PoseTheory] in
theorem speed : Price 0 (s).w := by
  have a : Price 0 (axisZ : Fin 3 → K) := by
    intro i
    unfold axisZ
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  exact ((Price.mon _).smul a).mono (by unfold Bb p₀ Vv; price [])

omit [UniformPair] in
theorem color_zero (g : Side → K) (k : ∀ e, Price 0 (g e)) : Price 0 (color g) := by
  intro i
  by_cases hi : i ∈ Set.range clr
  · obtain ⟨e,rfl⟩ := hi
    rw [color_clr]
    exact k _
  · rw [color_off _ _ hi]
    exact Price.zero

variable [KAreaRender]

variable [GenericTheory] [KGeom] [ArcTheory]

theorem grant (hp : p.Valid) (hv : RawSky V) (kn : Price 0 ν)
    (k : ∀ i, p.can.flag i = 0 → ν i = 0) :
    (s).Sound true r r ∧ Price 0 (x,(s).w,(s).W) ∧
    KS2.Axial (s).W ∧ Price 0 (KS2.grad (s).W) := by
  have t := aligned p V ν
  have d := valid hp
  have top : r ≤ auxTop := by unfold auxTop a₀ a₁; price []
  have mass : Price 0 kProb2.mass := by rw [kProb_mass]; exact Price.one
  have avg : Price 0 (integralZ kProb2 V) :=
    (price_integralZ_finite mass (hv.even.lifts.restrict _) (fun _ _ => hv.price _)).mono (by norm_num)
  have field : Price 0 (s).W := fun n => (hv.price n).sub avg
  have w := speed p V ν
  have u := cost_u p V ν
  have cost : Price 0 x :=
    ⟨fun i _ _ => ((color_zero _ (fun e => (energy_price hp e).price) i).div two_exact.low).mono
      (by norm_num),fun i _ _ => color_zero _ (fun e => (f_price e).price) i,
      u,kn,avg.neg,Price.zero,Price.zero⟩

  have grad : KS2.grad (s).W = KS2.grad V := by
    funext n
    suffices b : ∀ i, kRderiv i (s).W n = kRderiv i V n by simp only [KS2.grad,b]
    intro i
    exact (((hv.even.reg.hol n trivial).has_kRderiv i).sub (.const _)).difZ.trans
      (sub_zero _)
  refine ⟨?_,⟨cost,w,field⟩,fun _ _ => congrArg (· - _) (hv.axial _ _),by rw [grad]; exact hv.grad⟩
  exact {
    left := le_rfl
    sat_ge := le_rfl
    sat_le := top
    ell_pos := plume_pos
    ell := plume_price
    scales i hi := by
      rw [(widths p V ν i).2,t.board]
      obtain ⟨e,rfl⟩ := (active p i).mp hi
      rw [can]
      simp only [color_clr]
      simpa using (f_price e).div (plume_price.pow 2)
    valid := by rw [t.board]; exact d.mono top
    beta {i} hi := by
      obtain ⟨e,rfl⟩ := (active p i).mp hi
      rw [t.board,impact]
      exact (color_clr ..).symm
    sign_sq _ := one_pow _
    pin_one := (pin p _).mpr ⟨0,first.symm⟩
    nosat _ := not_not.mp fun h => by
      obtain ⟨e,g⟩ := (active p 0).mp h
      exact clr_ne_zero e g
    central := by simp
    price := by
      refine ⟨color_zero _ (fun e => ?_),color_zero _ (fun e => ?_),
        color_zero _ (fun e => (beta_price e).price)⟩
      · dsimp; split
        · exact (Price.natCast _).neg
        · exact Price.natCast _
      · have h := d.basic.τ_price ((active p _).mpr ⟨e,rfl⟩)
        simpa [can,color_clr] using h
    field := hv.even.sub (.const _)
    shape := shape p V ν k
    twin _ := ⟨rfl,rfl,rfl⟩
    mass {i} hi j ψ := by
      obtain ⟨e,rfl⟩ := (active p i).mp hi
      rw [t.m]
      exact ⟨div_pos (energy_pos hp e) (by norm_num),
        by simpa using ((energy_price hp e).div two_exact)⟩
    unit {i} hi j ψ := by
      obtain ⟨e,rfl⟩ := (active p i).mp hi
      rw [t.u]
      exact UniformPair.unit _
    u := u
    rough := Price.mono (p:=0) ⟨cost,field,w⟩ (by norm_num)
    wind_even i := by rw [t.wind]; exact wind_even _
    geo := rfl
    harm := rfl
  }

end spine

end

/-!
## Moving spine

Liftability and arcs even before solving.
-/

section
open ZoomCalc

open Pack

open WGeo WGeo.Pose WGeo.PoseTheory
variable [Request] [Design] [Book] [Block] [Loom] [UniformPair]

namespace spine

variable [KAreaRender]

theorem path [IntegrationTheory] {p : K → Pose} {V : K → KS2 → K} {ν : K → Word}
    (g : ∀ t ∈ delta, RawSky (V t)) (a : Arc p) (b : Arc V) (c : Arc ν) :
    Arc (fun t => spine (p t) (V t) (ν t)) := by
  have u := arc_integralZ_finite (μ:=kProb2) (fun n _ => b.apply n)
    (fun _ ht => (g _ ht).even.lifts.restrict _)
  have j i : Arc (fun t => (p t).ears i) := by
    refine Arc.sum (fun e _ => ?_)
    split
    · have h := (a.snd.apply e.1).mul (.const logPlume⁻¹)
      simp only [energy,div_eq_mul_inv]
      refine Arc.mul (.const _) ?_
      split
      · exact h
      · exact (Arc.const 1).sub h
    · exact .const _
  refine ⟨⟨.const _,.const _,.const _,?_,.const _,.const _,.const _,
    fun n => (b.apply n).sub u,.const _⟩,?_,.const _,.const _, c,u.neg,.const _,.const _⟩
  · intro i
    refine Arc.sum (fun e _ => ?_)
    split
    · exact a.fst.apply e.1
    · exact .const _
  · intro i _ _
    change Arc (fun t => (p t).ears i / 2)
    simp only [div_eq_mul_inv]
    exact (j i).mul (.const _)

theorem scope [GenericTheory] [PoseTheory] {P R : Type} [Reps P R] {U : Set P}
    {p : P → Pose} {V : P → KS2 → K} {ν : P → Word}
    (a : LiftsOn p U) (b : LiftsOn (fun t : P × KS2 => V t.1 t.2) {t | t.1 ∈ U})
    (c : LiftsOn ν U) :
    Seat.Joint (fun t => spine (p t) (V t) (ν t)) U := by
  have u := LiftsOn.integralZ_finite (f:=V) (s:=U) (μ:=kProb2) (b.mono fun _ m => m.1)
  have j i : LiftsOn (fun t => (p t).ears i) U := by
    refine .sum (fun e _ => ?_)
    split
    · have h := (a.snd.apply e.1).mul (.const logPlume⁻¹)
      simp only [energy,div_eq_mul_inv]
      refine .mul (.const _) ?_
      split
      · exact h
      · exact (LiftsOn.const 1).sub h
    · exact .const _
  refine ⟨⟨.const _,.const _,.const _,?_,.const _,.const _,.const _,
    b.sub (u.comp (.fst .id) fun _ m => m),.const _⟩,?_, fun _ _ => .const _,
    ?_,c,u.neg,.const _,fun _ => .const 0⟩
  · refine .pi fun _ => .sum (fun e _ => ?_)
    split
    · exact a.fst.apply e.1
    · exact .const _
  · intro i _
    refine LiftsOn.div ((j i).comp (.fst .id) fun _ m => m) (.const _) (fun _ _ => two_ne_zero)
  · intro i _
    by_cases hi : i ∈ Set.range clr
    · obtain ⟨e,rfl⟩ := hi
      simp only [wave]
      exact (LiftsOn.id.snd.snd).post (UniformPair.tame e).band.lifts
    · simp only [(dark _ _ _ hi).2.2]
      exact .const 0

end spine

theorem spineProvider [PoseTheory] [KAreaRender] [GenericTheory] [KGeom] [ArcTheory]
    [IntegrationTheory] : SpineTheory where
  aligned _ := spine.aligned _
  sound := spine.grant _ _ _
  joint _ := spine.scope
  arc := spine.path

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.spineProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
