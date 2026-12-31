module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.PolyAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAveragePersist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core

/-!
# Carrying a polynomial dial through optical averaging

For a computation at fixed spectra (fixed operators, aperture and guards),
the variation of a series in a discrete scenario can be treated by
`Logic.Twist`.

On a slice of scenarios this gives a relationship on families of series.
It's persistent in the sense of `Avg.Frame.Persistent`: it uses the change
of one coefficient to describe the tangent of a different coefficient,
and this rule passes through the operations of optical averaging.

For linear operations like the primitive, the key is to apply the
polynomial approximation lemma for bounded linear maps. We need one
such map globally (all shifts), not just pointwise: want a *uniform*
polynomial approximation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Avg

open Set Logic ZoomCalc OpticK
open Raw (PriceOn Above)

variable [Zoom]

/-! ### The primitive -/

section
variable {i : Type} [Finite i] {B : Guard i} {D : Device i} {Ω : Port} {w ε : ℝ} {Q : OH}

private theorem jsafe [ArcTheory] (s : B.Secures Ω w ε D Q)
    {F : OP i} (hf : B.Admit Ω F) {p : ℝ} (hp : Above Ω p F) :
    Above Ω (p - (w + w)) (D.J F) := by
  have e : br (inert Q) (0 : OP i) = 0 := by
    funext z
    have zero (v : Phase 4) : difZ (0 : Phase 4 → KC) z.2 v = 0 := difZ_const _ _ _
    simp [br, brC, OpticK.dx, OpticK.dp, zero]
  have a : B.wt (p - w) (0 - D.J 0 + D.J F) := by
    apply s.improve_to (p := p - w - ε) s.admit_zero s.admit_zero hf s.wt_zero (by simp)
    rw [e, sub_zero, sub_add_cancel, zero_sub]
    exact hp.neg
  rw [← sub_sub]
  refine s.of_wt (s.wt_congr a fun x hx => ?_)
  simp [s.zero hx]

private theorem admit_add (s : B.Secures Ω w ε D Q)
    {F G} (hf : B.Admit Ω F) (hg : B.Admit Ω G) :
    B.Admit Ω (F + G) := by
  simpa using s.admit_sub hf (s.admit_sub s.admit_zero hg)

private theorem J_add (s : B.Secures Ω w ε D Q) (l : Score.LinearOn B D Ω)
    {F G} (hf : B.Admit Ω F) (hg : B.Admit Ω G) :
    EqOn (D.J (F + G)) (D.J F + D.J G) (over Ω) := by
  intro x hx
  have h := l.J_sub (admit_add s hf hg) hg hx
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm
end

variable {α : Type} [LinearOrder α] {ι : α → Type} [∀ a, Finite (ι a)]

/-- The primitive as a bounded linear map, applying at every focus. -/
private theorem link_primitive [ArcTheory] {a : α} {D : Clocks ι → Device (ι a)}
    {B : Clocks ι → Guard (ι a)} {Ω : Port} {w ε : ℝ} {Q : OH}
    (s : ∀ θ, (B θ).Secures Ω w ε (D θ) Q)
    (l : ∀ θ, Score.LinearOn (B θ) (D θ) Ω) :
    LinkMap (over Ω) (over Ω)
      (fun F => ∀ θ, (B θ).Admit Ω (Clocks.focus a F θ)) (primitive a D) where
  zero θ := (s θ).admit_zero
  add hf hg θ := admit_add (s θ) (hf θ) (hg θ)
  smul c _ hf θ := (l θ).admit_smul c (hf θ)
  map_add hf hg x hx := J_add (s x.1) (l x.1) (hf _) (hg _) (x := (x.1 a, x.2)) hx
  map_smul c _ hf x hx := (l x.1).J_smul c (hf _) (x := (x.1 a, x.2)) hx
  price := by
    refine ⟨w + w, fun F p hf hp x hx => ?_⟩
    have : Above Ω p (Clocks.focus a F x.1) :=
      fun y hy => hp (_, y.2) hy
    exact jsafe (s x.1) (hf _) this (x.1 a, x.2) hx

/-! ### Persistence through averaging -/

/-- Multiply by a fixed function on the right (throughout the series). -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Twist.weigh {X σ : Type} [Finite σ]
    {U : Set X} {τ : Dial σ} {D : Set (MI σ)} {F : ℕ → Series σ (X → KC)}
    (h : Twist τ D U F) (d : MI.Down D)
    {g : X → KC} {p : ℝ} (hg : PriceOn U p g) :
    Twist τ D U (fun n => ⟨fun i x => F n i x * g x⟩) := by
  refine (h.mul (Twist.C ⟨_, hg⟩) d).congr d fun n i _ => ?_
  rw [Pi.mul_apply, mul_comm, Series.C_mul_apply]
  exact fun _ _ => mul_comm _ _

variable [Finite α]

namespace Frame

variable {β σ : Type} [Finite σ]

/-- Inputs for a dial in one direction through a computation. -/
structure Route (A : Frame β σ (Clocks ι)) (L : β → Rig ι)
    (B : β → Guards ι) (Q : β → OH) (D : Set (MI σ)) (k : ℕ → β) : Prop where
  armed : A.Armed L B Q
  linear (a θ) : Score.LinearOn (B (k 0) a θ) ((L (k 0)).dev a θ) (A.Ω (k 0))
  through : D ⊆ A.degrees
  down : MI.Down D
  rig (n) : L (k n) = L (k 0)
  guards (n) : B (k n) = B (k 0)
  port (n) : A.Ω (k n) = A.Ω (k 0)

/-- Twisting on a slice, with approximation above the port. -/
def Sway (A : Frame β σ (Clocks ι)) (τ : Dial σ) (D : Set (MI σ))
    (k : ℕ → β) (F : β → Series σ (GO ι)) : Prop :=
  Twist τ D (over (A.Ω (k 0))) (fun n => F (k n))

namespace Route
variable {A : Frame β σ (Clocks ι)} {L : β → Rig ι} {B : β → Guards ι}
  {Q : β → OH} {τ : Dial σ} {D : Set (MI σ)} {k : ℕ → β}
  (r : A.Route L B Q D k) {F : β → Series σ (GO ι)}
include r

omit [Finite σ] in
private theorem well (h : A.Script F) (n) {d} (hd : d ∈ D) :
    Well A.w (over (A.Ω (k 0))) (F (k n) d) := by
  rw [← r.port n]
  exact r.armed.master.well (r.through hd) (h d (r.through hd)) (k n)

variable [ArcTheory]

omit [Finite σ] in
private theorem prim {a : α} (hf : A.Admitted B a F) (h : A.Sway τ D k F) :
    A.Sway τ D k (fun b => (F b).map (primitive a ((L b).dev a))) := by
  have t := Twist.map h r.down
    (link_primitive ((r.armed.axis a).secure (k 0)) (r.linear a))
    (fun n d hd => by
      rw [← r.port n, ← r.guards n]
      exact hf d (r.through hd) (k n))
  refine t.congr r.down fun n d _ => ?_
  beta_reduce
  rw [r.rig n]
  exact fun _ _ => rfl

omit [Finite σ] in
private theorem dif (hf : A.Script F) (h : A.Sway τ D k F) (v : Phase 4) :
    A.Sway τ D k (fun b =>
      (F b).map (fun f z => difZ (freeze f z.1) z.2 v)) := by
  obtain ⟨p, hp⟩ := exists_price v
  refine Twist.map h r.down
    (LinkMap.dif A.w p (fun (z : Clocks ι × Phase 4) y => (z.1, y))
      (V := over (A.Ω (k 0))) Prod.snd (fun _ => v)
      (fun z hz _ hx => r.armed.master.wide (k 0) z.2 hz hx) (fun _ _ => hp)) ?_
  intro n d hd z hz
  refine ((r.well hf n hd).hol z hz).comp ((Hol.const z.1).pair Hol.id) ?_
  intro x hx
  have he : High A.w (z.1 - z.1) := by rw [sub_self]; exact .zero
  exact he.pair hx

omit [ArcTheory] in
private theorem sway_id {f : β → GO ι} (hf : A.G 0 f)
    (he : ∀ n, f (k n) = f (k 0)) :
    A.Sway τ D k (fun b => Series.C (f b)) := by
  obtain ⟨p,hp⟩ := r.armed.master.bound r.armed.master.down.zero hf
  refine (Twist.C ⟨p,hp (k 0)⟩).congr r.down fun n i _ => ?_
  beta_reduce
  rw [he n]
  exact fun _ _ => rfl

variable [RawTheory]

omit [ArcTheory] [Finite σ] in
private theorem avg {a : α} (hf : A.Script F) (he : A.Free (Iio a) F)
    (h : A.Sway τ D k F) :
    A.Sway τ D k (fun b => (F b).map (Clocks.mean a)) := by
  have t := Twist.map h r.down (LinkMap.before (A.Ω (k 0)) ι (Iic a))
    (fun n d hd z hz => (r.well hf n hd).lifts.comp
      (LiftsOn.id.pair (LiftsOn.const z)) (fun _ _ => hz))
  refine t.congr r.down fun n d hd => ?_
  have e : Clocks.before (Iic a) (F (k n) d) = Clocks.mean a (F (k n) d) := by
    rw [Clocks.before_Iic, (he d (r.through hd) (k n)).before_eq]
  exact fun _ _ => congrFun e _

/-- Sway is preserved through all axes. -/
theorem persistent : A.Persistent L B univ (A.Sway τ D k) where
  zero := Twist.zero
  one := Twist.one
  add _ _ := Twist.add
  mul _ _ h h' := Twist.mul h h' r.down
  smul {F} q _ h := by
    obtain ⟨p,hp⟩ := exists_price (q : KC)
    refine (Twist.weigh h r.down (g := fun _ => q) (fun _ _ => hp)).congr r.down ?_
    exact fun _ _ _ _ _ => mul_comm _ _
  deriv_x hf h j := r.dif hf h _
  deriv_p hf h j := r.dif hf h _
  limit _ h he := by
    refine Twist.lim r.down h fun i hi p => ?_
    refine (he i (r.through hi) p).mono fun _ hm n => ?_
    rw [← r.port n]
    exact hm (k n)
  χ {a} _ := r.sway_id (r.armed.axis a).χ (fun n => by rw [r.rig n])
  M {a} _ j l := r.sway_id ((r.armed.axis a).M j l) (fun n => by rw [r.rig n])
  mean _ := r.avg
  J _ _ _ := r.prim

end Route
end Frame
end Avg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
