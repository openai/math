module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell.Lode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.VortexReal

/-!
# Real-width problem

Fulfills the radial exit of `Vortex.Real`.

Transport estimates and identities to the radial specification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open Filter Set Topology

open scoped ContDiff

variable {m n : ℕ} {f : Line} {M : ℝ}

theorem bound_iff :
    Bound n f M ↔ ∀ j : Fin (n+1), Cost n (iteratedDeriv j.val f) M := by
  simp [Bound,Cost,w,Fin.forall_iff]

theorem b_mono (h : Bound n f M) (p : m ≤ n) : Bound m f M :=
  bound_iff.mpr fun j =>
    (bound_iff.mp h ⟨j.val, by omega⟩).mono (by omega)

theorem b_le {N : ℝ} (h : Bound n f M) (p : M ≤ N) : Bound n f N :=
  fun _ q x => (h _ q x).trans p

theorem b_value (h : Bound n f M) : Cost n f M := by
  simpa using bound_iff.mp h 0

theorem b_scale (h : Bound n f M) {r : ℝ} (p : 0 ≤ r) :
    Bound n (r • f) (M * r) := by
  intro j e x
  rw [show r • f = (fun t => r * f t) from rfl, iteratedDeriv_const_mul_field,
    abs_mul, abs_of_nonneg p, mul_assoc, mul_comm M]
  exact mul_le_mul_of_nonneg_left (h j e x) p

theorem b_unit (h : Bound n f M) : Bound n (M⁻¹ • f) 1 :=
  b_le (b_scale h (inv_nonneg.mpr (b_value h).nonneg)) (by
    by_cases m : M = 0
    · simp [m]
    · rw [mul_inv_cancel₀ m])

theorem b_reset (h : Bound n f M) : M • M⁻¹ • f = f := by
  by_cases m : M = 0
  · ext x
    have k := (b_value h).decay x
    simp [m] at k
    simp [m,k]
  · exact smul_inv_smul₀ m _

theorem b_deriv (h : Bound (n+1) f M) : Bound n (deriv f) M := by
  refine bound_iff.mpr fun j => ?_
  rw [← iteratedDeriv_succ']
  exact (bound_iff.mp h ⟨j.val+1, by omega⟩).mono (by omega)

theorem scale (h : Rapid f) {r : ℝ} (p : 0 ≤ r) : Rapid (r • f) :=
  ⟨contDiff_const.mul h.smooth, fun n =>
    let ⟨_,b⟩ := h.bounds n; ⟨_,b_scale b p⟩⟩

theorem derivative (h : Rapid f) : Rapid (deriv f) :=
  ⟨(contDiff_succ_iff_deriv (n := ∞) |>.mp h.smooth).2.2, fun n =>
    let ⟨_,b⟩ := h.bounds (n+1); ⟨_,b_deriv b⟩⟩

theorem tame (h : Rapid f) (k : ℤ) : Tame k f :=
  let ⟨_,b⟩ := h.bounds k.toNat
  ⟨h.smooth.continuous, _, (b_value b).mono (by omega)⟩

variable {I : Type} {l : Filter I} {y : I → Line} {k : ℤ}

structure Squad (l : Filter I) (y : I → Line) : Prop where
  rapid (s : I) : Rapid (y s)
  bounds (n : ℕ) : ∃ C, ∀ᶠ s in l, Bound n (y s) C

theorem Squad.soft (h : Squad l y) (k) : Soft l k y :=
  let ⟨_,e⟩ := h.bounds k.toNat
  ⟨fun s => tame (h.rapid s) k, _, e.mono fun _ b => (b_value b).mono (by omega)⟩

theorem Squad.swift (h : Squad l y) (n) : Swift l n y := by
  induction n generalizing y with
  | zero => exact h.soft
  | succ n ih =>
    have d : Squad l (fun s => deriv (y s)) :=
      ⟨fun s => derivative (h.rapid s), fun m =>
        let ⟨_,e⟩ := h.bounds (m+1)
        ⟨_, e.mono fun _ b => b_deriv b⟩⟩
    exact fun k => ⟨h.soft k, fun s => (h.rapid s).smooth.differentiable (by simp), ih d k⟩

theorem Mesh.cd (h : Mesh l n k y) (s) : ContDiff ℝ n (y s) := by
  induction n generalizing y with
  | zero => simpa using (h.value.tame s).ct
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    exact ⟨h.diff s, by simp, ih h.d⟩

theorem Mesh.iter (h : Mesh l n k y) :
    Soft l k (fun s => iteratedDeriv n (y s)) := by
  induction n generalizing y with
  | zero => simpa using h.value
  | succ n ih =>
    simp only [iteratedDeriv_succ']
    exact ih h.d

theorem squad (h : ∀ n, Swift l n y) : Squad l y := by
  refine ⟨fun s => ⟨contDiff_infty.mpr (fun n => (h n 0).cd s),fun n => ?_⟩,fun n => ?_⟩
  · choose B b using fun j : Fin (n+1) => ((h j n).iter.tame s).bound
    obtain ⟨_,r⟩ := Finite.exists_le B
    exact ⟨_,bound_iff.mpr fun j => (b j).le (r j)⟩
  · choose B b using fun j : Fin (n+1) => (h j n).iter.fee
    obtain ⟨_,r⟩ := Finite.exists_le B
    exact ⟨_, (eventually_all.mpr b).mono fun _ z => bound_iff.mpr fun j => (z j).le (r j)⟩

/-- Filter for uniform-bounds arguments. -/
def basis (P : ℕ → I → Prop) (drop : ∀ {m n}, m ≤ n → ∀ s, P n s → P m s) :
    Filter I where
  sets := {S | ∃ n, ∀ s, P n s → s ∈ S}
  univ_sets := ⟨0, fun _ _ => mem_univ _⟩
  sets_of_superset := fun ⟨n,h⟩ sub => ⟨n, fun s p => sub (h s p)⟩
  inter_sets := fun ⟨m,h⟩ ⟨n,g⟩ =>
    ⟨max m n,fun s p => ⟨h s (drop (le_max_left ..) s p),g s (drop (le_max_right ..) s p)⟩⟩

/-! ## Continuity estimates -/

variable {p : Params} {L : Data}

theorem rapid_ground (h : Ground p L) (i) : Rapid (L.f i) :=
  (squad (fun n => h.swift (⊥ : Filter Unit) n i)).rapid ()

theorem Solo.rapid {i} {a : ℕ} {T} (s : Solo p L i a T)
    (g : Ground p L) (ha : 1 ≤ a) :
    (∀ y, Rapid y → Rapid (T y)) ∧
    ∀ n, ∃ m C, ∀ y B, Rapid y → Bound m y B → Bound n (T y) (C * B) := by
  let l := basis (fun m (y : {f // Rapid f}) => Bound m y.val 1) (fun h _ w => b_mono w h)
  have step : Squad l Subtype.val := ⟨Subtype.property,fun m => ⟨1,m,fun _ => id⟩⟩
  have out := squad (swift_solo g ha s step.swift)
  refine ⟨fun y r => out.rapid ⟨y,r⟩,fun n => ?_⟩
  obtain ⟨C,m,r⟩ := out.bounds n
  refine ⟨m,C,fun y B h b => ?_⟩
  have p := (b_value b).nonneg
  have t : Bound n (T (B⁻¹ • y)) C := r ⟨_,scale h (inv_nonneg.mpr p)⟩ (b_unit b)
  have w := b_scale t p
  rwa [← map_smul, b_reset b] at w

def inBall (m : ℕ) (B : ℝ) (u : Input) :=
  (∀ i, Bound m (u.1 i) B) ∧ ‖u.2‖ ≤ B

def outBall (m : ℕ) (C : ℝ) (z : Output) :=
  (∀ i, Bound m (z.1 i) C) ∧ ‖z.2‖ ≤ C

theorem shrinkBall {u} (h : inBall m M u) :
    inBall m 1 (M⁻¹ • u) ∧ M • M⁻¹ • u = u := by
  have p := (norm_nonneg _).trans h.2
  refine ⟨⟨fun i => b_unit (h.1 i),?_⟩,Prod.ext (funext fun i => b_reset (h.1 i)) ?_⟩
  · rw [Prod.smul_snd,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr p)]
    rcases p.eq_or_lt with z | t
    · simp [← z]
    · rw [inv_mul_le_iff₀ t,mul_one]
      exact h.2
  · rcases p.eq_or_lt with z | t
    · simp [← z,norm_le_zero_iff.mp (h.2.trans z.ge)]
    · rw [smul_inv_smul₀ t.ne']

theorem inflate {z C} (h : outBall n C z) (p : 0 ≤ M) :
    outBall n (C*M) (M • z) := by
  refine ⟨fun i => b_scale (h.1 i) p,?_⟩
  rw [Prod.smul_snd,norm_smul,Real.norm_eq_abs,abs_of_nonneg p,mul_comm C]
  exact mul_le_mul_of_nonneg_left h.2 p

theorem Duet.rapid {T} (s : Duet p L T) (g : Ground p L) :
    (∀ u : Input, (∀ i, Rapid (u.1 i)) → ∀ i, Rapid ((T u).1 i)) ∧
    ∀ n, ∃ m C, ∀ (u : Input) B, (∀ i, Rapid (u.1 i)) → inBall m B u →
      outBall n (C * B) (T u) := by
  let S := {u : Input // ∀ i, Rapid (u.1 i)}
  let l := basis (fun m (t : S) => inBall m 1 t.val)
    (fun h _ w => ⟨fun i => b_mono (w.1 i) h,w.2⟩)
  have step i : Squad l (fun t => t.val.1 i) :=
    ⟨fun t => t.property i,fun m => ⟨1,m,fun _ w => w.1 i⟩⟩
  obtain ⟨v,A,a⟩ := swift_duet g s (u := Subtype.val)
    (fun n i => (step i).swift n) ⟨1,0,fun _ w => w.2⟩
  have out i := squad (fun n => v n i)
  refine ⟨fun u r i => (out i).rapid ⟨u,r⟩,fun n => ?_⟩
  choose D b using fun i => (out i).bounds n
  obtain ⟨E,e⟩ := Finite.exists_le D
  let C := max E A
  have r : ∀ᶠ t in l, outBall n C (T t.val) := by
    filter_upwards [a,eventually_all.mpr b] with _ w z
    exact ⟨fun i => b_le (z i) ((e i).trans (le_max_left ..)), w.trans (le_max_right ..)⟩
  obtain ⟨m,r⟩ := r
  refine ⟨m,C,fun u B h f => ?_⟩
  have p := (norm_nonneg _).trans f.2
  have t : outBall n C (T (B⁻¹ • u)) :=
    r ⟨B⁻¹ • u,fun i => scale (h i) (inv_nonneg.mpr p)⟩ (shrinkBall f).1
  have w := inflate t p
  rwa [← map_smul, (shrinkBall f).2] at w

/-! ## Transport of parameters -/

namespace Chosen

variable (h : Chosen p)
include h

theorem good : Ground p (twin p) := h.active.ground

abbrev spec : Spec where
  q := freq p
  a := a p
  q_pos := h.good.toValid.fpos
  a_pos := h.good.apos
  sum := by simp [a]
  ne := h.ne
  prod := h.prod

def level (p : Params) : Level := ⟨(twin p).f,(twin p).E⟩

theorem wall_eq (i : Hand) :
    @wall h.spec (level p) i = W p (twin p) i := by
  funext x
  rw [W,(h.good.small _).sq.pit_eq]
  rfl

theorem op_eq (i) (k) (y) :
    @op h.spec (level p) i k y =
      ham ((k:ℝ)^2 * Q p i) (W p (twin p) i) y := by
  let := h.spec
  funext x
  have a : 2 * (@Spec.q h.spec i)^2 = Q p i := h.good.toValid.freq_sq i
  rw [op, h.wall_eq, mul_pow, mul_left_comm, a]
  rfl

theorem bare_eq (i) (y) : @bare h.spec i y = free p i y := by
  let := h.spec
  funext x
  have a : 2 * (@Spec.q h.spec i)^2 = Q p i := h.good.toValid.freq_sq i
  rw [bare, a, sub_eq_add_neg, ← neg_mul]
  rfl

theorem state : @State h.spec (level p) := by
  let := h.spec
  have g := h.good
  have rd i := (g.dom i).tame_d
  refine {
    rapid := rapid_ground g
    mass := fun i => ((g.small i).sq.money_eq).symm.trans (g.normed i)
    op_zero := fun i => ?_
    wall_d := fun i x => ?_
    wall_dd := fun i x => ?_
    positive := g.pos
    action := fun i => ?_
    translate := fun i => ?_
    virial := fun i => ?_ }
  · rw [h.op_eq, Nat.cast_one, one_pow, one_mul]
    exact g.ham_zero i
  · rw [h.wall_eq]
    exact W_d i (g.small _) x
  · rw [h.wall_eq]
    exact (g.bend i).sec x
  · have t : (Spec.q i * ∫ x, √(-2 * W p (twin p) i x)) = Action.loss p i := by
      rw [← MeasureTheory.integral_const_mul]
      have e x : Spec.q i * √(-2 * W p (twin p) i x) =
          √(-(Q p i * Action.field p i x)) := by
        rw [← g.toValid.freq_sq, show -(2 * freq p i ^ 2 * Action.field p i x)
          = freq p i ^ 2 * (-2 * W p (twin p) i x) by unfold Action.field; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (g.toValid.fpos i).le]
        rfl
      simp only [e,Action.loss]
    rw [h.wall_eq, div_mul_eq_mul_div, t]
    exact h.loss i
  · have e := (g.dom i).translate
    rw [g.normed] at e
    refine ((rd i).mul (Tame.arg.mul (g.small i))).money_eq.symm.trans ?_
    linarith
  · rw [h.bare_eq]
    have e := (g.dom i).drive p i
    rw [g.normed] at e
    have f := ((g.free_swift (⊥ : Filter Unit) 0 i).value 2).tame ()
    refine ((rd i).mul f).money_eq.symm.trans ?_
    change _ = a p i / 2
    linarith

theorem single : @Single h.spec (level p) := by
  let := h.spec
  intro i k kp
  obtain ⟨T,s⟩ := h.solo i k kp
  obtain ⟨w,c⟩ := s.rapid h.good kp
  refine ⟨T,fun y r => ⟨w y r,fun x => ?_⟩,c⟩
  rw [h.op_eq, s.eqn _ (tame r 2), shadow]
  split
  · rw [((h.good.small i).mul (tame r 2)).money_eq]
    rfl
  · simp

theorem response (g : Profile) (μ : ScalarPair) (Z : Data) (d : ℝ)
    (r : ∀ i, Rapid (g i)) (dom : ∀ i, Dom (Z.f i)) (v : ∀ i, Rapid (Z.f i))
    (eqn : linear p (twin p) Z d = g)
    (pay : weight (twin p) Z = μ) :
    @Response h.spec (level p) g μ Z.f Z.E d := by
  let := h.spec
  have t i := (h.good.small i).mul (tame (v i) 2)
  have dens i : density (twin p) Z i = fun x => 2 * ((twin p).f i x * Z.f i x) :=
    funext fun _ => mul_assoc ..
  refine ⟨v,fun i => ?_,fun i x => ?_,?_⟩
  · rw [← pay,weight,dens,money_scale,(t i).money_eq]
    rfl
  · rw [← eqn,h.op_eq,Nat.cast_one,one_pow,one_mul,h.bare_eq,
        linear,bump,dens,pit_scale,(t _).pit_eq]
    rfl
  · have w := h.good.linear_ward dom d
    rw [eqn,pay] at w
    refine Eq.trans (congrArg (fun x : ℝ => 2*x) ?_) w
    exact Finset.sum_congr rfl fun i _ =>
      ((h.good.dom i).tame_d.mul (tame (r i) 2)).money_eq.symm

theorem pair : @Pair h.spec (level p) := by
  obtain ⟨T,s⟩ := h.good.duet
  obtain ⟨w,c⟩ := s.rapid h.good
  refine ⟨T,fun g μ r =>
    h.response g μ (record (T (g,μ))) _ r (s.dom _) (w _ r)
      (s.eqn _ (fun i => tame (r i) 2)) (s.pay _),fun n => ?_⟩
  obtain ⟨m,C,b⟩ := c n
  refine ⟨m,C,fun g μ M r v f => ?_⟩
  obtain ⟨j,h⟩ := b (g,μ) M r ⟨v,(pi_norm_le_iff_of_nonneg (b_value (v 0)).nonneg).mpr f⟩
  exact ⟨j,fun i => (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans h),
    (norm_snd_le _).trans h⟩

end Chosen

theorem viable [Ridge] [Ridge.Valid] : Nonempty Seed := by
  obtain ⟨p,h,r⟩ := select (fun j i => √(Ridge.power 0 j i))
    (fun j i => Real.sqrt_pos.mpr (Ridge.Valid.power_pos j i))
  exact ⟨h.spec, r, Chosen.level p, h.state, h.single, h.pair⟩

@[instance_reducible]
def planted [Ridge] [Ridge.Valid] : Seed := Classical.choice viable

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Radii.Cell.planted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell
