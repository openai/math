module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Four.Delay
public import OAI.MathematicalPhysics.NewtonianGravity.UArc
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Projected and isolated triples

Set up the comparisons needed for Paper I X.5–9. Produces data for the
comparison lemmas (in `Delay`) from segments of four-body motion, or
from isolated three-body data with both ends complete. Also a time
occupancy bound (`Trio.occupancy`).

## Laboratory triples

We will use laboratory triple data for the isolated backward sweep;
center positions and velocities serve as dummy variables. Each
motion is analyzed in any chart (choice of ordering; see `Trio.chart`).
First, algebra of Jacobi coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Four

open Ul Set
open scoped Gauge Superscripts

abbrev V₂ := V 2

open scoped FastNormed in
/-- Split a two-group sum. -/
private lemma binary {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V₂ →L[ℝ] V₂ →L[ℝ] F) {a b : ℝ} (h : 0 < a + b)
    {x y X Y c d : V₂}
    (hc : (a + b) • c = a • x + b • y)
    (hd : (a + b) • d = a • X + b • Y) :
    a • L x X + b • L y Y =
      (a + b) • L c d + (a * b / (a + b)) • L (x - y) (X - Y) := by
  vector [h, congrArg₂ (fun x y => L x y) hc hd]

private lemma dots [World] {ι : Type} [Fintype ι] {m : Mass ι} {z : Ul (Phase ι 2)} {t}
    (h : t ∈ m.utimes z) :
    UDeriv (fun s => (m.uflow s z).fst) (m.uflow t z).snd t ∧
    UDeriv (fun s => (m.uflow s z).snd) (m.ua (m.uflow t z).fst) t := by
  transfer [h]
  intro h
  have v := (m.vf 2).hasDerivAt_flow h
  exact ⟨⟨trivial, v.fst⟩, trivial, v.snd⟩

namespace Trio
open ContinuousLinearMap
variable (T : Trio) (i : Chart)

private lemma sum {F : Type} [AddCommMonoid F] (f : I₃ → F) :
    ∑ j, f j = f (i 0) + f (i 1) + f (i 2) := by
  rw [← Equiv.sum_comp i f, Fin.sum_univ_three]

def smallMap : Q₃ →L[ℝ] V₂ := (proj (i 0) : Q₃ →L[ℝ] V₂) - (proj (i 1) : Q₃ →L[ℝ] V₂)

def bigMap : Q₃ →L[ℝ] V₂ :=
  ((proj (i 2) : Q₃ →L[ℝ] V₂) - (proj (i 0) : Q₃ →L[ℝ] V₂)) +
  (T.m (i 1) / (T.m (i 0) + T.m (i 1))) • smallMap i

lemma small_eq (q) : smallMap i q = q (i 0) - q (i 1) := rfl

lemma big_eq (q) : T.bigMap i q =
    q (i 2) - q (i 0) + (T.m (i 1) / (T.m (i 0) + T.m (i 1))) • (q (i 0) - q (i 1)) := rfl

private lemma gal (x y : Q₃) (s : smallMap i x = smallMap i y)
    (b : T.bigMap i x = T.bigMap i y) :
    ∃ d, ∀ k, x k = y k + d := by
  rw [big_eq, big_eq] at b
  rw [small_eq, small_eq] at s
  rw [s] at b
  refine ⟨x (i 0) - y (i 0), ?_⟩
  rw [← i.forall_congr_right]
  intro k
  have : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases this with rfl | rfl | rfl <;> vector [s, add_right_cancel b]

lemma inject (x y : Q₃) (s : smallMap i x = smallMap i y)
    (b : T.bigMap i x = T.bigMap i y) (c : T.m.cm x = T.m.cm y) : x = y := by
  obtain ⟨d, h⟩ := T.gal i x y s b
  have eq : x = y + (fun _ => d) := funext h
  rw [eq, map_add, T.pos.cm_const] at c
  funext k; rw [h]; vector [c]

private lemma translate (q : Q₃) (d : V₂) :
    smallMap i (fun k => q k + d) = smallMap i q ∧
    T.bigMap i (fun k => q k + d) = T.bigMap i q := by
  simp only [small_eq, big_eq, add_sub_add_right_eq_sub, and_self]

open scoped FastNormed in
private lemma split {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V₂ →L[ℝ] V₂ →L[ℝ] F) (x y : Q₃) :
    let a := T.m (i 0)
    let b := T.m (i 1)
    let c := T.m (i 2)
    T.m.form L x y = T.m.total • L (T.m.cm x) (T.m.cm y)
      + ((a * b / (a + b)) • L (smallMap i x) (smallMap i y)
        + ((a + b) * c / (a + b + c)) • L (T.bigMap i x) (T.bigMap i y)) := by
  intro a b c
  have ab : 0 < a + b := add_pos (T.pos _) (T.pos _)
  have full : T.m.total = a + b + c := sum i T.m
  let r (z : Q₃) := z (i 2) - T.bigMap i z
  have p (z : Q₃) : (a + b) • r z = a • z (i 0) + b • z (i 1) := by
    unfold r
    rw [big_eq]
    unfold a b at *
    vector [ab]
  have h (z : Q₃) : (a + b + c) • T.m.cm z = (a + b) • r z + c • z (i 2) := by
    rw [p, ← full, T.pos.smul_cm, sum i]
  rw [Mass.form_apply, sum i, full, small_eq, small_eq]
  unfold r a b c at *
  vector [binary L ab (p x) (p y), binary L (add_pos ab (T.pos _)) (h x) (h y)]

private lemma potential (q : Q₃) :
    T.m.U q =
      T.m (i 0) * T.m (i 1) / ‖q (i 0) - q (i 1)‖ +
      (T.m (i 0) * T.m (i 2) / ‖q (i 2) - q (i 0)‖ +
       T.m (i 1) * T.m (i 2) / ‖q (i 2) - q (i 1)‖) := by
  simp only [Mass.U, sum i, sub_self, norm_zero, div_zero, add_zero, zero_add]
  rw [norm_sub_rev _ (q (i 2)), norm_sub_rev _ (q (i 2)), norm_sub_rev (q (i 1)) (q (i 0))]
  vector

private lemma kinetics (q : Q₃) :
    let a := T.m (i 0)
    let b := T.m (i 1)
    let c := T.m (i 2)
    T.m.K q = (T.m.total * ‖T.m.cm q‖² +
      (a * b / (a + b) * ‖smallMap i q‖² + (a + b) * c / (a + b + c) * ‖T.bigMap i q‖²)) / 2 := by
  dsimp only
  rw [Mass.K, Mass.inertia, Mass.pairing, T.split i]
  simp only [← real_inner_self_eq_norm_sq]
  rfl

variable [World]

@[ultra] def cm := T.m.uc (d := 2) Finset.univ

lemma galilean_of_same {x y : Ul Z₃} (same : T.chart i x = T.chart i y) :
    ∃ d : Ul (V₂ × V₂), x = std galilean d y := by
  transfer [congrArg Modes.q same, congrArg Modes.x same,
    congrArg Modes.p same, congrArg Modes.y same]
  intro q b p v
  obtain ⟨a, ha⟩ := T.gal i _ _ q b
  obtain ⟨c, hc⟩ := T.gal i _ _ p v
  exact ⟨(a, c), Prod.ext (funext ha) (funext hc)⟩

lemma chart_galilean (d : Ul (V₂ × V₂)) (x : Ul Z₃) :
    T.chart i (std galilean d x) = T.chart i x := by
  rw [chart, chart, Modes.mk.injEq]
  transfer
  exact ⟨(T.translate i _ _).1, (T.translate i _ _).1,
    (T.translate i _ _).2, (T.translate i _ _).2⟩

lemma spin (z : Ul Z₃) :
    T.m.uJ z = std T.m.total • uwedge (T.cm z.fst) (T.cm z.snd) + (T.chart i z).J := by
  transfer; exact T.split i _ _ _

lemma energy (z : Ul Z₃) :
    T.m.uH z = std T.m.total * (un (T.cm z.snd))² / 2 + (T.chart i z).H := by
  rw [Modes.H, ← T.edge₁, ← T.edge₂]
  transfer
  rw [Mass.H, T.kinetics i, T.potential i, small_eq, big_eq]
  simp only [weights, Mass.cm]
  vector [add_pos (T.pos (i 0)) (T.pos (i 1))]

lemma forces (z : Ul Z₃) :
    small i (T.m.ua z.fst) =
      (-(T.weights i).m) • field (T.chart i z).q + (T.chart i z).tide ∧
    T.big i (T.m.ua z.fst) = (T.chart i z).force := by
  rw [Modes.tide, Modes.force, ← T.edge₁, ← T.edge₂]
  transfer
  simp only [weights, Mass.accel, sum i, sub_self, grav_zero]
  rename_i w
  let q := (z.rep w).1
  have e a b : grav (q (i a) - q (i b)) = -grav (q (i b) - q (i a)) := by
    rw [← grav_neg, neg_sub]
  unfold q at e
  rw [e 1 0, e 0 2, e 1 2]
  constructor
  · vector
  · vector [add_pos (T.pos (i 0)) (T.pos (i 1))]

lemma small_map : small i = std (fun q => smallMap i q) := by funext x; transfer; rfl
lemma big_map : T.big i = std (fun q => T.bigMap i q) := by funext x; transfer; rfl

lemma bp {z : Ul Z₃} (h : z ∈ std ordinary) : 0 < (T.chart i z).b := by
  transfer [h]
  exact fun h => norm_pos_iff.mpr <| sub_ne_zero.mpr <| mem_regularConfig.mp h (ne₀ i)

/-- Laboratory or projected triple path with possible perturbation. -/
structure Motion (z : Path₃) (extra : R → Ul Q₃) (hi : R) : Prop where
  nonneg : 0 ≤ hi
  reg ⦃t⦄ : t ∈ Icc 0 hi → z t ∈ std ordinary
  dq ⦃t⦄ : t ∈ Icc 0 hi → UDeriv (fun s => (z s).fst) (z t).snd t
  dv ⦃t⦄ : t ∈ Icc 0 hi → UDeriv (fun s => (z s).snd) (T.m.ua (z t).fst + extra t) t

namespace Motion
variable {T} {z : Path₃} {extra : R → Ul Q₃} {hi : R}
  (B : T.Motion z extra hi)
include B

def leg : Leg (T.atTime i z) hi where
  nonneg := B.nonneg
  P t := (T.chart i (z t)).tide + small i (extra t)
  F t := (T.chart i (z t)).force + T.big i (extra t)
  b_pos _ h := T.bp i (B.reg h)
  dq t h := by
    change UDeriv (fun s => small i (z s).fst) (small i (z t).snd) t
    rw [small_map]; exact (B.dq h).clm _
  dp t h := by
    change UDeriv (fun s => small i (z s).snd)
      (_ • field (T.chart i (z t)).q + _) t
    rw [← add_assoc, ← (T.forces i _).1, small_map]
    refine ((B.dv h).clm _).congr ?_
    transfer; exact ContinuousLinearMap.map_add ..
  dx t h := by
    change UDeriv (fun s => T.big i (z s).fst) (T.big i (z t).snd) t
    rw [big_map]; exact (B.dq h).clm _
  dy t h := by
    change UDeriv (fun s => T.big i (z s).snd) _ t
    rw [← (T.forces i _).2, big_map]
    refine ((B.dv h).clm _).congr ?_
    transfer; exact ContinuousLinearMap.map_add ..

lemma remote (t : R) (r : R)
    (hs : un (small i (extra t)) ≼₀ (T.chart i (z t)).b / r³)
    (hb : un (T.big i (extra t)) ≼₀ 1 / r²) :
    Remote (T.atTime i z t) ((B.leg i).P t) ((B.leg i).F t) r := by
  constructor
  · change un (_ + small i _ - (T.chart i (z t)).tide) ≼₀ _
    rw [add_sub_cancel_left]
    exact hs
  · change un (_ + T.big i _ - (T.chart i (z t)).force) ≼₀ _
    rw [add_sub_cancel_left]
    exact hb

end Motion

/-! ### Isolated motion -/

/-- Launch data **after velocity reversal**. In particular we will have
backward escape (in the reversed time) when used with completeness. -/
structure Launch (z : Ul Z₃) (u v D : R) : Prop where
  low : Low (T.chart 1 z) u
  fast : Fast (T.chart 1 z) (T.chart 1 z).ρ v
  sign : inn (T.chart 1 z).x (T.chart 1 z).y ≤ 0
  width : (T.chart 1 z).ρ ≼₀ D³ / v²

@[ultra] def path (z : Ul Z₃) : Path₃ := fun t => T.m.uflow t z

@[ultra] def Full (z : Ul Z₃) : Prop := ∀ t, t ∈ T.m.utimes z

@[simp] lemma zero (z) : T.path z 0 = z := by transfer; exact VF.flow_zero ..

lemma energy_path (z t) :
    (T.chart i (T.path z t)).H = (T.chart 1 z).H := by
  have e : T.m.uH (T.path z t) = T.m.uH z := by transfer; exact T.m.H_flow ..
  have c : T.cm (T.path z t).snd = T.cm z.snd := by transfer; exact T.m.cm_flow_snd ..
  rw [T.energy i, T.energy 1, c] at e
  exact add_left_cancel e

lemma drift {z} (hz : T.Full z) (t) :
    T.cm (T.path z t).snd = T.cm z.snd ∧
      T.cm (T.path z t).fst = T.cm z.fst + t • T.cm z.snd := by
  transfer [hz t]
  exact fun h => ⟨T.m.cm_flow_snd .., T.m.cm_flow_fst h⟩

lemma spin_path {z} (hz : T.Full z) (t) :
    (T.chart i (T.path z t)).J = (T.chart 1 z).J := by
  have e : T.m.uJ (T.path z t) = T.m.uJ z := by transfer; exact T.m.J_flow ..
  obtain ⟨V, X⟩ := T.drift hz t
  have move (x y : E) : uwedge (x + t • y) y = uwedge x y := by transfer; vector [@wedge_swap 2]
  rw [T.spin i, T.spin 1, V, X, move] at e
  exact add_left_cancel e

lemma regular {z} (hz : T.Full z) (t) : T.path z t ∈ std ordinary := by
  transfer [hz t]
  exact T.m.flow_ordinary

lemma isolated {z} (hz : T.Full z) {τ} (p : 0 ≤ τ) :
    T.Motion (T.path z) (fun _ => 0) τ :=
  ⟨p, fun t _ => T.regular hz t, fun t _ => (dots (hz t)).1,
    fun t _ => by rw [add_zero]; exact (dots (hz t)).2⟩

namespace Launch

variable {T} {u v D L τ : R} {z : Ul Z₃} (g : T.Launch z u v D) (hz : T.Full z)
include g hz

lemma low_path (t) : Low (T.chart i (T.path z t)) u :=
  ⟨g.low.pos, T.bp i (T.regular hz t), by rw [T.energy_path]; exact g.low.neg,
    by rw [T.energy_path]; exact g.low.size⟩

omit g in
lemma distant (p : 0 ≤ τ) (t r) :
    let B := (T.isolated hz p).leg i
    Remote (T.atTime i (T.path z) t) (B.P t) (B.F t) r := by
  have s : small i 0 = 0 := by transfer; exact (smallMap i).map_zero
  have b : T.big i 0 = 0 := by transfer; exact (T.bigMap i).map_zero
  exact (T.isolated hz p).remote i t r (by rw [s, un_zero]; trop) (by rw [b, un_zero]; trop)

lemma good (p : 0 ≤ τ) :
    ((T.isolated hz p).leg i).Good u :=
  ⟨fun t _ => g.low_path i hz t, fun t _ => distant i hz p t _⟩

def horizon (p : 0 ≤ τ) (lp : 0 < L) (len : L ≼₀ τ * u³) :
    Horizon (T.atTime i (T.path z)) u L τ :=
  ⟨(T.isolated hz p).leg i, lp, len, g.good i hz p, fun t _ _ => distant i hz p t _⟩

lemma soon (p : 0 ≤ τ) (ret : T.Launch (T.path z τ) u v D) :
    τ ≼₀ D³ / v³ := by
  have esc : Fast (T.chart 1 (T.path z 0))
      ((T.chart 1 (T.path z τ)).ρ + |0 - τ| * v) v :=
    (g.good 1 hz p).escape ⟨p, le_rfl⟩ ⟨le_rfl, p⟩ ret.fast
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr p) ret.sign)
  rw [T.zero] at esc
  trop [esc.diam, g.width, esc.vp, ret.fast.pos]

end Launch

/-! ### Time occupancy: comparing returns up to Galilean shifts -/

private lemma return_shape {x y : Ul Z₃} {a b : R} (hx : T.Full x) (hy : T.Full y)
    (same : T.chart i (T.path x a) = T.chart i (T.path y b)) :
    T.chart 1 (T.path x (a - b)) = T.chart 1 y := by
  obtain ⟨d, hd⟩ := T.galilean_of_same i same
  suffices ∃ e : Ul (V₂ × V₂), T.path x (a - b) = std galilean e y by
    obtain ⟨e, he⟩ := this
    rw [he, T.chart_galilean]
  rw [sub_eq_neg_add]
  transfer [hx, hy, hd]
  intro hx hy hd
  rename_i w
  rw [VF.flow_add _ (hx _) (hx _), hd,
    T.m.flow_galilean _ ((VF.mem_times_flow _ (hy (b.rep w))).mpr (hy _)),
    ← VF.flow_add _ (hy _) (hy _), neg_add_cancel, VF.flow_zero]
  exact ⟨_, rfl⟩

variable {T} {x y : Ul Z₃} {u v D a b : R}

private lemma later (g : T.Launch x u v D) (g' : T.Launch y u v D)
    (hx : T.Full x) (hy : T.Full y) (h : b ≤ a)
    (same : T.chart i (T.path x a) = T.chart i (T.path y b)) :
    a - b ≼₀ D³ / v³ := by
  apply g.soon hx (sub_nonneg.mpr h)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := g'
  constructor <;> rw [T.return_shape i hx hy same] <;> assumption

/-- At a fixed observation of the internal modes, the elapsed
times from launch have small diameter. -/
lemma occupancy (g : T.Launch x u v D) (g' : T.Launch y u v D)
    (hx : T.Full x) (hy : T.Full y)
    (same : T.chart i (T.path x a) = T.chart i (T.path y b)) :
    a - b ≼₀ D³ / v³ := by
  rcases le_total b a with h | h
  · exact later i g g' hx hy h same
  · rw [← neg_sub]
    trop [later i g' g hy hx h same.symm]

end Trio

/-!
## A triple inside a quadruple

For a long-gap switch, the sibling cluster is a triple. We
organize data according to such a grouping (`Fold`): slots
0,1,2, and the fourth (distal) label. The `cast` operation
forgets the fourth and translates the triple, so that the
center of mass is unchanged. It is the triple projection we
will use for entropy. For dynamics we simply use the original
triple, without translating — the same internal variables.
-/

abbrev Q₄ := Config (Fin 4) 2
abbrev Z₄ := Phase (Fin 4) 2

abbrev Fold (m : Mass (Fin 4)) := {_e : Option I₃ ≃ Fin 4 // m.Pos}

namespace Fold
variable {m : Mass (Fin 4)} (f : Fold m)

def sel (i : I₃) := f.val (some i)

def tip := f.val none

lemma sel_inj : Function.Injective f.sel := f.val.injective.comp (Option.some_injective _)

lemma tip_ne i : f.tip ≠ f.sel i := f.val.injective.ne (by simp)

def trio : Trio where
  m i := m (f.sel i)
  pos _ := f.property _

def massIn := f.trio.m.total

def massTip := m f.tip

def μ := f.massTip * f.massIn / m.total

lemma massIn_pos : 0 < f.massIn := f.trio.pos.total_pos

lemma massTip_pos : 0 < f.massTip := f.property _

lemma μ_pos : 0 < f.μ := div_pos (mul_pos f.massTip_pos f.massIn_pos) f.property.total_pos

lemma sum {F : Type} [AddCommMonoid F] (g : Fin 4 → F) :
    ∑ i, g i = g f.tip + ∑ i, g (f.sel i) := by
  rw [← f.val.sum_comp g, Fintype.sum_option]
  rfl

lemma total : m.total = f.massTip + f.massIn := f.sum m

def group : Q₄ →L[ℝ] Q₃ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (f.sel i)

def center := f.trio.m.cm.comp f.group

def outer : Q₄ →L[ℝ] V₂ :=
  (ContinuousLinearMap.proj f.tip : Q₄ →L[ℝ] V₂) - f.center

def copy : Q₄ →L[ℝ] Q₃ :=
  f.group + ContinuousLinearMap.pi (fun _ => m.cm - f.center)

lemma group_eq (q) (i) : f.group q i = q (f.sel i) := rfl

lemma outer_eq (q) : f.outer q = q f.tip - f.trio.m.cm (f.group q) := rfl

lemma copy_eq (q) :
    f.copy q = f.group q + (fun _ => m.cm q - f.trio.m.cm (f.group q)) := rfl

lemma cm_copy (q) : f.trio.m.cm (f.copy q) = m.cm q := by
  rw [copy_eq, map_add, f.trio.pos.cm_const, add_sub_cancel]

lemma split_center (q : Q₄) :
    (f.massTip + f.massIn) • m.cm q =
      f.massTip • q f.tip + f.massIn • f.trio.m.cm (f.group q) := by
  rw [← f.total, f.property.smul_cm, f.sum, massIn, f.trio.pos.smul_cm]
  rfl

lemma inject {q r : Q₄} (copy0 : f.copy q = f.copy r) (outer0 : f.outer q = f.outer r) :
    q = r := by
  have c : m.cm q = m.cm r := by rw [← f.cm_copy, ← f.cm_copy r, copy0]
  rw [outer_eq, outer_eq] at outer0
  have t : q f.tip = r f.tip := by
    vector [c, outer0, f.split_center q, f.split_center r, add_pos f.massTip_pos f.massIn_pos]
  rw [t] at outer0
  rw [copy_eq, copy_eq, c, sub_right_injective outer0] at copy0
  have h := add_right_cancel copy0
  funext j
  obtain ⟨_ | i, rfl⟩ := f.val.surjective j
  · exact t
  · exact congrFun h i

open scoped FastNormed in
private lemma form {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V₂ →L[ℝ] V₂ →L[ℝ] F) (x y : Q₄) :
    m.form L x y =
      m.total • L (m.cm x) (m.cm y) + f.μ • L (f.outer x) (f.outer y)
      + (f.trio.m.form L (f.group x) (f.group y) -
          f.massIn • L (f.trio.m.cm (f.group x)) (f.trio.m.cm (f.group y))) := by
  rw [μ, f.total, outer_eq, outer_eq,
    ← binary L (add_pos f.massTip_pos f.massIn_pos) (f.split_center x) (f.split_center y),
    add_assoc, add_sub_cancel, Mass.form_apply, Mass.form_apply, f.sum]
  rfl

/-- (Positive-sign) potential between groups. -/
def cross (q : Q₄) :=
  ∑ i, m (f.sel i) * f.massTip / ‖q f.tip - q (f.sel i)‖

lemma potential (q : Q₄) : m.U q = f.trio.m.U (f.group q) + f.cross q := by
  simp only [Mass.U, f.sum, Finset.sum_add_distrib, sub_self, norm_zero, div_zero, zero_add]
  simp only [norm_sub_rev _ (q f.tip), mul_comm (m f.tip)]
  let S := ∑ i, ∑ j, f.trio.m i * f.trio.m j / ‖f.group q i - f.group q j‖
  change (f.cross q + (f.cross q + S)) / 2 = S / 2 + f.cross q
  vector

/-- External perturbation on the triple. -/
def extra (q : Q₄) : Q₃ :=
  fun i => f.massTip • grav (q f.tip - q (f.sel i))

lemma accel (q : Q₄) :
    f.group (m.accel q) = f.trio.m.accel (f.group q) + f.extra q := by
  funext i
  rw [group_eq, Mass.accel, f.sum, add_comm]
  rfl

private lemma kinetics (q : Q₄) :
    m.K q = m.total * ‖m.cm q‖² / 2 + f.μ * ‖f.outer q‖² / 2 +
      (f.trio.m.K (f.group q) - f.massIn * ‖f.trio.m.cm (f.group q)‖² / 2) := by
  rw [Mass.K, Mass.inertia, Mass.pairing, f.form, add_div, add_div, sub_div]
  simp only [← real_inner_self_eq_norm_sq]
  rfl

lemma energy_split (z : Z₄) :
    m.H z = m.total * ‖m.cm z.2‖² / 2 + f.μ * ‖f.outer z.2‖² / 2 +
      (f.trio.m.H (f.group z.1, f.group z.2) -
       f.massIn * ‖f.trio.m.cm (f.group z.2)‖² / 2) - f.cross z.1 := by
  simp only [Mass.H]
  rw [f.kinetics, f.potential]
  vector

variable [World]

@[ultra] def project (z : Ul Z₄) : Ul Z₃ :=
  pair (std (fun q => f.group q) z.fst) (std (fun q => f.group q) z.snd)

@[ultra] def cast (z : Ul Z₄) : Ul Z₃ :=
  pair (std (fun q => f.copy q) z.fst) (std (fun q => f.copy q) z.snd)

@[ultra] def X (q : Ul Q₄) := std (fun q => f.outer q) q

@[ultra] def radius (z : Ul Z₄) := un (f.X z.fst)

def mode (z : Ul Z₄) := f.trio.chart 1 (f.project z)

lemma cm_cast (z : Ul Z₄) :
    f.trio.cm (f.cast z).fst = m.uc Finset.univ z.fst ∧
    f.trio.cm (f.cast z).snd = m.uc Finset.univ z.snd := by
  transfer; exact ⟨f.cm_copy _, f.cm_copy _⟩

lemma chart_cast (z : Ul Z₄) (i : Chart) :
    f.trio.chart i (f.cast z) = f.trio.chart i (f.project z) := by
  have : ∃ d : Ul (V₂ × V₂), f.cast z = std galilean d (f.project z) := by
    transfer
    rw [copy_eq, copy_eq]
    exact ⟨(_, _), rfl⟩
  obtain ⟨d, eq⟩ := this
  rw [eq, f.trio.chart_galilean]

lemma fst_inject {z z' : Ul Z₄} (h : f.cast z = f.cast z') (x : f.X z.fst = f.X z'.fst) :
    z.fst = z'.fst := by
  transfer [h, x]
  exact fun h x => f.inject (congrArg Prod.fst h) x

lemma energy (i) (z : Ul Z₄) :
    m.uH z =
      std m.total * (un (m.uc Finset.univ z.snd))² / 2 +
      std f.μ * (un (f.X z.snd))² / 2 +
      (f.trio.chart i (f.project z)).H -
      std f.cross z.fst := by
  have eq := f.trio.energy i (f.project z)
  rw [eq_sub_iff_add_eq'.mpr eq.symm]
  transfer; exact f.energy_split _

lemma spin (i) (z : Ul Z₄) :
    m.uJ z =
      std m.total • uwedge (m.uc Finset.univ z.fst) (m.uc Finset.univ z.snd) +
      std f.μ • uwedge (f.X z.fst) (f.X z.snd) +
      (f.trio.chart i (f.project z)).J := by
  rw [eq_sub_iff_add_eq'.mpr (f.trio.spin i (f.project z)).symm]
  transfer; exact f.form _ _ _

/-! ### Perturbation from the fourth body -/

@[ultra] def edge (q : Ul Q₄) (i) := q.at f.tip - q.at (f.sel i)

lemma proj_edge (z : Ul Z₄) (i j) :
    f.edge z.fst i - f.edge z.fst j = Trio.edge (f.project z).fst j i := by
  transfer; exact sub_sub_sub_cancel_left ..

/-- Well-separated at outer speed scale u. -/
structure Wide (u : R) (z : Ul Z₄) : Prop where
  pos : 0 < f.radius z
  gap (i) : un (f.edge z.fst i) ≍₀ f.radius z
  large : 1 ≼₀ f.radius z
  outer : un (f.X z.snd) ≍₀ u
  cm : un (m.uc Finset.univ z.snd) ≼₀ 1

namespace Wide
variable {f} {z : Ul Z₄} {u} (g : f.Wide u z)
include g

lemma cross : std f.cross z.fst ≼₀ 1 / f.radius z := by
  let term i := std (m (f.sel i)) * std f.massTip / un (f.edge z.fst i)
  have : std f.cross z.fst = term 0 + term 1 + term 2 := by
    unfold term; transfer; exact Fin.sum_univ_three _
  unfold term at this
  trop [this, g.gap 0, g.gap 1, g.gap 2]

lemma diam (i) : (f.trio.chart i (f.project z)).ρ ≼₀ f.radius z := by
  rw [Modes.ρ, ← f.trio.edge₁, ← f.trio.edge₂]
  change max (un (Trio.edge _ _ _)) _ ≼₀ _
  rw [← f.proj_edge, ← f.proj_edge, ← f.proj_edge]
  trop [g.gap (i 0), g.gap (i 1), g.gap (i 2)]

lemma twin (i j) :
    Twin (un (Trio.edge (f.project z).fst i j) / f.radius z)
      (1 / (f.radius z)²) (std f.extra z.fst (std i)) (std f.extra z.fst (std j)) := by
  have e k : std f.extra z.fst (std k) = std f.massTip • field (f.edge z.fst k) := by transfer; rfl
  rw [e, e]
  refine Twin.csmul (Twin.gravity ?_ (g.gap i).2 (g.gap j).2) _ (by trop)
  refine ⟨(g.gap i).1, (g.gap j).1, ?_⟩
  rw [f.proj_edge, Trio.edge_symm, un_neg]
  trop [g.pos]

lemma small (i) : un (Trio.small i (std f.extra z.fst)) ≼₀
    (f.trio.chart i (f.project z)).b / (f.radius z)³ :=
  (g.twin (i 0) (i 1)).delta.trans (by
    change _ ≼₀ un (Trio.edge (f.project z).fst (i 0) (i 1)) / _
    trop)

lemma big (i) : un (f.trio.big i (std f.extra z.fst)) ≼₀ 1 / (f.radius z)² := by
  unfold Trio.big Trio.small Trio.edge
  trop [(g.twin (i 2) (i 0)).left, (g.twin (i 2) (i 0)).right, (g.twin (i 1) (i 0)).left]

end Wide

/-!
### Segments

Given motion where X has speed of order u and the two groups stay
well separated (in the sense of `Wide`; internal distances of the
triple needn't be small compared to the group separation).
`horizon` (for delay comparison) and `forward` (for comparing
aims) provide inputs to the comparisons of `Delay`. We simply read
the triple motion in our chart, with energy negative of order u².
Perturbation terms have the natural bounds in terms of distance,
which agrees in order of magnitude with the initial distance
at sufficiently early times.
-/

@[ultra] def path (z : Ul Z₄) : Path₃ := fun t => f.project (m.uflow t z)

@[simp] lemma zero (z : Ul Z₄) : f.path z 0 = f.project z := by rw [path, m.uflow_zero]

/-- A confined segment from time zero (used either forwards
or in reversed time from the launch). -/
structure Segment (z : Ul Z₄) (u τ : R) : Prop where
  up : 0 < u
  fast : 1 ≺₀ u
  energy : m.uH z ≼₀ 1
  nonneg : 0 ≤ τ
  times ⦃t⦄ : t ∈ Icc 0 τ → t ∈ m.utimes z
  wide ⦃t⦄ : t ∈ Icc 0 τ → f.Wide u (m.uflow t z)

namespace Segment
variable {f} {z : Ul Z₄} {u τ t : R} (g : f.Segment z u τ)
include g

lemma start : f.Wide u z :=
  m.uflow_zero z ▸ g.wide ⟨le_rfl, g.nonneg⟩

lemma motion :
    f.trio.Motion (f.path z) (fun t => std f.extra (m.uflow t z).fst) τ where
  nonneg := g.nonneg
  reg t ht := by
    transfer [g.times ht]
    intro ht
    have h := mem_regularConfig.mp (m.flow_ordinary ht)
    exact mem_regularConfig.mpr (fun _ _ ne => h (f.sel_inj.ne ne))
  dq t ht := by
    simp only [path, project, fst_pair, snd_pair]
    exact (dots (g.times ht)).1.clm f.group
  dv t ht := by
    simp only [path, project, fst_pair, snd_pair]
    refine ((dots (g.times ht)).2.clm f.group).congr ?_
    transfer; exact f.accel _

def leg (i) := g.motion.leg i

lemma remote (i) (ht : t ∈ Icc 0 τ) :
    Remote (f.trio.atTime i (f.path z) t) ((g.leg i).P t) ((g.leg i).F t)
      (f.radius (m.uflow t z)) :=
  g.motion.remote i t _ ((g.wide ht).small i) ((g.wide ht).big i)

lemma low (i) (ht : t ∈ Icc 0 τ) :
    Low (f.trio.chart i (f.project (m.uflow t z))) u := by
  have h := g.wide ht
  have c : 0 < std f.μ := by transfer; exact f.μ_pos
  have E : m.uH (m.uflow t z) = m.uH z := by transfer; exact m.H_flow ..
  have a := g.energy
  rw [← E, f.energy i] at a
  refine ⟨g.up, f.trio.bp i (g.motion.reg ht), ?_, ?_⟩ <;>
    trop [c, a, h.cm, h.outer, h.cross, h.large, g.fast]

lemma good (i) : (g.leg i).Good u where
  low _ h := g.low i h
  rem _ h := (g.remote i h).shrink (Modes.ρ_pos (g.low i h).bp).ne' ((g.wide h).diam i)

lemma drift (ht : t ∈ Icc 0 τ) : f.radius (m.uflow t z) - f.radius z ≼₀ t * u := by
  obtain ⟨w, hw, mv⟩ := umvt_id (fun t => f.X (m.uflow t z).fst) ht.1
  have wi := Icc_subset_Icc_right ht.2 hw
  specialize mv ((dots (g.times wi)).1.clm f.outer)
  change un _ ≤ _ * un (f.X (m.uflow w z).snd) at mv
  rw [m.uflow_zero] at mv
  unfold radius
  trop [un_abs_sub_le (f.X (m.uflow t z).fst) (f.X z.fst), mv, (g.wide wi).outer]

lemma near (ht : t ∈ Icc 0 τ) (early : t * u ≺₀ f.radius z) :
    f.radius (m.uflow t z) ≍₀ f.radius z := by
  trop [g.drift ht, early]

def horizon (i) (past : f.radius (m.uflow τ z) ≺₀ f.radius z) :
    Horizon (f.trio.atTime i (f.path z)) u (f.radius z * u²) τ where
  toLeg := g.leg i
  pos := by trop [g.start.pos, g.up]
  size := by trop [g.drift ⟨g.nonneg, le_rfl⟩, past]
  good := g.good i
  distant t ht early := (g.remote i ht).shrink (by trop [g.start.pos, g.up])
    (by trop [g.near ht (by trop [early])])

lemma forward {v d L : R} (fast : Fast (f.mode z) d v)
    (sign : 0 ≤ inn (f.mode z).x (f.mode z).y)
    (uv : u ≼₀ v) (size : d * v² ≼₀ L) (pos : 0 < L)
    (short : L ≺₀ f.radius z * v²) (len : τ ≍₀ L / v³) :
    (g.leg 1).Forward u v d L := by
  have eq : f.trio.atTime 1 (f.path z) 0 = f.mode z := by
    rw [Trio.atTime, zero]; rfl
  refine ⟨g.good 1, eq.symm ▸ fast, eq.symm ▸ sign, uv, size, pos, len, ?_⟩
  intro t ht
  have n := g.near ht (by trop [len, short, uv, ht.1, ht.2])
  exact (g.remote 1 ht).shrink (by trop [pos, fast.vp]) (by trop [n, short])

end Segment
end Fold
end OAI.MathematicalPhysics.NewtonianGravity.One.Four
