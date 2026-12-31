module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows.Incidence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Perturbing the active stencil

F.D5: transport, pressure, joint restriction, compact metric stress.
Apply the `Sings` calculus to elementary kernels of the stencil.
Keep track of two versions, actual stencil and leading map, which
agree modulo `tau` as operators on families (`Duet`).

Here we include a small term even in the leading transport:
we use the vector field exactly tangent to the corrected intercept.
Consequently the normal jet rows are still governed by scalar
transport. This simplification just moves a small term between
the "lead" and "error" in the perturbation bookkeeping.

We also assemble both systems by entries on finite packets
(`Room.run`, `Room.lead`). The high lift gives a right inverse
on the high part (at the leading map), also an operation on
families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows

set_option autoImplicit false
set_option synthInstance.maxSize 256
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra
open Place Symbol Stencil Minor
open scoped Matrix

/-! ## Metric coefficients -/

section
variable {R : Type} [CommRing R] [Algebra ℚ R] (a b μ ν : Fin 4)

/-- Coefficients of ordered second derivatives in the metric column. -/
def factor (i j : Fin 4) : R :=
  EE.linDensity 0 1 Symbol.eta Symbol.eta 0 0 0 0
    (fun p q => if i = p ∧ j = q then Staff.unit a b else 0) μ ν

lemma map_factor {S : Type} [CommRing S] [Algebra ℚ S] (f : R →+* S) (i j) :
    f (factor a b μ ν i j) = factor a b μ ν i j := by
  have het : Symbol.eta.map f = Symbol.eta := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [Symbol.eta]
  have un : (Staff.unit a b).map f = Staff.unit a b := by
    ext x y
    simp [Staff.unit, EE.map_half, Matrix.single, apply_ite f, mul_add, mul_ite]
  unfold factor
  change Matrix.map (EE.linDensity 0 1 Symbol.eta Symbol.eta 0 0 0 0
    (fun p q => if i = p ∧ j = q then Staff.unit a b else 0)) f μ ν = _
  rw [EE.map_linDensity]
  simp only [map_zero, map_one, het, Pi.zero_apply]
  simp_rw [apply_ite (fun A => Matrix.map A f), un, Matrix.map_zero f (map_zero f)]
  rfl

local notation "η" => Symbol.eta

lemma factor_sum (c : Fin 4 → Fin 4 → R) :
    EE.linDensity 0 1 η η 0 0 0 0 (fun i j => c i j • Staff.unit a b) μ ν =
    ∑ i, ∑ j, factor a b μ ν i j * c i j := by
  have lin := EE.linDensity_linear (0 : R) 1 η η 0 0
  let L : (Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) R) →ₗ[R] Matrix _ _ R :=
    { toFun := EE.linDensity 0 1 η η 0 0 0 0
      map_add' x y := by simpa only [add_zero] using lin.add 0 0 x 0 0 y
      map_smul' r x := by simpa only [smul_zero, RingHom.id_apply] using lin.smul r 0 0 x }
  let t (i j p q : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
    if i = p ∧ j = q then Staff.unit a b else 0
  have e : (fun i j => c i j • Staff.unit a b) = ∑ i, ∑ j, c i j • t i j := by
    funext p q
    simp [t, Finset.sum_apply, ite_and, smul_ite]
  change L _ μ ν = ∑ i, ∑ j, L (t i j) μ ν * c i j
  rw [e]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

lemma factor_symbol (p : Fin 4 → R) :
    -EE.symbol η η p (Staff.unit a b) μ ν =
    ∑ i, ∑ j, factor a b μ ν i j * (p i * p j) := by
  have un : (Staff.unit (R := R) a b).IsSymm := by
    simp [Matrix.IsSymm, Staff.unit, Matrix.transpose_single, add_comm]
  have et : (Symbol.eta (R := R)).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← one_smul R (EE.symbol η η p (Staff.unit a b)),
    ← EE.linDensity_plane 0 1 η et 0 0 p un]
  unfold EE.plane
  rw [factor_sum]
  simp

end

variable [Boards] {d : Dim} {k : Kind} {a : Pad d k} {u : Bench d k}
variable [ArcTheory]

namespace Sings

variable {f : Booklet u a}

theorem dirs_map {ι : Type} (v : ι → ∀ [Zoom], a.Z)
    (h : ∀ j, Beat a (v j)) (hf : Sings u a f) (l : List ι) :
    Sings u a (fun s i p z => dirs (f s i p) z (l.map fun j => v j)) := by
  induction l with
  | nil => simpa [dirs] using hf
  | cons j _ ih =>
    simp only [List.map_cons, dirs]
    exact ih.beat (h j)

theorem parts {f} (hf : Sings u .x f) (l) :
    Sings u .x (fun s i p z => partsD (f s i p) z l) :=
  dirs_map _ Beat.x hf l

theorem debt {j f} (hf : Sings u (.m j) f) (l) :
    Sings u (.m j) (fun s i p z => debtD (f s i p) z l) := by
  let v : Fin 3 ⊕ Fin 2 → ∀ [Zoom], (Pad.m j).Z
    | .inl r => Axis.mx r
    | .inr r => Axis.my r
  have h : ∀ r, Beat _ (v r)
    | .inl _ => Beat.mx ..
    | .inr _ => Beat.my ..
  have t := dirs_map v h hf (l.1.map Sum.inl ++ l.2.map Sum.inr)
  simp only [List.map_append, List.map_map] at t
  exact t

theorem span {e f} (hf : Sings u (.w e) f) (l) :
    Sings u (.w e) (fun s i p z => spanD (f s i p) z l) := by
  have t := dirs_map (a := .w e) (fun r : d.Part × Fin 2 => Axis.w r.1 r.2)
    (fun _ => Beat.w ..) hf (Finset.univ.toList.flatMap fun j => (l j).map (j, ·))
  simp only [List.map_flatMap, List.map_map] at t
  exact t

open MvPolynomial in
theorem eval_mul (hf : Sings u a f) {x} (hx : Scans a .x x)
    (r : MvPolynomial (Knob d k ⊕ Fin 3) ℂ) :
    Sings u a (fun s i p z =>
      eval₂ KC.complex (fun j => (Sum.elim (s.z p).values (x s p z) j : K)) r * f s i p z) := by
  induction r using induction_on with
  | C c =>
    simp only [eval₂_C]
    exact hf.solid (.const c)
  | add _ _ h g =>
    simp only [eval₂_add, add_mul]
    exact h.add g
  | mul_X r j ih =>
    rw [mul_comm r]
    simp only [eval₂_mul, eval₂_X, mul_assoc]
    cases j with
    | inl j => exact ih.solid (.dial j)
    | inr j => exact ih.coord hx j

theorem eval {x} (hx : Scans a .x x)
    {α : Type} {fs : α → Booklet u a}
    (h : ∀ j, Sings u a (fs j))
    (r : Rule (Knob d k) α) :
    Sings u a (fun s i p z =>
      r.eval (s.z p).values (x s p z) fun j => fs j s i p z) := by
  unfold Stencil.Rule.eval
  induction r with
  | nil => exact .zero
  | cons v _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((h v.1).eval_mul hx v.2).add ih

end Sings

section
omit [ArcTheory]

theorem SolidK.neg {f} (h : SolidK (d := d) (k := k) f) :
    SolidK fun s p => -f s p := by
  simpa using SolidK.zero.sub h

theorem SolidK.dual (i : d.Leg k) (j) :
    SolidK fun s p => (s.z p).s.k i j := by
  fin_cases j
  · exact (SolidK.cost i).neg
  · exact (SolidK.sample _).neg
  · exact (SolidK.sample _).neg
  · exact SolidK.one.neg

theorem SolidK.pressure (i : d.Leg k) (μ ν : Fin 4) :
    SolidK fun s p => (s.z p).pressure i μ ν := by
  have t : SolidK (d := d) (k := k) fun _ _ => -2 := by
    simpa [map_ofNat] using SolidK.real (d := d) (k := k) (-2)
  exact ((t.mul ((SolidK.sample _).pow 2)).mul (.dual ..)).mul (.dual ..)

omit [Boards] in
theorem complex_I [Zoom] : KC.complex Complex.I = KC.I := by ext <;> simp

theorem Solid.Iz :
    Solid (d := d) (k := k) fun s p => KC.I * (s.z p).zeta := by
  refine ((Solid.const Complex.I).mul (.dial .zeta)).eq ?_
  simp [Room.zeta, complex_I]

theorem Solid.weight (i : d.Leg k) :
    Solid fun s p => 4 * KC.I * (s.z p).s.w i := by
  have t : Solid (d := d) (k := k) fun _ _ => 4 * KC.I := by
    simpa [map_ofNat, complex_I] using Solid.const (d := d) (k := k) (4 * Complex.I)
  exact t.mul (SolidK.sample _)

theorem Solid.factor (a b μ ν i j : Fin 4) :
    Solid (d := d) (k := k) fun _ _ => Rows.factor a b μ ν i j :=
  (Solid.const _).eq fun _ _ => map_factor ..

end

namespace Sings

variable {fs : List (Fin 3) → Booklet u a}

theorem grad (hf : ∀ l, Sings u a (fs l)) (j) :
    Sings u a (fun s i p z => Stencil.grad (s.z p).zeta (fun l => fs l s i p z) j) := by
  cases j using Fin.cases
  · simpa only [Stencil.grad, Fin.cons_zero] using (hf []).solid .Iz
  · simpa only [Stencil.grad, Fin.cons_succ] using hf [_]

theorem transport (hf : ∀ l, Sings u a (fs l)) (j) :
    Sings u a (fun s i p z => (s.z p).transport j fun l => fs l s i p z) := by
  refine .solid ?_ (.weight j)
  unfold dotProduct
  apply Sings.sum
  exact fun k _ => ((grad hf k).solid (SolidK.dual j k)).of_eq fun _ _ _ _ => mul_comm ..

theorem leadH (hf : ∀ l, Sings u a (fs l)) (b c μ ν) :
    Sings u a (fun s i p z =>
      Stencil.leadH (s.z p).zeta b c μ ν fun l => fs l s i p z) := by
  simp only [Stencil.leadH, factor_sum]
  apply Sings.sum; intro j _
  apply Sings.sum; intro k _
  exact (grad (fun l => grad (fun t => hf (l ++ t)) k) j).solid (.factor ..)

end Sings

/-- Two versions agree modulo tau. A uniform assertion on families.
The discrepancy, after taking out a factor of tau, itself sings.
Intended for a stencil and its lead, or a stencil and a symbol
(on a jet). -/
def Duet (u : Bench d k) (a : Pad d k) (f g : Booklet u a) : Prop :=
  Sings u a g ∧ ∃ r : Booklet u a, Sings u a r ∧
    ∀ [Zoom] (s : Room d k) i p z,
      f s i p z = g s i p z + (s.z p).tau * r s i p z

namespace Duet

variable {f g h : Booklet u a}

theorem left (t : Duet u a f g) : Sings u a f := by
  obtain ⟨hg, _, hr, e⟩ := t
  exact (hg.add (hr.solid SolidK.tau)).of_eq e

omit [ArcTheory] in
theorem refl (t : Sings u a f) : Duet u a f f :=
  ⟨t, _, .zero, by simp⟩

omit [ArcTheory] in
theorem zero : Duet u a (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) :=
  refl .zero

theorem trans (t : Duet u a f g) (t' : Duet u a g h) : Duet u a f h := by
  obtain ⟨_, _, hr, e⟩ := t
  obtain ⟨hh, _, hr', e'⟩ := t'
  exact ⟨hh, _, hr'.add hr, fun _ _ _ _ => by simp [e, e', mul_add, add_assoc]⟩

theorem symm (t : Duet u a f g) : Duet u a g f := by
  refine ⟨t.left, ?_⟩
  obtain ⟨_, _, hr, e⟩ := t
  exact ⟨_, hr.neg, fun _ _ _ _ => by simp [e]⟩

omit [ArcTheory] in
theorem right_eq (t : Duet u a f g)
    (e : ∀ [Zoom] (s : Room d k) i p z, g s i p z = h s i p z) :
    Duet u a f h := (show @g = @h from by funext; apply e) ▸ t

omit [ArcTheory] in
theorem left_eq (t : Duet u a f g)
    (e : ∀ [Zoom] (s : Room d k) i p z, f s i p z = h s i p z) :
    Duet u a h g := (show @f = @h from by funext; apply e) ▸ t

theorem add {f' g' : Booklet u a} (t : Duet u a f g) (t' : Duet u a f' g') :
    Duet u a (fun s i => f s i + f' s i) (fun s i => g s i + g' s i) := by
  obtain ⟨hg, _, hr, e⟩ := t
  obtain ⟨hg', _, hr', e'⟩ := t'
  exact ⟨hg.add hg', _, hr.add hr', fun _ _ _ _ => by
    simp only [Pi.add_apply, e, e', mul_add]
    exact add_add_add_comm ..⟩

theorem sum {ι : Type} (l : Finset ι) (fs gs : ι → Booklet u a)
    (t : ∀ j ∈ l, Duet u a (fs j) (gs j)) :
    Duet u a (fun s i p z => ∑ j ∈ l, fs j s i p z) (fun s i p z => ∑ j ∈ l, gs j s i p z) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using Duet.zero
  | @insert j l hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (t j (by simp)).add (ih fun _ m => t _ (Finset.mem_insert_of_mem m))

theorem solid (t : Duet u a f g) {c} (hc : Solid (d := d) (k := k) c) :
    Duet u a (fun s i p z => c s p * f s i p z) (fun s i p z => c s p * g s i p z) := by
  obtain ⟨hg, _, hr, e⟩ := t
  exact ⟨hg.solid hc, _, hr.solid hc, fun _ _ _ _ => by
    simp only [e, mul_add]; exact congrArg (_ + ·) (mul_left_comm ..)⟩

variable [ElemTheory]

theorem pick {j f g} (t : Duet u (.m j) f g) (n) :
    Duet u .x (fun s i => s.pick j n (f s i)) (fun s i => s.pick j n (g s i)) := by
  obtain ⟨hg, r, hr, e⟩ := t
  refine ⟨hg.pick n, _, hr.pick n, fun s i p z => ?_⟩
  have add := Room.pick_add (hg.good s i) ((hr.solid SolidK.tau).good s i) n
  dsimp only
  rw [show f s i = g s i + fun p z => (s.z p).tau * r s i p z
      from funext fun p => funext (e s i p), add]
  exact congrArg (_ + ·) (Room.pick_mul (fun p => (s.z p).tau) (hr.good s i) n p z)

theorem high {j f g} (t : Duet u (.m j) f g) :
    Duet u (.m j) (fun s i => s.high j (f s i)) (fun s i => s.high j (g s i)) := by
  obtain ⟨hg, r, hr, e⟩ := t
  refine ⟨hg.high, _, hr.high, fun s i p z => ?_⟩
  have add := Room.high_add (hg.good s i) ((hr.solid SolidK.tau).good s i)
  dsimp only
  rw [show f s i = g s i + fun p z => (s.z p).tau * r s i p z
      from funext fun p => funext (e s i p), add]
  exact congrArg (_ + ·) (Room.high_mul (fun p => (s.z p).tau) (hr.good s i) p z)

end Duet

/-! ## Tangent transport -/

namespace Room
variable [Zoom] (s : Room d k) (i : d.Leg k)

def vector (p : s.P) : X3 :=
  fun j => (s.z p).s.k i j.succ

def axial (p : s.P) : KC :=
  KC.I * (s.z p).zeta * (s.z p).s.k i 0

def weight (p : s.P) : KC :=
  4 * KC.I * (s.z p).s.w i

def flux (f : s.Base) : s.Base :=
  fun p x => (s.z p).transport i (partsD (f p) x)

def flow (f : s.Leg) : s.Leg :=
  fun p z => (s.z p).transport i fun l => debtD (f p) z (l, [])

/-- Modified transport tangent to the spine. -/
def glide (f : s.Leg) : s.Leg :=
  fun p z => s.weight i p *
    (s.axial i p * f p z + difZ (f p) z (s.spine i p (s.vector i p)))

omit [Boards] in
theorem difX {f : X3 → KC} {x} (h : HolAt f x) (v : X3) :
    difZ f x v = ∑ j, v j * difZ f x (Axis.x j) := by
  have e : ∑ j, v j • Axis.x j = v := by
    ext j
    simp [Axis.x, Finset.sum_apply, Pi.single_apply]
  nth_rw 1 [← e]
  simp only [h.difZ_dir_sum, h.difZ_dir_smul, KC.smul_def]

omit [Boards] in
theorem difM {f : X3 × Y2 → KC} {z} (h : HolAt f z) (v : X3) :
    difZ f z (v, 0) = ∑ j, v j * difZ f z (Axis.mx j) := by
  have e : ∑ j, v j • Axis.mx j = (v, 0) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Axis.mx, Axis.x, Finset.sum_apply, Pi.single_apply]
  rw [← e]
  simp only [h.difZ_dir_sum, h.difZ_dir_smul, KC.smul_def]

lemma flux_eq (f : s.Base) (p x) (h : HolAt (f p) x) :
    s.flux i f p x =
    s.weight i p * (s.axial i p * f p x + difZ (f p) x (s.vector i p)) := by
  rw [difX h]
  unfold flux vector axial Stamp.transport weight dotProduct
  rw [Fin.sum_univ_succ]
  simp only [grad, partsD, Fin.cons_zero, Fin.cons_succ, List.map_nil,
    List.map_cons, dirs]
  rw [mul_right_comm _ (f p x)]
  simp_rw [mul_comm (difZ _ _ _)]
  rfl

lemma flow_eq (f : s.Leg) (p z) (h : HolAt (f p) z) :
    s.flow i f p z =
    s.weight i p * (s.axial i p * f p z + difZ (f p) z (s.vector i p, 0)) := by
  rw [difM h]
  unfold flow vector axial Stamp.transport weight dotProduct
  rw [Fin.sum_univ_succ]
  simp only [grad, debtD, Fin.cons_zero, Fin.cons_succ, List.map_nil,
    List.map_cons, List.append_nil, dirs]
  rw [mul_right_comm _ (f p z)]
  simp_rw [mul_comm (difZ _ _ _)]
  rfl

omit [ArcTheory] in
lemma vector_eq (p : s.P) :
    (s.vector i p, (0 : Y2)) = s.spine i p (s.vector i p) +
      ((s.z p).tau ^ 3 * (s.z p).s.cost i) • Axis.my 1 := by
  unfold spine diag vector Stamp.intercept intercept Axis.my
  ext j
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    fin_cases j <;> simp [Sample.k, Stamp.drift, Axis.y]
    ring

def flick (f : s.Leg) : s.Leg :=
  fun p z => s.weight i p * (((s.z p).tau ^ 2 * (s.z p).s.cost i : K) * difZ (f p) z (Axis.my 1))

lemma flow_glide (f : s.Leg) (p z) (h : HolAt (f p) z) :
    s.flow i f p z = s.glide i f p z + (s.z p).tau * s.flick i f p z := by
  unfold glide flick
  rw [flow_eq s i f p z h, vector_eq, h.difZ_dir_add, h.difZ_dir_smul, KC.smul_def]
  simp only [KC.ofK_mul, KC.ofK_pow]
  ring

/-- Restricting the lead flow to a normal jet. -/
lemma pick_glide [ElemTheory] {f : s.Leg} (h : s.Good (.m i) f) (n) :
    s.pick i n (s.glide i f) = s.flux i (s.pick i n f) := by
  funext p x
  rw [flux_eq _ _ _ _ _ ((h.pick n).hol _ _)]
  let L := (Carrier.diagonal (a := Pad.m i)).linear s p |>.mk' _
  have hsp : HolAt (s.spine i p) x := HolAt.id.linear L
  have e (v) : difZ (s.spine i p) x v = s.spine i p v := by
    simpa only [difZ_id] using! HolAt.id.difZ_linear (x := x) L v
  have h := h.hol p (s.spine i p x)
  cases n with
  | none =>
    simp only [pick, glide, h.difZ_comp hsp, e]
  | some n =>
    let v := s.spine i p (s.vector i p)
    let a := s.axial i p
    have ha := HolAt.const a (x := s.spine i p x)
    have hw := HolAt.const (s.weight i p) (x := s.spine i p x)
    have hd := h.holAt_difZ_const v
    simp only [pick]
    unfold glide
    rw [hw.difZ_mul ((ha.mul h).add hd), (ha.mul h).difZ_add hd,
      ha.difZ_mul h, (h.holAt_difZ_const _).difZ_comp hsp, h.difZ_comm (Axis.my n) v, e]
    simp [a, v]

end Room

theorem Sings.flow {j f} (hf : Sings u (.m j) f) :
    Sings u (.m j) (fun s i => s.flow j (f s i)) :=
  Sings.transport (fun l => hf.debt (l, [])) j

theorem Sings.flux {f} (hf : Sings u .x f) (j) :
    Sings u .x (fun s i => s.flux j (f s i)) :=
  Sings.transport (fun l => hf.parts l) j

theorem Duet.flow {j f} (hf : Sings u (.m j) f) :
    Duet u (.m j) (fun s i => s.flow j (f s i)) (fun s i => s.glide j (f s i)) := by
  have h : Sings u (.m j) (fun s i => s.flick j (f s i)) :=
    ((hf.beat (.my j 1)).solid ((SolidK.tau.pow 2).mul (.cost j))).solid (.weight j)
  refine Duet.symm ⟨hf.flow, _, h.neg, fun s i p z => ?_⟩
  dsimp only [Pi.neg_apply]
  rw [Room.flow_glide _ _ _ _ _ ((hf.good s i).hol _ _)]
  simp

/-! ## Elementary kernels -/

abbrev Tailor (d : Dim) (k : Kind) := Tail d k (Knob d k)

namespace Room
variable [Zoom] (s : Room d k)

/-- Missing response (lead) from a joint profile. -/
def transact (e : d.Edge k) (o : Word d) (f : s.Weave)
    (i : d.Leg k) (a b : Fin 2) : s.Leg :=
  fun p z => if d.On e i ∧ o (d.part i) = a then
    ((s.z p).s.edge e).action (Function.update o (d.part i) b) *
      f p (s.slit p e (d.part i) z) else 0

/-- Pressure (lead). -/
def pressurize (i : d.Leg k) (f : s.Leg) (μ ν : Fin 4) : s.Base :=
  fun p x => (s.z p).pressure i μ ν * s.pick i none f p x

/-- Metric term (lead). -/
def curve (a b : Fin 4) (f : s.Base) (μ ν : Fin 4) : s.Base :=
  fun p x => leadH (s.z p).zeta a b μ ν (partsD (f p) x)

end Room

variable [ElemTheory]

theorem Sings.slit {e f} (hf : Sings u (.w e) f)
    (j : d.Part) {k} (hk : d.hit e j = k) :
    Sings u (.m k) (fun s i p z => f s i p (s.slit p e j z)) :=
  hf.pull (Carrier.slit e j hk) (Carrier.slitBack e j hk (cross j).g)
    fun s _ _ => Prod.ext (s.readback_slit _ _ _ _ (cross j).awayG _) (s.slit_self ..)

theorem Sings.hit {e f} (hf : Sings u (.w e) f) :
    Sings u .x (fun s i p x => f s i p ((s.z p).hit e x)) :=
  hf.pull Carrier.diagonal (Scans.readback e (cross (d := d) 0).g).toX
    fun s _ _ => s.readback_hit ..

namespace Duet
variable (t : Tailor d k)

theorem paySpan {e f} (hf : Sings u (.w e) f) (o μ ν) :
    Duet u .x
      (fun s i p => t.paySpan (s.z p) e o (f s i p) μ ν)
      (fun _ _ _ _ => 0) := by
  refine ⟨.zero, _, Sings.eval Scans.xx (fun l => (hf.span l).hit) (t.allW e o μ ν),
    fun _ _ _ _ => ?_⟩
  rw [zero_add]
  rfl

theorem mendSpan {e f} (hf : Sings u (.w e) f) (o : Word d) (j a b) :
    Duet u (.m j)
      (fun s i p z => if d.On e j ∧ o (d.part j) = a then
        t.mendSpan (s.z p) e o (f s i p) (d.part j) b z else 0)
      (fun s i => s.transact e o (f s i) j a b) := by
  unfold Room.transact
  split_ifs with h
  · refine ⟨(hf.slit (d.part j) h.1).solid (SolidK.action ..), _,
      Sings.eval (Scans.mx j)
        (fun l => (hf.span (skip (d.part j) l)).slit (d.part j) h.1)
        (t.missW e o (d.part j) b), fun s i p z => ?_⟩
    have nil {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by simp
    simp [Room.slit, nil, Tail.mendSpan, Tail.mendW, spanD, skip, dirs]
  · exact .zero

theorem payDebt {j f} (hf : Sings u (.m j) f) (a b μ ν) :
    Duet u .x
      (fun s i p => t.payDebt (s.z p) j a b (f s i p) μ ν)
      (fun s i p x => if a = b then s.pressurize j (f s i) μ ν p x else 0) := by
  refine ⟨?_, _, Sings.eval Scans.xx (fun l => (hf.debt l).pick none) (t.allK j a b μ ν),
    fun s i p z => ?_⟩
  · split_ifs
    · exact (hf.pick none).solid (SolidK.pressure j μ ν)
    · exact .zero
  · unfold Tail.payDebt Tail.payK
    simp only [debtD, List.map_nil, List.append_nil, dirs]
    rfl

omit [ElemTheory] in
theorem mendDebt {j f} (hf : Sings u (.m j) f) (a b c) :
    Duet u (.m j)
      (fun s i p => t.mendDebt (s.z p) j a b (f s i p) c)
      (fun s i p z => if b = c then s.glide j (f s i) p z else 0) := by
  refine Duet.trans (a := .m j)
    (g := fun s i p z => if b = c then s.flow j (f s i) p z else 0)
    ⟨?_, _, Sings.eval (Scans.mx j) (fun l => hf.debt (l, [])) (t.missK j a b c),
      fun _ _ _ _ => rfl⟩ ?_
  · split_ifs
    · exact hf.flow
    · exact .zero
  · split_ifs
    · exact Duet.flow hf
    · exact .zero

omit [ElemTheory] in
theorem payMetric {f} (hf : Sings u .x f) (a b μ ν) :
    Duet u .x
      (fun s i p => t.payMetric (s.z p) a b (f s i p) μ ν)
      (fun s i => s.curve a b (f s i) μ ν) :=
  ⟨Sings.leadH hf.parts .., _, Sings.eval Scans.xx hf.parts (t.allH a b μ ν),
    fun _ _ _ _ => rfl⟩

end Duet

/-! ## Active packets

Index inputs and outputs by finite sets. Include trivial variables
and equations (stress switch), to match the single format of the
plane symbol in all cases. We use individual kernel entries also
as a convenient interface for adding back the passive arguments.
-/

inductive Input (d : Dim) (k : Kind)
  | span (e : d.Edge k) (o : Word d)
  | debt (j : d.Leg k) (a b : Fin 2)
  | metric (μ ν : Fin 4)
  | cushion (j : Fin 4)
  | pass (μ ν : Fin 4)
  deriving Fintype, DecidableEq

inductive Output (d : Dim) (k : Kind)
  | miss (i : d.Leg k) (a b : Fin 2)
  | stress (μ ν : Fin 4)
  deriving Fintype, DecidableEq

@[instance_reducible] def Input.pad : Input d k → Pad d k
  | span e _ => .w e
  | debt j _ _ => .m j
  | _ => .x

@[instance_reducible] def Output.pad : Output d k → Pad d k
  | miss i _ _ => .m i
  | stress _ _ => .x

variable {ι : Type}

namespace Room
variable [Zoom] (s : Room d k)

abbrev Packet (a : ι → Pad d k) :=
  ∀ i, s.Sheaf (a i)

abbrev Cmd := s.Packet Input.pad
abbrev Task := s.Packet Output.pad

end Room

structure System (d : Dim) (k : Kind) where
  stress : Bool
  rhs : Tailor d k

def cushion (stress : Bool) (j : Fin 4) (i : d.Leg k) (a b : Fin 2) : Bool :=
  decide (stress ∧ i = pin d k j ∧ a = 0 ∧ b = 0)

namespace Room
variable [Zoom] (s : Room d k) (t : System d k)

/-- Active response kernel. If `base` take just its leading part. -/
def kernel (base : Bool) :
    (o : Output d k) → (r : Input d k) → s.Sheaf r.pad → s.Sheaf o.pad
  | .miss i a c, .span e w, f =>
      if base then s.transact e w f i a c
      else fun p z => if d.On e i ∧ w (d.part i) = a then
        t.rhs.mendSpan (s.z p) e w (f p) (d.part i) c z else 0
  | .miss i a c, .debt j g b, f =>
      if j = i ∧ g = a then
        if base then fun p z => if b = c then s.glide i f p z else 0
        else fun p => t.rhs.mendDebt (s.z p) i a b (f p) c
      else 0
  | .miss i a b, .cushion j, f =>
      if cushion t.stress j i a b then s.spread i f else 0
  | .stress μ ν, .span e w, f =>
      if t.stress then
        if base then 0 else fun p => t.rhs.paySpan (s.z p) e w (f p) μ ν
      else 0
  | .stress μ ν, .debt j a b, f =>
      if t.stress then
        if base then fun p x => if a = b then s.pressurize j f μ ν p x else 0
        else fun p => t.rhs.payDebt (s.z p) j a b (f p) μ ν
      else 0
  | .stress μ ν, .metric a b, f =>
      if t.stress then
        if base then s.curve a b f μ ν
        else fun p => t.rhs.payMetric (s.z p) a b (f p) μ ν
      else 0
  | .stress μ ν, .pass a b, f =>
      fun p x => Staff.pass t.stress a b μ ν * f p x
  | _, _, _ => 0

def apply (base : Bool) (f : s.Cmd) : s.Task :=
  fun o => ∑ r, s.kernel t base o r (f r)

abbrev run := s.apply t false
abbrev lead := s.apply t true

end Room

omit [Boards] [ArcTheory] [ElemTheory] in
lemma map_pass {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (stress : Bool) (a b μ ν) :
    f (Staff.pass stress a b μ ν) = Staff.pass stress a b μ ν := by
  cases stress <;> simp [Staff.pass, Matrix.single, apply_ite f]

theorem Duet.kernel (t : System d k) (o : Output d k) (r : Input d k)
    {f} (hf : Sings u r.pad f) :
    Duet u o.pad
      (fun s i => s.kernel t false o r (f s i))
      (fun s i => s.kernel t true o r (f s i)) := by
  cases o <;> cases r <;>
    simp only [Room.kernel, Bool.false_eq_true, ↓reduceIte]
  · exact mendSpan t.rhs hf ..
  · rename_i i a c j g b
    by_cases h : j = i ∧ g = a <;> simp only [h, ↓reduceIte]
    · obtain ⟨rfl, _⟩ := h
      exact mendDebt t.rhs hf ..
    · exact .zero
  · exact .zero
  · split_ifs
    · exact .refl (hf.spread _)
    · exact .zero
  · exact .zero
  · split_ifs
    · exact paySpan t.rhs hf ..
    · exact .zero
  · by_cases h : t.stress <;> simp only [h, ↓reduceIte]
    · exact payDebt t.rhs hf ..
    · exact .zero
  · split_ifs
    · exact payMetric t.rhs hf ..
    · exact .zero
  · exact .zero
  · exact .refl (hf.solid ((Solid.const _).eq fun _ _ => map_pass ..))

abbrev Pieces (u : Bench d k) (b : ι → Pad d k) :=
  ∀ [Zoom] (s : Room d k), u.trial s → s.Packet b

def Chorus (u : Bench d k) (b : ι → Pad d k) (f : Pieces u b) : Prop :=
  ∀ j, Sings u (b j) fun s i => f s i j

def Room.Sound [Zoom] (s : Room d k) (b : ι → Pad d k)
    (f : s.Packet b) : Prop :=
  ∀ j, s.Good (b j) (f j)

namespace Chorus

variable {b : ι → Pad d k} {f g : Pieces u b}

theorem compare (t : System d k) {f} (hf : Chorus u Input.pad f) (o : Output d k) :
    Duet u o.pad (fun s i => s.run t (f s i) o) (fun s i => s.lead t (f s i) o) := by
  unfold Room.run Room.lead Room.apply
  simp only [Finset.sum_fn]
  exact Duet.sum _ _ _ fun r _ => Duet.kernel t o r (hf r)

theorem apply {f} (hf : Chorus u Input.pad f) (t : System d k) (base : Bool) :
    Chorus u Output.pad (fun s i => s.apply t base (f s i)) := by
  intro o
  cases base
  · exact (hf.compare t o).left
  · exact (hf.compare t o).1

omit [ElemTheory]

theorem sum {J : Type} (l : Finset J) (f : J → Pieces u b)
    (hf : ∀ j ∈ l, Chorus u b (f j)) :
    Chorus u b (fun s i => ∑ j ∈ l, f j s i) := by
  intro r
  simp only [Finset.sum_fn]
  exact Sings.sum _ _ fun j h => hf j h r

theorem sub (hf : Chorus u b f) (hg : Chorus u b g) :
    Chorus u b (fun s i => f s i - g s i) :=
  fun j => (hf j).sub (hg j)

omit [ArcTheory]

theorem single [DecidableEq ι] (r) {f} (hf : Sings u (b r) f) :
    Chorus u b (fun s i => Pi.single r (f s i)) := by
  intro j
  by_cases h : j = r
  · subst j; simpa using hf
  · simp only [Pi.single_eq_of_ne h]
    exact .zero

theorem sound (hf : Chorus u b f) [Zoom] (s : Room d k) (i : u.trial s) :
    s.Sound b (f s i) :=
  fun r => (hf r).good s i

theorem joint (hf : Chorus u b f) [Zoom] (s : Room d k)
    (i j k : u.trial s) (e : u.joint s i j k) :
    f s k = f s i + f s j :=
  funext fun r => (hf r).joint s e

open Filter in
theorem cheap [Finite ι] (hf : Chorus u b f) :
    ∀ᶠ c in atTop, ∀ [Zoom] (s : Room d k) i p,
      u.fee s i p → Price (p - c * s.q) (f s i) :=
  (eventually_all.mpr fun r => (hf r).cheap).mono fun _ h _ _ _ _ e r => h r _ _ _ e

end Chorus

/-- Harvest on all good packets. -/
def soloP (b : ι → Pad d k) : Bench d k :=
  .plain (fun s => {f // s.Sound b f})
    (fun _ x y z => z.1 = x.1 + y.1)
    (fun _ x p => Price p x.1)

omit [ElemTheory] in
theorem chorusSolo (b : ι → Pad d k) : Chorus (soloP b) b (fun _ x => x.1) :=
  fun j => Bench.test (fun _ x => x.2 j) (fun _ _ _ _ e => congrFun e j)
    (fun _ _ _ h => h j)

namespace Room

variable [Zoom] {s : Room d k} {b : ι → Pad d k}

omit [ArcTheory] [ElemTheory] in
theorem firm_good (s : Room d k) (a : Pad d k) : Firm (s.Good a) where
  zero := .zero
  add := Good.add
  neg := Good.neg
  close h :=
    { toComfy := Comfy.closed fun r => let ⟨_, g, p⟩ := h r; ⟨_, g.toComfy, p⟩
      price := by
        obtain ⟨y, g, p⟩ := h 0
        obtain ⟨r, pr⟩ := g.price
        exact ⟨min 0 r, by
          simpa using (p.mono (min_le_left 0 r)).add (pr.mono (min_le_right 0 r))⟩ }

omit [ArcTheory] [ElemTheory] in
theorem firm_sound (s : Room d k) (b : ι → Pad d k) : Firm (s.Sound b) :=
  .pi fun _ => s.firm_good _

omit [ArcTheory] [ElemTheory] in
theorem Sound.add {f g} (hf : s.Sound b f) (hg : s.Sound b g) : s.Sound b (f + g) :=
  (s.firm_sound b).add hf hg

omit [ArcTheory] [ElemTheory] in
theorem Sound.sub {f g} (hf : s.Sound b f) (hg : s.Sound b g) : s.Sound b (f - g) :=
  (s.firm_sound b).sub hf hg

theorem Sound.apply {f} (hf : s.Sound Input.pad f) (t base) :
    s.Sound Output.pad (s.apply t base f) :=
  ((chorusSolo _).apply t base).sound s ⟨f, hf⟩

theorem apply_add (t base) {f g} (hf : s.Sound Input.pad f) (hg : s.Sound Input.pad g) :
    s.apply t base (f + g) = s.apply t base f + s.apply t base g :=
  ((chorusSolo _).apply t base).joint s ⟨_, hf⟩ ⟨_, hg⟩ ⟨_, hf.add hg⟩ rfl

variable (s)

theorem kernel_zero (t base o r) : s.kernel t base o r 0 = 0 := by
  have d := Duet.kernel t o r (singsSolo _)
  have k : Sings (solo r.pad) o.pad (fun s f => s.kernel t base o r f.1) := by
    cases base
    · exact d.left
    · exact d.1
  let z : (solo r.pad).trial s := ⟨0, .zero⟩
  simpa [z] using (k.joint_test s z z z (zero_add _).symm).symm

theorem apply_single (t base r f o) :
    s.apply t base (Pi.single r f) o = s.kernel t base o r f := by
  unfold Room.apply
  rw [Finset.sum_eq_single r]
  · rw [Pi.single_eq_same]
  · intro i _ h
    rw [Pi.single_eq_of_ne h, kernel_zero]
  · simp

variable {s}

theorem apply_sum (t base) (l : Finset ι) (f : ι → s.Cmd)
    (h : ∀ j ∈ l, s.Sound Input.pad (f j)) :
    s.apply t base (∑ j ∈ l, f j) = ∑ j ∈ l, s.apply t base (f j) := by
  have hz := (s.firm_sound Input.pad).zero
  classical
  induction l using Finset.induction_on with
  | empty => simpa using (apply_add t base hz hz).symm
  | @insert j l hj ih =>
    have g := fun i m => h i (Finset.mem_insert_of_mem m)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      apply_add _ _ (h _ (by simp))
        (Finset.sum_induction _ _ (fun _ _ => Sound.add) hz g), ih g]

end Room

/-! ## Lifting the high equations

Invert on one output at a time: hoist the profile to joint
profiles, using a flattening minor for the polarization indices.
-/

omit [ArcTheory] [ElemTheory] [Boards] in
theorem exists_serving (i : d.Leg k) : ∃ e, d.On e i := by
  cases k
  · exact ⟨i.1, rfl⟩
  · exact ⟨(), rfl⟩
  · exact ⟨(i.1, false, i.2.1), Prod.ext rfl (d.atStripe_row _)⟩
  · exact ⟨.inl (i.1, false, i.2.1), Prod.ext rfl (d.atStripe_row _)⟩
  · exact ⟨(false, i.1), d.atStripe_row _⟩

def table (i : d.Leg k) : d.Edge k := (exists_serving i).choose

omit [ArcTheory] [ElemTheory] [Boards] in
theorem table_on (i : d.Leg k) : d.On (table i) i := (exists_serving i).choose_spec

def polar (i : d.Leg k) (a b : Fin 2) : Word d :=
  Function.update (fun _ => b) (d.part i) a

namespace Room

variable [Zoom] (s : Room d k)

def pair (i : d.Leg k) (p : s.P) :=
  Symbol.flat ((s.z p).s.edge (table i)).action (d.part i)

def wave (i : d.Leg k) (a b c : Fin 2) (f : s.Leg) : s.Cmd :=
  Pi.single (.span (table i) (polar i a c)) (fun p y =>
    (s.pair i p)⁻¹ c b * s.hoist (table i) (d.part i) f p y)

def repair : (o : Output d k) → s.Sheaf o.pad → s.Cmd
  | .miss i a b, f => ∑ c, s.wave i a b c f
  | .stress _ _, _ => 0

/-- Lift high data (at the leading operator). -/
def mend (f : s.Task) : s.Cmd :=
  ∑ o, s.repair o (f o)

/-- High data: each slit entry has vanishing first normal jet,
and no stress data. -/
def Upper (f : s.Task) : Prop :=
  (∀ i a b, s.Blank i (f (.miss i a b))) ∧
  ∀ μ ν, f (.stress μ ν) = 0

omit [ArcTheory] [ElemTheory] in
lemma pair_det (i : d.Leg k) (p : s.P) : IsUnit (s.pair i p).det :=
  isUnit_iff_ne_zero.mpr ((s.fuel p).regular (.flatten ..))

end Room

omit [ArcTheory] [ElemTheory] in
theorem SolidK.pair_inv (i : d.Leg k) (a b : Fin 2) :
    SolidK fun s p => (s.pair i p)⁻¹ a b := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_two]
  apply SolidK.mul
  · simpa only [Room.pair, Symbol.gap] using
      SolidK.gap (Gap.flatten (table i) (d.part i))
  have pair (a b) : SolidK fun s p => s.pair i p a b := by
    simp only [Room.pair, Symbol.flat, Matrix.of_apply]
    exact SolidK.action (table i) (Function.update (fun _ => b) (d.part i) a)
  fin_cases a <;> fin_cases b <;> simp
  · exact pair 1 1
  · exact (pair 0 1).neg
  · exact (pair 1 0).neg
  · exact pair 0 0

variable [GenericTheory] [IntegrationTheory]

namespace Chorus

theorem wave {i f} (hf : Sings u (.m i) f) (a b c) :
    Chorus u Input.pad (fun s j => s.wave i a b c (f s j)) :=
  Chorus.single _ ((hf.hoist (table i) (d.part i) (table_on i)).solid (SolidK.pair_inv ..))

theorem repair {o : Output d k} {f} (hf : Sings u o.pad f) :
    Chorus u Input.pad (fun s j => s.repair o (f s j)) := by
  cases o with
  | miss i a b => exact Chorus.sum _ _ fun c _ => wave hf a b c
  | stress => exact fun _ => .zero

theorem mend {f} (hf : Chorus u Output.pad f) :
    Chorus u Input.pad (fun s j => s.mend (f s j)) := by
  apply Chorus.sum
  exact fun o _ => repair (hf o)

end Chorus

namespace Room
variable [Zoom] {s : Room d k} {i : d.Leg k} {f : s.Leg}

omit [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] in
lemma action_polar (i : d.Leg k) (a b c : Fin 2) (p : s.P) :
    ((s.z p).s.edge (table i)).action
      (Function.update (polar i a c) (d.part i) b) = s.pair i p b c := by
  simp [pair, Symbol.flat, polar, Function.update_idem]

lemma hoist_table (hf : s.Good (.m i) f) (h : s.Blank i f)
    (p z) (l : d.Part) :
    s.hoist (table i) (d.part i) f p (s.slit p (table i) l z) =
    if d.part i = l then f p z else 0 := by
  have ht : d.hit (table i) (d.part i) = i := table_on i
  split_ifs with e
  · subst l
    exact s.hoist_slit _ _ _ (ht.symm ▸ h) p z
  · exact s.hoist_slit_ne _ _ _ (ht.symm ▸ hf) (ht.symm ▸ h) p z e

lemma lead_wave (hf : s.Good (.m i) f) (h : s.Blank i f) (t a b c j a' b' p z) :
    s.lead t (s.wave i a b c f) (.miss j a' b') p z =
    if j = i ∧ a = a' then
      (s.pair i p b' c * (s.pair i p)⁻¹ c b : K) * f p z else 0 := by
  rw [wave, lead, apply_single, kernel, ite_eq_left rfl, transact, hoist_table hf h]
  by_cases e : j = i
  · subst j
    rw [action_polar]
    simp [table_on, polar, mul_assoc]
  · by_cases g : d.On (table i) j
    · have ne : d.part i ≠ d.part j := fun h =>
        e ((show d.hit (table i) (d.part j) = j from g).symm.trans
          (h ▸ (table_on i : d.hit (table i) (d.part i) = i)))
      simp [ne, e]
    · simp [g, e]

lemma lead_repair (hf : s.Good (.m i) f) (h : s.Blank i f) (t a b) :
    s.lead t (s.repair (.miss i a b) f) = Pi.single (.miss i a b) f := by
  have hw (c) : s.Sound Input.pad (s.wave i a b c f) :=
    (Chorus.wave (singsSolo (.m i)) a b c).sound s ⟨_, hf⟩
  calc
    _ = ∑ c, s.lead t (s.wave i a b c f) := apply_sum _ _ _ _ (fun c _ => hw c)
    _ = _ := by
      funext o p z
      cases o with
      | stress =>
        simp [wave, lead, apply_single, kernel]
      | miss j a' b' =>
        simp only [Finset.sum_apply, lead_wave hf h]
        by_cases e : j = i ∧ a = a'
        · obtain ⟨rfl, rfl⟩ := e
          simp only [and_self, ↓reduceIte, ← Finset.sum_mul]
          rw [← KC.ofK_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (pair_det ..)]
          by_cases h : b' = b
          · subst b; simp
          · rw [Pi.single_eq_of_ne (by grind)]
            simp [h]
        · rw [Pi.single_eq_of_ne]
          · simp [e]
          · grind

theorem lead_mend {f : s.Task} (hf : s.Sound Output.pad f) (h : s.Upper f) (t) :
    s.lead t (s.mend f) = f := by
  have sound (o) : s.Sound Input.pad (s.repair o (f o)) :=
    (Chorus.repair (o := o) (singsSolo o.pad)).sound s ⟨_, hf o⟩
  have hzero : s.lead t 0 = 0 := by
    funext o
    simp [lead, apply, kernel_zero]
  calc
    _ = ∑ o, s.lead t (s.repair o (f o)) := apply_sum _ _ _ _ (fun o _ => sound o)
    _ = ∑ o, Pi.single o (f o) := by
      refine Finset.sum_congr rfl fun o _ => ?_
      cases o with
      | miss i a b => exact lead_repair (hf (.miss i a b)) (h.1 i a b) ..
      | stress μ ν => simp [repair, hzero, h.2]
    _ = _ := by
      funext o
      rw [Finset.sum_apply, Finset.sum_eq_single o]
      · exact Pi.single_eq_same ..
      · exact fun _ _ h => Pi.single_eq_of_ne (Ne.symm h) _
      · simp

end Room

/-! ## Splitting off the low data -/

omit [GenericTheory] [IntegrationTheory]

namespace Room
variable [Zoom] (s : Room d k)

def get (f : s.Task) : Row d k → s.Base
  | .miss i a b n => s.pick i n (f (.miss i a b))
  | .stress μ ν => f (.stress μ ν)

def top (f : s.Task) : s.Task
  | .miss i a b => s.high i (f (.miss i a b))
  | .stress _ _ => 0

def put (f : Row d k → s.Base) : s.Task
  | .miss i a b => ∑ n, s.fork i n (f (.miss i a b n))
  | .stress μ ν => f (.stress μ ν)

omit [ArcTheory] [ElemTheory] in
theorem put_top (f : s.Task) : s.put (s.get f) + s.top f = f := by
  funext o p z
  cases o <;> simp [put, top, high, low, get]

theorem upper_top {f} (hf : s.Sound Output.pad f) : s.Upper (s.top f) :=
  ⟨fun i a b => blank_high (hf (.miss i a b)), fun _ _ => rfl⟩

omit [ArcTheory] [ElemTheory] in
theorem Upper.eq {f} (h : s.Upper f) : s.top f = f := by
  funext o
  cases o with
  | miss i a b => exact (h.1 i a b).high_eq
  | stress μ ν => exact (h.2 μ ν).symm

omit [ArcTheory] [ElemTheory] in
theorem Upper.get {f} (h : s.Upper f) (r) : s.get f r = 0 := by
  cases r
  · exact h.1 ..
  · exact h.2 ..

end Room

abbrev RowsX (d : Dim) (k : Kind) (_ : Row d k) : Pad d k := .x

namespace Chorus

theorem get {f} (hf : Chorus u Output.pad f) :
    Chorus u (RowsX d k) (fun s i => s.get (f s i)) := by
  rintro (⟨j, a, b, n⟩ | ⟨μ, ν⟩)
  · exact (hf (.miss j a b)).pick n
  · exact hf (.stress ..)

theorem top {f} (hf : Chorus u Output.pad f) :
    Chorus u Output.pad (fun s i => s.top (f s i)) := by
  intro o
  cases o with
  | miss j a b => exact (hf (.miss j a b)).high
  | stress => exact .zero

theorem put {f} (hf : Chorus u (RowsX d k) f) :
    Chorus u Output.pad (fun s i => s.put (f s i)) := by
  intro o
  cases o with
  | miss j a b =>
    unfold Room.put
    simp only [Finset.sum_fn]
    exact Sings.sum _ _ fun n _ => (hf (.miss j a b n)).fork j n
  | stress => exact hf (.stress ..)

theorem compare_get {f} (hf : Chorus u Input.pad f) (t : System d k) (r) :
    Duet u .x
      (fun s i => s.get (s.run t (f s i)) r)
      (fun s i => s.get (s.lead t (f s i)) r) := by
  cases r with
  | miss j a b n => exact (hf.compare t (.miss j a b)).pick n
  | stress => exact hf.compare t (.stress ..)

theorem compare_top {f} (hf : Chorus u Input.pad f) (t : System d k) (o : Output d k) :
    Duet u o.pad
      (fun s i => s.top (s.run t (f s i)) o)
      (fun s i => s.top (s.lead t (f s i)) o) := by
  cases o with
  | miss j a b => exact (hf.compare t (.miss j a b)).high
  | stress => exact .zero

end Chorus

/-- The low seeds, indexed like the plane symbol. -/
def Room.seed [Zoom] (s : Room d k) : Col d k → s.Base → s.Cmd
  | .miss i a b n, f => Pi.single (.debt i a b) (s.fork i n f)
  | .joint e o g t, f => Pi.single (.span e o) (s.flag e g t f)
  | .metric a b, f => Pi.single (.metric a b) f
  | .cushion j, f => Pi.single (.cushion j) f
  | .pass a b, f => Pi.single (.pass a b) f

theorem Chorus.seed {f} (hf : Sings u .x f) (c : Col d k) :
    Chorus u Input.pad (fun s i => s.seed c (f s i)) := by
  cases c with
  | miss => exact Chorus.single _ (hf.fork ..)
  | joint => exact Chorus.single _ (hf.flag ..)
  | _ => exact Chorus.single _ hf

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows
