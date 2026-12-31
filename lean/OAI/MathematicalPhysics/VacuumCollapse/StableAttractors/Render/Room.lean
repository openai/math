module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Calculus with multiple regularities

A room X is a normed space sitting inside some ambient vector space E
(e.g., of paths with values in Fourier distributions). More precisely, X
comes with an injective linear map to E. Read `X.Has u` as: u ∈ E has
sufficient regularity to lie in X.

Maps are defined between ambient spaces; properties of maps are asserted on
rooms. We don't need to specify the behaviour outside a room. For instance

```
X.Lin Y f
X.Smooth Y f df
```

say respectively f restricts to a continuous linear map X → Y, and f
restricts to a smooth map X → Y whose derivative is given by the rule df.
Typically we work with unbundled elements of E and expressions like

```
df u v
```

(no proof arguments); we vary the regularity to suit the context. The formula
for df can even be more permissive than what we need to show smoothness
(e.g., taking v much rougher than u). When needed we can switch to working
directly in the normed spaces.

Used in rendering as we pass through many regularity scales.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Function Filter
open scoped ContDiff Topology

/-- Normed space `B` sitting inside `E`. -/
structure Room (E : Type) [AddCommGroup E] [Module ℝ E] where
  B : Type
  [add : NormedAddCommGroup B]
  [modu : NormedSpace ℝ B]
  val : B →ₗ[ℝ] E
  inj : Injective val

namespace Room

attribute [instance] add modu

variable {E F G : Type}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  {X : Room E} {Y : Room F} {Z : Room G}

section

variable {u v : E} {f : E → F} {g : F → G}

variable (X) in
/-- Membership (regularity). -/
def Has : E → Prop := fun u => ∃ x, X.val x = u

variable (X) in
/-- Inverse to `val` when in the room. See `Has.val`. -/
def pack (u : E) : X.B := Classical.epsilon fun x => X.val x = u

theorem Has.val (h : X.Has u) : X.val (X.pack u) = u :=
  Classical.epsilon_spec h

theorem has (X : Room E) (x : X.B) : X.Has (X.val x) := ⟨x, rfl⟩

@[simp] theorem pack_val (X : Room E) (x : X.B) : X.pack (X.val x) = x := X.inj (X.has x).val

theorem has_zero (X : Room E) : X.Has 0 := ⟨0, map_zero _⟩
theorem Has.add (h : X.Has u) (h' : X.Has v) : X.Has (u + v) := X.val.range.add_mem h h'
theorem Has.sub (h : X.Has u) (h' : X.Has v) : X.Has (u - v) := X.val.range.sub_mem h h'
theorem Has.smul (h : X.Has u) (c : ℝ) : X.Has (c • u) := X.val.range.smul_mem _ h
theorem Has.congr (h : X.Has u) (e : u = v) : X.Has v := e ▸ h

@[simp] theorem pack_zero (X : Room E) : X.pack 0 = 0 :=
  X.inj (by rw [X.has_zero.val, map_zero])

theorem Has.pack_add (h : X.Has u) (h' : X.Has v) :
    X.pack (u + v) = X.pack u + X.pack v :=
  X.inj (by rw [(h.add h').val, map_add, h.val, h'.val])
theorem Has.pack_sub (h : X.Has u) (h' : X.Has v) :
    X.pack (u - v) = X.pack u - X.pack v :=
  X.inj (by rw [(h.sub h').val, map_sub, h.val, h'.val])
theorem Has.pack_smul (h : X.Has u) (c : ℝ) :
    X.pack (c • u) = c • X.pack u :=
  X.inj (by rw [(h.smul _).val, map_smul, h.val])

section
variable (X Y)

abbrev prod : Room (E × F) where
  B := X.B × Y.B
  val := X.val.prodMap Y.val
  inj := X.inj.prodMap Y.inj

instance [CompleteSpace X.B] [CompleteSpace Y.B] : CompleteSpace (X.prod Y).B :=
  inferInstanceAs (CompleteSpace (X.B × Y.B))

abbrev full (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Room V where
  B := V
  val := LinearMap.id
  inj := injective_id

theorem full_has {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) : (full V).Has v := ⟨v, rfl⟩

theorem full_pack {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : F) :
    (full F).pack x = x := (full_has x).val

end

theorem Has.pair {y : F} (hu : X.Has u) (hy : Y.Has y) :
    (X.prod Y).Has (u, y) := ⟨(_, _), Prod.ext hu.val hy.val⟩

theorem Has.fst {z} (h : (X.prod Y).Has z) : X.Has z.1 := ⟨_, congrArg Prod.fst h.val⟩
theorem Has.snd {z} (h : (X.prod Y).Has z) : Y.Has z.2 := ⟨_, congrArg Prod.snd h.val⟩

/-! ## Convergence -/

section
variable (X)

/-- Convergence (as in `Cv`) in a room. Requires membership for the limit, and eventual
membership for the family. -/
structure Con (u : ℋ E) (v : E) : Prop where
  has : X.Has v
  ev : Ev (X.Has u)
  cv : Cv (X.pack u) (X.pack v)

theorem con_intro {u : ℋ E} {v : E} {x : ℋ X.B} {y : X.B}
    (h : Cv x y) (he : Ev (X.val x = u)) (he' : X.val y = v) : X.Con u v := by
  subst v
  refine ⟨X.has y, by evt [he]; exact ⟨_, he⟩, ?_⟩
  rw [pack_val]
  refine h.congr_ev ?_
  evt [he]
  rw [← he, pack_val]

theorem con {x : ℋ X.B} {y : X.B} (h : Cv x y) : X.Con (X.val x) (X.val y) :=
  X.con_intro h (Ev.all rfl) rfl

end

theorem Has.const (h : X.Has u) : X.Con u u := ⟨h, Ev.all h, cv_const⟩
theorem con_zero (X : Room E) : X.Con 0 0 := X.has_zero.const

section Con
variable {w z : ℋ E} (h : X.Con w u)
include h

theorem Con.val : Ev (X.val (X.pack w) = w) := by evt [h.ev] with h; exact h.val

theorem Con.congr (hw : Ev (w = z)) (hu : u = v) : X.Con z v :=
  X.con_intro h.cv (by evt [h.val, hw] with h e; exact h.trans e) (h.has.val.trans hu)

theorem Con.pair {x : ℋ F} {y} (hy : Y.Con x y) : (X.prod Y).Con (w, x) (u, y) :=
  (X.prod Y).con_intro (h.cv.prodMk_nhds hy.cv)
    (by evt [h.val, hy.val] with h h'; exact Prod.ext h h') (Prod.ext h.has.val hy.has.val)

end Con

theorem Con.cv_zero {x : ℋ E} (hx : X.Con x 0) : Cv (X.pack x) 0 := by
  simpa using hx.cv

theorem Con.unique {a : ℋ E} (h : X.Con a u) (h' : X.Con a v) : u = v :=
  h.has.val.symm.trans ((congrArg _ (tendsto_nhds_unique h.cv h'.cv)).trans h'.has.val)

theorem Con.full {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℋ F} {y}
    (h : (full F).Con x y) : Cv x y := by
  simpa only [full_pack] using h.cv

/-! ## Operators -/

section
variable (X Y)

/-- `f` restricts to a continuous linear map between the rooms. -/
def Lin (f : E → F) : Prop := ∃ L : X.B →L[ℝ] Y.B, ∀ x, Y.val (L x) = f (X.val x)

/-- Compact linear operator. -/
def Compact (f : E → F) : Prop :=
  ∃ L : X.B →L[ℝ] Y.B, IsCompactOperator L ∧ ∀ x, Y.val (L x) = f (X.val x)

/-- Smooth with given derivative. -/
def Smooth (f : E → F) (df : E → E → F) : Prop :=
  ∃ A : X.B → Y.B, ContDiff ℝ ∞ A ∧ (∀ x, Y.val (A x) = f (X.val x)) ∧
    ∀ x y, Y.val (fderiv ℝ A x y) = df (X.val x) (X.val y)

end

/-! ### Continuous linear maps -/

namespace Lin

variable (h : X.Lin Y f)
include h

/-- The actual continuous linear map. See `Lin.val`. -/
def clm (h : X.Lin Y f) : X.B →L[ℝ] Y.B := h.choose

theorem val (x) : Y.val (h.clm x) = f (X.val x) := h.choose_spec x

theorem val_pack (hu : X.Has u) : Y.val (h.clm (X.pack u)) = f u := by rw [h.val, hu.val]

theorem has (hu : X.Has u) : Y.Has (f u) := ⟨_, h.val_pack hu⟩

theorem pack (hu : X.Has u) : Y.pack (f u) = h.clm (X.pack u) := by rw [← h.val_pack hu, pack_val]

theorem zero : f 0 = 0 := by rw [← map_zero X.val, ← h.val, map_zero, map_zero]

theorem map_add (hu : X.Has u) (hv : X.Has v) : f (u + v) = f u + f v := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  rw [← map_add, ← h.val, ← h.val, ← h.val, map_add, map_add]

theorem map_sub (hu : X.Has u) (hv : X.Has v) : f (u - v) = f u - f v := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  rw [← map_sub, ← h.val, ← h.val, ← h.val, map_sub, map_sub]

theorem map_smul (hu : X.Has u) (c : ℝ) : f (c • u) = c • f u := by
  obtain ⟨x, rfl⟩ := hu
  rw [← map_smul, ← h.val, ← h.val, map_smul, map_smul]

theorem con {w : ℋ E} (hw : X.Con w u) : Y.Con (f w) (f u) :=
  Y.con_intro (hw.cv.post h.clm.continuous.continuousAt)
    (by evt [hw.ev] with h'; exact h.val_pack h') (h.val_pack hw.has)

theorem congr {f' : E → F} (e : ∀ x, X.Has x → f x = f' x) : X.Lin Y f' :=
  ⟨h.clm, fun x => (h.val x).trans (e _ (X.has x))⟩

@[elab_without_expected_type]
theorem trans (hg : Y.Lin Z g) : X.Lin Z (fun u => g (f u)) :=
  ⟨hg.clm.comp h.clm, fun _ => by rw [ContinuousLinearMap.comp_apply, hg.val, h.val]⟩

@[elab_without_expected_type]
theorem pair {g : E → G} (hg : X.Lin Z g) : X.Lin (Y.prod Z) (fun u => (f u, g u)) :=
  ⟨h.clm.prod hg.clm, fun x => Prod.ext (h.val x) (hg.val x)⟩

@[elab_without_expected_type]
theorem add {g} (hg : X.Lin Y g) : X.Lin Y (fun u => f u + g u) :=
  ⟨h.clm + hg.clm, fun _ => by rw [add_apply, _root_.map_add, h.val, hg.val]⟩

@[elab_without_expected_type]
theorem sub {g} (hg : X.Lin Y g) : X.Lin Y (fun u => f u - g u) :=
  ⟨h.clm - hg.clm, fun _ => by rw [sub_apply, _root_.map_sub, h.val, hg.val]⟩

theorem smooth : X.Smooth Y f (fun _ v => f v) :=
  ⟨_, h.clm.contDiff, h.val, fun _ _ => by rw [h.clm.fderiv, h.val]⟩

end Lin

theorem Lin.null {x : ℋ E} (h : X.Lin Y f) (hx : X.Con x 0) : Y.Con (f x) 0 :=
  (h.con hx).congr (Ev.all rfl) h.zero

variable (X Y) in
theorem lin_zero : X.Lin Y (fun _ => 0) := ⟨0, fun _ => map_zero _⟩

variable (X) in
theorem refl : X.Lin X (fun u => u) := ⟨.id ℝ X.B, fun _ => rfl⟩

variable (X Y) in
theorem fst : (X.prod Y).Lin X Prod.fst := ⟨.fst ℝ X.B Y.B, fun _ => rfl⟩

variable (X Y) in
theorem snd : (X.prod Y).Lin Y Prod.snd := ⟨.snd ℝ X.B Y.B, fun _ => rfl⟩

variable (X) in
theorem lin_add : (X.prod X).Lin X (fun z => z.1 + z.2) := (X.fst X).add (X.snd X)

variable (X) in
theorem lin_sub : (X.prod X).Lin X (fun z => z.1 - z.2) := (X.fst X).sub (X.snd X)

theorem Con.add {w z : ℋ E} (h : X.Con w u) (hz : X.Con z v) : X.Con (w + z) (u + v) :=
  X.lin_add.con (h.pair hz)
theorem Con.sub {w z : ℋ E} (h : X.Con w u) (hz : X.Con z v) : X.Con (w - z) (u - v) :=
  X.lin_sub.con (h.pair hz)
theorem Con.of_sub {x : ℋ E} {y} (h : X.Con (x - y) 0) (hy : X.Has y) : X.Con x y :=
  (h.add hy.const).congr (Ev.all (sub_add_cancel _ _)) (zero_add _)

/-- A convenient criterion for `Lin`: additive, and respects `Con`. -/
theorem lin_of_con (ha : ∀ u v, X.Has u → X.Has v → f (u + v) = f u + f v)
    (hc : ∀ (w : ℋ E) u, X.Con w u → Y.Con (f w) (f u)) :
    X.Lin Y f := by
  have hf (x) : Y.Has (f (X.val x)) := (hc _ _ (X.has x).const).has
  let m : X.B →+ Y.B := .mk' (fun x => Y.pack (f (X.val x))) fun x y => by
    rw [map_add, ha _ _ (X.has x) (X.has y), (hf x).pack_add (hf y)]
  refine ⟨m.toRealLinearMap ?_, fun x => (hf x).val⟩
  exact continuous_iff_continuousAt.mpr fun _ =>
    tendsto_of_follows fun _ hw => (hc _ _ (X.con hw)).cv

/-- Variant testing continuity only at zero. -/
theorem lin_of_null (ha : ∀ u v, X.Has u → X.Has v → f (u + v) = f u + f v)
    (hf : ∀ u, X.Has u → Y.Has (f u))
    (hc : ∀ x : ℋ E, X.Con x 0 → Y.Con (f x) 0) : X.Lin Y f := by
  refine lin_of_con ha fun x y h => .of_sub ?_ (hf _ h.has)
  refine (hc _ ((h.sub h.has.const).congr (Ev.all rfl) (sub_self _))).congr ?_ rfl
  evt [h.ev] with hx
  apply eq_sub_of_add_eq
  rw [← ha _ _ (hx.sub h.has) h.has, sub_add_cancel]

/-- Bootstrap target regularity: by the closed graph theorem, it suffices to show that
the operator values are more regular, no need for quantitative estimates. -/
theorem Lin.lift {Z : Room F} [CompleteSpace X.B] [CompleteSpace Z.B]
    (h : X.Lin Y f) (j : Z.Lin Y (fun x => x)) (hf : ∀ u, X.Has u → Z.Has (f u)) :
    X.Lin Z f := by
  have hg x := hf _ (X.has x)
  let m : X.B →ₗ[ℝ] Z.B := {
    toFun := fun x => Z.pack (f (X.val x))
    map_add' := fun x y => by
      rw [_root_.map_add, h.map_add (X.has x) (X.has y), (hg x).pack_add (hg y)]
    map_smul' := fun c x => by
      dsimp
      rw [_root_.map_smul, h.map_smul (X.has x), (hg x).pack_smul] }
  refine ⟨.ofIsClosedGraph (g := m) ?_, fun x => (hg x).val⟩
  have eq : (m.graph : Set (X.B × Z.B)) = {p | j.clm p.2 = h.clm p.1} := Set.ext fun ⟨x, y⟩ => by
    change y = Z.pack (f (X.val x)) ↔ j.clm y = h.clm x
    rw [← Z.inj.eq_iff, (hg x).val, ← Y.inj.eq_iff, h.val, j.val]
  rw [eq]
  exact isClosed_eq (j.clm.continuous.comp continuous_snd) (h.clm.continuous.comp continuous_fst)

theorem Compact.lin (h : X.Compact Y f) : X.Lin Y f := ⟨_, h.choose_spec.2⟩

theorem Compact.isCompact (h : X.Compact Y f) : IsCompactOperator h.lin.clm := by
  have e : h.lin.clm = h.choose :=
    ContinuousLinearMap.ext fun x => Y.inj ((h.lin.val x).trans (h.choose_spec.2 x).symm)
  rw [e]
  exact h.choose_spec.1

@[elab_without_expected_type]
theorem Lin.post_compact {W : Room G} {g : F → G}
    (h : X.Lin Y f) (j : Y.Compact W g) : X.Compact W (fun x => g (f x)) := by
  obtain ⟨m, hc, hm⟩ := j
  exact ⟨m.comp h.clm, hc.comp_clm _, fun x => by rw [ContinuousLinearMap.comp_apply, hm, h.val]⟩

/-- Compactness: bounded family goes to a convergent one (`Con` uses an ultrafilter). -/
theorem Compact.exists_con {C : ℝ} (h : X.Compact Y f)
    (v : ℋ X.B) (hv : Ev (‖v‖ ≤ C)) : ∃ y, Y.Con (f (X.val v)) y := by
  obtain ⟨m, hc, he⟩ := h
  have him : Ev (m v ∈ closure (m '' Metric.closedBall 0 C)) := by
    evt [hv]
    exact subset_closure ⟨_, mem_closedBall_zero_iff.mpr hv, rfl⟩
  obtain ⟨_, _, hx⟩ := exists_cv_mem (hc.isCompact_closure_image_closedBall C) him
  exact ⟨_, Y.con_intro hx (Ev.all (he _)) rfl⟩

variable {df : E → E → F}

/-! ### Smooth maps -/

namespace Smooth

variable (h : X.Smooth Y f df)
include h

theorem has (hu : X.Has u) : Y.Has (f u) := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨_, _, he, _⟩ := h
  exact ⟨_, he x⟩

theorem con {w : ℋ E} (hw : X.Con w u) : Y.Con (f w) (f u) := by
  obtain ⟨A, ha, he, _⟩ := h
  refine Y.con_intro (hw.cv.post ha.continuous.continuousAt) ?_ (by rw [he, hw.has.val])
  evt [hw.val] with hv
  rw [he, hv]

theorem dlin (hu : X.Has u) : X.Lin Y (df u) := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨_, _, _, he⟩ := h
  exact ⟨_, he x⟩

theorem congr {f' df'} (e : ∀ u, X.Has u → f u = f' u)
    (e' : ∀ u v, X.Has u → X.Has v → df u v = df' u v) :
    X.Smooth Y f' df' := by
  obtain ⟨A, ha, he, hd⟩ := h
  exact ⟨_, ha, fun x => (he x).trans (e _ (X.has _)),
    fun x y => (hd x y).trans (e' _ _ (X.has _) (X.has _))⟩

@[elab_without_expected_type]
theorem trans {dg} (hg : Y.Smooth Z g dg) :
    X.Smooth Z (fun u => g (f u)) (fun u v => dg (f u) (df u v)) := by
  obtain ⟨A, ha, he, hd⟩ := h
  obtain ⟨B, hb, hf, hg⟩ := hg
  refine ⟨_, hb.comp ha, fun x => by rw [comp_apply, hf, he], fun x y => ?_⟩
  rw [fderiv_comp x (hb.differentiable (by decide) _) (ha.differentiable (by decide) _),
    ContinuousLinearMap.comp_apply, hg, he, hd]

@[elab_without_expected_type]
theorem pair {g dg} (hg : X.Smooth Z g dg) :
    X.Smooth (Y.prod Z) (fun u => (f u, g u)) (fun u v => (df u v, dg u v)) := by
  obtain ⟨A, ha, he, hd⟩ := h
  obtain ⟨B, hb, hf, hg⟩ := hg
  refine ⟨_, ha.prodMk hb, fun x => Prod.ext (he x) (hf x), fun x y => ?_⟩
  rw [(ha.differentiable (by decide) x).fderiv_prodMk (hb.differentiable (by decide) x)]
  exact Prod.ext (hd x y) (hg x y)

@[elab_without_expected_type]
theorem add {g dg} (hg : X.Smooth Y g dg) :
    X.Smooth Y (fun u => f u + g u) (fun u v => df u v + dg u v) :=
  (h.pair hg).trans Y.lin_add.smooth

@[elab_without_expected_type]
theorem sub {g dg} (hg : X.Smooth Y g dg) :
    X.Smooth Y (fun u => f u - g u) (fun u v => df u v - dg u v) :=
  (h.pair hg).trans Y.lin_sub.smooth

end Smooth

end

variable (X Y Z) in
/-- Continuous bilinear map. -/
def Bilin (f : E → F → G) : Prop :=
  ∃ B : X.B →L[ℝ] Y.B →L[ℝ] Z.B, ∀ x y, Z.val (B x y) = f (X.val x) (Y.val y)

namespace Bilin

variable {f : E → F → G} (h : X.Bilin Y Z f)
include h

theorem right {u} (hu : X.Has u) : Y.Lin Z (f u) := by
  obtain ⟨B, hb⟩ := h
  obtain ⟨x, rfl⟩ := hu
  exact ⟨B x, hb x⟩

theorem left {v} (hv : Y.Has v) : X.Lin Z (fun u => f u v) := by
  obtain ⟨B, hb⟩ := h
  obtain ⟨y, rfl⟩ := hv
  exact ⟨B.flip y, fun x => hb x y⟩

theorem smooth : (X.prod Y).Smooth Z (fun z => f z.1 z.2)
    (fun z w => f z.1 w.2 + f w.1 z.2) := by
  obtain ⟨B, hb⟩ := h
  have hB := B.isBoundedBilinearMap
  refine ⟨_, hB.contDiff, fun _ => hb _ _, fun z w => ?_⟩
  rw [hB.fderiv, hB.deriv_apply, map_add]
  exact congrArg₂ _ (hb _ _) (hb _ _)

theorem has {u v} (hu : X.Has u) (hv : Y.Has v) : Z.Has (f u v) :=
  (h.right hu).has hv

theorem con {w : ℋ E} {u} {z : ℋ F} {v} (hu : X.Con w u) (hv : Y.Con z v) :
    Z.Con (f w z) (f u v) := h.smooth.con (hu.pair hv)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {W : Room V}

@[elab_without_expected_type]
theorem pre_right {g : V → F} (hg : W.Lin Y g) : X.Bilin W Z (fun x y => f x (g y)) := by
  obtain ⟨B, hb⟩ := h
  exact ⟨(B.flip.comp hg.clm).flip, fun x y =>
    (hb x (hg.clm y)).trans (congrArg _ (hg.val y))⟩

@[elab_without_expected_type]
theorem post {g : G → V} (hg : Z.Lin W g) : X.Bilin Y W (fun x y => g (f x y)) := by
  obtain ⟨B, hb⟩ := h
  exact ⟨(ContinuousLinearMap.compL ℝ _ _ _ hg.clm).comp B, fun x y =>
    (hg.val (B x y)).trans (congrArg _ (hb x y))⟩

end Bilin

/-! ## Curves -/

/-- `f` is a smooth curve, as seen in the room. -/
def Regular (X : Room E) (f : ℝ → E) : Prop :=
  ∃ u : ℝ → X.B, ContDiff ℝ ∞ u ∧ ∀ z, X.val (u z) = f z

/-- `f` has derivative `d` at `z`, as seen in the room. -/
def Slope (X : Room E) (f : ℝ → E) (d : E) (z : ℝ) : Prop :=
  ∃ (u : ℝ → X.B) (v : X.B), HasDerivAt u v z ∧ (∀ᶠ t in 𝓝 z, X.val (u t) = f t) ∧ X.val v = d

variable {f : ℝ → E} {x y d : E} {z : ℝ} {a : E → F} {da : E → E → F}

theorem regular_line (hx : X.Has x) (hy : X.Has y) :
    X.Regular (fun t => x + t • y) :=
  ⟨fun t => X.pack x + t • X.pack y, by fun_prop,
    fun _ => by rw [map_add, map_smul, hx.val, hy.val]⟩

theorem slope_line (hx : X.Has x) (hy : X.Has y) (z : ℝ) :
    X.Slope (fun t => x + t • y) y z := by
  have h := ((hasDerivAt_id' z).smul_const (X.pack y)).const_add (X.pack x)
  rw [one_smul] at h
  exact ⟨_, _, h, Eventually.of_forall fun _ => by rw [map_add, map_smul, hx.val, hy.val], hy.val⟩

theorem Smooth.regular (ha : X.Smooth Y a da) (hf : X.Regular f) :
    Y.Regular (fun t => a (f t)) := by
  obtain ⟨g, h, e, _⟩ := ha
  obtain ⟨u, k, l⟩ := hf
  exact ⟨_, h.comp k, fun t => (e (u t)).trans (congrArg a (l t))⟩

theorem Smooth.slope (ha : X.Smooth Y a da) (hf : X.Slope f d z) :
    Y.Slope (fun t => a (f t)) (da (f z) d) z := by
  obtain ⟨g, h, e, b⟩ := ha
  obtain ⟨u, v, k, l, m⟩ := hf
  exact ⟨_, _, (h.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt z k,
    l.mono (fun _ q => (e _).trans (congrArg a q)), by rw [b, l.self_of_nhds, m]⟩

theorem Lin.slope (ha : X.Lin Y a) (hf : X.Slope f d z) :
    Y.Slope (fun t => a (f t)) (a d) z :=
  ha.smooth.slope hf

namespace Slope
variable (h : X.Slope f d z)
include h

theorem congr {g d'} (e : f =ᶠ[𝓝 z] g) (k : d = d') : X.Slope g d' z := by
  obtain ⟨_, _, a, b, c⟩ := h
  exact ⟨_, _, a, EventuallyEq.trans b e, c.trans k⟩

theorem has : X.Has d := by obtain ⟨_, _, _, _, e⟩ := h; exact ⟨_, e⟩

theorem pair {g : ℝ → F} {e} (k : Y.Slope g e z) :
    (X.prod Y).Slope (fun t => (f t, g t)) (d, e) z := by
  obtain ⟨_, _, a, b, c⟩ := h
  obtain ⟨_, _, l, m, n⟩ := k
  exact ⟨_, _, HasDerivAt.prodMk a l, (b.and m).mono fun _ q => Prod.ext q.1 q.2, Prod.ext c n⟩

theorem sub {g e} (k : X.Slope g e z) : X.Slope (fun t => f t - g t) (d - e) z :=
  X.lin_sub.slope (h.pair k)

theorem here : X.Has (f z) := by
  obtain ⟨_, _, _, e, _⟩ := h
  exact ⟨_, e.self_of_nhds⟩

theorem pack : HasDerivAt (fun t => X.pack (f t)) (X.pack d) z := by
  obtain ⟨_, _, a, b, rfl⟩ := h
  rw [pack_val]
  apply a.congr_of_eventuallyEq
  filter_upwards [b] with t ht
  rw [← ht, pack_val]

theorem unique {e} (k : X.Slope f e z) : d = e := by
  rw [← h.has.val, h.pack.unique k.pack, k.has.val]

end Slope

theorem Slope.full {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : ℝ → H} {d} (h : (full H).Slope g d z) : HasDerivAt g d z := by
  simpa only [full_pack] using h.pack

theorem Regular.has (h : X.Regular f) (t) : X.Has (f t) := by
  obtain ⟨_, _, e⟩ := h
  exact ⟨_, e t⟩

theorem Regular.con (h : X.Regular f) {t : ℋ ℝ} {r} (ht : Cv t r) : X.Con (f t) (f r) := by
  obtain ⟨_, c, e⟩ := h
  exact X.con_intro (c.continuous.tendsto r |>.comp ht) (Ev.all (e _)) (e _)

theorem Regular.tangent (h : X.Regular f) :
    ∃ g, X.Regular g ∧ ∀ z, X.Slope f (g z) z := by
  obtain ⟨u, c, e⟩ := h
  exact ⟨fun t => X.val (deriv u t), ⟨_, (contDiff_infty_iff_deriv.mp c).2, fun _ => rfl⟩,
    fun z => ⟨_, _, (c.differentiable (by decide) z).hasDerivAt, Eventually.of_forall e, rfl⟩⟩

end Room

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
