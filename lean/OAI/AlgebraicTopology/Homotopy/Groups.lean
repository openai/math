module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Functoriality of homotopy groups

We record that `π_n` is `π₀` of the based cube map space, define its action on pointed
maps, and verify compatibility with products. We then prove the change of base point and
homotopy invariance results we need.
-/

noncomputable section

open scoped ContinuousMap Topology Topology.Homotopy unitInterval

@[expose] public section

variable {N X Y Z ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {x : X} {y : Y} {z : Z}
  {A : ι → Type*} [∀ i, TopologicalSpace (A i)]

/-- Transfer bijectivity from an equivalence by pointwise equality. -/
lemma OAI.AlgebraicTopology.Homotopy.Equiv.bijective_of_eq {α β : Sort*} (e : α ≃ β) {f : α → β}
    (h : ∀ a, e a = f a) : Function.Bijective f := funext h ▸ e.bijective

namespace OAI.AlgebraicTopology.Homotopy.ZerothHomotopy

open _root_.ZerothHomotopy

lemma mk_eq_mk {a b : X} : mk a = mk b ↔ Joined a b := Quotient.eq

/-- Action of a continuous map on path components. -/
def map (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  lift (fun a ↦ mk (f a)) fun _ _ p ↦ sound (p.map f.continuous)

@[simp] lemma map_mk (f : C(X, Y)) (a : X) : map f (mk a) = mk (f a) := rfl

/-- Homotopy equivalences induce bijections of path components. -/
def congr (e : X ≃ₕ Y) : ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by
    obtain ⟨h⟩ := e.left_inv
    cases a with | mk a => exact sound (h.evalAt a)
  right_inv b := by
    obtain ⟨h⟩ := e.right_inv
    cases b with | mk b => exact sound (h.evalAt b)

@[simp] lemma congr_mk (e : X ≃ₕ Y) (a : X) : congr e (mk a) = mk (e a) := rfl

/-- Path components of a product. -/
def pi : ZerothHomotopy (∀ i, A i) ≃ ∀ i, ZerothHomotopy (A i) :=
  Equiv.ofBijective (fun a i ↦ map (.eval i) a) (by
    constructor
    · intro a b h
      cases a; cases b
      exact sound (.pi fun i ↦ (mk_eq_mk.mp (congrFun h i)).some)
    · intro a
      choose f hf using fun i ↦ mk_surjective (a i)
      exact ⟨mk f, funext hf⟩)

@[simp] lemma pi_mk (a : ∀ i, A i) : pi (mk a) = fun i ↦ mk (a i) := rfl

end OAI.AlgebraicTopology.Homotopy.ZerothHomotopy

namespace OAI.AlgebraicTopology.Homotopy.GenLoop

open _root_.GenLoop

lemma continuous_of_uncurry {f : Y → Ω^ N X x}
    (h : Continuous fun p : Y × I^N ↦ f p.1 p.2) : Continuous f :=
  continuous_induced_rng.mpr (ContinuousMap.continuous_of_continuous_uncurry _ h)

lemma homotopic_iff {a b : Ω^ N X x} : Homotopic a b ↔ Joined a b := by
  constructor
  · rintro ⟨H⟩
    exact ⟨{
      toFun t := ⟨H.toContinuousMap.curry t, fun _ hs ↦
        (H.eq_fst t hs).trans (boundary a _ hs)⟩
      continuous_toFun := continuous_of_uncurry H.continuous
      source' := ext _ _ H.apply_zero
      target' := ext _ _ H.apply_one }⟩
  · rintro ⟨p⟩
    exact ⟨{
      toFun t := p t.1 t.2
      map_zero_left := fun s ↦ congrArg (· s) p.source
      map_one_left := fun s ↦ congrArg (· s) p.target
      prop' := fun t s hs ↦ (boundary (p t) s hs).trans (boundary a s hs).symm }⟩

/-- Postcomposition, as a continuous map. -/
def map (f : C(X, Y)) (h : f x = y) : C(Ω^ N X x, Ω^ N Y y) where
  toFun a := ⟨f.comp a.1, fun s hs ↦ (congrArg f (boundary a s hs)).trans h⟩
  continuous_toFun := continuous_of_uncurry (f.continuous.comp continuous_eval)

@[simp] lemma map_apply (f : C(X, Y)) (h : f x = y) (a : Ω^ N X x) (s : I^N) :
    map f h a s = f (a s) := rfl

lemma map_transAt [DecidableEq N] (f : C(X, Y)) (h : f x = y) (i : N) (a b : Ω^ N X x) :
    map f h (transAt i a b) = transAt i (map f h a) (map f h b) :=
  ext _ _ fun _ ↦ by simp only [map_apply, transAt, coe_copy]; split <;> rfl

/-- Loops of a product. -/
def pi {a : ∀ i, A i} : Ω^ N _ a ≃ₜ ∀ i, Ω^ N _ (a i) where
  toFun b i := map (.eval i) rfl b
  continuous_toFun := continuous_pi fun i ↦ (map (.eval i) rfl).continuous
  invFun b := ⟨⟨fun s i ↦ b i s, by fun_prop⟩, fun s hs ↦ funext fun i ↦ boundary (b i) s hs⟩
  continuous_invFun := continuous_of_uncurry (continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_fst).eval continuous_snd)
  left_inv _ := rfl
  right_inv _ := rfl

end OAI.AlgebraicTopology.Homotopy.GenLoop

namespace OAI.AlgebraicTopology.Homotopy.HomotopyGroup

open _root_.HomotopyGroup

/-- The class of a based cube map. -/
def mk (a : Ω^ N X x) : HomotopyGroup N X x := ⟦a⟧

@[elab_as_elim, induction_eliminator, cases_eliminator]
lemma rec {motive : HomotopyGroup N X x → Prop}
    (mk : ∀ a, motive (mk a)) (p : HomotopyGroup N X x) : motive p :=
  Quotient.inductionOn p mk

/-- Identification with path components of the loop space. -/
def zeroth : HomotopyGroup N X x ≃ ZerothHomotopy (Ω^ N X x) :=
  Quotient.congr (Equiv.refl _) fun _ _ ↦ GenLoop.homotopic_iff

@[simp] lemma zeroth_mk (a : Ω^ N X x) : zeroth (mk a) = .mk a := rfl

@[simp] lemma zeroth_symm_mk (a : Ω^ N X x) : zeroth.symm (.mk a) = mk a := rfl

variable [DecidableEq N] [Nonempty N]

@[simp] lemma mk_transAt (i : N) (a b : Ω^ N X x) :
    mk (GenLoop.transAt i a b) = mk b * mk a := mul_spec.symm

/-- Action on homotopy groups. -/
def map (f : C(X, Y)) (h : f x = y) : HomotopyGroup N X x →* HomotopyGroup N Y y :=
  MonoidHom.mk' (zeroth.symm ∘ ZerothHomotopy.map (GenLoop.map f h) ∘ zeroth) (by
    intro a b
    cases a; cases b
    rw [← mk_transAt (Classical.arbitrary N)]
    simp only [Function.comp_apply, zeroth_mk, ZerothHomotopy.map_mk,
      zeroth_symm_mk, GenLoop.map_transAt]
    exact mk_transAt _ _ _)

@[simp] lemma map_mk (f : C(X, Y)) (h : f x = y) (a : Ω^ N X x) :
    map f h (mk a) = mk (GenLoop.map f h a) := rfl

lemma map_id (a : HomotopyGroup N X x) : map (.id _) rfl a = a := by cases a; rfl

lemma map_comp (f : C(X, Y)) (g : C(Y, Z)) (h : f x = y) (h' : g y = z)
    (a : HomotopyGroup N X x) :
    map (g.comp f) ((congrArg g h).trans h') a = map g h' (map f h a) := by cases a; rfl

/-- Homotopy groups of a product. -/
def pi {a : ∀ i, A i} : HomotopyGroup N _ a ≃* ∀ i, HomotopyGroup N _ (a i) :=
  .ofBijective (MonoidHom.pi fun i ↦ map (.eval i) rfl) (by
    apply Equiv.bijective_of_eq (zeroth.trans <| (ZerothHomotopy.congr GenLoop.pi.toHomotopyEquiv).trans <|
      ZerothHomotopy.pi.trans <| Equiv.piCongrRight fun _ ↦ zeroth.symm)
    intro p; cases p; rfl)

@[simp] lemma pi_apply {a : ∀ i, A i} (p : HomotopyGroup N _ a) (i : ι) :
    pi p i = map (.eval i) rfl p := rfl

/-! The fundamental group as `π_ 1`. -/

/-- Class of a loop. -/
def loop (p : Path x x) : π_ 1 X x :=
  pi1MulEquivFundamentalGroup.symm (.fromPath (.mk p))

@[simp] lemma pi1_loop (p : Path x x) :
    pi1MulEquivFundamentalGroup (loop p) = .fromPath (.mk p) :=
  pi1MulEquivFundamentalGroup.apply_symm_apply _

lemma loop_eq_loop {p q : Path x x} : loop p = loop q ↔ p.Homotopic q :=
  pi1MulEquivFundamentalGroup.symm.injective.eq_iff.trans Quotient.eq

@[elab_as_elim]
lemma loop_ind {motive : π_ 1 X x → Prop} (loop : ∀ p, motive (loop p)) (a : π_ 1 X x) :
    motive a := by
  obtain ⟨p, rfl⟩ := pi1MulEquivFundamentalGroup.symm.surjective a
  induction p using Path.Homotopic.Quotient.ind with | mk p => exact loop p

@[simp] lemma loop_refl (x : X) : loop (.refl x) = 1 :=
  map_one pi1MulEquivFundamentalGroup.symm

@[simp] lemma loop_trans (p q : Path x x) : loop (p.trans q) = loop q * loop p :=
  map_mul pi1MulEquivFundamentalGroup.symm (.fromPath (.mk q)) (.fromPath (.mk p))

lemma map_loop (f : C(X, Y)) (h : f x = y) (p : Path x x) :
    map f h (loop p) = loop ((p.map f.continuous).cast h.symm h.symm) := rfl

end OAI.AlgebraicTopology.Homotopy.HomotopyGroup

end

/-!
## Change of base point; homotopy equivalences induce homotopy group isomorphisms

Key fact: in the path space, evaluation induces isomorphisms (at *any* base path),
by adding a collar to the testing cube. So change of base along `p` can be defined as
"lift to path space based at `p`, then evaluate at the other endpoint". Multiplicativity,
and compatibility with maps and homotopies, are automatic.
-/

open Set.Icc

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

@[expose] public section

/-- Evaluation at a fixed point as a continuous map. -/
def OAI.AlgebraicTopology.Homotopy.ContinuousMap.evalPoint (x : X) : C(C(X, Y), Y) := ⟨(· x), by fun_prop⟩

@[simp] lemma OAI.AlgebraicTopology.Homotopy.ContinuousMap.evalPoint_apply (x : X) (f : C(X, Y)) : OAI.AlgebraicTopology.Homotopy.ContinuousMap.evalPoint x f = f x := rfl

end

namespace OAI.AlgebraicTopology.Homotopy.GenLoop.Collar

open _root_.GenLoop

local notation "clip" => Set.projIcc (0 : ℝ) 1 zero_le_one

def stretch (x : I) : ℝ := 3 * x - 1

-- Enlarge the cube by factor three (clamping); deform back.
def push : C(I × I^N, I^N) where
  toFun p i := convexComb (clip (stretch (p.2 i))) (p.2 i) p.1
  continuous_toFun := by unfold stretch convexComb; fun_prop

lemma push_side (s : I) {x : I^N} (hx : x ∈ Cube.boundary N) :
    push (s, x) ∈ Cube.boundary N := by
  obtain ⟨i, hi⟩ := hx
  use i
  have : clip (stretch (x i)) = x i := by
    rcases hi with h | h <;> rw [h]
    · exact Set.projIcc_of_le_left _ (by norm_num [stretch])
    · exact Set.projIcc_of_right_le _ (by norm_num [stretch])
  simpa [push, this, convexComb_eq] using hi

lemma push_one (x : I^N) : push (1, x) = x := funext fun _ ↦ convexComb_one _ _

variable [Fintype N] [Nonempty N]

-- Height in collar; negative in the interior of the middle third.
def height : C(I^N, ℝ) where
  toFun x := Finset.univ.sup' Finset.univ_nonempty fun i ↦ max (-stretch (x i)) (stretch (x i) - 1)
  continuous_toFun := .finset_sup'_apply _ fun i _ ↦ by unfold stretch; fun_prop

lemma outer {x : I^N} (hx : 0 ≤ height x) : push (0, x) ∈ Cube.boundary N := by
  obtain ⟨i, -, hi⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp hx
  use i
  simp only [push, ContinuousMap.coe_mk, convexComb_zero]
  rcases le_max_iff.mp hi with h | h
  · exact .inl (Set.projIcc_of_le_left _ (neg_nonneg.mp h))
  · exact .inr (Set.projIcc_of_right_le _ (sub_nonneg.mp h))

lemma high {x : I^N} (hx : x ∈ Cube.boundary N) : 1 ≤ height x := by
  obtain ⟨i, hi⟩ := hx
  refine (Finset.le_sup'_iff Finset.univ_nonempty).mpr ⟨i, Finset.mem_univ _, ?_⟩
  rcases hi with h | h <;> norm_num [h, stretch]

variable (t : I) (p : C(I, X))

-- The time argument paired with push. Starts by freezing at t in the middle third.
def time : C(I × (I^N) × I, I) where
  toFun v := convexComb t v.2.2 (max (clip (height v.2.1)) v.1)
  continuous_toFun := by unfold convexComb; fun_prop

lemma time_inner {x : I^N} (hx : height x ≤ 0) (u : I) : time t (0, x, u) = t := by
  have h : clip (height x) = 0 := Set.projIcc_of_le_left _ hx
  simp [time, h]

lemma time_side (s : I) {x : I^N} (hx : x ∈ Cube.boundary N) (u : I) :
    time t (s, x, u) = u := by
  have h : clip (height x) = 1 := Set.projIcc_of_right_le _ (high hx)
  simp [time, h, max_eq_left (show s ≤ 1 from le_top)]

lemma time_one (x : I^N) (u : I) : time t (1, x, u) = u := by
  simp [time, max_eq_right (show clip (height x) ≤ 1 from le_top)]

-- Lift a based test map to one based at the path itself.
def lift₀ : C(((Ω^ N X (p t)) × I^N) × I, X) where
  toFun v := if height v.1.2 ≤ 0 then v.1.1 (push (0, v.1.2)) else p (time t (0, v.1.2, v.2))
  continuous_toFun := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
    intro v hv
    rw [time_inner _ hv.le, boundary _ _ (outer hv.ge)]

def lift : C(Ω^ N X (p t), Ω^ N C(I, X) p) where
  toFun a := ⟨(lift₀ t p).curry.curry a, by
    intro x hx
    ext u
    change lift₀ t p ((a, x), u) = p u
    simp only [lift₀, ContinuousMap.coe_mk]
    rw [ite_eq_right (not_le.mpr (zero_lt_one.trans_le (high hx))), time_side _ _ hx]⟩
  continuous_toFun := continuous_induced_rng.mpr (lift₀ t p).curry.curry.continuous

lemma lift_t (a : Ω^ N X (p t)) (x : I^N) : lift t p a x t = a (push (0, x)) := by
  change lift₀ t p ((a, x), t) = _
  simp only [lift₀, ContinuousMap.coe_mk]
  split
  · rfl
  · rename_i h
    rw [boundary _ _ (outer (le_of_not_ge h))]
    exact congrArg p (convexComb_eq _ _)

lemma lift_eval (a : Ω^ N C(I, X) p) (x : I^N) (u : I) :
    lift t p (map (ContinuousMap.evalPoint t) rfl a) x u = a (push (0, x)) (time t (0, x, u)) := by
  change lift₀ t p ((_, x), u) = _
  simp only [lift₀, ContinuousMap.coe_mk]
  split
  · rename_i h
    rw [time_inner _ h]
    rfl
  · rename_i h
    rw [boundary _ _ (outer (le_of_not_ge h))]

-- Evaluation of histories and 'lift' are homotopy inverses. To see the more
-- interesting composite, start with a history (a map from cube × time) and
-- precompose with (push, time). This deforms it to lift(evaluation(history)).
def equiv : Ω^ N C(I, X) p ≃ₕ Ω^ N X (p t) where
  toFun := map (ContinuousMap.evalPoint t) rfl
  invFun := lift t p
  left_inv := by
    let H : C(((I × (Ω^ N C(I, X) p)) × I^N) × I, X) :=
      ⟨fun v ↦ v.1.1.2 (push (v.1.1.1, v.1.2)) (time t (v.1.1.1, v.1.2, v.2)), by fun_prop⟩
    refine ⟨{
      toFun a := ⟨H.curry.curry a, fun x hx ↦ ContinuousMap.ext fun u ↦ ?_⟩
      continuous_toFun := continuous_induced_rng.mpr H.curry.curry.continuous
      map_zero_left a := ext _ _ fun x ↦ ContinuousMap.ext fun u ↦ (lift_eval _ _ _ _ _).symm
      map_one_left a := ext _ _ fun x ↦ ContinuousMap.ext fun u ↦ ?_ }⟩
    · change a.2 (push (a.1, x)) (time t (a.1, x, u)) = _
      rw [time_side _ _ hx, boundary _ _ (push_side _ hx)]
    · change a (push (1, x)) (time t (1, x, u)) = a x u
      rw [push_one, time_one]
  right_inv := ⟨{
    toFun a := ⟨⟨fun x ↦ a.2 (push (a.1, x)), by fun_prop⟩,
      fun _ hx ↦ boundary _ _ (push_side _ hx)⟩
    continuous_toFun := by
      apply continuous_of_uncurry
      change Continuous fun v : (I × Ω^ N X (p t)) × I^N ↦
        v.1.2 (push (v.1.1, v.2))
      fun_prop
    map_zero_left _ := ext _ _ fun _ ↦ (lift_t _ _ _ _).symm
    map_one_left a := ext _ _ fun x ↦ congrArg a (push_one x) }⟩

end OAI.AlgebraicTopology.Homotopy.GenLoop.Collar

@[expose] public section

namespace OAI.AlgebraicTopology.Homotopy.HomotopyGroup

open _root_.HomotopyGroup

variable [DecidableEq N] [Nonempty N] [Finite N] {x x' : X}

lemma bijective_map_eval (t : I) (p : C(I, X)) (h : p t = x) :
    Function.Bijective (map (N := N) (ContinuousMap.evalPoint t) (x := p) h) := by
  subst x
  let := Fintype.ofFinite N
  exact (zeroth.trans ((ZerothHomotopy.congr (GenLoop.Collar.equiv t p)).trans
    zeroth.symm)).bijective

/-- Change of base point along a path. -/
def change (p : Path x x') : HomotopyGroup N X x ≃* HomotopyGroup N X x' :=
  (MulEquiv.ofBijective _ (bijective_map_eval 0 p.toContinuousMap p.source)).symm.trans
    (.ofBijective _ (bijective_map_eval 1 p.toContinuousMap p.target))

lemma change_eval (p : Path x x') (a : HomotopyGroup N C(I, X) p.toContinuousMap) :
    change p (map (ContinuousMap.evalPoint 0) p.source a) = map (ContinuousMap.evalPoint 1) p.target a := by
  let g := MulEquiv.ofBijective _ (bijective_map_eval (N := N) 0 _ p.source)
  exact congrArg (map (ContinuousMap.evalPoint 1) p.target) (g.symm_apply_apply a)

omit [Finite N] in
lemma map_map {Z : Type*} [TopologicalSpace Z] {y : Y} {z : Z}
    (f : C(X, Y)) (hf : f x = y) (g : C(Y, Z)) (hg : g y = z)
    (k : C(X, Z)) (hk : k x = z) (h : ∀ a, g (f a) = k a) (a : HomotopyGroup N X x) :
    map g hg (map f hf a) = map k hk a := by
  obtain rfl : g.comp f = k := ContinuousMap.ext h
  exact (map_comp _ _ hf hg _).symm

/-- Track the base point during a homotopy. -/
lemma change_homotopy {f g : C(X, Y)} (H : f.Homotopy g) (a : HomotopyGroup N X x) :
    change (H.evalAt x) (map f rfl a) = map g rfl a := by
  let p := H.evalAt x
  let k : C(X, C(I, Y)) :=
    ContinuousMap.curry ⟨fun v ↦ H (v.2, v.1), by fun_prop⟩
  have hk : k x = p.toContinuousMap := rfl
  erw [← map_map k hk (ContinuousMap.evalPoint 0) p.source f rfl H.apply_zero,
    change_eval, map_map _ _ _ _ g rfl H.apply_one]

lemma map_change (f : C(X, Y)) (p : Path x x') (a : HomotopyGroup N X x) :
    map f rfl (change p a) = change (p.map f.continuous) (map f rfl a) := by
  obtain ⟨b, rfl⟩ := (bijective_map_eval 0 p.toContinuousMap p.source).2 a
  rw [change_eval]
  let k : C(C(I, X), C(I, Y)) := ⟨f.comp, f.continuous_postcomp⟩
  cases b with | mk c => exact (change_eval (p.map f.continuous) (map k rfl (mk c))).symm

private lemma bijective_comp (e : X ≃ₕ Y) (x : X) :
    Function.Bijective (map e.invFun rfl ∘ map (N := N) (x := x) e.toFun rfl) := by
  obtain ⟨H⟩ := e.left_inv
  apply Equiv.bijective_of_eq (change (N := N) (H.evalAt x)).symm.toEquiv
  intro a
  apply (change (H.evalAt x)).injective
  change change _ ((change _).symm a) = _
  erw [MulEquiv.apply_symm_apply, Function.comp_apply, ← map_comp]
  exact ((change_homotopy (x := x) H a).trans (map_id (x := x) a)).symm

lemma bijective_map (e : X ≃ₕ Y) (x : X) :
    Function.Bijective (map (N := N) (x := x) e.toFun rfl) := by
  have h := bijective_comp (N := N) e x
  refine ⟨h.1.of_comp, fun a ↦ ?_⟩
  obtain ⟨b, hb⟩ := h.2 (map e.invFun rfl a)
  exact ⟨b, (bijective_comp e.symm (e x)).1.of_comp hb⟩

/-- Homotopy equivalences induce isomorphisms. -/
def congr (e : X ≃ₕ Y) (x : X) : HomotopyGroup N X x ≃* HomotopyGroup N Y (e x) :=
  .ofBijective _ (bijective_map e x)

@[simp] lemma congr_apply (e : X ≃ₕ Y) (a : HomotopyGroup N X x) :
    congr e x a = map e.toFun rfl a := rfl

end OAI.AlgebraicTopology.Homotopy.HomotopyGroup
