module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMatrix

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI

/-!
# Spaces and costs for rapid-data operators

This is the language of the tiles proof,
generically on an HScale.

* Bundle smooth data (`Rapid`, the intersection of all levels).
  Give them the norm at level zero, convenient for seam measurements.
* `Fee` on rapid-data operators: level preservation estimate with
  fixed power cost at every fixed level. Implies band preservation
  (`FreqCap`).
* Row clipping lemma (`cropped_spec`): on a suitable high-frequency HScale, we
  can produce genuine rapid-data operators of this kind even when we
  only have estimates for all *fixed* levels.
* Also conversion and negligible-error APIs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section

open scoped Price

section
variable {E : Type} [AddCommGroup E] [Module ℂ E]

/-- Smooth data, norm at level zero. -/
def Rapid (S : HScale E) := ↥S.fastModule

namespace Rapid

variable {S : HScale E}

instance : AddCommGroup (Rapid S) := inferInstanceAs (AddCommGroup ↥S.fastModule)
instance : Module ℂ (Rapid S) := inferInstanceAs (Module ℂ ↥S.fastModule)

def mk (x : E) (h : S.Fast x) : Rapid S := ⟨x, h⟩

def raw (x : Rapid S) : E := x.1

lemma fast (x : Rapid S) : S.Fast x.raw := x.2
lemma has (x : Rapid S) (l : ℝ) : S.Has l x.raw := x.fast l

@[ext] lemma ext {x y : Rapid S} (h : x.raw = y.raw) : x = y := Subtype.ext h

def atLevel (l : ℝ) : Rapid S →ₗ[ℂ] S.Space l where
  toFun x := ⟨_, x.has l⟩
  map_add' _ _ := HScale.Space.ext rfl
  map_smul' _ _ := HScale.Space.ext rfl

instance : NormedAddCommGroup (Rapid S) :=
  NormedAddCommGroup.induced _ _ (atLevel 0)
    (fun _ _ h => ext (congrArg HScale.Space.val h))

instance : NormedSpace ℂ (Rapid S) :=
  NormedSpace.induced ℂ _ _ (atLevel 0)

-- Direct alias for frequent linear maps.

instance : Module ℝ (Rapid S) := inferInstance

variable (x y : Rapid S)

lemma raw_sub : (x-y).raw = x.raw - y.raw := rfl
lemma norm_def : ‖x‖ = S.norm 0 x.raw := rfl

def size (l : ℝ) (x : Rapid S) := S.norm l x.raw

lemma size_nonneg (l) : 0 ≤ x.size l := S.norm_nonneg _ _

section Pi
variable {ι : Type} [Finite ι]

def part (i : ι) : Rapid (S.pi ι) →ₗ[ℝ] Rapid S where
  toFun x := mk (x.raw i) (fun l => (x.has l).eval i)
  map_add' _ _ := ext rfl
  map_smul' _ _ := ext rfl

def collect : (ι → Rapid S) →ₗ[ℝ] Rapid (S.pi ι) where
  toFun xs := mk (fun i => (xs i).raw) (fun l =>
    HScale.pi_has_finite.mpr (fun i => (xs i).has l))
  map_add' _ _ := ext rfl
  map_smul' _ _ := ext rfl

lemma raw_part (i : ι) (v : Rapid (S.pi ι)) : (part i v).raw = v.raw i := rfl
lemma part_collect (i : ι) (v : ι → Rapid S) : part i (collect v) = v i := rfl

lemma parts_ext {x y : Rapid (S.pi ι)} (h : ∀ i, part i x = part i y) : x = y :=
  ext (funext fun i => congrArg raw (h i))

lemma size_part_le (i : ι) (v : Rapid (S.pi ι)) (l) : (part i v).size l ≤ v.size l :=
  ((v.has l).bd.eval i).norm_le

end Pi

lemma size_pi_sq {ι : Type} [Fintype ι] (v : Rapid (S.pi ι)) (l : ℝ) :
    v.size l ^ 2 = ∑ i, (part i v).size l ^ 2 :=
  ((v.has l).pi_norm_sq).trans (tsum_fintype _)

lemma size_pi {ι : Type} [Fintype ι] (v : Rapid (S.pi ι)) (l : ℝ) :
    v.size l ≤ ∑ i, (part i v).size l := by
  refine (sq_le_sq₀ (v.size_nonneg l)
    (Finset.sum_nonneg fun i _ => size_nonneg (part i v) l)).mp ?_
  rw [size_pi_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => size_nonneg _ _)

/-- Lift a formula on coefficients to a linear map on rapid spaces if possible. -/
@[no_expose] def lift (S : HScale E) {F : Type} [AddCommGroup F] [Module ℂ F]
    (T : HScale F) (f : E → F) : Rapid S →ₗ[ℝ] Rapid T :=
  Classical.epsilon (fun L => ∀ x, (L x).raw = f x.raw)

lemma lift_spec {F : Type} [AddCommGroup F] [Module ℂ F] {T : HScale F}
    {f : E → F} {l r C : ℝ} (h : S.Op l T r f C)
    (fast : ∀ x, S.Fast x → T.Fast (f x)) :
    ∀ x, (lift S T f x).raw = f x.raw := by
  apply Classical.epsilon_spec (p := fun L : Rapid S →ₗ[ℝ] Rapid T =>
    ∀ x, (L x).raw = f x.raw)
  exact ⟨{
    toFun := fun x => mk _ (fast x.raw x.fast)
    map_add' := fun x y => ext (h.add (x.has _) (y.has _))
    map_smul' := fun c x => ext (h.smul (c : ℂ) (x.has _))
  }, fun _ => rfl⟩

end Rapid
end

/-! ## Negligible differences

Two flavors in parallel:
* `Blur` for normed spaces, including Rapid (level zero);
* `Fuzzy` on raw coefficient data, using a given Sobolev level.

We use distinct names (even when equivalent as in `Port.raw_blur`)
for clarity and dot notation.
-/

variable {k : Scale}
local notation "K[" x "]" => (k.val ^ (x : ℝ))

def Blur {E : ℋ (Type)} [∀ [Cur], SeminormedAddCommGroup E]
    (k : Scale) (x y : ℋ E) :=
  k.Negl (x - y)

namespace Blur
variable {E : ℋ (Type)} [∀ [Cur], SeminormedAddCommGroup E] {u v w z : ℋ E}

lemma of_ev (h : Ev (u = v)) : Blur k u v :=
  Scale.Negl.zero.congr (h.mono fun h => (sub_eq_zero.mpr h).symm)

lemma symm (h : Blur k u v) : Blur k v u :=
  (Scale.Negl.neg h).congr (Ev.all (neg_sub ..))

lemma trans (h : Blur k u v) (g : Blur k v w) : Blur k u w :=
  (Scale.Negl.add h g).congr (Ev.all (sub_add_sub_cancel ..))

lemma add (h : Blur k u v) (g : Blur k w z) : Blur k (u + w) (v + z) :=
  (Scale.Negl.add h g).congr (Ev.all (sub_add_sub_comm ..))

lemma sub (h : Blur k u v) (g : Blur k w z) : Blur k (u - w) (v - z) :=
  (Scale.Negl.sub h g).congr (Ev.all (sub_sub_sub_comm ..))

lemma bd {a : ℝ} (h : Blur k u v) (g : k.Bd a v) : k.Bd a u :=
  ((h a).add g).congr (Ev.all (sub_add_cancel ..))

lemma negl (h : Blur k u v) (g : k.Negl v) : k.Negl u :=
  fun a => h.bd (g a)

end Blur

section

variable {E F : ℋ (Type)} [∀ [Cur], AddCommGroup E] [∀ [Cur], Module ℂ E]
  [∀ [Cur], AddCommGroup F] [∀ [Cur], Module ℂ F]
  {S : ℋ (HScale E)} {T : ℋ (HScale F)}

section
variable {x y z w : ℋ E} {c l r : ℝ}

lemma bd_congr (h : k.BdH S l c x) (e : Ev (x = y)) : k.BdH S l c y :=
  h.control.congr e

lemma negl_congr (h : k.NeglH S l x) (e : Ev (x = y)) : k.NeglH S l y :=
  fun b => bd_congr (h b) e

lemma modt_has (h : k.ModtH S l x) : Ev (S.Has l x) :=
  h.elim fun _ h => h.has

lemma modt_map (h : k.ModtH S l x) {f : ℋ (E → F)}
    (op : k.g.Op S l T r f K[c]) : k.ModtH T r (f x) := by
  obtain ⟨_, h⟩ := h
  exact (op.control_pow h).modt

/-- Equal modulo negligible level errors. -/
def Fuzzy (k : Scale) (S : ℋ (HScale E)) (l : ℝ) (x y : ℋ E) :=
  k.NeglH S l (x - y)

namespace Fuzzy

lemma of_ev (h : Ev (x = y)) : Fuzzy k S l x y :=
  negl_congr .zero (h.mono fun h => (sub_eq_zero.mpr h).symm)

lemma refl : Fuzzy k S l x x := of_ev (Ev.all rfl)

lemma symm (h : Fuzzy k S l x y) : Fuzzy k S l y x :=
  negl_congr (Scale.NeglH.neg h) (Ev.all (neg_sub ..))

lemma trans (h : Fuzzy k S l x y) (g : Fuzzy k S l y z) : Fuzzy k S l x z :=
  negl_congr (Scale.NeglH.add h g) (Ev.all (sub_add_sub_cancel ..))

lemma sub (h : Fuzzy k S l x y) (g : Fuzzy k S l z w) :
    Fuzzy k S l (x-z) (y-w) :=
  negl_congr (Scale.NeglH.sub h g) (Ev.all (sub_sub_sub_comm ..))

lemma bd (h : Fuzzy k S l x y) (g : k.BdH S l c y) : k.BdH S l c x :=
  bd_congr ((h c).add g) (Ev.all (sub_add_cancel ..))

lemma modt (h : Fuzzy k S l x y) (g : k.ModtH S l y) : k.ModtH S l x :=
  g.imp (fun _ => h.bd)

lemma negl (h : Fuzzy k S l x y) (g : k.NeglH S l y) : k.NeglH S l x :=
  fun c => h.bd (g c)

lemma map (h : Fuzzy k S l x y) (hx : Ev (S.Has l x)) {f : ℋ (E → F)}
    (op : k.g.Op S l T r f K[c]) : Fuzzy k T r (f x) (f y) := by
  apply negl_congr (Scale.NeglH.map h op)
  obtain ⟨_, -, op⟩ := op
  evt [hx, (h 0).has, op] with hx hs op
  have hy := hx.sub hs
  rw [sub_sub_cancel] at hy
  exact op.sub hx hy

end Fuzzy

end

/-! ## Operations respecting all shifted levels -/
section

/-- Cost at level l, in powers. -/
def Sized (k : Scale) (l a : ℝ) (x : ℋ (Rapid S)) :=
  k.BdH S l a x.raw

/-- Power cost on rapid data: the map increases power
by at most a, at every fixed level. -/
def Fee (k : Scale) (a : ℝ) (L : ℋ (Rapid S →ₗ[ℝ] Rapid T)) :=
  ∀ (l b : ℝ) (x : ℋ (Rapid S)), Sized k l b x → Sized k l (a+b) (L x)

variable {l a b : ℝ} {x y : ℋ (Rapid S)}

namespace Sized

lemma mono (h : Sized k l a x) (le : a ≤ b) : Sized k l b x := Scale.BdH.mono h le

lemma add (hx : Sized k l a x) (hy : Sized k l a y) : Sized k l a (x+y) := Scale.BdH.add hx hy

lemma sub (hx : Sized k l a x) (hy : Sized k l a y) : Sized k l a (x-y) := Scale.BdH.sub hx hy

lemma size (h : Sized k l a x) : k.Bd a (x.size l) := Scale.BdH.norm h

lemma bound {r : ℋ ℝ} (hr : k.Bd a r) (h : Ev (x.size l ≤ r)) : Sized k l a x :=
  Scale.BdH.of_bd (h.mono fun g => (x.has l).bd.mono g) hr

lemma iff_size : Sized k l a x ↔ k.Bd a (x.size l) :=
  ⟨size, fun h => bound h (.all le_rfl)⟩

lemma congr (h : Sized k l a x) (he : Ev (x = y)) : Sized k l a y :=
  iff_size.mpr (h.size.congr (he.mono fun g => congrArg _ g))

lemma zero_level : Sized k 0 a x ↔ k.Bd a x :=
  iff_size.trans (show k.Bd _ ‖x‖ ↔ _ from ⟨Scale.Bd.of_norm, Scale.Bd.norm⟩)

lemma pi {ι : Type} [Fintype ι] {v : ℋ (Rapid (S.pi ι))} :
    Sized k l a v ↔ ∀ i, Sized k l a (Rapid.part i v) := by
  constructor
  · intro h i
    exact bound h.size (Ev.all (Rapid.size_part_le ..))
  intro h
  refine bound ?_ (Ev.all (Rapid.size_pi ..))
  exact Scale.Bd.sum _ (fun i _ => (h i).size)

end Sized

namespace Fee

variable {L : ℋ (Rapid S →ₗ[ℝ] Rapid T)}

lemma mono (h : Fee k a L) (le : a ≤ b) : Fee k b L :=
  fun l _ x hx => (h l _ x hx).mono (by gcongr)

lemma congr (h : Fee k a L) {Q : ℋ (Rapid S →ₗ[ℝ] Rapid T)}
    (eqn : ∀ x : ℋ (Rapid S), Ev (L x = Q x)) : Fee k a Q :=
  fun l _ x hx => (h l _ x hx).congr (eqn x)

/-- Zero-cost level-preserving maps. -/
lemma contraction
    (h : ∀ (l : ℝ) (x : ℋ (Rapid S)), Ev ((L x).size l ≤ x.size l)) :
    Fee k 0 L := by
  intro l _ x hx
  rw [zero_add]
  exact Sized.bound hx.size (h l x)

lemma comp {G : ℋ (Type)} [∀ [Cur], AddCommGroup G] [∀ [Cur], Module ℂ G]
    {U : ℋ (HScale G)} {A : ℋ (Rapid T →ₗ[ℝ] Rapid U)}
    (h : Fee k a A) (g : Fee k b L) : Fee k (a+b) (A.comp L) := by
  intro l c x hx
  rw [add_assoc]
  exact h l (b+c) (L x) (g l c x hx)

lemma identity : Fee (S := S) k 0 LinearMap.id :=
  contraction (fun _ _ => Ev.all le_rfl)

lemma sub {Q : ℋ (Rapid S →ₗ[ℝ] Rapid T)} (h : Fee k a L) (g : Fee k a Q) :
    Fee k a (L-Q) :=
  fun l b x hx => (h l b x hx).sub (g l b x hx)

lemma bd (h : Fee k a L) (hx : k.Bd b x) : k.Bd (a+b) (L x) :=
  Sized.zero_level.mp (h 0 _ x (Sized.zero_level.mpr hx))

lemma modt (h : Fee k a L) (hx : k.Modt x) : k.Modt (L x) := by
  obtain ⟨_, b⟩ := hx
  exact (h.bd b).modt

lemma negl (h : Fee k a L) (hx : k.Negl x) : k.Negl (L x) :=
  fun b => (h.bd (hx (b-a))).mono (by linarith only)

lemma close (h : Fee k a L) (hc : Blur k x y) : Blur k (L x) (L y) :=
  (h.negl hc).congr (Ev.all (map_sub L _ _))

lemma of_op {f : ℋ (E → F)}
    (h : ∀ l : ℝ, k.g.Op S l T l f (k.val ^ a))
    (eqn : ∀ x : ℋ (Rapid S), Ev ((L x).raw = f x.raw)) : Fee k a L := by
  intro l b x hx
  exact ((h l).control_pow hx).control.congr ((eqn x).mono Eq.symm)

end Fee

end

section
variable {ι : Type} [Fintype ι] {x y : ℋ (Rapid (S.pi ι))}

lemma part_fee (e : ι) : Fee k 0 (Rapid.part (S := S) e) :=
  Fee.contraction (fun _ _ => Ev.all (Rapid.size_part_le ..))

lemma negl_parts :
    k.Negl x ↔ ∀ i, k.Negl (Rapid.part i x) := by
  simp only [Scale.Negl, ← Sized.zero_level, Sized.pi]
  exact forall_comm

lemma modt_part (h : k.Modt x) (i : ι) : k.Modt (Rapid.part i x) :=
  (part_fee i).modt h

lemma blur_parts :
    Blur k x y ↔ ∀ i, Blur k (Rapid.part i x) (Rapid.part i y) := by
  unfold Blur
  rw [negl_parts]
  simp only [map_sub]

end
end

/-! ## Frequency caps -/

namespace Rapid

variable {E : Type} [AddCommGroup E] [Module ℂ E] {S : HScale E}

def Upper (x : Rapid S) (r : ℝ) := ∀ i, S.read x.raw i ≠ 0 → S.w i ≤ r
def Lower (x : Rapid S) (r : ℝ) := ∀ i, S.read x.raw i ≠ 0 → r ≤ S.w i

end Rapid

section

variable {E F : ℋ (Type)} [∀ [Cur], AddCommGroup E] [∀ [Cur], Module ℂ E]
  [∀ [Cur], AddCommGroup F] [∀ [Cur], Module ℂ F]
  {S : ℋ (HScale E)} {T : ℋ (HScale F)}

/-- Band with exponent r: cost bounds on all fixed natural
levels n, anchored at a single intercept a. -/
def FreqCap (k : Scale) (r : ℝ) (x : ℋ (Rapid S)) :=
  ∃ a : ℝ, ∀ n : ℕ, Sized k n (a + n * r) x

variable {x : ℋ (Rapid S)} {L : ℋ (Rapid S →ₗ[ℝ] Rapid T)}
  {a l m r r' : ℝ}

lemma Sized.shift (h : Sized k l a x)
    (g : Ev ((x.Upper (k.val ^ r) ∧ l ≤ m) ∨ (x.Lower (k.val ^ r) ∧ m ≤ l))) :
    Sized k m (a + (m-l)*r) x := by
  rw [add_comm]
  refine bound ((k.pow_mag _).bd.mul h.size) ?_
  evt [g]
  apply HScale.Bd.norm_le
  refine ⟨(x.has l).bd.toSq.dom_weight S.one_le
    (Real.rpow_nonneg k.pos.le _) (fun i => ?_), (x.has m).ok⟩
  by_cases hi : S.read x.raw i = 0
  · simp [hi]
  rcases g with ⟨g, le⟩ | ⟨g, le⟩ <;>
    price +logs only [le, g i hi, S.one_le i, k.pos]

lemma Sized.upper (h : Sized k l a x) (u : Ev (x.Upper (k.val ^ r))) (lm : l ≤ m) :
    Sized k m (a + (m-l)*r) x := h.shift (u.mono fun g => .inl ⟨g, lm⟩)

lemma Fee.cap (h : Fee k a L) (c : FreqCap k r x) :
    FreqCap k r (L x) := by
  obtain ⟨b, w⟩ := c
  exact ⟨a+b, fun n => (h _ _ x (w n)).mono (by price)⟩

namespace FreqCap

lemma upper (h : k.Modt x) (u : Ev (x.Upper (k.val ^ r))) : FreqCap k r x := by
  obtain ⟨b, h⟩ := h
  refine ⟨b, fun n => ?_⟩
  simpa only [sub_zero] using
    (Sized.zero_level.mpr h).upper u (Nat.cast_nonneg n)

lemma modt (h : FreqCap k r x) : k.Modt x := by
  obtain ⟨a, h⟩ := h
  specialize h 0
  rw [Nat.cast_zero, Sized.zero_level] at h
  exact h.modt

lemma negl (h : FreqCap k r x) (u : Ev (x.Lower (k.val ^ r'))) (lt : r < r') :
    k.Negl x := by
  obtain ⟨a, h⟩ := h
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt ((a-b)/(r'-r))
  rw [div_lt_iff₀ (by price : 0 < r'-r)] at hn
  have e := (h n).shift (u.mono fun g => .inr ⟨g, Nat.cast_nonneg n⟩)
  exact (Sized.zero_level.mp e).mono (by price only [hn])

end FreqCap
end

/-! ## Ports

We have to cross between different frequency weights (with and without
a large offset); for level-zero estimates we want free conversion.
-/

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] {S T : HScale E}

/-- Common regularity spaces, same level-zero norm. -/
structure Port (S T : HScale E) : Prop where
  has : S.Has = T.Has
  norm : S.norm 0 = T.norm 0

namespace Port

lemma refl (S : HScale E) : Port S S := ⟨rfl, rfl⟩

lemma symm (h : Port S T) : Port T S := ⟨h.has.symm, h.norm.symm⟩

lemma rapid (h : Port S T) (x : Rapid S) (l) : T.Has l x.raw := h.has ▸ x.has l

lemma lb (h : Port S T) {x} {c} (hx : S.Bd 0 x c) : T.Bd 0 x c := by
  have hr : T.Has 0 x := h.has ▸ hx.has
  exact hr.bd.mono (by rw [← h.norm]; exact hx.norm_le)

lemma push {F : Type} [AddCommGroup F] [Module ℂ F] {U V : HScale F}
    (h : Port S T) (g : Port U V) {f c} (op : S.Op 0 U 0 f c) :
    T.Op 0 V 0 f c where
  add hx hy := op.add (h.has.symm ▸ hx) (h.has.symm ▸ hy)
  smul z _ hx := op.smul z (h.has.symm ▸ hx)
  bd hx := g.lb (op.bd (h.symm.lb hx))

end Port

end

namespace Port

variable {b : ℝ} {E : ℋ (Type)}
  [∀ [Cur], AddCommGroup E] [∀ [Cur], Module ℂ E] {S T : ℋ (HScale E)}

variable (h : ℋ (Port S T))

include h

lemma bdH {u : ℋ E} (hu : k.BdH S 0 b u) : k.BdH T 0 b u :=
  ⟨hu.1.mono (fun g => h.has ▸ g), hu.2.congr (Ev.all (congrFun h.norm _))⟩

lemma raw_bd {x : ℋ (Rapid S)} : k.Bd b x ↔ k.BdH T 0 b x.raw :=
  Sized.zero_level.symm.trans ⟨bdH h, bdH h.symm⟩

lemma raw_modt {x : ℋ (Rapid S)} : k.Modt x ↔ k.ModtH T 0 x.raw :=
  exists_congr fun _ => raw_bd h

lemma raw_negl {x : ℋ (Rapid S)} : k.Negl x ↔ k.NeglH T 0 x.raw :=
  forall_congr' fun _ => raw_bd h

lemma raw_blur {x y : ℋ (Rapid S)} : Blur k x y ↔ Fuzzy k T 0 x.raw y.raw :=
  raw_negl h

variable {x y : ℋ E}

lemma modtH (hx : k.ModtH S 0 x) : k.ModtH T 0 x :=
  hx.imp (fun _ => bdH h)

lemma neglH (hx : k.NeglH S 0 x) : k.NeglH T 0 x :=
  fun c => bdH h (hx c)

lemma fuzzy (g : Fuzzy k S 0 x y) : Fuzzy k T 0 x y :=
  neglH h g

end Port

/-! ## Row clipping

Assume a full coefficient scale with polynomial sparsity (a square-summable
negative power of frequency). Frequencies all at least the large parameter k.

Modify an order zero operator: for each output row of frequency λ, exclude the input
frequencies ≤ √λ. This ensures genuine rapid-sequence preservation (just the level zero
bound suffices for that). For a family with all fixed level bounds of fixed cost,
it's a negligible change (since frequencies are all large): on the excluded contribution,
go up m levels at a cost (√λ)^m, down at a gain λ^m.
-/

section
variable {X : Type} [AddCommGroup X] [Module ℂ X]

private def crop (S : HScale X) (f : X → X) (x : X) :=
  S.write (fun i => S.read (f (S.tail (S.w i ^ (1/2:ℝ)) x)) i)

/-- Lift by clipping (`crop`) then taking `Rapid.lift`. -/
@[no_expose] def cropped (S : HScale X) (f : X → X) : Rapid S →ₗ[ℝ] Rapid S :=
  Rapid.lift S S (crop S f)

variable {S : HScale X} [S.Solid] {p q ρ d C : ℝ} {f : X → X}

/-- Estimation one row at a time; spend ρ powers for square summation. -/
private lemma rows {r : ℝ} (s : HScale.Sq S.w (-ρ) 1 d) (hc : 0 ≤ C)
    (h : ∀ i, ∃ g, S.Op p S r g (C * S.w i ^ (r-q-ρ)) ∧
      ∀ x, S.Has p x → S.read (f x) i = S.read (g x) i) :
    S.Op p S q f (C*d) where
  add hx hy := S.read_injective (funext fun i => by
    obtain ⟨_, op, e⟩ := h i
    rw [e _ (hx.add hy), op.add hx hy, S.read_add, S.read_add, Pi.add_apply,
      Pi.add_apply, e _ hx, e _ hy])
  smul z x hx := S.read_injective (funext fun i => by
    obtain ⟨_, op, e⟩ := h i
    rw [e _ (hx.smul z), op.smul z hx, S.read_smul, S.read_smul, Pi.smul_apply,
      Pi.smul_apply, e _ hx])
  bd {x a} hx := by
    rw [mul_right_comm, S.solid_bd]
    refine s.dom_weight S.one_le (mul_nonneg hc hx.nonneg) (fun i => ?_)
    obtain ⟨_, op, e⟩ := h i
    rw [e _ hx.has, Pi.one_apply, norm_one]
    price +logs only [(op.bd hx).coord i, S.one_le i, hc, hx.nonneg]

private lemma crop_fast (s : HScale.Sq S.w (-ρ) 1 d) (h : S.Op 0 S 0 f C)
    (x) (hx : S.Fast x) : S.Fast (crop S f x) := by
  intro l
  have op : S.Op (2*(|l|+|ρ|)) S l (crop S f) (C*d) := by
    refine rows (r := 0) s h.nonneg (fun i => ?_)
    have t : 0 < S.w i ^ (1/2:ℝ) := by price +logs only [S.one_le i]
    refine ⟨_, (h.comp (S.solid_op_tail_down t (by price))).mono ?_, ?_⟩
    · price +logs only [S.one_le i, h.nonneg]
    exact fun _ _ => congrFun (S.read_write _) i
  exact op.has (hx _)

/-- Gain using cost C at a higher level q. -/
private lemma crop_diff {v C' : ℝ} (s : HScale.Sq S.w (-ρ) 1 d)
    (v1 : 1 ≤ v) (w : ∀ i, v ≤ S.w i)
    (h : S.Op p S p f C') (hq : p+2*|ρ| ≤ q) (g : S.Op q S q f C) :
    S.Op p S p (f - crop S f) (C*v^((p-q)/2 + ρ)*d) := by
  refine rows (r := q) s (by price +logs only [v1, g.nonneg]) (fun i => ?_)
  have t : 0 ≤ S.w i ^ (1/2:ℝ) := by price +logs only [S.one_le i]
  refine ⟨_, (g.comp (S.solid_op_cut_up t (by price only [hq]))).mono ?_, ?_⟩
  · price +logs only [v1, w i, hq, g.nonneg]
  intro x hx
  rw [Pi.sub_apply, S.read_sub, Pi.sub_apply, crop, S.read_write, Function.comp_apply,
    sub_eq_iff_eq_add, ← Pi.add_apply, ← S.read_add, ← h.add (hx.cut _) (hx.tail _),
    hx.cut_add_tail]

end

section
variable {E : ℋ (Type)} [∀ [Cur], AddCommGroup E] [∀ [Cur], Module ℂ E]
  {S : ℋ (HScale E)} [∀ [Cur], S.Solid] {f : ℋ (E → E)} {c ρ d : ℝ}

/-- Level-preserving at fixed power cost c at all fixed levels.
High frequencies, polynomial counting bound via square sum.
Then clipping gives a genuine rapid-data operator with fee c,
still representing f to negligible error at level zero.
-/
lemma cropped_spec
    (op : ∀ m, k.g.Op S m S m f K[c])
    (w : Ev (∀ i, k.val ≤ S.w i))
    (s : Ev (HScale.Sq S.w (-ρ) 1 d)) :
    Fee k c (cropped S f) ∧ ∀ x : ℋ (Rapid S), k.Modt x →
      Fuzzy k S 0 (f x.raw) (cropped S f x).raw := by
  have diff m : k.NeglOp S m S m (f - crop S f) := by
    intro j
    obtain ⟨_, -, oa⟩ := op m
    let q := m+2*(|j-c|+|ρ|)
    obtain ⟨C, dc, hi⟩ := op q
    refine ⟨C * K[(m-q)/2 + ρ] * d, Scale.Bd.dom ?_, ?_⟩
    · exact (((Scale.Bd.of_dom dc).mul (k.pow_mag _).bd).mul (k.const_bd d)).mono
        (by unfold q; price only)
    evt [s, w, oa, hi]
    exact crop_diff s k.one_lt.le w oa (by unfold q; price only) hi
  have crop_op m : k.g.Op S m S m (crop S f) K[c] := by
    simpa only [sub_sub_cancel] using! (op m).sub (diff m c)
  have formula (x : ℋ (Rapid S)) :
      Ev ((cropped S f x).raw = crop S f x.raw) := by
    obtain ⟨_, -, oc⟩ := crop_op 0
    obtain ⟨_, -, oa⟩ := op 0
    evt [s, oc, oa]
    exact Rapid.lift_spec oc (crop_fast s oa) x
  refine ⟨Fee.of_op crop_op formula, fun x hx => ?_⟩
  apply negl_congr ((diff 0).apply ((Port.raw_modt (Port.refl S)).mp hx))
  evt [formula x] with e
  rw [Pi.sub_apply, e]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
