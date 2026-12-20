module

public import OAI.NumberTheory.BSD.C11.E.Grid.Amplifies
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit
public import OAI.NumberTheory.BSD.Cat.Mat.Mask
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Data.Finset.NoncommProd

/-!
# Constructing the spectator: finite grids, partitions, ultralimit
-/

@[expose] public section
noncomputable section

/-!
## Families of commuting ring actions

We will frequently form products of endomorphisms acting in independent slots.
-/

namespace OAI.NumberTheory.BSD.C11.GridAux

open Finset

/-- Pairwise commuting actions, as in tensor slots. -/
structure Relay (I R S : Type*) [Semiring R] [Semiring S] where
  act : I → R →+* S
  comm {i j} (h : i ≠ j) (x y) : Commute (act i x) (act j y)

namespace Relay
variable {I J R S T : Type*} [Fintype I] [Fintype J]
  [Semiring R] [Semiring S] [Semiring T]
variable (r : Relay I R S)

lemma pairwise (a : I → R) :
    ((univ : Finset I) : Set I).Pairwise (Function.onFun Commute fun i => r.act i (a i)) :=
  fun _ _ _ _ h => r.comm h ..

/-- Multiply, using one factor from each action. -/
def stack : (I → R) →* S where
  toFun a := univ.noncommProd (fun i => r.act i (a i))
    (r.pairwise a)
  map_one' := by
    rw [noncommProd_eq_pow_card _ _ _ 1, one_pow]
    intro i _; exact map_one _
  map_mul' a b := by
    rw [←noncommProd_mul_distrib _ _ _ _ (fun _ _ _ _ h => r.comm h ..)]
    exact noncommProd_congr rfl (fun _ _ => map_mul ..) _

lemma stack_induction (a : I → R) (P : S → Prop)
    (one : P 1) (mul : ∀ x y, P x → P y → P (x*y)) (base : ∀ i, P (r.act i (a i))) :
    P (r.stack a) :=
  noncommProd_induction _ _ (r.pairwise a) P mul one (fun i _ => base i)

lemma commute_stack (a : I → R) (u : S)
    (h : ∀ i, Commute u (r.act i (a i))) : Commute u (r.stack a) :=
  noncommProd_commute _ _ (r.pairwise a) u (fun i _ => h i)

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma stack_single [DecidableEq I] (i : I) (x : R) :
    r.stack (Pi.mulSingle i x) = r.act i x := by
  change univ.noncommProd _ (r.pairwise (Pi.mulSingle i x)) = _
  rw [← mul_noncommProd_erase _ (mem_univ i), noncommProd_eq_pow_card _ _ _ 1, one_pow,
    mul_one, Pi.mulSingle_eq_same]
  intro j hj
  rw [Pi.mulSingle_eq_of_ne (ne_of_mem_erase hj), map_one]

lemma map_stack (s : Relay J R T) (f : S →+* T) (j : I → J) (hj : Function.Injective j)
    (h : ∀ i x, f (r.act i x) = s.act (j i) x)
    (b : J → R) (hb : ∀ k, k ∉ Set.range j → b k = 1) :
    f (r.stack (b ∘ j)) = s.stack b := by
  classical
  let e : (I → R) →* (J → R) := {
    toFun := fun a => Function.extend j a 1
    map_one' := by
      funext k
      by_cases hk : k ∈ Set.range j
      · obtain ⟨i,rfl⟩ := hk; exact hj.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ hk
    map_mul' := by
      intro a₁ a₂
      funext k
      rw [Pi.mul_apply]
      by_cases hk : k ∈ Set.range j
      · obtain ⟨i,rfl⟩ := hk
        simp only [hj.extend_apply, Pi.mul_apply]
      · simp only [Function.extend_apply' _ _ _ hk, Pi.one_apply, mul_one]
  }
  have heb : e (b ∘ j) = b := by
    funext k
    by_cases hk : k ∈ Set.range j
    · obtain ⟨i,rfl⟩ := hk; exact hj.extend_apply (b ∘ j) _ _
    · rw [hb _ hk]; exact Function.extend_apply' _ (1 : J → R) _ hk
  suffices hm : f.toMonoidHom.comp r.stack = s.stack.comp e by
    exact (DFunLike.congr_fun hm (b ∘ j)).trans (congrArg s.stack heb)
  apply MonoidHom.pi_ext
  intro i x
  change f (r.stack _) = s.stack (e _)
  have : e (Pi.mulSingle i x) = Pi.mulSingle (j i) x := by
    funext k
    change Function.extend _ _ _ _ = _
    by_cases hk : k ∈ Set.range j
    · obtain ⟨l,rfl⟩ := hk
      rw [hj.extend_apply, Pi.mulSingle_apply, Pi.mulSingle_apply]
      simp only [hj.eq_iff]
    · have hne : k ≠ j i := fun he => hk ⟨_, he.symm⟩
      rw [Function.extend_apply' _ _ _ hk, Pi.mulSingle_eq_of_ne hne, Pi.one_apply]
  rw [this, stack_single, stack_single, h]

end Relay
end OAI.NumberTheory.BSD.C11.GridAux

/-!
## Finite grids by orthogonal idempotents

Patching and forming grids of masks on words.
-/

namespace OAI.NumberTheory.BSD.C11.GridAux

/-- Bundled finite partition. -/
structure Mosaic (X R : Type*) [Fintype X] [Ring R] where
  proj : X → R
  partition : CompleteOrthogonalIdempotents proj

variable {I J X Y R S T : Type*} [Ring R] [Ring S] [Ring T]
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
namespace Mosaic
variable (m : Mosaic X R)

/-- Assemble values by multiplying on the left by masks. -/
def patch (a : X → R) : R :=
  ∑ x, m.proj x * a x

lemma patch_const (c : R) : m.patch (fun _ => c) = c := by
  rw [patch, ← Finset.sum_mul, m.partition.complete, one_mul]

lemma mul_ext {a b : R} (h : ∀ x, m.proj x * a = m.proj x * b) : a = b := by
  rw [← m.patch_const a, ← m.patch_const b, patch, patch]
  exact Finset.sum_congr rfl (fun i _ => h i)

lemma proj_patch (a : X → R) (x : X) :
    m.proj x * m.patch a = m.proj x * a x := by
  rw [patch, Finset.mul_sum, Fintype.sum_eq_single x, ← mul_assoc, m.partition.idem x]
  intro y h
  rw [← mul_assoc, m.partition.ortho h.symm, zero_mul]

lemma twist_patch (a b : X → R) (u : R) (e : X → X)
    (hu : ∀ x, m.proj x * u = u * m.proj (e x))
    (hc : ∀ x, u * a (e x) = b x * u) :
    u * m.patch a = m.patch b * u :=
  m.mul_ext fun x => by
    rw [← mul_assoc, hu, mul_assoc, proj_patch, ← mul_assoc, ← hu, mul_assoc,
      hc, ← mul_assoc _ (m.patch _), proj_patch, mul_assoc]

lemma patch_mul (a b : X → R) (h : ∀ x, Commute (m.proj x) (a x)) :
    m.patch (fun x => a x * b x) = m.patch a * m.patch b :=
  m.mul_ext fun x => by
    rw [proj_patch, ← mul_assoc, ← mul_assoc _ (m.patch _), proj_patch, h,
      mul_assoc, mul_assoc, proj_patch]

/-- Patch ring actions. -/
def patchHom (f : X → S →+* R)
    (h : ∀ x a, Commute (m.proj x) (f x a)) : S →+* R where
  toFun a := m.patch (fun x => f x a)
  map_zero' := by simp only [map_zero, patch_const]
  map_one' := by simp only [map_one, patch_const]
  map_add' := by simp only [map_add, patch, mul_add, Finset.sum_add_distrib, implies_true]
  map_mul' a b := by simp only [map_mul]; exact m.patch_mul _ _ (fun x => h x a)

def map (f : R →+* S) : Mosaic X S :=
  ⟨_, m.partition.map f⟩

/-- Refinement of mosaics preserves patching. -/
lemma map_patch (n : Mosaic Y S) (f : R →+* S) (e : Y → X)
    (h : ∀ y, n.proj y * f (m.proj (e y)) = n.proj y)
    (a : X → R) (b : Y → S) (hc : ∀ y, f (a (e y)) = b y) :
    f (m.patch a) = n.patch b :=
  n.mul_ext fun y => by
    rw [proj_patch, ← h y, mul_assoc, ← map_mul, proj_patch, map_mul, hc, mul_assoc]

variable (r : Relay I R S)

private theorem stack_ext (t : Finset I) (u v : S)
    (h : ∀ a : I → R, (∀ i ∈ t, ∃ x, m.proj x = a i) → (∀ i ∉ t, a i = 1) →
      r.stack a * u = r.stack a * v) :
    u = v := by
  classical
  induction t using Finset.induction_on generalizing u v with
  | empty =>
      simpa only [map_one, one_mul] using h 1 (by simp) (by simp)
  | @insert i t hi ih =>
      refine (m.map (r.act i)).mul_ext fun x => ih _ _ fun a ha ha' => ?_
      change _ * (r.act i (m.proj x) * _) = _ * (r.act i (m.proj x) * _)
      rw [← mul_assoc, ← mul_assoc, ← r.stack_single i, ← map_mul]
      apply h
      · intro j hj
        rw [Pi.mul_apply]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [Pi.mulSingle_eq_same, ha' _ hi, one_mul]
          exact ⟨_,rfl⟩
        · rw [Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem hj hi), mul_one]
          exact ha _ hj
      · intro j hj
        obtain ⟨hne,hn⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
        rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hne, mul_one, ha' _ hn]

private lemma stack_zero (a : I → R) (i : I) (h : a i = 0) : r.stack a = 0 := by
  classical
  have eq : a = a * Pi.mulSingle i 0 := by
    funext j
    by_cases hj : j = i <;> simp [hj, h]
  rw [eq, map_mul, r.stack_single, map_zero, mul_zero]

theorem stackComplete [DecidableEq I] :
    CompleteOrthogonalIdempotents (fun y : I → X => r.stack (m.proj ∘ y)) := by
  have ho : OrthogonalIdempotents (fun y : I → X => r.stack (m.proj ∘ y)) := by
    constructor
    · intro y
      rw [IsIdempotentElem, ← map_mul]
      exact congrArg _ (funext fun i => m.partition.idem (y i))
    · intro y z hyz
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hyz
      rw [← map_mul]
      exact stack_zero r _ i (m.partition.ortho hi)
  refine ⟨ho, m.stack_ext r Finset.univ _ _ fun a ha _ => ?_⟩
  choose y hy using (fun i => ha i (Finset.mem_univ _))
  rw [show a = m.proj ∘ y from (funext hy).symm, mul_one]
  exact ho.mul_sum_of_mem (Finset.mem_univ y)

variable [DecidableEq I] [DecidableEq J]

/-- Joint grading over all slots. -/
def power : Mosaic (I → X) S := ⟨_, m.stackComplete r⟩

lemma power_proj (y : I → X) :
    (m.power r).proj y = r.stack (m.proj ∘ y) := rfl

lemma refine_single (y : I → X) (i : I) :
    (m.power r).proj y * r.act i (m.proj (y i)) = (m.power r).proj y := by
  rw [power_proj, ← r.stack_single, ← map_mul]
  refine congrArg _ (funext fun j => ?_)
  rw [Pi.mul_apply, Pi.mulSingle_apply]
  split
  · next h => subst j; exact m.partition.idem _
  · exact mul_one _

lemma refine_power (s : Relay J R T) (f : S →+* T) (e : I → J)
    (h : ∀ i x, f (r.act i x) = s.act (e i) x) (y : J → X) :
    (m.power s).proj y * f ((m.power r).proj (y ∘ e)) = (m.power s).proj y :=
  r.stack_induction _ (fun a => (m.power s).proj y * f a = (m.power s).proj y)
    (by rw [map_one, mul_one])
    (fun _ _ ha hb => by rw [map_mul, ← mul_assoc, ha, hb])
    (fun i => by rw [h]; exact m.refine_single s y (e i))

end Mosaic
end OAI.NumberTheory.BSD.C11.GridAux

/-!
## Coloring a display

Combine a spectator display with sectors.
-/

namespace OAI.NumberTheory.BSD.C11.D.Display
open GridAux ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C C' : Stage} {V : C.Obj} {V' : C'.Obj} {P S T P' S' T' : Type} [Fintype T]
variable (g : Display V P S) (m : Mosaic T V.End)
  (h : ∀ t, g.Lands (Commute (m.proj t)))

/-- Use a mosaic to repartition into sectors. -/
def color (h : ∀ t, g.Lands (Commute (m.proj t))) : Display V P T where
  scal := g.scal
  ρ := m.patchHom
    (fun t => g.ρ.comp (RingHom.pi fun y => Pi.evalRingHom _ (t,y.2)))
    (fun t _ => (h t).rho _)
  constant a :=
    (m.patch_const (g.ρ (fun _ => a))).trans (g.constant a)
  shift := g.shift
  shift_zero := g.shift_zero
  shift_add := g.shift_add
  shift_mul b a :=
    m.twist_patch (fun t => g.ρ (fun y => a (t,y.2)))
      (fun t => g.ρ (fun y => a (t,y.2 + b))) _ id
      (fun t => (h t).shift b)
      (fun _ => g.shift_mul b _)

lemma color_rho (a : Site P T → Kalg) :
    (g.color m h).ρ a = m.patch (fun t => g.ρ (fun y => a (t,y.2))) :=
  rfl

lemma color_independent (a : (P → Tors) → Kalg) :
    (g.color m h).ρ (fun y => a y.2) = g.ρ (fun y => a y.2) :=
  m.patch_const (g.ρ (fun y => a y.2))

lemma color_proj (U : Set T) [DecidablePred (· ∈ U)] :
    (g.color m h).proj U = ∑ t ∈ Finset.univ.filter (· ∈ U), m.proj t := by
  rw [proj, color_rho, Mosaic.patch, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  dsimp only
  by_cases ht : t ∈ U
  · rw [ite_eq_left ht, Set.indicator_of_mem ht]
    change _ * g.ρ 1 = _
    rw [map_one, mul_one]
  · rw [ite_eq_right ht, Set.indicator_of_notMem ht]
    change _ * g.ρ 0 = _
    rw [map_zero, mul_zero]

lemma color_lands (R : Subring V.End) (hg : g.Lands (· ∈ R))
    (hm : ∀ t, m.proj t ∈ R) :
    (g.color m h).Lands (· ∈ R) where
  rho a := by
    rw [color_rho, Mosaic.patch]
    exact sum_mem (fun t _ => R.mul_mem (hm t) (hg.rho _))
  shift := hg.shift

variable [Fintype T']
variable (g' : Display V' P' S') (m' : Mosaic T' V'.End)
  (h' : ∀ t, g'.Lands (Commute (m'.proj t)))

lemma amplifies_color (f : V.End →+* V'.End) (j : P → P') (e : S' → S) (c : T' → T)
    (hamp : g.Amplifies g' f j e)
    (hc : ∀ t, m'.proj t * f (m.proj (c t)) = m'.proj t) :
    (g.color m h).Amplifies (g'.color m' h') f j c where
  rho a := by
    rw [color_rho, color_rho]
    exact m.map_patch m' f c hc _ _ (fun _ => hamp.rho _)
  shift := hamp.shift

end OAI.NumberTheory.BSD.C11.D.Display

/-!
## The spectator on finite grids

Make displays on finite columns, valid for shifts on a grid.
They extend to powers via independent slot actions.
-/

namespace OAI.NumberTheory.BSD.C11.GridAux

open D ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

/-- Display whose shifts only work at one finite level. Keep total shift
functions even here so we can pass directly to the ultraproduct. -/
structure Tent {C : Stage} (k : C.Scalars Kalg) (n : ℕ) (V : C.Obj) (P S : Type) where
  rho : (Site P S → Kalg) →+* V.End
  constant (c : Kalg) : rho (fun _ => c) = k.map V c
  shift : (P → Tors) → V.End
  zero : shift 0 = 1
  add (b c : P → Tors) (hb : ∀ i, b i ∈ Tors.grid n) (hc : ∀ i, c i ∈ Tors.grid n) :
    shift (b + c) = shift b * shift c
  mul (b : P → Tors) (a) (hb : ∀ i, b i ∈ Tors.grid n) :
    shift b * rho a = rho (fun x => a (x.1, x.2 + b)) * shift b

variable {C : Stage} {X Y : C.Obj} {S P S' P' : Type}

structure Tent.Amplifies {k : C.Scalars Kalg} {n : ℕ}
    (g : Tent k n X P S) (h : Tent k n Y P' S')
    (f : X.End → Y.End) (j : P → P') (e : S' → S) : Prop where
  rho (a : Site P S → Kalg) :
    f (g.rho a) = h.rho (fun x => a (e x.1, x.2 ∘ j))
  shift (b : P' → Tors) (hb : ∀ i, i ∉ Set.range j → b i = 0) :
    f (g.shift (b ∘ j)) = h.shift b

/-- Coordinate blocks. -/
def Mosaic.pi [Fintype S] (V : S → C.Obj) : Mosaic S (C.pi V).End where
  proj s := maskHom V {s}
  partition := by
    rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
    exact ⟨fun _ _ h => (ortho_maskHom V).mul h, sum_maskHom_one V⟩

namespace Pool
variable (P) [Fintype P] [DecidableEq P]
variable (n : ℕ) [NeZero n] (B : C.Obj)

abbrev row := P → Tors.grid n

/-- One copy per site. -/
abbrev box := C.copies (row P n) B

def mosaic : Mosaic (row P n) (box P n B).End := .pi _

open Classical in
def snap (x : Tors) : Tors.grid n := if h : x ∈ Tors.grid n then ⟨x,h⟩ else 0

omit [NeZero n] in
lemma snap_val (x : Tors) (h : x ∈ Tors.grid n) : (snap n x : Tors) = x := by
  rw [snap, dite_eq_left h]

def shift (b : P → Tors) : (box P n B).End :=
  Hom.pi fun y => eval _ (y + snap n ∘ b)

omit [DecidableEq P] in
lemma shift_zero : shift P n B 0 = 1 := by
  have : snap n ∘ (0 : P → Tors) = 0 := funext fun _ =>
    Subtype.ext (snap_val _ 0 (zero_mem _))
  refine Hom.ext fun x => funext fun y => ?_
  change x (y + snap n ∘ (0 : P → Tors)) = x y
  rw [this, add_zero]

omit [DecidableEq P] in
lemma shift_add (b c : P → Tors) (hb : ∀ i, b i ∈ Tors.grid n) (hc : ∀ i, c i ∈ Tors.grid n) :
    shift P n B (b + c) = shift P n B b * shift P n B c := by
  have : snap n ∘ (b + c) = snap n ∘ b + snap n ∘ c := by
    refine funext fun i => Subtype.ext ?_
    change (snap n (b i + c i) : Tors) = (snap n (b i) : Tors) + (snap n (c i) : Tors)
    rw [snap_val _ _ (add_mem (hb _) (hc _)), snap_val _ _ (hb _), snap_val _ _ (hc _)]
  refine Hom.ext fun x => funext fun y => ?_
  change x (y + snap n ∘ (b + c)) = x (y + snap n ∘ b + snap n ∘ c)
  rw [this, add_assoc]

lemma proj_shift (b : P → Tors) (y : row P n) :
    (mosaic P n B).proj y * shift P n B b =
      shift P n B b * (mosaic P n B).proj (y + snap n ∘ b) := by
  classical
  refine Hom.ext fun x => funext fun z => ?_
  change maskHom _ {y} (shift P n B b x) z =
    maskHom _ {y + snap n ∘ b} x (z + snap n ∘ b)
  rw [maskHom_apply, maskHom_apply]
  simp only [Set.mem_singleton_iff, add_left_inj]
  rfl

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {P n B} (k : C.Scalars Kalg)

/-- Tuple of rows as a product-grid site (single sector here). -/
def site (y : I → row P n) : Site (I × P) (I → Unit) :=
  (fun _ => (), fun i => y i.1 i.2)

variable (r : Relay I (box P n B).End X.End)

def tent : Tent k n X (I × P) (I → Unit) where
  rho := ((mosaic P n B).power r).patchHom
    (fun y => (k.map X).comp (Pi.evalRingHom _ (site y)))
    (fun _ _ => k.comm _ _)
  constant c := ((mosaic P n B).power r).patch_const (k.map X c)
  shift b := r.stack (fun i => shift P n B (b ∘ Prod.mk i))
  zero := by
    rw [← map_one r.stack]
    exact congrArg r.stack (funext fun _ => shift_zero _ _ _)
  add b c hb hc := by
    rw [← map_mul]
    exact congrArg r.stack (funext fun i =>
      shift_add P n B (b ∘ Prod.mk i) (c ∘ Prod.mk i) (fun _ => hb _) (fun _ => hc _))
  mul b a hb := by
    let e := fun y : I → row P n => fun i => y i + snap n ∘ (b ∘ Prod.mk i)
    apply Mosaic.twist_patch _
      (fun y => k.map X (a (site y)))
      (fun y => k.map X (a ((site y).1, (site y).2 + b))) _ e
    · intro y
      rw [Mosaic.power_proj, Mosaic.power_proj, ← map_mul, ← map_mul]
      exact congrArg r.stack (funext fun i => proj_shift P n B (b ∘ Prod.mk i) (y i))
    · intro y
      have : site (e y) = ((site y).1, (site y).2 + b) := Prod.ext rfl (funext fun i =>
        congrArg (fun t => (site y).2 i + t) (snap_val _ _ (hb i)))
      rw [this]
      exact k.comm _ _

lemma amplifies (s : Relay J (box P n B).End Y.End)
    (f : X.End →+* Y.End) (j : I → J) (hj : Function.Injective j)
    (hk : ∀ a, f (k.map X a) = k.map Y a)
    (h : ∀ i x, f (r.act i x) = s.act (j i) x) :
    (tent k r).Amplifies (tent k s) f (Prod.map j id) (fun v => v ∘ j) where
  rho a := Mosaic.map_patch _ _ f (fun y => y ∘ j)
    ((mosaic P n B).refine_power r s f j h)
    (fun y => k.map X (a (site y)))
    (fun y => k.map Y (a (site (y ∘ j)))) (fun _ => hk _)
  shift b hb :=
    r.map_stack s f j hj h (fun i => shift P n B (b ∘ Prod.mk i)) fun i hi => by
      have : b ∘ Prod.mk i = 0 :=
        funext fun t => hb (i,t) (fun ⟨z,hz⟩ => hi ⟨z.1, congrArg Prod.fst hz⟩)
      rw [this, shift_zero]

lemma exists_vol_one (P : Type) [Fintype P] (n : ℕ) [NeZero n]
    (h : ∀ r : ℝ, 0 < r → ∃ B : C.Obj, B.vol = r) :
    ∃ B : C.Obj, (box P n B).vol = 1 := by
  classical
  have hp : 0 < (Fintype.card (row P n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨B,hB⟩ := h _ (inv_pos.mpr hp)
  exact ⟨B, by rw [box, copies, vol_pi]; simp [hB]⟩

end Pool
end OAI.NumberTheory.BSD.C11.GridAux

/-!
## Passing the spectator through a rank ultraproduct

For all products and insertions this works simply by functoriality
(using further tensor structure later to make the insertions).
-/

namespace OAI.NumberTheory.BSD.C11.GridAux

open D ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Filter

variable {I : Type} {C N : Stage} {P : Transport (fun _ : I => C) N}
  {X Y : I → C.Obj} {x y : N.Obj}

def endMap (l : P.Link X x) : (∀ i, (X i).End) →+* x.End where
  toFun := l.map l
  map_zero' := l.map_zero l
  map_add' := l.map_add l
  map_one' := l.map_id
  map_mul' := l.map_comp l l

variable [P.Exact]

/-- Linear rank-ultraproduct with chosen grid sizes exhausting torsion. -/
structure Canal (P : Transport (fun _ : I => C) N) [P.Exact]
    (k : C.Scalars Kalg) (k' : N.Scalars Kalg) where
  u : Ultrafilter I
  ultra : P.Ultra u
  linear {X : I → C.Obj} {x : N.Obj} (l : P.Link X x) (c : Kalg) : l.relHom l (fun i => k.map (X i) c) (k'.map x c)
  n : I → ℕ
  [ne : ∀ i, NeZero (n i)]
  deep (t : Tors) : ∀ᶠ i in u, t ∈ Tors.grid (n i)

attribute [instance] Canal.ne

namespace Canal
variable {k : C.Scalars Kalg} {k' : N.Scalars Kalg}

lemma inhabited {u : Ultrafilter I} (hu : P.Ultra u)
    (hfree : ∃ f : I → ℕ, Tendsto f u atTop)
    (hlin : ∀ {X x} (l : P.Link X x) c, l.relHom l (fun i => k.map (X i) c) (k'.map x c)) :
    Nonempty (Canal P k k') := by
  obtain ⟨f,hf⟩ := hfree
  refine ⟨{ u := u, ultra := hu, linear := hlin,
            n := fun i => (f i).factorial, ne := fun i => ⟨Nat.factorial_ne_zero _⟩,
            deep := fun t => ?_ }⟩
  obtain ⟨m,hm,ht⟩ := Tors.exists_grid t
  filter_upwards [hf.eventually (eventually_ge_atTop m)] with i hi
  exact Tors.grid_le_grid (Nat.dvd_factorial hm hi) ht

variable (c : Canal P k k') {A S A' S' : Type}

lemma deep_all [Finite A] (b : A → Tors) : ∀ᶠ i in c.u, ∀ a, b a ∈ Tors.grid (c.n i) :=
  eventually_all.mpr fun _ => c.deep _

/-- A display at the ultralimit. -/
def lim [Finite A] (l : P.Link X x) (t : ∀ i, Tent k (c.n i) (X i) A S) :
    Display x A S where
  scal := k'
  ρ := (endMap l).comp (RingHom.pi fun i => (t i).rho)
  constant z := (c.linear l z).congr (fun i => ((t i).constant z).symm)
  shift b := l.map l (fun i => (t i).shift b)
  shift_zero := l.rel_id.congr fun i => (t i).zero.symm
  shift_add b d := by
    let := c.ultra.strict
    apply c.ultra.toLimit.hom_eq (l.rel_map l _)
      ((l.rel_map l _).comp (l.rel_map l _))
    filter_upwards [c.deep_all b, c.deep_all d] with i hb hd
    exact (t i).add b d hb hd
  shift_mul b a := by
    let := c.ultra.strict
    apply c.ultra.toLimit.hom_eq
      ((l.rel_map l _).comp (l.rel_map l _))
      ((l.rel_map l _).comp (l.rel_map l _))
    filter_upwards [c.deep_all b] with i hb
    exact (t i).mul b a hb

lemma amplifies [Finite A] [Finite A'] (l : P.Link X x) (m : P.Link Y y)
    (t : ∀ i, Tent k (c.n i) (X i) A S) (s : ∀ i, Tent k (c.n i) (Y i) A' S')
    (f : ∀ i, (X i).End → (Y i).End) (g : x.End → y.End)
    (hf : ∀ ⦃a b⦄, l.relHom l a b → m.relHom m (fun i => f i (a i)) (g b))
    {j : A → A'} {e : S' → S}
    (h : ∀ i, (t i).Amplifies (s i) (f i) j e) :
    (c.lim l t).Amplifies (c.lim m s) g j e where
  rho a :=
    (hf (l.rel_map l (fun i => (t i).rho a))).congr_eq
      (m.rel_map m _) (fun i => (h i).rho a)
  shift b hb :=
    (hf (l.rel_map l (fun i => (t i).shift (b ∘ j)))).congr_eq
      (m.rel_map m _) (fun i => (h i).shift b hb)

lemma pool (A : Type) [Fintype A] (h : ∀ r : ℝ, 0 < r → ∃ B : C.Obj, B.vol = r) :
    ∃ (B : I → C.Obj) (g : N.Obj),
      Nonempty (P.Link (fun i => Pool.box A (c.n i) (B i)) g) ∧ g.vol = 1 := by
  choose B hB using fun i => Pool.exists_vol_one A (c.n i) h
  have hm : P.adm fun i => Pool.box A (c.n i) (B i) :=
    c.ultra.adm ⟨1,.of_forall fun i => by rw [hB, Pi.one_apply, one_mul]⟩
  refine ⟨B,_,⟨P.root hm⟩,
    tendsto_nhds_unique (c.ultra.tendsto_vol (P.root hm)) ?_⟩
  simpa only [hB, Pi.one_apply, one_mul] using tendsto_const_nhds

end Canal
end OAI.NumberTheory.BSD.C11.GridAux
