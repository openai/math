module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.ValveAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Shape
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.LM.Row

/-!
# Operator families

We work first **without** imposing horizontality. For a Twist (seams with thickness),
with any auxiliary set of axes, make the ring of supported families, preserving seams
and bounded below. Equip this with a filtration (uniform operator shifts).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb

open scoped Classical

variable {p : Nat.Primes} {E : Enamel p} {A : Type*} [Ring A] {G : Grid A}

def Grid.Frame.Avoids {I : Type} (F : G.Frame I) (P : Finset G.Axis) : Prop :=
  ∀ j, F.axis j ∉ P

lemma Grid.Frame.Avoids.subset {I : Type} {F : G.Frame I} {P Q : Finset G.Axis}
    (h : F.Avoids Q) (s : P ⊆ Q) : F.Avoids P :=
  fun j a => h j (s a)

namespace Twist

abbrev Raw (P : Finset G.Axis) := ∀ i : G.Chart, i.1 ∉ P → LM Unit A

variable {P Q : Finset G.Axis}

def Bound (b : ℝ) (x : Raw P) : Prop :=
  ∀ i hi, G.Shift i (x i hi) b

structure Sound (T : Twist E G) (x : Raw P) : Prop where
  support (i hi) : (x i hi).Entries (G.bank (insert i.1 P))
  preserve (F : G.Pair) (h : F.Avoids P) (m g a) :
    Commute (onAxes (side false) (x (T.turn (F.atChart false) g) (h false)))
      ((T.slot F m).write true a)
  bounded : ∃ b, Bound b x

section
abbrev Tuple (P : Finset G.Axis) := {i : G.Chart // i.1 ∉ P} → LM Unit A

abbrev Allowed (T : Twist E G) (x : Tuple P) := T.Sound (P := P) (fun i hi => x ⟨i, hi⟩)

variable {T : Twist E G} {x y : Tuple P}

lemma Allowed.one : T.Allowed (1 : Tuple P) where
  support _ _ := LM.entries_one
  preserve := by
    intro F h m g a
    simpa only [Pi.one_apply, map_one] using Commute.one_left _
  bounded := ⟨0, fun _ _ => .one⟩

lemma Allowed.sub (h : T.Allowed x) (k : T.Allowed y) : T.Allowed (x - y) where
  support i hi := (h.support i hi).sub (k.support i hi)
  preserve F l m g a := by
    simp only [Pi.sub_apply, map_sub]
    exact (h.preserve F l m g a).sub_left (k.preserve F l m g a)
  bounded := by
    obtain ⟨a, ha⟩ := h.bounded
    obtain ⟨b, hb⟩ := k.bounded
    exact ⟨min a b, fun i hi =>
      ((ha i hi).mono (min_le_left ..)).sub ((hb i hi).mono (min_le_right ..))⟩

lemma Allowed.mul (h : T.Allowed x) (k : T.Allowed y) : T.Allowed (x * y) where
  support i hi := (h.support i hi).mul (k.support i hi)
  preserve F l m g a := by
    simp only [Pi.mul_apply, map_mul]
    exact (h.preserve F l m g a).mul_left (k.preserve F l m g a)
  bounded := by
    obtain ⟨a, ha⟩ := h.bounded
    obtain ⟨b, hb⟩ := k.bounded
    exact ⟨a + b, fun i hi => (ha i hi).mul (hb i hi)⟩

lemma Allowed.zero : T.Allowed (0 : Tuple P) :=
  sub_self (1 : Tuple P) ▸ Allowed.one.sub Allowed.one

lemma Allowed.neg (h : T.Allowed x) : T.Allowed (-x) :=
  zero_sub x ▸ Allowed.zero.sub h
end

variable (T : Twist E G)

def families (P : Finset G.Axis) : Subring (Tuple P) where
  carrier := {x | T.Allowed x}
  one_mem' := Allowed.one
  zero_mem' := Allowed.zero
  mul_mem' := Allowed.mul
  neg_mem' := Allowed.neg
  add_mem' {x y} hx hy := sub_neg_eq_add x y ▸ Allowed.sub hx (Allowed.neg hy)

/-- Operator families outside P. Evaluated at a chart using the homomorphism `leg`. -/
def Fam (P : Finset G.Axis) := ↥(T.families P)

instance : Ring (T.Fam P) := inferInstanceAs (Ring (T.families P))

variable {T}

def Fam.mk (x : Raw P) (h : T.Sound x) : T.Fam P := ⟨(fun i => x i i.property), h⟩

def leg (i : G.Chart) (hi : i.1 ∉ P) : T.Fam P →+* LM Unit A where
  toFun x := x.1 ⟨i, hi⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma Fam.sound (x : T.Fam P) : T.Sound (P := P) (fun i hi => leg i hi x) := x.2

@[ext] lemma Fam.ext {x y : T.Fam P} (h : ∀ i hi, leg i hi x = leg i hi y) : x = y :=
  Subtype.ext (funext fun i => h i i.property)

instance : Filtered (T.Fam P) where
  atLevel b x := Bound (P := P) b (fun i hi => leg i hi x)
  zero _ _ _ := .zero
  one _ _ := .one
  sub h k i hi := (h i hi).sub (k i hi)
  mul h k i hi := (h i hi).mul (k i hi)
  mono h l i hi := (h i hi).mono l
  exhaustive x := x.sound.bounded
  separated h := Fam.ext fun i hi => Grid.eq_zero_of_shifts (fun b => h b i hi)

lemma fil_fam {x : T.Fam P} {b : ℝ} :
    Fil b x ↔ ∀ i hi, G.Shift i (leg i hi x) b := Iff.rfl

/-! ### Restriction -/

def res (s : P ⊆ Q) : T.Fam P →+* T.Fam Q where
  toFun x := Fam.mk (fun i hi => leg i (mt (@s i.1) hi) x) {
    support := fun i hi => (x.sound.support i (mt (@s i.1) hi)).mono
      (G.bank_mono (Finset.insert_subset_insert _ s))
    preserve := fun F h => x.sound.preserve F (h.subset s)
    bounded := by
      obtain ⟨b, hb⟩ := x.sound.bounded
      exact ⟨b, fun i hi => hb i (mt (@s i.1) hi)⟩
  }
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma leg_res (s : P ⊆ Q) (x : T.Fam P) (i hi) :
    leg i hi (res s x) = leg i (mt (@s i.1) hi) x := rfl

lemma res_fil (s : P ⊆ Q) {b} {x : T.Fam P} (h : Fil b x) : Fil b (res s x) :=
  fun i hi => h i (mt (@s i.1) hi)

/-! ### Cellwise constants -/

lemma constant_commute {I : Type} {c : A} {M : LM I A}
    (hd : Disjoint P Q) (hc : c ∈ G.bank P) (hM : M.Entries (G.bank Q)) :
    Commute (diagonal (fun _ => c)) M := by
  apply LM.ext
  intro i j
  rw [LM.entry_diagonal_mul, LM.entry_mul_diagonal]
  exact (Grid.bank_commute hd hc (hM i j)).eq

variable (T)

def const (P : Finset G.Axis) : G.bank P →+* T.Fam P where
  toFun c := Fam.mk (fun _ _ => diagonal (fun _ => (c : A))) {
    support := fun _ _ => LM.entries_diagonal (fun _ =>
      G.bank_mono (Finset.subset_insert ..) c.property)
    preserve := by
      intro F h m g a
      rw [LM.onAxes_diagonal]
      have hd : Disjoint P (Finset.univ.map F.axis) := by
        rw [Finset.disjoint_right]
        intro _ hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hu
        exact h j
      exact constant_commute hd c.property (fun i j => G.reg_le_bank _
        ((T.slot F m).supported true a i j))
    bounded := ⟨0, fun _ hi => Grid.shift_constant hi c.property⟩
  }
  map_one' := Fam.ext fun _ _ => map_one diagonal
  map_zero' := Fam.ext fun _ _ => map_zero diagonal
  map_mul' _ _ := Fam.ext fun _ _ => map_mul diagonal _ _
  map_add' _ _ := Fam.ext fun _ _ => map_add diagonal _ _

lemma leg_const (c) (i hi) : leg i hi (T.const P c) = diagonal (fun _ => (c : A)) := rfl

lemma const_fil (c) : Fil 0 (T.const P c) := fun _ hi => Grid.shift_constant hi c.property

lemma const_central (c x) : Commute (T.const ∅ c) x := by
  apply Fam.ext
  intro i hi
  rw [map_mul, map_mul, leg_const]
  exact (constant_commute (by simp) c.property (x.sound.support i hi)).eq

attribute [local instance] Grid.infinite

lemma const_injective : Function.Injective (T.const P) := by
  obtain ⟨i, hi⟩ := P.exists_notMem
  obtain ⟨k⟩ := T.inhabited
  intro x y e
  have h := congrArg (fun w => leg (i,k) hi w) e
  rw [leg_const, leg_const] at h
  exact Subtype.ext (congrFun (LM.diagonal_injective h) 0)

lemma char [CharP A p] : CharP (T.Fam P) p :=
  haveI : CharP (G.bank P) p := ⟨fun n => by simp [Subtype.ext_iff, CharP.cast_eq_zero_iff A (p : ℕ)]⟩
  charP_of_injective_ringHom T.const_injective p

/-! ### Weil action -/

variable {T}

def rotate (g : E.W) : T.Fam P →+* T.Fam P where
  toFun x := Fam.mk (fun i hi => leg (T.turn i g) hi x) {
    support := fun i hi => x.sound.support (T.turn i g) hi
    preserve := by
      intro F h m g' a
      have h' := x.sound.preserve F h m (g' * g) a
      simp only [turn_mul] at h'
      exact h'
    bounded := by
      obtain ⟨b, hb⟩ := x.sound.bounded
      exact ⟨_, fun i hi => (hb (T.turn i g) hi).unturn⟩
  }
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma leg_rotate (x : T.Fam P) (g i hi) :
    leg i hi (rotate g x) = leg (T.turn i g) hi x := rfl

lemma rotate_one (x : T.Fam P) : rotate 1 x = x :=
  Fam.ext fun i hi => by simp [leg_rotate]

lemma rotate_mul (x : T.Fam P) (g g') : rotate (g*g') x = rotate g (rotate g' x) :=
  Fam.ext fun i hi => by simp [leg_rotate, turn_mul]

lemma rotate_fil {x : T.Fam P} {b} (g) (h : Fil b x) :
    Fil ((p : ℝ) ^ (-E.k g) * b) (rotate g x) :=
  fun i hi => (h (T.turn i g) hi).unturn

end Twist
end BSDSpec.Timepiece.Comb


namespace BSDSpec.Timepiece.Comb

open scoped Classical

variable {p : Nat.Primes} {E : Enamel p} {A : Type*} [Ring A] {G : Grid A}

lemma Slot.Restricts.eqn {F F' : G.Pair} {r r'} {U : Slot F r} {V : Slot F' r'}
    (h : U.Restricts V) {x y} (e : V.rep * x = V.rep * y) :
    U.rep * x = U.rep * y := by
  rw [← h, mul_assoc, mul_assoc, e]

lemma Slot.rewrite_eqn {F : G.Pair} {r} {U : Slot F r} {x y} (e : U.rep * x = U.rep * y) (i a) :
    U.write i a * x = U.write i a * y := by
  have h : U.write i a * U.rep = U.write i a := U.common ..
  rw [← h, mul_assoc, mul_assoc, e]

namespace Twist

variable {P Q : Finset G.Axis} {T : Twist E G} {F : G.Pair} {H K : E.Level}

/-- Evaluate on one of a pair of charts, adding the other axis as spectator. -/
def arm (h : F.Avoids P) (j : Bool) : T.Fam P →+* LM Bool A :=
  (onAxes (side j)).comp (leg (F.atChart j) (h j))

lemma arm_eq (h : F.Avoids P) (j) (x : T.Fam P) :
    arm h j x = onAxes (side j) (leg (F.atChart j) (h j) x) := rfl

lemma preserved (x : T.Fam P) (h : F.Avoids P) (H : E.Level) :
    (T.prim H F).rep * arm h false x * (T.prim H F).rep =
      (T.prim H F).rep * arm h false x := by
  have h₀ : Commute (arm h false x) ((T.prim H F).write true 0) := by
    have h' := x.sound.preserve F h (Fur.coupon H (E.h H)) 1 0
    simp only [turn_one] at h'
    exact h'
  generalize T.prim H F = U at *
  rw [← show U.rep * U.write true 0 = U.rep from U.common .., mul_assoc U.rep,
    ← h₀.eq, mul_assoc, mul_assoc]
  unfold Slot.rep
  rw [U.common, U.common]

/-- Equality on each primitive quotient. -/
def Flat (H : E.Level) (x : T.Fam P) : Prop :=
  ∀ ⦃F : G.Pair⦄ (h : F.Avoids P),
    (T.prim H F).rep * arm h false x = (T.prim H F).rep * arm h true x

def horizontal (T : Twist E G) (P : Finset G.Axis) (H : E.Level) : Subring (T.Fam P) where
  carrier := {x | Flat H x}
  zero_mem' := fun _ _ => by rw [map_zero, map_zero]
  one_mem' := fun _ _ => by rw [map_one, map_one]
  add_mem' := fun hx hy _ h => by
    rw [map_add, map_add, mul_add, mul_add, hx h, hy h]
  neg_mem' := fun hx _ h => by rw [map_neg, map_neg, mul_neg, mul_neg, hx h]
  mul_mem' := by
    intro x y hx hy F h
    rw [map_mul, map_mul, ← mul_assoc, ← preserved, mul_assoc, hy h, ← mul_assoc,
      preserved, hx h, mul_assoc]

lemma flat_iff {x : T.Fam P} : Flat H x ↔ x ∈ T.horizontal P H := Iff.rfl

lemma Flat.inverse {x y : T.Fam P} (hx : Flat H x) (hxy : x*y = 1) (hyx : y*x = 1) :
    Flat H y := by
  intro F h
  have e : (T.prim H F).rep * arm h false y * arm h true x = (T.prim H F).rep := by
    rw [← preserved, mul_assoc, ← hx h, ← mul_assoc, preserved, mul_assoc, ← map_mul, hyx,
      map_one, mul_one]
  have := congrArg (· * arm h true y) e
  rwa [mul_assoc, ← map_mul, hxy, map_one, mul_one] at this

lemma Flat.mono {x : T.Fam P} (hx : Flat H x) (s : K ≤ H) : Flat K x :=
  fun F h => (T.prim_mono s F).eqn (hx h)

lemma Flat.res {x : T.Fam P} (hx : Flat H x) (s : P ⊆ Q) : Flat H (res s x) :=
  fun _ h => hx (h.subset s)

lemma const_flat (T : Twist E G) (P H c) : Flat H (T.const P c) := by
  intro F h
  rw [arm_eq, arm_eq, leg_const, leg_const, LM.onAxes_diagonal, LM.onAxes_diagonal]

/-! ### Completeness -/

open Filter

private lemma limit_shift {i : G.Chart} {x : ℕ → LM Unit A} {y}
    (h : LM.Stabilizes x y) {b M} (k : ∀ᶠ n in atTop, G.Shift i (M - x n) b) :
    G.Shift i (M - y) b := by
  rw [Grid.shift_iff_entry]
  intro u v t
  obtain ⟨n, hn, e⟩ := (k.and (h.entry u v)).exists
  simpa only [LM.entry_sub, e] using Grid.shift_iff_entry.mp hn u v t

private lemma stabilizes (x : ℕ → T.Fam P) (h : Fil.Cauchy x) (i : G.Chart) (hi : i.1 ∉ P) :
    ∃ y, LM.Stabilizes (fun n => leg i hi (x n)) y := by
  refine LM.exists_stabilizes _ fun k => ?_
  obtain ⟨n, hn⟩ := h (((k : ℝ) + 1) * G.size i.2)
  exact ⟨n, fun d hd e he => (hn d hd e he i hi).match_entry k le_rfl⟩

instance : Filtered.Complete (T.Fam P) := by
  constructor
  intro x h
  choose y hy using stabilizes x h
  have lim (b : ℝ) : ∀ᶠ n in atTop, ∀ i hi, G.Shift i (leg i hi (x n) - y i hi) b := by
    obtain ⟨n, hn⟩ := h b
    rw [eventually_atTop]
    refine ⟨n, fun d hd i hi => limit_shift (hy i hi) ?_⟩
    exact eventually_atTop.mpr ⟨n, fun e he => hn d hd e he i hi⟩
  refine ⟨Fam.mk y ?_, lim⟩
  constructor
  · intro i hi u v
    obtain ⟨n, e⟩ := ((hy i hi).entry u v).exists
    rw [← e]
    exact (x n).sound.support i hi u v
  · intro F l m g a
    apply LM.ext
    intro u v
    have hm := hy (T.turn (F.atChart false) g) (l false)
    let s := side false
    let M := (T.slot F m).write true a
    obtain ⟨n, h₁, h₂⟩ := ((hm.mul_right s M u v).and (hm.mul_left s M u v)).exists
    rw [← h₁, ← h₂, ((x n).sound.preserve F l m g a).eq]
  · obtain ⟨n, hn⟩ := (lim 0).exists
    obtain ⟨b, hb⟩ := (x n).sound.bounded
    refine ⟨min b 0, fun i hi => ?_⟩
    have s := ((hb i hi).mono (min_le_left _ 0)).sub ((hn i hi).mono (min_le_right b _))
    rwa [sub_sub_cancel] at s

instance : Filtered.Complete (T.horizontal P H) := by
  refine Filtered.Complete.subring _ ?_
  intro x y hx hy F h
  apply LM.ext
  intro u v
  have stab (j : Bool) :
      LM.Stabilizes (fun n => leg (F.atChart j) (h j) (x n)) (leg (F.atChart j) (h j) y) := by
    intro k
    filter_upwards [hy (((k : ℝ) + 1) * G.size (F.kind j))] with n hn
    exact (hn (F.atChart j) (h j)).match_entry k le_rfl
  have ev (j : Bool) : ∀ᶠ n in atTop,
      ((T.prim H F).rep * arm h j (x n)).entry u v = ((T.prim H F).rep * arm h j y).entry u v :=
    (stab j).mul_left _ _ u v
  obtain ⟨n, e₁, e₂⟩ := ((ev false).and (ev true)).exists
  rw [← e₁, ← e₂, hx n h]

end Twist
end BSDSpec.Timepiece.Comb

/-!
# Gluing compatible operator families

Gluing the inverse operators uses the same support argument via reservoirs.
-/

namespace BSDSpec.Timepiece.Comb.Twist

open scoped Classical

attribute [local instance] Grid.infinite

variable {p : Nat.Primes} {E : Enamel p} {A : Type*} [Ring A] {G : Grid A}
  {T : Twist E G} {P : Finset G.Axis} {b : ℝ}

private lemma commute_inv {M : Type*} [Monoid M] {x y u : M} (c : Commute x u)
    (hxy : x * y = 1) (hyx : y * x = 1) : Commute y u := by
  calc
    y * u = y * (u * x) * y := by rw [mul_assoc, mul_assoc, hxy, mul_one]
    _ = u * y := by rw [← c.eq, ← mul_assoc y x, hyx, one_mul]

lemma strong_of_inverse {x : T.Fam P} (hx : Fil b x)
    (h : ∀ i hi, ∃ y, leg i hi x * y = 1 ∧ y * leg i hi x = 1 ∧
      y.Entries (G.bank (insert i.1 P)) ∧ G.Shift i y (-b)) :
    Strong b x := by
  choose y m n sp bd using h
  have sy : T.Sound (P := P) y := by
    refine ⟨sp, ?_, -b, bd⟩
    intro F l k g a
    apply commute_inv (x.sound.preserve F l k g a)
    · rw [← map_mul, m, map_one]
    · rw [← map_mul, n, map_one]
  exact ⟨hx, Fam.mk y sy, Fam.ext m, Fam.ext n, bd⟩

private lemma fresh_index (i : G.Chart) : ∃ j : G.Axis, i.1 ∉ ({j} : Finset G.Axis) := by
  obtain ⟨j, hj⟩ := ({i.1} : Finset G.Axis).exists_notMem
  exact ⟨j, by simpa [eq_comm] using hj⟩

private lemma fresh_pair (F : G.Pair) : ∃ j, F.Avoids {j} := by
  obtain ⟨j, hj⟩ := (Finset.univ.map F.axis).exists_notMem
  refine ⟨j, fun k hk => hj (Finset.mem_map.mpr ?_)⟩
  exact ⟨k, Finset.mem_univ _, Finset.mem_singleton.mp hk⟩

private abbrev drop (j) : T.Fam ∅ →+* T.Fam {j} :=
  res (Finset.empty_subset _)

private lemma joint_injective {x y : T.Fam ∅} (h : ∀ j, drop j x = drop j y) : x = y := by
  refine Fam.ext fun i _ => ?_
  obtain ⟨j, hj⟩ := fresh_index i
  exact congrArg (leg i hj) (h j)

private def Consistent (x : ∀ j, T.Fam {j}) : Prop :=
  ∀ j k, res (Q := {j,k}) (by simp) (x j) = res (by simp) (x k)

private lemma glue (x : ∀ j, T.Fam {j}) (bound : ∀ j, Fil b (x j)) (c : Consistent x) :
    ∃ y, Fil b y ∧ ∀ j, drop j y = x j := by
  have coord (i : G.Chart) : ∃ y, ∀ j hj, y = leg i hj (x j) := by
    obtain ⟨j, hj⟩ := fresh_index i
    refine ⟨leg i hj (x j), fun k hk => ?_⟩
    have hi : i.1 ∉ ({j,k} : Finset G.Axis) := by simpa using And.intro hj hk
    exact congrArg (leg i hi) (c j k)
  choose Y hY using coord
  let z : Raw (G := G) ∅ := fun i _ => Y i
  have hb : Bound b z := by
    intro i _
    obtain ⟨j, hj⟩ := fresh_index i
    change G.Shift i (Y i) b
    rw [hY i j hj]
    exact bound j i hj
  refine ⟨Fam.mk z ?_, hb, fun j => Fam.ext fun i => hY i j⟩
  refine ⟨?_, ?_, b, hb⟩
  · intro i _ u v
    apply Grid.mem_bank_of_fresh
    intro j hj
    have hi : i.1 ∉ ({j} : Finset G.Axis) := by simpa [eq_comm] using hj
    rw [Finset.insert_comm, show insert j ∅ = ({j} : Finset G.Axis) by simp]
    change (Y i).entry u v ∈ _
    rw [hY i j hi]
    exact (x j).sound.support i hi u v
  · intro F _ m g a
    obtain ⟨j, hj⟩ := fresh_pair F
    dsimp only [z]
    rw [hY (T.turn (F.atChart false) g) j (hj false)]
    exact (x j).sound.preserve F hj m g a

lemma reflect_strong {x : T.Fam ∅}
    (h : ∀ j, Strong b (res (Finset.empty_subset {j}) x)) : Strong b x := by
  choose y m n bd using fun j => (h j).2
  have c : Consistent y := by
    intro j k
    refine left_inv_eq_right_inv (a := res (Finset.empty_subset {j,k}) x) ?_ ?_
    · let f := res (T := T) (P := {j}) (Q := {j,k}) (by simp)
      exact (map_mul f _ _).symm.trans ((congrArg f (n j)).trans (map_one f))
    · let f := res (T := T) (P := {k}) (Q := {j,k}) (by simp)
      exact (map_mul f _ _).symm.trans ((congrArg f (m k)).trans (map_one f))
  obtain ⟨z, hz, e⟩ := glue y bd c
  refine ⟨?_, z, joint_injective ?_, joint_injective ?_, hz⟩
  · intro i _
    obtain ⟨j, hj⟩ := fresh_index i
    exact (h j).1 i hj
  · intro j; rw [map_mul, map_one, e]; exact m j
  · intro j; rw [map_mul, map_one, e]; exact n j

lemma descend {H : E.Level} (x : ∀ j, T.Fam {j}) (hx : ∀ j, Flat H (x j))
    (hb : ∀ j, Strong b (x j))
    (c : ∀ j k, res (Q := {j,k}) (by simp) (x j) = res (by simp) (x k)) :
    ∃ y, Flat H y ∧ Strong b y ∧ ∀ j, res (Finset.empty_subset {j}) y = x j := by
  obtain ⟨y, _, e⟩ := glue x (fun j => (hb j).1) c
  refine ⟨y, ?_, reflect_strong fun j => (e j).symm ▸ hb j, e⟩
  intro F _
  obtain ⟨j, hj⟩ := fresh_pair F
  have h := hx j hj
  rw [← e] at h
  exact h

end BSDSpec.Timepiece.Comb.Twist

end OAI.NumberTheory.BirchSwinnertonDyer
