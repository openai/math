module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Quarry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Arena.Pt

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}
variable {B C D : Obj.{0}}

theorem info_Source (E : EC.Env) : topS.Mod (info (Source E)) := by
  trop [info_stock E]

theorem hH_mod (X : Source E ⟶ᵢ B) : topS.Mod (hH X) := by trop [info_Source E]

namespace Gourd

variable (g : Gourd E V)

theorem pos_same {X : Source E ⟶ᵢ B} {Y : Source E ⟶ᵢ C}
    (h : hSame X Y) : g.pos X = g.pos Y := by
  unfold pos
  congr 1
  standardize with h
  funext p; exact propext ⟨fun t => h.2 t,fun t => h.1 t⟩

end Gourd

namespace Quarry

variable (q : Quarry E V)

theorem pos_sq (X : Source E ⟶ᵢ B) (x : WideArrow X) :
    (q.pos X).norm ^ 2 = topS.res (W * hH X) :=
  (pair_self _).symm.trans (q.gold.nested (hFactors.refl X) x x).1

theorem pos_joint_bound (X : Source E ⟶ᵢ B) (Y : Source E ⟶ᵢ C)
    (x : WideArrow X) (y : WideArrow Y) :
    (q.pos X + q.pos Y).d (q.pos (joint X Y)) ^ 2 ≤
      2 * (q.pos X).pair (q.pos Y) := by
  let Z := joint X Y
  have z : WideArrow Z := by brief

  have e : topS.res (W * hH Z) ≤ topS.res (W * hH X) + topS.res (W * hH Y) := by
    have : hH Z ≤ hH X + hH Y := by standardize; exact H_pair_le ..
    have : W*hH Z ≤ W*hH X + W*hH Y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left this (by trop)
    rtrop [info_Source E]
  have hx : hFactors X Z := by standardize; exact fun _ _ e => (Prod.mk.inj e).1
  have hy : hFactors Y Z := by standardize; exact fun _ _ e => (Prod.mk.inj e).2
  have j := pair_superadd (q.pos X) (q.pos Y) (q.pos Z)
  rw [(q.gold.nested hx x z).1,(q.gold.nested hy y z).1] at j
  rw [d_sq,Arena.Pt.norm_add_sq,q.pos_sq X x,q.pos_sq Y y,q.pos_sq Z z]
  linarith only [j,e]

theorem pos_pair_nonneg {X : Source E ⟶ᵢ B} {Y : Source E ⟶ᵢ C}
    (x : WideArrow X) (y : WideArrow Y) :
    0 ≤ (q.pos X).pair (q.pos Y) :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (q.pos_joint_bound X Y x y)) (by norm_num)

theorem pos_joint {X : Source E ⟶ᵢ B} {Y : Source E ⟶ᵢ C}
    (h : hIndep X Y) (x : WideArrow X) (y : WideArrow Y) :
    q.pos (joint X Y) = q.pos X + q.pos Y := by
  have b := q.pos_joint_bound X Y x y
  rw [q.gold.indep h x y,mul_zero,sq_nonpos_iff,d_eq_zero] at b
  exact b.symm

@[simp] theorem pos_nil : q.pos (nilRead (Source E)) = 0 := by
  have h := q.pos_sq (nilRead (Source E)) (by brief)
  have e : hH (nilRead (Source E)) = 0 := by standardize; exact H_of_subsingleton _
  simpa [e] using h

/-- A bipolar cone, for pairing through legal tree evaluations. -/
def Warm (X : Source E ⟶ᵢ B) (r : V.Pt) : Prop :=
  ∀ t : V.Pt, (∀ (C : Obj.{0}) (Y : Source E ⟶ᵢ C),
    hFactors Y X → WideArrow Y → 0 ≤ (q.pos Y).pair t) → 0 ≤ r.pair t

theorem warm_pos (X : Source E ⟶ᵢ B) (x : WideArrow X) :
    q.Warm X (q.pos X) := fun _ h => h _ _ (.refl _) x

theorem warm_zero (X : Source E ⟶ᵢ B) : q.Warm X 0 := fun _ _ => by simp

variable {q} {X : Source E ⟶ᵢ B} {Y : Source E ⟶ᵢ C} {r s : V.Pt}

theorem Warm.mono (h : q.Warm X r) (f : hFactors X Y) :
    q.Warm Y r := fun _ k => h _ (fun C y g => k C y (g.trans f))

theorem Warm.add (h : q.Warm X r) (k : q.Warm X s) : q.Warm X (r+s) :=
  fun _ f => (add_nonneg (h _ f) (k _ f)).trans (pair_superadd ..)

theorem Warm.pos (h : q.Warm X r) (y : WideArrow Y) :
    0 ≤ r.pair (q.pos Y) := h _ (fun _ _ _ z => q.pos_pair_nonneg z y)

theorem Warm.neg (h : q.Warm X r) (f : hFactors X Y) (y : WideArrow Y) :
    0 ≤ r.pair (q.neg Y) :=
  h _ (fun _ _ g z => (q.gold.nested (g.trans f) z y).2.ge)

theorem Warm.pair (h : q.Warm X r) (k : q.Warm Y s) : 0 ≤ r.pair s :=
  h _ (fun _ _ _ z => by rw [pair_comm]; exact k.pos z)
