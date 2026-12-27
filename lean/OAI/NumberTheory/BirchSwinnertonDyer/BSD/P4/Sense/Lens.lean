module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Walk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Walk.Natural

/-!
# Pupil of a seam

Spaces of scalar operations of prescribed weight, on an edge of
a given geometry. The matrix transport with y as source and x paying
allows us to compare phase columns at the two endpoints here, including
estimates of the difference to high depth on the edge. These operations
will be evaluated later in actually pinned slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Sense
open P3 P2 Surf Disk SharedCat
open scoped SharedCat.Cut _root_.Matrix

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] (S : Sense R p I) {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {f : NNReal}

/-- Natural scalar operations on eligible slots. -/
def socket (x y : I) (E : Cut Seam) (f : NNReal) :
    AddSubgroup ((ps : _) → PLift (S.Wade x y E ps) →
      Sat (S.pond ps) (S.pond ps) (physPin p x f).val) where
  carrier := {a | ∀ {ps qs} (w : S.Wade x y E ps)
    (r : QSlot.Restr S.mat ps qs) t u h,
    (a ps ⟨w⟩).app t u h ≫ (QSlot.res _ _ _ r).app u =
      (QSlot.res _ _ _ r).app t ≫ (a qs ⟨w.res r⟩).app t u h}
  zero_mem' := by
    intro _ _ _ _ _ _ _
    simp
  add_mem' := by
    intro _ _ h k _ _ _ _ _ _ _
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Sat.add_app, Sat.add_app,
      Preadditive.add_comp, Preadditive.comp_add, h, k]
  neg_mem' := by
    intro _ h _ _ _ _ _ _ _
    rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Sat.neg_app, Sat.neg_app,
      Preadditive.neg_comp, Preadditive.comp_neg, h]

/-- Space of operators of physical x fee f, on the seam E. -/
def Pupil (x y : I) (E : Cut Seam) (f : NNReal) := ↥(S.socket x y E f)

variable {S}
namespace Pupil

instance : AddCommGroup (S.Pupil x y E f) := inferInstanceAs (AddCommGroup ↥(S.socket ..))

/-- Actual operator on slot. -/
def op (w : S.Wade x y E ps) :
    S.Pupil x y E f →+ Sat (S.pond ps) (S.pond ps) (physPin p x f).val where
  toFun a := a.1 ps ⟨w⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ext {a b : S.Pupil x y E f} (h : ∀ {ps} (w : S.Wade x y E ps), op w a = op w b) :
    a = b :=
  Subtype.ext (funext fun _ => funext (fun w => h w.1))

@[reassoc]
lemma op_res (a : S.Pupil x y E f) (w : S.Wade x y E ps) (r : QSlot.Restr S.mat ps qs) (t u h) :
    (op w a).app t u h ≫ (QSlot.res _ _ _ r).app u =
      (QSlot.res _ _ _ r).app t ≫ (op (w.res r) a).app t u h :=
  a.2 w r t u h

end Pupil

lemma Wade.mono (w : S.Wade x y E' ps) (l : E' ≤ E) :
    S.Wade x y E ps :=
  ⟨w.live, w.seam.mono (Twist.pair_mono x y l)⟩

variable [LinearOrder I]
open Preadditive

@[reassoc]
lemma pondAct_res (u : Spume p S.n) (l : QSlot.Live S.mat [S.unet.c x] ps)
    (r : QSlot.Restr S.mat ps qs) (t) :
    (S.pondAct x l u).app t ≫ (QSlot.res _ _ _ r).app t =
      (QSlot.res _ _ _ r).app t ≫ (S.pondAct x (l.res r) u).app t :=
  NatTrans.congr_app (TowerEnd.res_slot _ ps qs l r).symm t

namespace Pupil

instance : SMul (Spume p S.n) (S.Pupil x y E f) where
  smul c a :=
    ⟨fun _ w => (op w.1 a).append (S.pondAct x w.1.left c), by
      intro _ _ w r t u h
      rw [Sat.append_app, Sat.append_app, Category.assoc, pondAct_res,
        op_res_assoc]⟩

lemma op_smul (w : S.Wade x y E ps) (c : Spume p S.n) (a : S.Pupil x y E f) :
    op w (c • a) = (op w a).append (S.pondAct x w.left c) := rfl

instance : Module (Spume p S.n) (S.Pupil x y E f) where
  add_smul _ _ _ := by
    refine ext (fun _ => Sat.ext fun _ _ _ => ?_)
    rw [op_smul, map_add]
    exact comp_add ..
  zero_smul _ := by
    refine ext (fun _ => Sat.ext fun _ _ _ => ?_)
    rw [op_smul, map_zero]
    exact Limits.comp_zero
  mul_smul _ _ _ := by
    refine ext (fun _ => Sat.ext fun _ _ _ => ?_)
    rw [op_smul, op_smul, op_smul, map_mul]
    exact (Category.assoc ..).symm
  one_smul _ := by
    refine ext (fun _ => Sat.ext fun _ _ _ => ?_)
    rw [op_smul, map_one]
    exact Category.comp_id _
  smul_add _ _ _ := by
    refine ext (fun _ => Sat.ext fun _ _ _ => ?_)
    rw [op_smul, map_add]
    exact add_comp ..
  smul_zero _ := by
    refine ext (fun _ => Sat.ext fun _ _ _ => ?_)
    rw [op_smul, map_zero]
    exact Limits.zero_comp

/-- Restrict to a smaller seam. -/
def see (l : E' ≤ E) : S.Pupil x y E f →ₗ[Spume p S.n] S.Pupil x y E' f where
  toFun a := ⟨fun _ w => op (w.1.mono l) a,
    by intro _ _ w; exact op_res a (w.mono l)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma op_see (l : E' ≤ E) (a : S.Pupil x y E f) (w : S.Wade x y E' ps) :
    op w (see l a) = op (w.mono l) a := rfl

/-- Depth D in z units, starting from fee. -/
def darkCone (D : ℕ) : Submodule (Spume p S.n) (S.Pupil x y E f) where
  carrier := {a | ∀ {ps} (w : S.Wade x y E ps),
    QSlot.Killed (S.pond ps) (D • S.unet.c x) → op w a = 0}
  zero_mem' := by intro _ _ _; rfl
  add_mem' := by intro _ _ h k _ w d; rw [map_add, h w d, k w d, add_zero]
  smul_mem' := by
    intro _ _ h _ w d
    rw [op_smul, h w d]
    exact Sat.ext (fun _ _ _ => Limits.zero_comp)

/-- Identity operation, paying the fee. -/
def glimmer : S.Pupil x y E f :=
  ⟨fun _ _ => (Sat.id _).relax (physPin p x f).2,
    by intro _ _ _ r _ _ _; exact (QSlot.res _ _ _ r).naturality _⟩

end Pupil

open Pupil

/-- Apply unary phase coefficient at x. -/
def castP (S : Sense R p I) (x y : I) (E : Cut Seam) (f : NNReal) :
    Spume p S.n →ₗ[Spume p S.n] S.Pupil x y E f where
  toFun a := a • glimmer
  map_add' _ _ := add_smul ..
  map_smul' _ _ := mul_smul ..

lemma op_castP (w : S.Wade x y E ps) (a) :
    op w (S.castP x y E f a) =
      (Sat.ofNat (S.pondAct x w.left a)).relax (physPin p x f).2 :=
  Sat.ext (fun _ _ _ => (S.pondAct x w.left a).naturality _)

lemma see_castP (l : E' ≤ E) (a) :
    see l (S.castP x y E f a) = S.castP x y E' f a := rfl

open _root_.MeasureTheory MeasureTheory

lemma pondAct_ae (l : QSlot.Live S.mat [S.unet.c x] ps) {a b : Spume p S.n}
    (e : a =ᵐ[volume] b) :
    S.pondAct x l a = S.pondAct x l b :=
  congrArg (TowerEnd.slot ps l) (S.phaseActs.act_ae x e)

lemma castP_ae {a b : Spume p S.n} (e : a =ᵐ[volume] b) :
    S.castP x y E f a = S.castP x y E f b := by
  refine Pupil.ext (fun _ => ?_)
  rw [op_castP, op_castP, pondAct_ae _ e]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : LocalRep p ι} {cx cy : ℝ}

abbrev Wind (x y : I) (E : Cut Seam) (X : LocalRep p ι) (cx cy : ℝ) (f : NNReal) :=
  Walkable x y E ⟨X,.toX,cx,cy⟩ (physPin p x f)

omit [LinearOrder I] in
lemma Wade.walk (w : S.Wade x y E ps) (v : Wind x y E X cx cy f) :
    S.Walk x y E ps ⟨X,.toX,cx,cy⟩ (physPin p x f) := ⟨v,w⟩

variable (S)

def oar (v : Wind x y E X cx cy f) (i k : ι) : S.Pupil x y E f :=
  ⟨fun ps _ => S.walk x y E ps ⟨X,.toX,cx,cy⟩ (physPin p x f) i k, by
    intro _ _ w r t u h
    exact congrArg (fun z => Sat.app z t u h) ((w.walk v).walk_res r i k)⟩


variable {S}

namespace Pupil

/-- Apply y-variable on the input of the operation. -/
def row (b : Spume p S.n) : Module.End (Spume p S.n) (S.Pupil x y E f) where
  toFun a :=
    ⟨fun _ w => (op w.1 a).prepend (S.pondAct y w.1.right b), by
      intro _ _ w r t u h
      rw [Sat.prepend_app, Sat.prepend_app, Category.assoc, op_res, pondAct_res_assoc]⟩
  map_add' _ _ := ext fun _ => Sat.ext (fun _ _ _ => comp_add ..)
  map_smul' _ _ := ext fun _ => Sat.ext (fun _ _ _ => (Category.assoc ..).symm)

variable (a : S.Pupil x y E f)

lemma op_row (b) (w : S.Wade x y E ps) :
    op w (row b a) = (op w a).prepend (S.pondAct y w.right b) := rfl

lemma row_add (b c) : row (b + c) a = row b a + row c a := by
  refine ext fun _ => ?_
  rw [op_row, map_add]
  exact Sat.ext (fun _ _ _ => add_comp ..)

lemma row_zero : row 0 a = 0 := by
  refine ext fun _ => ?_
  rw [op_row, map_zero]
  exact Sat.ext (fun _ _ _ => Limits.zero_comp)

lemma row_mul (b c) : row (b * c) a = row c (row b a) := by
  refine ext fun _ => ?_
  rw [op_row, map_mul]
  exact Sat.ext (fun _ _ _ => Category.assoc ..)

lemma see_row (b) (l : E' ≤ E) :
    see l (row b a) = row b (see l a) := rfl

end Pupil

/-- Lift the phase column from y and transport. -/
def sail (S : Sense R p I) (v : Wind x y E X cx cy f) :
    (ι → Spume p S.n) →+ (ι → S.Pupil x y E f) where
  toFun a i := ∑ k, row (a k) (S.oar v i k)
  map_add' _ _ := by funext; simp only [Pi.add_apply, row_add, Finset.sum_add_distrib]
  map_zero' := by funext; simp [row_zero]

variable (v : Wind x y E X cx cy f)

lemma sail_apply (a i) :
    S.sail v a i = ∑ k, row (a k) (S.oar v i k) := rfl

lemma op_sail (w : S.Wade x y E ps) (a i) :
    op w (S.sail v a i) =
      ∑ k, (S.walk x y E ps ⟨X,.toX,cx,cy⟩ (physPin p x f) i k).prepend
        (S.pondAct y w.right (a k)) := by
  rw [sail_apply,map_sum]
  rfl

lemma sail_ae {a b : ι → Spume p S.n} (e : ∀ i, a i =ᵐ[volume] b i) :
    S.sail v a = S.sail v b := by
  refine funext fun i => Pupil.ext fun w => ?_
  simp only [op_sail, pondAct_ae _ (e _)]

lemma see_sail (l : E' ≤ E) (a i) :
    see l (S.sail v a i) = S.sail (v.restrict l) a i := by
  refine Pupil.ext fun w => ?_
  rw [op_see, op_sail, op_sail, ((w.mono l).walk v).walk_restrict l w.seam]

/-- Local étale comparison. -/
lemma sail_glaze {a b : ι → Spume p S.n}
    (g : (⟨X,.toX,cx,cy⟩ : Job p ι).Glaze E Set.univ a b) (i) :
    S.sail v b i = S.castP x y E f (a i) := by
  refine Pupil.ext fun w => ?_
  rw [op_sail, op_castP]
  exact ((w.walk v).glaze .univ g).all i

open Common Hodge

/-- Horizontal estimate for probe columns. -/
lemma dark_shines {D N} (h : E.val.Horizon p D N) {d : X.DC}
    (fixd : Cris.phi (base p) _ d = d)
    {a b : ι → Mist p} (xa : X.Shines cx D d a) (yb : X.Shines cy N d b) (i) :
    S.castP x y E f (Mist.red p S.n (a i)) - S.sail v (Mist.red p S.n ∘ b) i
      ∈ darkCone D := by
  intro _ w kill
  rw [map_sub, op_castP, op_sail, sub_eq_zero, eq_comm]
  have u : Set.univ ⊆ X.sync E d d := (MatRep.sync_of_fixed fixd).ge
  exact ((w.walk v).shines kill h .univ u xa yb).all i

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {Y : LocalRep p κ} {dx dy : ℝ}
variable (j : Wind x y E Y dx dy f)
variable {g : Matrix κ ι ℤ_[p]} {F G : Matrix κ ι (Mist p)}

lemma oar_prism (hg : X.IsEquivariant Y g)
    (Fx : X.Prism Y cx dx g F) (Gy : X.Prism Y cy dy g G) (i k) :
    (∑ h, row (Mist.red p S.n (G h k)) (S.oar j i h)) =
      ∑ h, Mist.red p S.n (F i h) • S.oar v h k := by
  refine Pupil.ext fun w => ?_
  rw [map_sum,map_sum]
  exact (w.walk v).prism (w.walk j) rfl hg Fx Gy i k

lemma Pupil.row_sum (a : S.Pupil x y E f) {α : Type*} (s : Finset α) (b : α → Spume p S.n) :
    row (∑ k ∈ s, b k) a = ∑ k ∈ s, row (b k) a :=
  map_sum (AddMonoidHom.mk ⟨fun c => row c a,row_zero a⟩ (row_add a)) b s

/-- Apply a prism to transported columns. -/
lemma sail_prism (hg : X.IsEquivariant Y g)
    (Fx : X.Prism Y cx dx g F) (Gy : X.Prism Y cy dy g G) (a i) :
    S.sail j (G.map (Mist.red p S.n) *ᵥ a) i =
      ∑ h, Mist.red p S.n (F i h) • S.sail v a h := by
  simp only [sail_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, row_sum, row_mul]
  rw [Finset.sum_comm]
  simp_rw [← map_sum, oar_prism v j hg Fx Gy, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
