module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetBasic

/-!
# Pointwise operations on fields

Some elementary constructors, including arithmetic and finite sums. In each case
`run` and `out` compute definitionally (except `∑`). See `jet%` (in Jet.Tactic) for
also forming fields directly in a pointwise style.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {z : Zone} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compose at each index, smoothly on the range. -/
def post (f : Jet z E) (g : Hy (E → F)) (h : ∀ [UIdx] (x : z.Loc), ContDiffAt ℝ ∞ g (f x)) :
    Jet z F where
  run x := g (f x)
  smooth := ⟨g ∘ f.rep,
    fun x => ContDiffAt.comp _ (by rw [f.rep_val]; exact h x) (f.cd x),
    fun x => congrArg g (f.rep_val x)⟩

def pair (f : Jet z E) (g : Jet z F) : Jet z (E × F) where
  run x := (f x, g x)
  smooth := ⟨fun y => (f.rep y, g.rep y), fun x => (f.cd x).prodMk (g.cd x),
    fun x => Prod.ext (f.rep_val x) (g.rep_val x)⟩

def fst (f : Jet z (E × F)) : Jet z E :=
  f.post Prod.fst fun _ => contDiffAt_fst

def snd (f : Jet z (E × F)) : Jet z F :=
  f.post Prod.snd fun _ => contDiffAt_snd

def ap (f : Jet z (E →L[ℝ] F)) (g : Jet z E) : Jet z F :=
  (f.pair g).post (fun p => p.1 p.2) fun _ => contDiffAt_fst.clm_apply contDiffAt_snd

variable {ι : Type} [Fintype ι]

def pi (f : ι → Jet z E) : Jet z (ι → E) where
  run x i := f i x
  smooth := ⟨fun y i => (f i).rep y,
    fun x => contDiffAt_pi.mpr fun i => (f i).cd x,
    fun x => funext fun i => (f i).rep_val x⟩

def get (f : Jet z (ι → E)) (i : ι) : Jet z E :=
  f.post (fun x => x i) fun _ => contDiffAt_pi.mp contDiffAt_id i

/-! ## Algebra -/

instance : Zero (Jet z E) := ⟨const z 0⟩
instance : Neg (Jet z E) := ⟨fun f => f.post (fun x => -x) fun _ => contDiffAt_id.neg⟩
instance : Add (Jet z E) := ⟨fun f g => (f.pair g).post (fun p => p.1 + p.2)
  fun _ => contDiffAt_fst.add contDiffAt_snd⟩
instance : Sub (Jet z E) := ⟨fun f g => (f.pair g).post (fun p => p.1 - p.2)
  fun _ => contDiffAt_fst.sub contDiffAt_snd⟩
instance : SMul ℕ (Jet z E) := ⟨fun c f => f.post (fun x => c • x)
  fun _ => contDiffAt_id.const_smul c⟩
instance : SMul ℤ (Jet z E) := ⟨fun c f => f.post (fun x => c • x)
  fun _ => contDiffAt_id.const_smul c⟩
instance : SMul ℝ (Jet z E) := ⟨fun c f => f.post (fun x => c • x)
  fun _ => contDiffAt_id.const_smul c⟩
instance : SMul (Jet z ℝ) (Jet z E) := ⟨fun f g => (f.pair g).post (fun p => p.1 • p.2)
  fun _ => contDiffAt_fst.smul contDiffAt_snd⟩

lemma run_injective : Function.Injective (@Jet.run z E _ _) := by
  rintro ⟨f,h⟩ ⟨g,h'⟩ rfl; rfl

instance : AddCommGroup (Jet z E) := fast_instance%
  Function.Injective.addCommGroup (@Jet.run z E _ _) run_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (Jet z E) :=
  Function.Injective.module ℝ ⟨⟨@Jet.run z E _ _,rfl⟩,fun _ _ => rfl⟩ run_injective (fun _ _ => rfl)

instance : One (Jet z ℝ) := ⟨const z 1⟩
instance : Mul (Jet z ℝ) := ⟨fun f g => f • g⟩
instance : Pow (Jet z ℝ) ℕ := ⟨fun f n => f.post (fun x => x ^ n)
  fun _ => contDiffAt_id.pow n⟩
instance : NatCast (Jet z ℝ) := ⟨fun n => const z n⟩
instance : IntCast (Jet z ℝ) := ⟨fun n => const z n⟩

instance : CommRing (Jet z ℝ) := fast_instance%
  Function.Injective.commRing (@Jet.run z ℝ _ _) run_injective rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

instance : Algebra ℝ (Jet z ℝ) where
  algebraMap :=
    { toFun := fun r => const z r
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  commutes' _ _ := mul_comm ..
  smul_def' _ _ := rfl

instance : Module (Jet z ℝ) (Jet z E) where
  one_smul f := ext fun x => one_smul ℝ (f x)
  mul_smul a b f := ext fun x => mul_smul (a x) (b x) (f x)
  smul_zero a := ext fun x => smul_zero (a x)
  smul_add a f g := ext fun x => smul_add (a x) (f x) (g x)
  add_smul a b f := ext fun x => add_smul (a x) (b x) (f x)
  zero_smul f := ext fun x => zero_smul ℝ (f x)

instance : IsScalarTower ℝ (Jet z ℝ) (Jet z E) where
  smul_assoc a b f := ext fun x => smul_assoc a (b x) (f x)

instance : Inhabited (Jet z E) := ⟨0⟩

/-! ## Evaluation -/

section
open SmoothBranching
variable [UIdx] (x : z.Loc)

/-- Evaluation as linear map. -/
def eval (x : z.Loc) : Jet z E →ₗ[ℝ] E where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma run_of {f : Hy (V 4 → E)} (h) : of z f h x = f x.val := rfl
@[simp] lemma run_const (c : Hy E) : const z c x = c := rfl
@[simp] lemma run_coord : coord z x = x.val := rfl
@[simp] lemma run_post (f : Jet z E) (g : Hy (E → F)) (h) : f.post g h x = g (f x) := rfl
@[simp] lemma run_pair (f : Jet z E) (g : Jet z F) : f.pair g x = (f x, g x) := rfl
@[simp] lemma run_fst (f : Jet z (E × F)) : f.fst x = (f x).1 := rfl
@[simp] lemma run_snd (f : Jet z (E × F)) : f.snd x = (f x).2 := rfl
@[simp] lemma run_pi (f : ι → Jet z E) : pi f x = (fun i => f i x) := rfl
@[simp] lemma run_get (f : Jet z (ι → E)) (i : ι) : f.get i x = f x i := rfl
@[simp] lemma run_ap (f : Jet z (E →L[ℝ] F)) (g : Jet z E) : f.ap g x = f x (g x) := rfl

@[simp] lemma run_zero : (0 : Jet z E) x = 0 := rfl
@[simp] lemma run_add (f g : Jet z E) : (f + g) x = f x + g x := rfl
@[simp] lemma run_neg (f : Jet z E) : (-f) x = -f x := rfl
@[simp] lemma run_sub (f g : Jet z E) : (f - g) x = f x - g x := rfl
@[simp] lemma run_nsmul (c : ℕ) (f : Jet z E) : (c • f) x = c • f x := rfl
@[simp] lemma run_zsmul (c : ℤ) (f : Jet z E) : (c • f) x = c • f x := rfl
@[simp] lemma run_real_smul (c : ℝ) (f : Jet z E) : (c • f) x = c • f x := rfl
@[simp] lemma run_smul (a : Jet z ℝ) (f : Jet z E) : (a • f) x = a x • f x := rfl

@[simp] lemma run_one : (1 : Jet z ℝ) x = 1 := rfl
@[simp] lemma run_mul (f g : Jet z ℝ) : (f * g) x = f x * g x := rfl
@[simp] lemma run_pow (f : Jet z ℝ) (k : ℕ) : (f ^ k) x = f x ^ k := rfl
@[simp] lemma run_natCast (n : ℕ) : (n : Jet z ℝ) x = n := rfl
@[simp] lemma run_intCast (n : ℤ) : (n : Jet z ℝ) x = n := rfl
@[simp] lemma run_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Jet z ℝ) x = ofNat(n) := rfl
@[simp] lemma run_algebraMap (c : ℝ) : algebraMap ℝ (Jet z ℝ) c x = c := rfl

@[simp] lemma run_sum {α : Type*} (s : Finset α) (f : α → Jet z E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) f s

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
