module
public import OAI.NumberTheory.BSD.AG.VB.Basic
public import OAI.NumberTheory.BSD.AG.VB.LineSection
import Mathlib.Order.Filter.Finite

/-!
# Vector bundle sections and maps

`evalRaw p s` evaluates a raw section. `Hom.act` is Pointwise action.
`Hom.ofAct` constructs a bundle map from preservation of regularity of
sections. `E.eval p`, `E.Γpull f` semilinear maps for global sections.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB
open Filter Topology
open scoped Matrix

variable {X Y Z : Space} {E F G : VB X} {p : Point X}

section
variable {m n : Type} {s t : m → Val X}

/-- Evaluation on points (no regularity needed). -/
def evalRaw (p : Point X) : (m → Val X) →ₛₗ[Val.eval p.x] (m → p.R) where
  toFun s i := s i p.x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalRaw_apply (i : m) : evalRaw p s i = s i p.x := rfl

theorem raw_ext (h : ∀ p, evalRaw p s = evalRaw p t) : s = t :=
  funext fun i => Val.ext _ _ fun x => congrFun (h ⟨_, x⟩) i

def pack (a : ∀ p : Point X, m → p.R) : m → Val X :=
  fun i => .ofFun fun x => a ⟨_, x⟩ i

@[simp] theorem evalRaw_pack (a : ∀ p : Point X, m → p.R) :
    evalRaw p (pack a) = a p := rfl

def pullRaw (f : AG.Hom Y X) : (m → Val X) →ₛₗ[f.val] (m → Val Y) where
  toFun s i := f.val (s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullRaw_apply (f : AG.Hom Y X) (i) : pullRaw f s i = f.val (s i) := rfl

@[simp] theorem evalRaw_pullRaw (f : AG.Hom Y X) (q : Point Y) :
    evalRaw q (pullRaw f s) = evalRaw (f.point q) s := rfl

variable [Fintype m]

theorem evalRaw_mulVec (M : Matrix n m (Val X)) :
    evalRaw p (M *ᵥ s) = M.map (Val.eval p.x) *ᵥ evalRaw p s :=
  funext ((Val.eval p.x).map_mulVec M s)

theorem pullRaw_mulVec (M : Matrix n m (Val X)) (f : AG.Hom Y X) :
    pullRaw f (M *ᵥ s) = M.map f.val *ᵥ pullRaw f s :=
  funext (f.val.map_mulVec M s)

end

def rawAct {m n : Type} (f : ∀ p : Point X, (m → p.R) →ₗ[p.R] n → p.R) :
    (m → Val X) →ₗ[Val X] n → Val X where
  toFun s := pack fun p => f p (evalRaw p s)
  map_add' _ _ := raw_ext fun p => by simp
  map_smul' _ _ := raw_ext fun p => by simp

@[simp] theorem evalRaw_rawAct {m n : Type} (f : ∀ p : Point X, (m → p.R) →ₗ[p.R] n → p.R)
    (s : m → Val X) : evalRaw p (rawAct f s) = f p (evalRaw p s) := rfl

theorem rawAct_eq (f : E.RawLin F) (s : E.Raw) : rawAct f s = matrix f *ᵥ s :=
  raw_ext fun p => by
    rw [evalRaw_rawAct, evalRaw_mulVec, matrix_eval, LinearMap.toMatrix'_mulVec]

variable {s t : E.Raw}

theorem RegAt.congr (h : E.RegAt p s) (he : ∀ᶠ q in 𝓝 p, evalRaw q s = evalRaw q t) :
    E.RegAt p t := by
  intro i
  apply (h i).congr
  filter_upwards [he] with q hq
  rw [← evalRaw_apply (p := q), ← evalRaw_apply (p := q), evalRaw_mulVec, evalRaw_mulVec, hq]

theorem RegAt.eventually (h : E.RegAt p s) : ∀ᶠ q in 𝓝 p, E.RegAt q s := by
  filter_upwards [E.coherence p, eventually_all.mpr (fun i => (h i).eventually)] with q hu hq
  have := hu.1.mulVec hq
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
  exact this

theorem RegAt.pull {f : AG.Hom Y X} {q : Point Y} (h : E.RegAt (f.point q) s) :
    (E.pull f).RegAt q (pullRaw f s) := by
  have : ∀ i, AG.RegAt q (pullRaw f (((E.frame _)⁻¹).val *ᵥ s) i) :=
    fun i => (h i).pull
  rw [pullRaw_mulVec] at this
  exact this

theorem Section.pull (h : E.Section s) (f : AG.Hom Y X) :
    (E.pull f).Section (pullRaw f s) := fun _ => (h _).pull

/-- Frame vector. -/
def vec (E : VB X) (p : Point X) (j : E.ι) : E.Raw := fun i => (E.frame p).val i j

theorem regAt_vec (E : VB X) (p : Point X) (j) : E.RegAt p (E.vec p j) :=
  fun i => ((E.coherence p).self_of_nhds.1 i j)

theorem isMatAt_of_vec {M : Matrix F.ι E.ι (Val X)}
    (h : ∀ j, F.RegAt p (M *ᵥ E.vec p j)) : E.IsMatAt F p M := by
  rw [IsMatAt, Matrix.mul_assoc]
  intro i j
  exact h j i

theorem IsMatAt.eventually {M : Matrix F.ι E.ι (Val X)} (h : IsMatAt E F p M) :
    ∀ᶠ q in 𝓝 p, IsMatAt E F q M := by
  filter_upwards [E.coherence p, F.coherence p,
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (h i j).eventually))]
    with q he hf hm
  have := (hf.1.mul hm).mul he.2
  simp only [Matrix.mul_assoc] at this
  rw [← Matrix.mul_assoc (F.frame p).val, Units.mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc (E.frame p).val, Units.mul_inv, Matrix.one_mul] at this
  simpa only [IsMatAt, Matrix.mul_assoc] using this

theorem IsMatAt.congr {M N : Matrix F.ι E.ι (Val X)} (h : IsMatAt E F p M)
    (he : ∀ᶠ q in 𝓝 p, M.map (Val.eval q.x) = N.map (Val.eval q.x)) :
    IsMatAt E F p N :=
  isMatAt_of_vec fun j =>
    (h.mulVec (E.regAt_vec p j)).congr (he.mono fun q hq => by simp [evalRaw_mulVec, hq])

theorem isMatAt_matrix_iff (f : E.RawLin F) :
    IsMatAt E F p (matrix f) ↔ ∀ s, E.RegAt p s → F.RegAt p (rawAct f s) := by
  simp only [rawAct_eq f]
  exact ⟨fun h _ => h.mulVec, fun h => isMatAt_of_vec fun j => h _ (E.regAt_vec p j)⟩

namespace Hom

def ofAct (f : E.RawLin F) (h : ∀ p s, E.RegAt p s → F.RegAt p (rawAct f s)) : E ⟶ᵥ F :=
  ⟨f, fun p => (isMatAt_matrix_iff f).mpr (h p)⟩

def act (f : E ⟶ᵥ F) : E.Raw →ₗ[Val X] F.Raw :=
  rawAct f.fiber

theorem act_eq (f : E ⟶ᵥ F) (s : E.Raw) : f.act s = f.mat *ᵥ s := rawAct_eq ..

@[simp] theorem evalRaw_act (f : E ⟶ᵥ F) :
    evalRaw p (f.act s) = f.fiber p (evalRaw p s) := rfl

theorem regAt (f : E ⟶ᵥ F) (h : E.RegAt p s) : F.RegAt p (f.act s) :=
  (isMatAt_matrix_iff f.fiber).mp (f.regular p) s h

@[simp] theorem id_act (s : E.Raw) : E.id.act s = s := rfl

@[simp] theorem comp_act (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) (s : E.Raw) :
    (g.comp f).act s = g.act (f.act s) := rfl

theorem pullRaw_act (f : E ⟶ᵥ F) (g : AG.Hom Y X) (s : E.Raw) :
    pullRaw g (f.act s) = (f.pull g).act (pullRaw g s) := rfl

@[simp] theorem Γ_val (f : E ⟶ᵥ F) (s : E.Γ) : (f.Γ s).val = f.act s.val :=
  (act_eq ..).symm

end Hom

theorem RegAt.sum {ι : Type*} {I : Finset ι} {a : ι → E.Raw}
    (h : ∀ i ∈ I, E.RegAt p (a i)) : E.RegAt p (∑ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- Frame coordinates on raw sections. -/
def coords (E : VB X) (p : Point X) : E.Raw →ₗ[Val X] E.Raw :=
  Matrix.toLin' ((E.frame p)⁻¹).val

theorem regAt_iff_coords : E.RegAt p s ↔ ∀ i, AG.RegAt p (E.coords p s i) := Iff.rfl

theorem sum_coords (E : VB X) (p : Point X) (s : E.Raw) :
    ∑ i, E.coords p s i • E.vec p i = s := by
  have : (E.frame p).val *ᵥ E.coords p s = s := by
    change _ *ᵥ (_ *ᵥ s) = s
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  refine Eq.trans ?_ this
  funext j
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm ..)

def SectionOn (E : VB X) (U : Set (Point X)) (s : E.Raw) : Prop :=
  ∀ p ∈ U, E.RegAt p s

theorem mem_sections : s ∈ E.sections ↔ E.Section s := Iff.rfl

theorem Section.sectionOn (h : E.Section s) (U) : E.SectionOn U s := fun p _ => h p

/-- Evaluated sections regular at p span the fiber. -/
theorem fiber_induction (E : VB X) (p : Point X) (P : E.Fiber p → Prop)
    (reg : ∀ s, E.RegAt p s → P (evalRaw p s))
    (add : ∀ v w, P v → P w → P (v + w))
    (smul : ∀ (r : p.R) v, P v → P (r • v)) (v : E.Fiber p) : P v := by
  classical
  let s : E.Raw := pack (Function.update (fun q : Point X => (0 : E.Fiber q)) p v)
  have h : evalRaw p s = v := by simp [s]
  rw [← h, ← E.sum_coords p s, map_sum]
  refine Finset.sum_induction _ _ (fun a b => add a b) ?_ ?_
  · simpa using reg 0 (E.regAt_zero p)
  · intro i _
    rw [LinearMap.map_smulₛₗ]
    exact smul _ _ (reg _ (E.regAt_vec p i))

theorem fiber_ext (E : VB X) (p : Point X)
    {V : Type*} [AddCommMonoid V] [Module p.R V] {f g : E.Fiber p →ₗ[p.R] V}
    (h : ∀ s, E.RegAt p s → f (evalRaw p s) = g (evalRaw p s)) : f = g :=
  LinearMap.ext (E.fiber_induction p _ h
    (fun _ _ hu hv => by rw [map_add, map_add, hu, hv])
    (fun _ _ hu => by rw [map_smul, map_smul, hu]))

/-! ## Global sections -/

def eval (E : VB X) (p : Point X) : E.Γ →ₛₗ[p.eval] E.Fiber p where
  toFun s := evalRaw p s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_apply (s : E.Γ) : E.eval p s = evalRaw p s.val := rfl

theorem Γ_ext {s t : E.Γ} (h : ∀ p, E.eval p s = E.eval p t) : s = t :=
  Subtype.ext (raw_ext h)

def Γpull (E : VB X) (f : AG.Hom Y X) : E.Γ →ₛₗ[f.reg] (E.pull f).Γ where
  toFun s := ⟨pullRaw f s.val, s.isSection.pull f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem Γpull_val (f : AG.Hom Y X) (s : E.Γ) :
    (E.Γpull f s).val = pullRaw f s.val := rfl

@[simp] theorem eval_Γpull (f : AG.Hom Y X) (s : E.Γ) (q : Point Y) :
    (E.pull f).eval q (E.Γpull f s) = E.eval (f.point q) s := rfl

theorem Γpull_comp (f : AG.Hom Y X) (g : AG.Hom Z Y) (s : E.Γ) :
    E.Γpull (f.comp g) s = (E.pull f).Γpull g (E.Γpull f s) := rfl

section
variable {A : Type} [CommRing A] [Over A X] [Over A Y] {f : AG.Hom Y X}

def ΓpullOver (E : VB X) (hf : f.IsOver A) : E.Γ →ₗ[A] (E.pull f).Γ where
  toFun := E.Γpull f
  map_add' _ _ := rfl
  map_smul' a s := by
    simpa only [hf a] using! (E.Γpull f).map_smulₛₗ (algebraMap A (O X) a) s

@[simp] theorem ΓpullOver_apply (hf : f.IsOver A) (s : E.Γ) :
    E.ΓpullOver hf s = E.Γpull f s := rfl
end

namespace Hom

@[simp] theorem eval_Γ (f : E ⟶ᵥ F) (s : E.Γ) :
    F.eval p (f.Γ s) = f.fiber p (E.eval p s) := by
  rw [eval_apply, Γ_val, evalRaw_act, eval_apply]

@[simp] theorem id_Γ (E : VB X) : E.id.Γ = .id :=
  LinearMap.ext fun _ => Γ_ext fun _ => by simp

@[simp] theorem comp_Γ (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (g.comp f).Γ = g.Γ.comp f.Γ :=
  LinearMap.ext fun _ => Γ_ext fun _ => by simp

@[simp] theorem zero_Γ : (0 : E ⟶ᵥ F).Γ = 0 :=
  LinearMap.ext fun _ => Γ_ext fun _ => by simp

@[simp] theorem add_Γ (f g : E ⟶ᵥ F) : (f + g).Γ = f.Γ + g.Γ :=
  LinearMap.ext fun _ => Γ_ext fun _ => by simp

@[simp] theorem osmul_Γ (a : O X) (f : E ⟶ᵥ F) : (a • f).Γ = a • f.Γ :=
  LinearMap.ext fun _ => Γ_ext fun _ => by simp [Point.eval_apply]

theorem Γpull_Γ (m : E ⟶ᵥ F) (f : AG.Hom Y X) (s : E.Γ) :
    F.Γpull f (m.Γ s) = (m.pull f).Γ (E.Γpull f s) :=
  Γ_ext fun _ => by rw [eval_Γpull, eval_Γ, eval_Γ, eval_Γpull]; rfl

theorem Inj.Γ {f : E ⟶ᵥ F} (h : f.Inj) : Function.Injective f.Γ :=
  fun _ _ he => Γ_ext fun p => h p (by rw [← eval_Γ, ← eval_Γ, he])

def fiberLinear (E F : VB X) (p : Point X) :
    (E ⟶ᵥ F) →ₛₗ[p.eval] (E.Fiber p →ₗ[p.R] F.Fiber p) where
  toFun f := f.fiber p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sum_fiber {ι : Type*} (I : Finset ι) (f : ι → E ⟶ᵥ F) :
    (∑ i ∈ I, f i).fiber p = ∑ i ∈ I, (f i).fiber p :=
  map_sum (fiberLinear E F p) f I

def ΓLinear (E F : VB X) :
    (E ⟶ᵥ F) →ₗ[O X] E.Γ →ₗ[O X] F.Γ where
  toFun f := f.Γ
  map_add' := add_Γ
  map_smul' := osmul_Γ

@[simp] theorem osmul_comp (a : O X) (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (a • g).comp f = a • (g.comp f) := rfl

@[simp] theorem comp_osmul (a : O X) (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    g.comp (a • f) = a • (g.comp f) := by
  ext; simp

@[simp] theorem smul_comp {A : Type} [CommRing A] [Over A X]
    (a : A) (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (a • g).comp f = a • (g.comp f) := rfl

@[simp] theorem comp_smul {A : Type} [CommRing A] [Over A X]
    (a : A) (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    g.comp (a • f) = a • (g.comp f) :=
  comp_osmul (algebraMap A _ a) g f

def compLinear (E F G : VB X) :
    (F ⟶ᵥ G) →ₗ[O X] (E ⟶ᵥ F) →ₗ[O X] (E ⟶ᵥ G) :=
  LinearMap.mk₂ _ comp add_comp osmul_comp comp_add comp_osmul

@[simp] theorem sum_comp {ι : Type*} (I : Finset ι) (g : ι → F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (∑ i ∈ I, g i).comp f = ∑ i ∈ I, (g i).comp f :=
  map_sum ((compLinear E F G).flip f) g I

@[simp] theorem comp_sum {ι : Type*} (I : Finset ι) (g : F ⟶ᵥ G) (f : ι → E ⟶ᵥ F) :
    g.comp (∑ i ∈ I, f i) = ∑ i ∈ I, g.comp (f i) :=
  map_sum (compLinear E F G g) f I

@[simp] theorem neg_comp (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (-g).comp f = -(g.comp f) := rfl
@[simp] theorem comp_neg (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    g.comp (-f) = -(g.comp f) :=
  map_neg (compLinear E F G g) f

@[simp] theorem sub_comp (g g' : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (g - g').comp f = g.comp f - g'.comp f := rfl
@[simp] theorem comp_sub (g : F ⟶ᵥ G) (f f' : E ⟶ᵥ F) :
    g.comp (f - f') = g.comp f - g.comp f' :=
  map_sub (compLinear E F G g) f f'

def pullLinear (E F : VB X) (g : AG.Hom Y X) :
    (E ⟶ᵥ F) →ₛₗ[g.reg] (E.pull g ⟶ᵥ F.pull g) where
  toFun f := f.pull g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem zero_pull (g : AG.Hom Y X) : (0 : E ⟶ᵥ F).pull g = 0 := rfl

@[simp] theorem add_pull (f f' : E ⟶ᵥ F) (g : AG.Hom Y X) :
    (f + f').pull g = f.pull g + f'.pull g := rfl

@[simp] theorem sum_pull {ι : Type*} (I : Finset ι) (f : ι → E ⟶ᵥ F) (g : AG.Hom Y X) :
    (∑ i ∈ I, f i).pull g = ∑ i ∈ I, (f i).pull g :=
  map_sum (pullLinear E F g) f I

@[simp] theorem osmul_pull (a : O X) (f : E ⟶ᵥ F) (g : AG.Hom Y X) :
    (a • f).pull g = g.reg a • f.pull g := rfl

theorem smul_pull {A : Type} [CommRing A] [Over A X] [Over A Y]
    (a : A) (f : E ⟶ᵥ F) {g : AG.Hom Y X} (hg : g.IsOver A) :
    (a • f).pull g = a • f.pull g := by
  simpa only [hg a] using! osmul_pull (algebraMap A _ a) f g

end Hom

namespace Iso

def Γ (e : E ≃ᵥ F) : E.Γ ≃ₗ[O X] F.Γ :=
  LinearEquiv.ofLinearMap e.hom.Γ e.inv.Γ
    (by rw [← Hom.comp_Γ, e.hom_inv, Hom.id_Γ])
    (by rw [← Hom.comp_Γ, e.inv_hom, Hom.id_Γ])

theorem Γ_apply (e : E ≃ᵥ F) (s : E.Γ) : e.Γ s = e.hom.Γ s := rfl

@[simp] theorem eval_Γ (e : E ≃ᵥ F) (s : E.Γ) :
    F.eval p (e.Γ s) = e.fiber p (E.eval p s) :=
  e.hom.eval_Γ s

@[simp] theorem refl_hom (E : VB X) : (refl E).hom = E.id := rfl
@[simp] theorem refl_inv (E : VB X) : (refl E).inv = E.id := rfl

variable (e : E ≃ᵥ F) (d : F ≃ᵥ G)

@[simp] theorem symm_hom : e.symm.hom = e.inv := rfl
@[simp] theorem symm_inv : e.symm.inv = e.hom := rfl
@[simp] theorem trans_hom : (e.trans d).hom = d.hom.comp e.hom := rfl
@[simp] theorem trans_inv : (e.trans d).inv = e.inv.comp d.inv := rfl
@[simp] theorem pull_hom (g : AG.Hom Y X) : (e.pull g).hom = e.hom.pull g := rfl
@[simp] theorem pull_inv (g : AG.Hom Y X) : (e.pull g).inv = e.inv.pull g := rfl

@[simp] theorem trans_symm : e.trans e.symm = refl E := ext e.inv_hom
@[simp] theorem symm_trans : e.symm.trans e = refl F := ext e.hom_inv

@[simp] theorem trans_fiber : (e.trans d).fiber p = (e.fiber p).trans (d.fiber p) := rfl
@[simp] theorem symm_fiber : e.symm.fiber p = (e.fiber p).symm := rfl

theorem hom_fiber : e.hom.fiber p = (e.fiber p).toLinearMap := rfl
theorem inv_fiber : e.inv.fiber p = (e.fiber p).symm.toLinearMap := rfl

@[simp] theorem hom_fiber_inv_fiber (v : F.Fiber p) :
    e.hom.fiber p (e.inv.fiber p v) = v :=
  (e.fiber p).apply_symm_apply v

@[simp] theorem inv_fiber_hom_fiber (v : E.Fiber p) :
    e.inv.fiber p (e.hom.fiber p v) = v :=
  (e.fiber p).symm_apply_apply v

end Iso

end OAI.NumberTheory.BSD.AG.VB
