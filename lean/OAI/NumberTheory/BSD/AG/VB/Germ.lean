module
public import OAI.NumberTheory.BSD.AG.VB.Section
public import OAI.NumberTheory.BSD.AG.Space.Germ
import Mathlib.Order.Filter.Finite

/-!
# Vector bundle stalks

In the chosen frame at p, the stalk is free over `Germ p`.
`germ` sends regular sections onto the stalk and detects equality
on a neighborhood, and `stalkEval` evaluates to the fiber.

We include the local Hom-stalk theorem for morphisms defined near p:
equality on stalks implies equality near p, and every linear map
comes from a morphism defined near p.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB
open Filter Topology
open scoped Matrix

variable {X Y : Space} {E F G : VB X} {p : Point X} {s t : E.Raw}

/-! ## Frame on fiber -/

def frameFiber (E : VB X) (p q : Point X) : E.Fiber q ≃ₗ[q.R] E.Fiber q :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin' ((E.frame p).val.map (Val.eval q.x)))
    (Matrix.toLin' (((E.frame p)⁻¹).val.map (Val.eval q.x)))
    (by rw [← Matrix.toLin'_mul, ← Matrix.map_mul]; simp)
    (by rw [← Matrix.toLin'_mul, ← Matrix.map_mul]; simp)

theorem evalRaw_coords (E : VB X) (p q : Point X) (s : E.Raw) :
    evalRaw q (E.coords p s) = (E.frameFiber p q).symm (evalRaw q s) :=
  evalRaw_mulVec _

theorem evalRaw_vec (E : VB X) (p q : Point X) (i) :
    evalRaw q (E.vec p i) = E.frameFiber p q (Pi.single i 1) :=
  (Matrix.mulVec_single_one ((E.frame p).val.map (Val.eval q.x)) i).symm

@[simp] theorem coords_vec (E : VB X) (p : Point X) (i) :
    E.coords p (E.vec p i) = Pi.single i 1 :=
  raw_ext fun q => by
    rw [evalRaw_coords, evalRaw_vec, LinearEquiv.symm_apply_apply]
    funext j; simp [Pi.single_apply, evalRaw_apply]; split <;> rfl

def vecBasis (E : VB X) (p q : Point X) : Module.Basis E.ι q.R (E.Fiber q) :=
  (Pi.basisFun q.R E.ι).map (E.frameFiber p q)

theorem vecBasis_apply (E : VB X) (p q : Point X) (i) :
    E.vecBasis p q i = evalRaw q (E.vec p i) := by
  simp [vecBasis, evalRaw_vec]

/-! ## Stalk -/

abbrev Stalk (E : VB X) (p : Point X) := E.ι → Germ p

def germ (E : VB X) (p : Point X) (s : E.Raw) : E.Stalk p :=
  fun i => Germ.mouth p (E.coords p s i)

theorem germ_congr (h : ∀ᶠ q in 𝓝 p, evalRaw q s = evalRaw q t) :
    E.germ p s = E.germ p t := by
  funext i
  apply Germ.mouth_congr
  filter_upwards [h] with q hq
  exact congrFun (by rw [evalRaw_coords, evalRaw_coords, hq] :
    evalRaw q (E.coords p s) = evalRaw q (E.coords p t)) i

theorem germ_eq (hs : E.RegAt p s) (ht : E.RegAt p t) :
    E.germ p s = E.germ p t ↔ ∀ᶠ q in 𝓝 p, evalRaw q s = evalRaw q t := by
  refine ⟨fun h => ?_, germ_congr⟩
  filter_upwards [eventually_all.mpr fun i => (Germ.mouth_eq (hs i) (ht i)).mp (congrFun h i)]
    with q hq
  exact (E.frameFiber p q).symm.injective (by rw [← evalRaw_coords, ← evalRaw_coords]; exact funext hq)

theorem germ_surj (E : VB X) (p : Point X) (v : E.Stalk p) :
    ∃ s, E.RegAt p s ∧ E.germ p s = v := by
  choose t ht he using fun i => Germ.mouth_surj (v i)
  refine ⟨(E.frame p).val *ᵥ t, ?_⟩
  unfold germ
  simp only [regAt_iff_coords, coords, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Units.inv_mul, Matrix.one_mulVec]
  exact ⟨ht, funext he⟩

@[simp] theorem germ_zero : E.germ p 0 = 0 := funext fun _ => by simp [germ]

@[simp] theorem germ_vec (E : VB X) (p : Point X) (i) :
    E.germ p (E.vec p i) = Pi.single i 1 := by
  funext j
  simp [germ, Pi.single_apply]
  split <;> simp

theorem germ_add (hs : E.RegAt p s) (ht : E.RegAt p t) :
    E.germ p (s+t) = E.germ p s + E.germ p t :=
  funext fun i => by simp [germ]; exact Germ.mouth_add (hs i) (ht i)

theorem germ_smul (hs : E.RegAt p s) {a : Val X} (ha : AG.RegAt p a) :
    E.germ p (a • s) = Germ.mouth p a • E.germ p s :=
  funext fun i => by simp [germ]; exact Germ.mouth_mul ha (hs i)

theorem germ_sum {ι : Type*} {I : Finset ι} {a : ι → E.Raw} (h : ∀ i ∈ I, E.RegAt p (a i)) :
    E.germ p (∑ i ∈ I, a i) = ∑ i ∈ I, E.germ p (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, germ_add h.1 (.sum h.2), ih h.2]

theorem germ_pull {f : AG.Hom Y X} {q : Point Y} (hs : E.RegAt (f.point q) s) (i) :
    (E.pull f).germ q (pullRaw f s) i = f.germ q (E.germ (f.point q) s i) := by
  have hh : (E.pull f).coords q (pullRaw f s) = pullRaw f (E.coords (f.point q) s) :=
    (pullRaw_mulVec (((E.frame (f.point q))⁻¹).val) f).symm
  rw [germ, hh]
  exact (f.germ_mouth q (hs i)).symm

def stalkEval (E : VB X) (p : Point X) : E.Stalk p →ₛₗ[Germ.eval p] E.Fiber p where
  toFun v := E.frameFiber p p (fun i => Germ.eval p (v i))
  map_add' v w := by
    rw [← map_add]
    exact congrArg _ (funext fun i => map_add _ _ _)
  map_smul' a v := by
    rw [← map_smul]
    exact congrArg _ (funext fun i => map_mul _ _ _)

theorem stalkEval_apply (E : VB X) (p : Point X) (v) :
    E.stalkEval p v = E.frameFiber p p (fun i => Germ.eval p (v i)) := rfl

theorem stalkEval_germ (hs : E.RegAt p s) :
    E.stalkEval p (E.germ p s) = evalRaw p s := by
  rw [stalkEval_apply, ← LinearEquiv.eq_symm_apply, ← evalRaw_coords]
  exact funext fun i => Germ.eval_mouth (hs i)

/-! ## Morphisms near p -/

def HomAt (p : Point X) (f : E.RawLin F) : Prop :=
  E.IsMatAt F p (matrix f)

variable {f f' : E.RawLin F}

theorem Hom.atFiber (f : E ⟶ᵥ F) (p) : HomAt p f.fiber := f.regular p

theorem homAt_vec (h : ∀ i, F.RegAt p (rawAct f (E.vec p i))) : HomAt p f := by
  simp only [rawAct_eq f] at h
  exact isMatAt_of_vec h

theorem HomAt.act (h : HomAt p f) (hs : E.RegAt p s) : F.RegAt p (rawAct f s) :=
  (isMatAt_matrix_iff f).mp h s hs

theorem HomAt.congr (h : HomAt p f) (he : ∀ᶠ q in 𝓝 p, f q = f' q) : HomAt p f' :=
  IsMatAt.congr h (he.mono fun q hq => by rw [matrix_eval, matrix_eval, hq])

theorem HomAt.eventually (h : HomAt p f) : ∀ᶠ q in 𝓝 p, HomAt q f :=
  IsMatAt.eventually h

def rawComp (g : F.RawLin G) (f : E.RawLin F) : E.RawLin G :=
  fun p => (g p).comp (f p)

theorem HomAt.comp {g : F.RawLin G} (hg : HomAt p g) (hf : HomAt p f) :
    HomAt p (rawComp g f) := by
  unfold rawComp
  rw [HomAt, matrix_comp]
  exact IsMatAt.comp hg hf

/-! ## Stalk maps -/

def stalkRaw (p : Point X) (f : E.RawLin F) : E.Stalk p →ₗ[Germ p] F.Stalk p :=
  (Pi.basisFun (Germ p) E.ι).constr (Germ p) (fun i => F.germ p (rawAct f (E.vec p i)))

theorem stalkRaw_vec (p : Point X) (f : E.RawLin F) (i) :
    stalkRaw p f (E.germ p (E.vec p i)) = F.germ p (rawAct f (E.vec p i)) := by
  rw [germ_vec, ← Pi.basisFun_apply, stalkRaw, Module.Basis.constr_basis]

theorem stalkRaw_germ (hf : HomAt p f) (hs : E.RegAt p s) :
    stalkRaw p f (E.germ p s) = F.germ p (rawAct f s) := by
  have he i : E.RegAt p (E.coords p s i • E.vec p i) := (E.regAt_vec p i).smul_val (hs i)
  rw [← E.sum_coords p s, germ_sum (fun i _ => he i), map_sum, map_sum,
    germ_sum (fun i _ => hf.act (he i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : AG.RegAt p (E.coords p s i) := hs i
  rw [germ_smul (E.regAt_vec p i) hc, map_smul, stalkRaw_vec, map_smul,
    germ_smul (hf.act (E.regAt_vec p i)) hc]

theorem stalkEval_stalkRaw (hf : HomAt p f) (v) :
    F.stalkEval p (stalkRaw p f v) = f p (E.stalkEval p v) := by
  obtain ⟨s, hs, rfl⟩ := E.germ_surj p v
  rw [stalkRaw_germ hf hs, stalkEval_germ (hf.act hs), stalkEval_germ hs, evalRaw_rawAct]

theorem stalkRaw_comp {g : F.RawLin G} (hg : HomAt p g) (hf : HomAt p f) :
    stalkRaw p (rawComp g f) = (stalkRaw p g).comp (stalkRaw p f) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨s, hs, rfl⟩ := E.germ_surj p v
  rw [stalkRaw_germ (hg.comp hf) hs, LinearMap.comp_apply, stalkRaw_germ hf hs,
    stalkRaw_germ hg (hf.act hs)]
  rfl

theorem stalkRaw_id : stalkRaw p E.id.fiber = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨s, hs, rfl⟩ := E.germ_surj p v
  rw [stalkRaw_germ (E.id.atFiber p) hs]; rfl

theorem stalkRaw_eq (h : HomAt p f) (h' : HomAt p f') :
    stalkRaw p f = stalkRaw p f' ↔ ∀ᶠ q in 𝓝 p, f q = f' q := by
  constructor
  · intro he
    have hi i := (germ_eq (h.act (E.regAt_vec p i)) (h'.act (E.regAt_vec p i))).mp
      (by rw [← stalkRaw_vec, ← stalkRaw_vec, he])
    filter_upwards [eventually_all.mpr hi] with q hq
    exact (E.vecBasis p q).ext fun i => by rw [vecBasis_apply]; exact hq i
  · intro he
    refine LinearMap.ext fun v => ?_
    obtain ⟨s, hs, rfl⟩ := E.germ_surj p v
    rw [stalkRaw_germ h hs, stalkRaw_germ h' hs]
    exact germ_congr (he.mono fun q hq => by rw [evalRaw_rawAct, evalRaw_rawAct, hq])

theorem stalkRaw_surj (a : E.Stalk p →ₗ[Germ p] F.Stalk p) :
    ∃ f : E.RawLin F, HomAt p f ∧ stalkRaw p f = a := by
  choose s hs he using fun i => F.germ_surj p (a (E.germ p (E.vec p i)))
  let f : E.RawLin F := fun q => (E.vecBasis p q).constr q.R (fun i => evalRaw q (s i))
  have hf i : rawAct f (E.vec p i) = s i :=
    raw_ext fun q => by
      rw [evalRaw_rawAct, ← vecBasis_apply]
      exact Module.Basis.constr_basis ..
  refine ⟨f, homAt_vec (fun i => by rw [hf]; exact hs i), ?_⟩
  refine (Pi.basisFun (Germ p) E.ι).ext fun i => ?_
  rw [Pi.basisFun_apply, ← E.germ_vec, stalkRaw_vec, hf, he]

namespace Hom

def stalk (f : E ⟶ᵥ F) (p : Point X) : E.Stalk p →ₗ[Germ p] F.Stalk p :=
  stalkRaw p f.fiber

theorem stalk_germ (f : E ⟶ᵥ F) (hs : E.RegAt p s) :
    f.stalk p (E.germ p s) = F.germ p (f.act s) :=
  stalkRaw_germ (f.atFiber p) hs

theorem stalk_eq (f g : E ⟶ᵥ F) (p : Point X) :
    f.stalk p = g.stalk p ↔ ∀ᶠ q in 𝓝 p, f.fiber q = g.fiber q :=
  stalkRaw_eq (f.atFiber p) (g.atFiber p)

theorem stalk_ext {f g : E ⟶ᵥ F} (h : ∀ p, f.stalk p = g.stalk p) : f = g :=
  ext fun p => ((stalk_eq f g p).mp (h p)).self_of_nhds

@[simp] theorem stalkEval_stalk (f : E ⟶ᵥ F) (p : Point X) (v) :
    F.stalkEval p (f.stalk p v) = f.fiber p (E.stalkEval p v) :=
  stalkEval_stalkRaw (f.atFiber p) v

@[simp] theorem id_stalk : E.id.stalk p = LinearMap.id := stalkRaw_id

@[simp] theorem comp_stalk (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (g.comp f).stalk p = (g.stalk p).comp (f.stalk p) :=
  stalkRaw_comp (g.atFiber p) (f.atFiber p)

theorem zero_act (s : E.Raw) : (0 : E ⟶ᵥ F).act s = 0 := rfl
theorem add_act (f g : E ⟶ᵥ F) (s : E.Raw) : (f + g).act s = f.act s + g.act s := rfl
theorem osmul_act (a : O X) (f : E ⟶ᵥ F) (s : E.Raw) : (a • f).act s = a.val • f.act s := rfl

@[simp] theorem zero_stalk : (0 : E ⟶ᵥ F).stalk p = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨s, hs, rfl⟩ := E.germ_surj p v
  rw [stalk_germ _ hs, zero_act, LinearMap.zero_apply]
  exact germ_zero

@[simp] theorem add_stalk (f g : E ⟶ᵥ F) :
    (f+g).stalk p = f.stalk p + g.stalk p := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨s, hs, rfl⟩ := E.germ_surj p v
  simp only [LinearMap.add_apply, stalk_germ _ hs, add_act]
  exact germ_add (f.regAt hs) (g.regAt hs)

theorem osmul_stalk (f : E ⟶ᵥ F) (a : O X) :
    (a • f).stalk p = algebraMap _ (Germ p) a • f.stalk p := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨s, hs, rfl⟩ := E.germ_surj p v
  simp only [LinearMap.smul_apply, stalk_germ _ hs, osmul_act, Germ.algebraMap_apply]
  exact germ_smul (f.regAt hs) (a.reg.regAt p)

end Hom
end OAI.NumberTheory.BSD.AG.VB
