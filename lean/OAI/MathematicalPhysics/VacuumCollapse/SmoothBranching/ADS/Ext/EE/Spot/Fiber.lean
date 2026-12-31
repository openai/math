module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import Mathlib.Order.Filter.Germ.Basic

/-!
# The differential algebra of regular field germs

At each point we use the ring of germs represented by fields nice at that point.
The point of doing the curvature calculations there is that the coordinate derivatives
become honest derivations; in particular we can reuse exactly the same formulas here as
for the Ward identities of the formal equations. We work both with germs and with
representatives, using the relation `Rep`.

For example, if a germ matrix `G` is represented by a field `g` invertible at
the point (`h : Frame G g`), then `h.ricci` says the Ricci curvature of `G`,
in the purely differential-algebraic sense, is represented by `Spot.ricci g`.
Then we can apply identities in `CoordD`, and use `Rep.eq` to transfer to the point
(or `Rep.iff` to transfer as germs). See `Geometry`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot

set_option autoImplicit false

public section

noncomputable section

open Filter Cal
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Spots F E] [Laws F E]
variable {x : ι → F}

@[expose] def regs (x : ι → F) : Subring (Germ (hood x) E) where
  carrier := {a | ∃ f, nice f x ∧ a = Germ.ofFun f}
  zero_mem' := ⟨_, nice_const 0, rfl⟩
  one_mem' := ⟨_, nice_const 1, rfl⟩
  add_mem' := by rintro _ _ ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩; exact ⟨_, hf.add hg, rfl⟩
  mul_mem' := by rintro _ _ ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩; exact ⟨_, hf.mul hg, rfl⟩
  neg_mem' := by rintro _ ⟨_, hf, rfl⟩; exact ⟨_, hf.neg, rfl⟩

/-- Ring of germs represented by regular fields. -/
@[expose] def Fiber (x : ι → F) (E : Type) [Field E] [Algebra F E] [Spots F E] [Laws F E] : Type :=
  regs (E := E) x

instance : CommRing (Fiber x E) :=
  inferInstanceAs (CommRing (regs (E := E) x))

namespace Fiber

private def raw : Fiber x E →+* Germ (hood x) E :=
  (regs (E := E) x).subtype

private theorem raw_injective : Function.Injective (raw (x := x) (E := E)) :=
  fun _ _ h => Subtype.ext h

/-- The field represents the germ. -/
def Rep (a : Fiber x E) (f : (ι → F) → E) : Prop :=
  raw a = Germ.ofFun f

/-- The germ of a field (junk if not regular). -/
def germ (x : ι → F) (f : (ι → F) → E) : Fiber x E := by
  classical
  exact if h : nice f x then ⟨_, f, h, rfl⟩ else 0

variable {f g : (ι → F) → E} {a b : Fiber x E}

theorem rep (hf : nice f x) : Rep (germ x f) f := by
  erw [germ, dite_eq_left hf]
  rfl

theorem exists_rep (a : Fiber x E) : ∃ f, Rep a f :=
  let ⟨_, f, _, h⟩ := a
  ⟨f, h⟩

def liftField (a : Fiber x E) : (ι → F) → E :=
  (exists_rep a).choose

theorem rep_liftField (a : Fiber x E) : Rep a (liftField a) :=
  (exists_rep a).choose_spec

namespace Rep

theorem iff (hf : Rep a f) (hg : Rep b g) : a = b ↔ f =ᶠ[hood x] g := by
  unfold Rep at hf hg
  rw [← raw_injective.eq_iff, hf, hg, Germ.coe_eq]

theorem congr (hf : Rep a f) (e : f =ᶠ[hood x] g) : Rep a g :=
  Eq.trans hf (Germ.coe_eq.mpr e)

theorem nice (hf : Rep a f) : Cal.nice f x := by
  rcases a with ⟨_, g, hg, he⟩
  exact hg.congr (Germ.coe_eq.mp (he.symm.trans hf))

theorem germ_eq (hf : Rep a f) : germ x f = a :=
  ((rep hf.nice).iff hf).mpr .rfl

theorem zero : Rep (0 : Fiber x E) (fun _ => 0) := by rfl

theorem one : Rep (1 : Fiber x E) (fun _ => 1) := by rfl

theorem two : Rep (2 : Fiber x E) (fun _ => 2) := by rfl

theorem add (hf : Rep a f) (hg : Rep b g) : Rep (a + b) (fun y => f y + g y) :=
  (map_add raw a b).trans (congrArg₂ (· + ·) hf hg)

theorem mul (hf : Rep a f) (hg : Rep b g) : Rep (a * b) (fun y => f y * g y) :=
  (map_mul raw a b).trans (congrArg₂ (· * ·) hf hg)

theorem neg (hf : Rep a f) : Rep (-a) (fun y => -f y) :=
  (map_neg raw a).trans (congrArg Neg.neg hf)

theorem sub (hf : Rep a f) (hg : Rep b g) : Rep (a - b) (fun y => f y - g y) :=
  (map_sub raw a b).trans (congrArg₂ (· - ·) hf hg)

theorem pow (hf : Rep a f) (n : ℕ) : Rep (a ^ n) (fun y => f y ^ n) :=
  (map_pow raw a n).trans (congrArg (· ^ n) hf)

theorem sum {τ : Type*} {s : Finset τ} {a : τ → Fiber x E} {f : (ι → F) → τ → E}
    (h : ∀ i, Rep (a i) (fun y => f y i)) :
    Rep (∑ i ∈ s, a i) (fun y => ∑ i ∈ s, f y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem isUnit (hf : Rep a f) (hn : f x ≠ 0) : IsUnit a := by
  have hi := rep (hf.nice.inv hn)
  exact isUnit_iff_exists_inv.mpr ⟨_, ((hf.mul hi).iff one).mpr
    ((hf.nice.eventually_ne hn).mono fun _ h => mul_inv_cancel₀ h)⟩

theorem eq [LinearOrder F] [IsStrictOrderedRing F] [City F]
    (hf : Rep a f) (hg : Rep b g) (e : a = b) : f x = g x :=
  hood_self ((hf.iff hg).mp e)

end Rep

/-- Constant germs. -/
def C (x : ι → F) : E →+* Fiber x E where
  toFun a := ⟨_, _, nice_const a, rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem rep_C (x : ι → F) (c : E) : Rep (C x c) (fun _ => c) := by
  rfl

@[no_expose] instance [Algebra ℚ E] : Algebra ℚ (Fiber x E) :=
  ((C x).comp (algebraMap ℚ E)).toAlgebra

theorem Rep.alg [Algebra ℚ E] (q : ℚ) :
    Rep (algebraMap ℚ (Fiber x E) q) (fun _ => algebraMap ℚ E q) :=
  rep_C x _

theorem Rep.half [Algebra ℚ E] :
    Rep (half : Fiber x E) (fun _ => half) :=
  Rep.alg _

/-! ## Evaluation and differentiation -/

section

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

def value : Fiber x E →+* E where
  toFun a := liftField a x
  map_zero' := (rep_liftField _).eq Rep.zero rfl
  map_one' := (rep_liftField _).eq Rep.one rfl
  map_add' a b := (rep_liftField _).eq ((rep_liftField a).add (rep_liftField b)) rfl
  map_mul' a b := (rep_liftField _).eq ((rep_liftField a).mul (rep_liftField b)) rfl

theorem Rep.value_eq (hf : Rep a f) : value a = f x :=
  (rep_liftField _).eq hf rfl

theorem Rep.isUnit_iff (hf : Rep a f) : IsUnit a ↔ f x ≠ 0 :=
  ⟨fun ha => hf.value_eq ▸ (ha.map value).ne_zero, hf.isUnit⟩

private def diff (i : ι) (a : Fiber x E) : Fiber x E :=
  germ x (D i (liftField a))

private theorem Rep.diff (hf : Rep a f) (i : ι) : Rep (Fiber.diff i a) (D i f) := by
  have h := rep_liftField a
  have e := (h.iff hf).mp rfl
  exact (rep (h.nice.diff i)).congr ((h.nice.eventually.and (hood_hood e)).mono
    fun _ hy => D_congr hy.1 hy.2 i)

variable [Algebra ℚ E]

private def deriv (i : ι) : Derivation ℚ (Fiber x E) (Fiber x E) where
  toFun := diff i
  map_add' a b := by
    have f := rep_liftField a
    have g := rep_liftField b
    exact (((f.add g).diff i).iff ((f.diff i).add (g.diff i))).mpr
      ((f.nice.eventually.and g.nice.eventually).mono fun _ h => D_add h.1 h.2 i)
  map_smul' q a := by
    change diff i (q • a) = q • diff i a
    rw [Algebra.smul_def, Algebra.smul_def]
    have c := Rep.alg (x := x) (E := E) q
    have f := rep_liftField a
    exact (((c.mul f).diff i).iff (c.mul (f.diff i))).mpr
      (f.nice.eventually.mono fun _ h => D_const_mul _ h i)
  map_one_eq_zero' :=
    ((Rep.one.diff i).iff Rep.zero).mpr (Eventually.of_forall fun _ => D_const i _)
  leibniz' a b := by
    change diff i (a * b) = a * diff i b + b * diff i a
    rw [add_comm, mul_comm b]
    have f := rep_liftField a
    have g := rep_liftField b
    exact (((f.mul g).diff i).iff (((f.diff i).mul g).add (f.mul (g.diff i)))).mpr
      ((f.nice.eventually.and g.nice.eventually).mono fun _ h => D_mul h.1 h.2 i)

/-- Coordinate derivations on germs. -/
def coord (x : ι → F) : CoordD ι (Fiber x E) where
  der := deriv
  commute i j a := by
    have f := rep_liftField a
    exact (((f.diff j).diff i).iff ((f.diff i).diff j)).mpr
      (f.nice.eventually.mono fun _ h => D_comm h i j)

theorem Rep.deriv (hf : Rep a f) (i : ι) : Rep (coord x i a) (D i f) :=
  hf.diff i

theorem isConst_C (x : ι → F) (c : E) : (coord x).IsConst (C x c) :=
  fun i => (((rep_C x c).deriv i).iff Rep.zero).mpr (Eventually.of_forall fun _ => D_const i _)

end

/-! ## Composition -/

section

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable [LinearOrder F] [IsStrictOrderedRing F] [City F]
variable {p : (ι → F) → κ → F}

private def precomp (p : (ι → F) → κ → F) (a : Fiber (p x) E) : Fiber x E :=
  germ x (fun y => liftField a (p y))

private theorem Rep.precomp {a : Fiber (p x) E} {h : (κ → F) → E}
    (ha : Rep a h) (hp : niceV p x) : Rep (Fiber.precomp p a) (fun y => h (p y)) := by
  have r := rep_liftField a
  exact (rep (r.nice.comp hp)).congr ((tendsto_hood hp).eventually ((r.iff ha).mp rfl))

def comp (hp : niceV p x) : Fiber (p x) E →+* Fiber x E where
  toFun := precomp p
  map_zero' := ((Rep.zero.precomp hp).iff Rep.zero).mpr .rfl
  map_one' := ((Rep.one.precomp hp).iff Rep.one).mpr .rfl
  map_add' a b := by
    have f := rep_liftField a
    have g := rep_liftField b
    exact (((f.add g).precomp hp).iff ((f.precomp hp).add (g.precomp hp))).mpr .rfl
  map_mul' a b := by
    have f := rep_liftField a
    have g := rep_liftField b
    exact (((f.mul g).precomp hp).iff ((f.precomp hp).mul (g.precomp hp))).mpr .rfl

theorem Rep.comp {a : Fiber (p x) E} {h : (κ → F) → E}
    (ha : Rep a h) (hp : niceV p x) : Rep (comp hp a) (fun y => h (p y)) :=
  ha.precomp hp

end

/-! ## Vector and matrix representatives -/

variable {α β : Type}

@[expose] def RepV (a : α → Fiber x E) (f : (ι → F) → α → E) :=
  ∀ i, Rep (a i) (fun y => f y i)

@[expose] def RepM (a : Matrix α β (Fiber x E)) (f : (ι → F) → Matrix α β E) :=
  ∀ i j, Rep (a i j) (fun y => f y i j)

@[expose] def germV (x : ι → F) (f : (ι → F) → α → E) : α → Fiber x E :=
  fun i => germ x (fun y => f y i)

@[expose] def germM (x : ι → F) (f : (ι → F) → Matrix α β E) : Matrix α β (Fiber x E) :=
  Matrix.of fun i j => germ x (fun y => f y i j)

section

variable {a b : α → Fiber x E} {f g : (ι → F) → α → E}

theorem repV (hf : niceV f x) : RepV (germV x f) f :=
  fun i => rep (hf i)

namespace RepV

theorem nice (hf : RepV a f) : niceV f x :=
  fun i => (hf i).nice

theorem iff [Finite α] (hf : RepV a f) (hg : RepV b g) :
    a = b ↔ f =ᶠ[hood x] g := by
  simp only [EventuallyEq, funext_iff, eventually_all]
  exact forall_congr' fun i => (hf i).iff (hg i)

theorem eq [LinearOrder F] [IsStrictOrderedRing F] [City F]
    (hf : RepV a f) (hg : RepV b g) (e : a = b) : f x = g x :=
  funext fun i => (hf i).eq (hg i) (congrFun e i)

theorem zero : RepV (0 : α → Fiber x E) (fun _ => 0) :=
  fun _ => Rep.zero

theorem add (hf : RepV a f) (hg : RepV b g) : RepV (a + b) (fun y => f y + g y) :=
  fun i => (hf i).add (hg i)

theorem sub (hf : RepV a f) (hg : RepV b g) : RepV (a - b) (fun y => f y - g y) :=
  fun i => (hf i).sub (hg i)

theorem neg (hf : RepV a f) : RepV (-a) (fun y => -f y) :=
  fun i => (hf i).neg

theorem smul {c : Fiber x E} {h : (ι → F) → E}
    (hf : RepV a f) (hh : Rep c h) : RepV (c • a) (fun y => h y • f y) :=
  fun i => hh.mul (hf i)

theorem dot [Fintype α] (hf : RepV a f) (hg : RepV b g) :
    Rep (a ⬝ᵥ b) (fun y => f y ⬝ᵥ g y) := by
  unfold dotProduct
  exact Rep.sum fun i => (hf i).mul (hg i)

end RepV
end

section

variable {a b : Matrix α β (Fiber x E)} {f g : (ι → F) → Matrix α β E}

theorem repM (hf : niceM f x) : RepM (germM x f) f :=
  fun i j => rep (hf i j)

namespace RepM

theorem nice (hf : RepM a f) : niceM f x :=
  fun i j => (hf i j).nice

theorem congr (hf : RepM a f) (e : f =ᶠ[hood x] g) : RepM a g :=
  fun i j => (hf i j).congr (e.mono fun _ h => congrArg (fun m => m i j) h)

theorem iff [Finite α] [Finite β] (hf : RepM a f) (hg : RepM b g) :
    a = b ↔ f =ᶠ[hood x] g := by
  simp only [EventuallyEq, ← Matrix.ext_iff, eventually_all]
  exact forall_congr' fun i => forall_congr' fun j => (hf i j).iff (hg i j)

theorem eq [LinearOrder F] [IsStrictOrderedRing F] [City F]
    (hf : RepM a f) (hg : RepM b g) (e : a = b) : f x = g x :=
  Matrix.ext fun i j => (hf i j).eq (hg i j) (congrArg (fun m => m i j) e)

theorem zero : RepM (0 : Matrix α β (Fiber x E)) (fun _ => 0) :=
  fun _ _ => Rep.zero

theorem add (hf : RepM a f) (hg : RepM b g) : RepM (a + b) (fun y => f y + g y) :=
  fun i j => (hf i j).add (hg i j)

theorem sub (hf : RepM a f) (hg : RepM b g) : RepM (a - b) (fun y => f y - g y) :=
  fun i j => (hf i j).sub (hg i j)

theorem neg (hf : RepM a f) : RepM (-a) (fun y => -f y) :=
  fun i j => (hf i j).neg

theorem smul {c : Fiber x E} {h : (ι → F) → E}
    (hf : RepM a f) (hh : Rep c h) : RepM (c • a) (fun y => h y • f y) :=
  fun i j => hh.mul (hf i j)

theorem transpose (hf : RepM a f) : RepM aᵀ (fun y => (f y)ᵀ) :=
  fun i j => hf j i

theorem mulVec [Fintype β] {b : β → Fiber x E} {g : (ι → F) → β → E}
    (hf : RepM a f) (hg : RepV b g) : RepV (a *ᵥ b) (fun y => f y *ᵥ g y) :=
  fun i => RepV.dot (f := fun y => f y i) (hf i) hg

theorem mul [Fintype β] {γ : Type} {b : Matrix β γ (Fiber x E)}
    {g : (ι → F) → Matrix β γ E} (hf : RepM a f) (hg : RepM b g) :
    RepM (a * b) (fun y => f y * g y) :=
  fun i j => RepV.dot (f := fun y => f y i) (g := fun y k => g y k j)
    (hf i) (fun k => hg k j)

theorem comp [LinearOrder F] [IsStrictOrderedRing F] [City F]
    {p : (ι → F) → ι → F} {a : Matrix α β (Fiber (p x) E)}
    (hf : RepM a f) (hp : niceV p x) :
    RepM (a.map (comp hp)) (fun y => f (p y)) :=
  fun i j => (hf i j).comp hp

variable {a : Matrix α α (Fiber x E)} {f : (ι → F) → Matrix α α E}

theorem one [DecidableEq α] : RepM (1 : Matrix α α (Fiber x E)) (fun _ => 1) := by
  intro i j
  by_cases e : i = j
  · subst j; simp only [Matrix.one_apply_eq]; exact Rep.one
  · simp only [Matrix.one_apply_ne e]; exact Rep.zero

theorem isSymm_iff [Finite α] (hf : RepM a f) :
    a.IsSymm ↔ ∀ᶠ y in hood x, (f y).IsSymm :=
  hf.transpose.iff hf

theorem inv [Fintype α] [DecidableEq α] (hf : RepM a f) (hn : (f x).det ≠ 0) :
    RepM a⁻¹ (fun y => (f y)⁻¹) := by
  let b := germM x (fun y => (f y)⁻¹)
  have hb : RepM b (fun y => (f y)⁻¹) := repM (hf.nice.inv hn)
  have e : a⁻¹ = b := Matrix.inv_eq_right_inv
    (((hf.mul hb).iff one).mpr
      ((hf.nice.det.eventually_ne hn).mono fun _ h => Matrix.mul_nonsing_inv _ h.isUnit))
  exact e.symm ▸ hb

end RepM
end

variable {G H : Matrix ι ι (Fiber x E)} {g h : (ι → F) → Matrix ι ι E}
variable {V : ι → Fiber x E} {v : (ι → F) → ι → E}

/-- A matrix representative invertible at the point. -/
structure Frame (G : Matrix ι ι (Fiber x E)) (g : (ι → F) → Matrix ι ι E) : Prop where
  rep : RepM G g
  det_ne : (g x).det ≠ 0

theorem frame (hg : niceM g x) (hn : (g x).det ≠ 0) : Frame (germM x g) g :=
  ⟨repM hg, hn⟩

theorem Frame.inv (hg : Frame G g) : RepM G⁻¹ (fun y => (g y)⁻¹) :=
  hg.rep.inv hg.det_ne

variable [Algebra ℚ E]

/-- `Rep` as a ring-compatible relation (ignoring costs). -/
@[expose] def rel (x : ι → F) : Rel (Fiber x E) ((ι → F) → E) where
  r _ := Rep
  mono h _ := h
  add h k := Rep.add h k
  mul h k := Rep.mul h k
  neg h := Rep.neg h
  zero := Rep.zero
  one := Rep.one
  half := Rep.half

theorem RepM.det [Fintype α] [DecidableEq α]
    {a : Matrix α α (Fiber x E)} {f : (ι → F) → Matrix α α E} (hf : RepM a f) :
    Rep a.det (fun y => (f y).det) :=
  (rel x).det_pi (p := 0) hf

theorem Frame.isUnit_det (hg : Frame G g) : IsUnit G.det :=
  hg.rep.det.isUnit hg.det_ne

theorem RepM.pair (hg : RepM G g) (hh : RepM H h) :
    Rep (pair G H) (fun y => pair (g y) (h y)) :=
  (rel x).pair_pi (p := 0) hg hh

theorem RepM.raise (hg : RepM G g) (hh : RepM H h) :
    RepM (raise G H) (fun y => raise (g y) (h y)) :=
  (rel x).raise_pi (p := 0) hg hh

theorem RepM.rev {U : Matrix ι ι (Fiber x E)} {u : (ι → F) → Matrix ι ι E}
    (hg : RepM G g) (hu : RepM U u) (hh : RepM H h) :
    RepM (rev G U H) (fun y => rev (g y) (u y) (h y)) :=
  (rel x).rev_pi (p := 0) hg hu hh

theorem Rep.linVol (hf : Rep a f) (hg : RepM G g) (hh : RepM H h) :
    Rep (linVol a G H) (fun y => linVol (f y) (g y) (h y)) :=
  (rel x).linVol_pi (p := 0) hf hg hh

/-! ## Differential expressions -/

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem Rep.ds (hf : Rep a f) :
    RepV ((coord x).ds a) (ds f) :=
  fun i => hf.deriv i

theorem RepV.dv (hv : RepV V v) (i : ι) :
    RepV ((coord x).dv V i) (fun y => dv v y i) :=
  fun j => (hv j).deriv i

theorem Rep.dds (hf : Rep a f) :
    RepM ((coord x).dds a) (dds f) :=
  fun i => hf.ds.dv i

theorem RepV.div (hv : RepV V v) :
    Rep ((coord x).div V) (div v) := by
  unfold CoordD.div Spot.div
  exact Rep.sum fun i => hv.dv i i

theorem RepM.dm (hg : RepM G g) (i : ι) :
    RepM ((coord x).dm G i) (fun y => dm g y i) :=
  fun j k => (hg j k).deriv i

theorem RepM.ddm (hg : RepM G g) (i j : ι) :
    RepM ((coord x).ddm G i j) (fun y => ddm g y i j) :=
  (hg.dm j).dm i

variable {M : Fiber x E} {μ : (ι → F) → E}

theorem Frame.density (hg : Frame G g) (Λ : E) (hμ : Rep M μ) :
    RepM ((coord x).density (C x Λ) M G) (density Λ μ g) :=
  (rel x).density_pi (p := 0) (rep_C x Λ) hμ hg.rep hg.inv hg.rep.dm hg.rep.ddm

theorem Frame.christ (hg : Frame G g) (i j k : ι) :
    Rep ((coord x).christ G i j k) (fun y => christ g y i j k) :=
  (rel x).christ_pi (p := 0) hg.inv hg.rep.dm i j k

theorem Frame.dChrist (hg : Frame G g) (i j k l : ι) :
    Rep ((coord x).dChrist G i j k l) (fun y => dChrist g y i j k l) :=
  (rel x).dChrist_pi (p := 0) hg.inv hg.rep.dm hg.rep.ddm i j k l

theorem Frame.riemannUp (hg : Frame G g) (i j k l : ι) :
    Rep ((coord x).riemannUp G i j k l) (fun y => riemannUp g y i j k l) :=
  (rel x).riemannUp_pi (p := 0) hg.inv hg.rep.dm hg.rep.ddm i j k l

theorem Frame.riemann (hg : Frame G g) (i j k l : ι) :
    Rep ((coord x).riemann G i j k l) (fun y => riemann g y i j k l) :=
  (rel x).riemann_pi (p := 0) hg.rep hg.inv hg.rep.dm hg.rep.ddm i j k l

theorem Frame.ricci (hg : Frame G g) :
    RepM ((coord x).ricci G) (ricci g) :=
  (rel x).ricci_pi (p := 0) hg.inv hg.rep.dm hg.rep.ddm

theorem Frame.scalar (hg : Frame G g) :
    Rep ((coord x).scalar G) (scalar g) :=
  (rel x).scalar_pi (p := 0) hg.inv hg.rep.dm hg.rep.ddm

theorem Frame.einstein (hg : Frame G g) (Λ : E) :
    RepM ((coord x).einstein (C x Λ) G) (einstein Λ g) :=
  (rel x).einstein_pi (p := 0) (rep_C x Λ) hg.rep hg.inv hg.rep.dm hg.rep.ddm

theorem Frame.lagr (hg : Frame G g) (Λ : E) (hμ : Rep M μ) :
    Rep ((coord x).lagr (C x Λ) M G) (lagr Λ μ g) :=
  (rel x).lagr_pi (p := 0) (rep_C x Λ) hμ hg.inv hg.rep.dm hg.rep.ddm

theorem Frame.linChrist (hg : Frame G g) (hh : RepM H h) (i j k : ι) :
    Rep ((coord x).linChrist G H i j k) (fun y => linChrist g h y i j k) :=
  (rel x).linChrist_pi (p := 0) hg.inv hg.rep.dm hh hh.dm i j k

theorem Frame.linDChrist (hg : Frame G g) (hh : RepM H h) (i j k l : ι) :
    Rep ((coord x).linDChrist G H i j k l) (fun y => linDChrist g h y i j k l) :=
  (rel x).linDChrist_pi (p := 0) hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm i j k l

theorem Frame.linRiemannUp (hg : Frame G g) (hh : RepM H h) (i j k l : ι) :
    Rep ((coord x).linRiemannUp G H i j k l) (fun y => linRiemannUp g h y i j k l) :=
  (rel x).linRiemannUp_pi (p := 0) hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm i j k l

theorem Frame.linRicci (hg : Frame G g) (hh : RepM H h) :
    RepM ((coord x).linRicci G H) (linRicci g h) :=
  (rel x).linRicci_pi (p := 0) hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm

theorem Frame.linScalar (hg : Frame G g) (hh : RepM H h) :
    Rep ((coord x).linScalar G H) (linScalar g h) :=
  (rel x).linScalar_pi (p := 0) hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm

theorem Frame.linEinstein (hg : Frame G g) (Λ : E) (hh : RepM H h) :
    RepM ((coord x).linEinstein (C x Λ) G H) (linEinstein Λ g h) :=
  (rel x).linEinstein_pi (p := 0) (rep_C x Λ) hg.rep hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm

theorem Frame.linDensity (hg : Frame G g) (Λ : E) (hμ : Rep M μ) (hh : RepM H h) :
    RepM ((coord x).linDensity (C x Λ) M G H) (linDensity Λ μ g h) :=
  (rel x).linDensity_pi (p := 0) (rep_C x Λ) hμ hg.rep hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm

theorem Frame.linLagr (hg : Frame G g) (Λ : E) (hμ : Rep M μ) (hh : RepM H h) :
    Rep ((coord x).linLagr (C x Λ) M G H) (linLagr Λ μ g h) :=
  (rel x).linLagr_pi (p := 0) (rep_C x Λ) hμ hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm

theorem Frame.boundary (hg : Frame G g) (hμ : Rep M μ) (hh : RepM H h) :
    RepV ((coord x).boundary M G H) (boundary μ g h) :=
  (rel x).boundary_pi (p := 0) hμ hg.inv hg.rep.dm hh hh.dm

theorem Frame.nabla (hg : Frame G g) (hh : RepM H h) (i : ι) :
    RepM ((coord x).nabla G H i) (fun y => nabla g h y i) :=
  (rel x).nabla_pi (p := 0) hg.christ hh hh.dm i

theorem Frame.nablaCov (hg : Frame G g) (hv : RepV V v) (i j : ι) :
    Rep ((coord x).nablaCov G V i j) (fun y => nablaCov g v y i j) :=
  (rel x).nablaCov_pi (p := 0) hg.christ hv hv.dv i j

theorem Frame.nablaVec (hg : Frame G g) (hv : RepV V v) (i j : ι) :
    Rep ((coord x).nablaVec G V i j) (fun y => nablaVec g v y i j) :=
  (rel x).nablaVec_pi (p := 0) hg.christ hv hv.dv i j

theorem Frame.divCov (hg : Frame G g) (hh : RepM H h) :
    RepV ((coord x).divCov G H) (divCov g h) :=
  (rel x).divCov_pi (p := 0) hg.inv hg.christ hh hh.dm

theorem Frame.divDen (hg : Frame G g) (hh : RepM H h) :
    RepV ((coord x).divDen G H) (divDen g h) :=
  (rel x).divDen_pi (p := 0) hg.christ hh hh.dm

theorem RepV.lieCov (hv : RepV V v) (hh : RepM H h) :
    RepM ((coord x).lieCov V H) (lieCov v h) :=
  (rel x).lieCov_pi (p := 0) hv hv.dv hh hh.dm

theorem RepV.lieDen (hv : RepV V v) (hh : RepM H h) :
    RepM ((coord x).lieDen V H) (lieDen v h) :=
  (rel x).lieDen_pi (p := 0) hv hv.dv hh hh.dm

theorem Frame.komar (hg : Frame G g) (hμ : Rep M μ) (hv : RepV V v) :
    RepM ((coord x).komar M G V) (komar μ g v) :=
  (rel x).komar_pi (p := 0) hμ hg.inv (hg.nablaVec hv)

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem twelfths_rel (x : ι → F) : (rel (E := E) x).Twelfths :=
  Rep.alg _

theorem Frame.linRiemann (hg : Frame G g) (hh : RepM H h) (i j k l : ι) :
    Rep ((coord x).linRiemann G H i j k l) (fun y => linRiemann g h y i j k l) :=
  (rel x).linRiemann_pi (p := 0) hg.rep hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm i j k l

theorem Frame.schouten (hg : Frame G g) :
    RepM ((coord x).schouten G) (schouten g) :=
  (rel x).schouten_pi (p := 0) (twelfths_rel x)
    hg.rep hg.inv hg.rep.dm hg.rep.ddm

theorem Frame.linSchouten (hg : Frame G g) (hh : RepM H h) :
    RepM ((coord x).linSchouten G H) (linSchouten g h) :=
  (rel x).linSchouten_pi (p := 0) (twelfths_rel x)
    hg.rep hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm

theorem Frame.weyl (hg : Frame G g) (i j k l : ι) :
    Rep ((coord x).weyl G i j k l) (fun y => weyl g y i j k l) :=
  (rel x).weyl_pi (p := 0) (twelfths_rel x)
    hg.rep hg.inv hg.rep.dm hg.rep.ddm i j k l

theorem Frame.linWeyl (hg : Frame G g) (hh : RepM H h) (i j k l : ι) :
    Rep ((coord x).linWeyl G H i j k l) (fun y => linWeyl g h y i j k l) :=
  (rel x).linWeyl_pi (p := 0) (twelfths_rel x)
    hg.rep hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm i j k l

section

variable {W : ι → ι → ι → ι → Fiber x E} {w : (ι → F) → ι → ι → ι → ι → E}

theorem Frame.nablaFour (hg : Frame G g) (hW : ∀ i j k l, Rep (W i j k l) (fun y => w y i j k l))
    (a i j k l : ι) :
    Rep ((coord x).nablaFour G W a i j k l) (fun y => nablaFour g w y a i j k l) := by
  unfold CoordD.nablaFour Spot.nablaFour EE.nablaFour
  refine Rep.sub ((hW i j k l).deriv a) (Rep.sum fun b => ?_)
  exact Rep.add (Rep.add
    (Rep.add ((hg.christ b a i).mul (hW ..)) ((hg.christ b a j).mul (hW ..)))
    ((hg.christ b a k).mul (hW ..))) ((hg.christ b a l).mul (hW ..))

theorem RepV.lieFour (hv : RepV V v) (hW : ∀ i j k l, Rep (W i j k l) (fun y => w y i j k l))
    (i j k l : ι) :
    Rep ((coord x).lieFour V W i j k l) (fun y => lieFour v w y i j k l) := by
  unfold CoordD.lieFour Spot.lieFour EE.lieFour
  refine Rep.sum fun a => ?_
  exact Rep.add (Rep.add (Rep.add
    (Rep.add ((hv a).mul ((hW i j k l).deriv a)) ((hv.dv i a).mul (hW ..)))
    ((hv.dv j a).mul (hW ..))) ((hv.dv k a).mul (hW ..))) ((hv.dv l a).mul (hW ..))

end

theorem Frame.nablaThree (hg : Frame G g) {T : ι → Matrix ι ι (Fiber x E)}
    {t : (ι → F) → ι → Matrix ι ι E} (ht : ∀ i, RepM (T i) (fun y => t y i)) (i j : ι) :
    RepM ((coord x).nablaThree G T i j) (fun y => nablaThree g t y i j) := by
  intro k l
  simp only [CoordD.nablaThree, Spot.nablaThree, EE.nablaThree, Matrix.of_apply]
  refine Rep.sub ((ht j).dm i k l) (Rep.sum fun a => ?_)
  exact Rep.add
    (Rep.add ((hg.christ a i j).mul (ht a k l)) ((hg.christ a i k).mul (ht j a l)))
    ((hg.christ a i l).mul (ht j k a))

theorem Frame.second (hg : Frame G g) (hh : RepM H h) (i j : ι) :
    RepM ((coord x).second G H i j) (fun y => second g h y i j) :=
  hg.nablaThree (hg.nabla hh) i j

theorem Frame.secondCov (hg : Frame G g) (hv : RepV V v) (i j k : ι) :
    Rep ((coord x).secondCov G V i j k) (fun y => secondCov g v y i j k) := by
  have e : RepM (Matrix.of ((coord x).nablaCov G V)) (fun y => Matrix.of (Spot.nablaCov g v y)) :=
    hg.nablaCov hv
  exact hg.nabla e i j k

theorem Frame.wave (hg : Frame G g) (hh : RepM H h) :
    RepM ((coord x).wave G H) (wave g h) := by
  intro k l
  simp only [CoordD.wave, Spot.wave, Matrix.sum_apply, Matrix.smul_apply]
  exact Rep.sum fun i => Rep.sum fun j => (hg.inv i j).mul (hg.second hh i j k l)

theorem Frame.waveCov (hg : Frame G g) (hv : RepV V v) :
    RepV ((coord x).waveCov G V) (waveCov g v) := by
  intro k
  simp only [CoordD.waveCov, Spot.waveCov, Finset.sum_apply, Pi.smul_apply]
  exact Rep.sum fun i => Rep.sum fun j => (hg.inv i j).mul (hg.secondCov hv i j k)

theorem Frame.hess (hg : Frame G g) (hf : Rep a f) :
    RepM ((coord x).hess G a) (hess g f) :=
  hg.nablaCov hf.ds

theorem Frame.bGauge (hg : Frame G g) (hh : RepM H h) :
    RepV ((coord x).bGauge G H) (bGauge g h) :=
  hg.divCov (hg.rep.rev hg.inv hh)

theorem Frame.deform (hg : Frame G g) (hv : RepV V v) :
    RepM ((coord x).deform G V) (deform g v) :=
  fun i j => (hg.nablaCov hv i j).add (hg.nablaCov hv j i)

section
variable {T : Matrix ι ι (Fiber x E)} {t : (ι → F) → Matrix ι ι E}

theorem Frame.varDivCov (hg : Frame G g) (hh : RepM H h) (ht : RepM T t) :
    RepV ((coord x).varDivCov G H T) (varDivCov g h t) := by
  intro i
  simp only [CoordD.varDivCov, Spot.varDivCov, Pi.add_apply]
  refine Rep.add ?_ ?_
  · exact (rel x).divCov_pi (p := 0) ((hg.inv.raise hh).neg) hg.christ ht ht.dm i
  · exact (rel x).divCov_pi (p := 0) (dh := 0) (dh' := fun _ => 0) hg.inv (hg.linChrist hh) ht
      (fun _ => RepM.zero) i

theorem Frame.varDivDen (hg : Frame G g) (hh : RepM H h) (ht : RepM T t) :
    RepV ((coord x).varDivDen G H T) (varDivDen g h t) :=
  (rel x).divDen_pi (p := 0) (dh := 0) (dh' := fun _ => 0) (hg.linChrist hh) ht
    (fun _ => RepM.zero)

end

theorem Rep.weightOne (hf : Rep a f) (hg : RepM G g) (i : ι) :
    RepM ((coord x).weightOne a G i) (fun y => weightOne f g y i) :=
  ((hg.dm i).smul hf).sub (hg.smul (Rep.two.mul (hf.ds i)))

theorem Rep.weightTwo (hf : Rep a f) (hg : RepM G g) (i j : ι) :
    RepM ((coord x).weightTwo a G i j) (fun y => weightTwo f g y i j) := by
  have six : Rep (6 : Fiber x E) (fun _ => 6) := by rfl
  have mid := ((hg.smul (hf.dds i j)).add ((hg.dm i).smul (hf.ds j))).add
    ((hg.dm j).smul (hf.ds i))
  exact (((hg.ddm i j).smul (hf.pow 2)).sub (mid.smul (Rep.two.mul hf))).add
    (hg.smul ((six.mul (hf.ds i)).mul (hf.ds j)))

/-! ## Transferring hypotheses -/

theorem RepM.isMetric_iff (hg : RepM G g) :
    IsMetric G ↔ IsMetricAt g x :=
  ⟨fun h => ⟨hg.nice, hg.isSymm_iff.mp h.isSymm, hg.det.isUnit_iff.mp h.isUnit_det⟩,
    fun h => ⟨hg.isSymm_iff.mpr h.eventually_isSymm, hg.det.isUnit h.det_ne⟩⟩

theorem Frame.isVolume_iff (hg : Frame G g) (hμ : Rep M μ) :
    (coord x).IsVolume G M ↔ IsVolumeAt g μ x := by
  have e (i : ι) := (hμ.deriv i).iff (hμ.linVol hg.inv (hg.rep.dm i))
  constructor
  · exact fun h => ⟨hμ.nice, eventually_all.mpr fun i => (e i).mp (h i)⟩
  · exact fun h i => (e i).mpr (h.compat.mono fun _ hy => hy i)

section

variable [Laws F F] {p : (ι → F) → ι → F} {J : Matrix ι ι (Fiber x E)}

theorem RepM.isJac (hp : IsChartAt p x) (hj : RepM J (jac E p)) :
    (coord (p x)).Jac (coord x) (Fiber.comp hp.nice) J := by
  refine ⟨hj.det.isUnit (hp.det_jac_ne E), fun i j k => ?_, fun i a => ?_⟩
  · exact ((hj.dm i k j).iff (hj.dm j k i)).mpr
      (hp.nice.eventually.mono fun _ h => dm_jac_symm E h i j k)
  · obtain ⟨f, hf⟩ := exists_rep a
    have h := Rep.sum (s := Finset.univ) (f := fun y j => jac E p y j i * D j f (p y))
      (fun j => (hj j i).mul ((hf.deriv j).comp hp.nice))
    refine (((hf.comp hp.nice).deriv i).iff h).mpr ?_
    filter_upwards [hp.nice.eventually, (tendsto_hood hp.nice).eventually hf.nice.eventually]
      with y hy hfy
    exact D_comp_jac hfy hy i

end

end Fiber

open Fiber

/-! Canonical witnesses in applications. -/

variable {g : (ι → F) → Matrix ι ι E} {μ : (ι → F) → E}

theorem IsSymmAt.rep (hg : IsSymmAt g x) : RepM (germM x g) g :=
  repM hg.nice

theorem IsSymmAt.germSymm (hg : IsSymmAt g x) : (germM x g).IsSymm :=
  hg.rep.isSymm_iff.mpr hg.eventually_isSymm

theorem IsMetricAt.frame (hg : IsMetricAt g x) : Frame (germM x g) g :=
  Fiber.frame hg.nice hg.det_ne

variable [Algebra ℚ E]
variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem IsMetricAt.germMetric (hg : IsMetricAt g x) : IsMetric (germM x g) :=
  hg.frame.rep.isMetric_iff.mpr hg

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem IsVolumeAt.rep (hμ : IsVolumeAt g μ x) : Rep (germ x μ) μ :=
  Fiber.rep hμ.nice

theorem IsVolumeAt.germVolume (hμ : IsVolumeAt g μ x) (hg : IsMetricAt g x) :
    (coord x).IsVolume (germM x g) (germ x μ) :=
  (hg.frame.isVolume_iff hμ.rep).mpr hμ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot
