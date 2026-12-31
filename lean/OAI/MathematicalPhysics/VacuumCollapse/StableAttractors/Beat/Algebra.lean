module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ

/-!
# The beat algebra

An algebra for the [V] J4 frequency-interaction argument.

Work at scale K near each point of S in a Euclidean domain E.

* `A K S`: strong and weak fields combined into a single differential
  algebra. Take `Good` pairs of fields (polynomial bounds), modulo
  `Dust` (smaller than any power). This lets us work with exact identities
  throughout the beat calculation, including linearized equations that
  mix strong and weak. `Rep` is the relation giving this quotient.
* `d`: action by coordinate derivatives. `res`: restriction to a
  smaller S; in particular `here` restricts to the germ at one point.
* `Split` structure: a projection `pr`, in this case onto the purely
  strong sector. Thus we can also extract the weak part `wk`, living
  here in a square-zero ideal.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak

/-- Unrestricted pair of fields (strong, weak). -/
structure Raw (E : Type) where
  f : ℋ (E → ℂ)
  w : ℋ (𝒲 (E → ℂ))

namespace Raw
variable {E : Type}

theorem ext {x y : Raw E} (hf : ∀ [Cur] z, x.f z = y.f z)
    (hw : ∀ [Cur] [Tick] z, x.w z = y.w z) : x = y := by
  cases x; cases y; congr 1
  · funext _ z; exact hf z
  · funext _ _ z; exact hw z

instance : Zero (Raw E) where
  zero := ⟨fun _ => 0, fun _ => 0⟩

@[simp] theorem f_zero [Cur] (z : E) : (0 : Raw E).f z = 0 := rfl

@[simp] theorem w_zero [Cur] [Tick] (z : E) :
    (0 : Raw E).w z = 0 := rfl

instance : One (Raw E) where
  one := ⟨fun _ => 1, fun _ => 0⟩

@[simp] theorem f_one [Cur] (z : E) : (1 : Raw E).f z = 1 := rfl

@[simp] theorem w_one [Cur] [Tick] (z : E) :
    (1 : Raw E).w z = 0 := rfl

instance : Add (Raw E) where
  add x y := ⟨fun z => x.f z + y.f z, fun z => x.w z + y.w z⟩

@[simp] theorem f_add [Cur] (x y : Raw E) (z : E) : (x + y).f z = x.f z + y.f z := rfl

@[simp] theorem w_add [Cur] [Tick] (x y : Raw E) (z : E) :
    (x + y).w z = x.w z + y.w z := rfl

instance : Sub (Raw E) where
  sub x y := ⟨fun z => x.f z - y.f z, fun z => x.w z - y.w z⟩

@[simp] theorem f_sub [Cur] (x y : Raw E) (z : E) : (x - y).f z = x.f z - y.f z := rfl

@[simp] theorem w_sub [Cur] [Tick] (x y : Raw E) (z : E) :
    (x - y).w z = x.w z - y.w z := rfl

instance : Mul (Raw E) where
  mul x y := ⟨fun z => x.f z * y.f z, fun z => x.f z * y.w z + y.f z * x.w z⟩

@[simp] theorem f_mul [Cur] (x y : Raw E) (z : E) : (x * y).f z = x.f z * y.f z := rfl

@[simp] theorem w_mul [Cur] [Tick] (x y : Raw E) (z : E) :
    (x * y).w z = x.f z * y.w z + y.f z * x.w z := rfl

instance : Neg (Raw E) where
  neg x := ⟨fun z => -x.f z, fun z => -x.w z⟩

@[simp] theorem f_neg [Cur] (x : Raw E) (z : E) : (-x).f z = -x.f z := rfl

@[simp] theorem w_neg [Cur] [Tick] (x : Raw E) (z : E) :
    (-x).w z = -x.w z := rfl

instance : CommRing (Raw E) := by
  refine {
    nsmul := nsmulRec
    zsmul := zsmulRec
    sub_eq_add_neg := ?_
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    add_comm := ?_
    mul_assoc := ?_
    one_mul := ?_
    mul_one := ?_
    zero_mul := ?_
    mul_zero := ?_
    left_distrib := ?_
    right_distrib := ?_
    neg_add_cancel := ?_
    mul_comm := ?_
  }
  all_goals
    intros
    apply ext <;> intros <;>
      simp only [f_zero, w_zero, f_one, w_one, f_add, w_add, f_mul, w_mul,
        f_sub, w_sub, f_neg, w_neg] <;> ring

@[simp] theorem f_mk [Cur] (f w) (z : E) : (mk f w).f z = f z := rfl
@[simp] theorem w_mk [Cur] [Tick] (f w) (z : E) : (mk f w).w z = w z := rfl

def const : ℂ →+* Raw E where
  toFun c := ⟨fun _ => c, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by apply ext <;> intros <;> simp
  map_mul' _ _ := by apply ext <;> intros <;> simp

instance : Algebra ℚ (Raw E) :=
  (const.comp (algebraMap ℚ ℂ)).toAlgebra

end Raw

section
variable {E : Type} [TopologicalSpace E] {S T : Set E}

/-- Quantifier: near each point of S (on sufficiently small patches). -/
def along (S : Set E) : Filter (Set E) := (𝓟 S).bind patches

theorem along_iff {p : Set E → Prop} :
    (∀ᶠ U in along S, p U) ↔ ∀ x ∈ S, ∀ᶠ U in patches x, p U := Iff.rfl

theorem along_mono (h : S ⊆ T) : along S ≤ along T :=
  fun _ h' _ hx => h' (h hx)

theorem along_point {x} (hx : x ∈ S) : patches x ≤ along S :=
  fun _ h => h hx

@[simp] theorem along_singleton (x : E) : along {x} = patches x :=
  le_antisymm (fun _ h _ hx => (Set.mem_singleton_iff.mp hx).symm ▸ h)
    (along_point rfl)

theorem along_open (S : Set E) : ∀ᶠ U in along S, IsOpen U :=
  fun x _ => patches_open x
end

open MeasureTheory

open scoped Accelerate

/-- Bundle our Euclidean domain assumptions to keep proof terms
and elaboration involving `A` light. Use only on spaces with canonical
choice of axes and volume, matching the unbundled instances. For abstract
spaces use `open scoped Room` to enable these projections as instances. -/
class Room (E : Type) (ι : outParam Type) [outParam (Fintype ι)] where
  [add : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [ms : MeasureSpace E]
  [borel : BorelSpace E]
  [axes : Axes E ι]
  [vol : IsAxesVolume E]

namespace Room

attribute [reducible] add space ms axes
attribute [scoped instance 10] add space ms borel axes vol

@[reducible] instance {n} : Room (Fin n → ℝ) (Fin n) := {}

attribute [local instance low] Axes.finiteDimensional
@[reducible] instance {E F ι κ} [Fintype ι] [Fintype κ] [Room E ι] [Room F κ] :
    Room (E × F) (ι ⊕ κ) := {}

end Room

open scoped Room

variable {E ι : Type} [Fintype ι] [Room E ι]
  {K : Scale} {U S T : Set E} {r s : Raw E}

def Good (K : Scale) (S : Set E) (r : Raw E) : Prop :=
  ∀ᶠ U in along S, Poly K U r.f ∧ WPoly K U r.w

def Dust (K : Scale) (S : Set E) (r : Raw E) : Prop :=
  ∀ᶠ U in along S, Tiny K U r.f ∧ WTiny K U r.w

@[no_expose] def stage (K : Scale) (S : Set E) : Stage (Raw E) where
  Ok := Good K S
  Small := Dust K S
  zero := Eventually.of_forall fun _ => ⟨.zero, .zero⟩
  ok h := h.mono fun _ h => ⟨h.1.poly, h.2.poly⟩
  rat q := Eventually.of_forall fun _ => ⟨.const₀ (algebraMap ℚ ℂ q), .zero⟩
  add h g := (h.and g).mono fun _ ⟨h, g⟩ => ⟨h.1.add g.1, h.2.add g.2⟩
  mul h g := (h.and g).mono fun _ ⟨h, g⟩ =>
    ⟨h.1.mul g.1, (g.2.mul_left h.1).add (h.2.mul_left g.1)⟩
  small_add h g := (h.and g).mono fun _ ⟨h, g⟩ => ⟨h.1.add g.1, h.2.add g.2⟩
  small_mul h g := (h.and g).mono fun _ ⟨h, g⟩ =>
    ⟨g.1.mul_left h.1, (g.2.mul_left h.1).add (h.2.mul_tiny_left g.1)⟩

abbrev A (K : Scale) (S : Set E) := (stage K S).Out

variable {a b : A K S}

abbrev Rep (r : Raw E) (a : A K S) := Stage.Rel r a

abbrev embed (K : Scale) (S : Set E) (r : Raw E) : A K S := (stage K S).out r

theorem Stage.Rel.good (h : Rep r a) : Good K S r := h.ok

theorem Good.rep (h : Good K S r) : Rep r (embed K S r) := Stage.rel_out h

lemma stage_ok : (stage K S).Ok r ↔ Good K S r := .rfl
lemma stage_small : (stage K S).Small r ↔ Dust K S r := .rfl

lemma rep_zero_iff : Rep r (0 : A K S) ↔ Dust K S r := Stage.rel_zero_iff

theorem Stage.Rel.small (hr : Rep r a) (hs : Rep s a) : Dust K S (r-s) :=
  (hr.eq hs).mp rfl

/-- Equality as germs (still *before* quotienting out dust). -/
def Agrees (S : Set E) (r s : Raw E) : Prop :=
  ∀ᶠ U in along S, Ev (U.EqOn r.f s.f ∧ WEqOn r.w s.w U)

theorem Stage.Rel.agree (hr : Rep r a) (h : Agrees S r s) : Rep s a := by
  refine hr.change (stage_small.mpr ?_)
  filter_upwards [h, along_open S] with U h ho
  refine ⟨fun _ => Bound.zero.congr ho (h.mono fun h _ hx => (sub_eq_zero.mpr (h.1 hx).symm).symm),
    fun _ => WBound.zero.congr ho (h.mono fun h x hx => ?_)⟩
  let := Axes.finiteDimensional (E := E)
  have e := h.2 x hx
  simpa only [sub_self] using! e.sub e.left.refl

theorem Dust.zeroOn
    (h : ∀ᶠ U in along S, Ev (U.EqOn r.f 0 ∧ ∀ [Tick], U.EqOn r.w 0)) :
    Dust K S r := by
  filter_upwards [h, along_open S] with U h ho
  exact ⟨fun _ => Bound.zero.congr ho (h.mono fun h => h.1.symm),
    fun _ => WBound.zero.eqOn ho (h.mono fun h => fun hx => (h.2 hx).symm)⟩

theorem Dust.sub
    (h : ∀ᶠ U in along S, Ev (U.EqOn r.f s.f ∧ ∀ [Tick], U.EqOn r.w s.w)) :
    Dust K S (r-s) :=
  .zeroOn (h.mono fun _ h => h.mono fun h =>
    ⟨fun _ hx => sub_eq_zero.mpr (h.1 hx), fun hx => sub_eq_zero.mpr (h.2 hx)⟩)

theorem Stage.Rel.eqOn (hr : Rep r a) (hs : Rep s b)
    (h : ∀ᶠ U in along S, Ev (U.EqOn r.f s.f ∧ ∀ [Tick], U.EqOn r.w s.w)) : a = b :=
  (hr.eq hs).mpr (Dust.sub h)

theorem Stage.Rel.congr (hr : Rep r a)
    (h : ∀ᶠ U in along S, Ev (U.EqOn s.f r.f ∧ ∀ [Tick], U.EqOn s.w r.w)) : Rep s a :=
  hr.change (Dust.sub h)

/-! ### Partial derivatives -/

theorem Stage.Rel.smooth (hr : Rep r a) :
    ∀ᶠ U in along S, Ev (COn ⊤ r.f U ∧ ∀ [Tick], COn ⊤ r.w U) :=
  hr.good.mono fun _ h => h.1.smooth.and (h.2.valid.mono fun h => h.smooth)

theorem Stage.Rel.diff (hr : Rep r a) :
    ∀ᶠ U in along S, Ev (∀ x ∈ U,
      DifferentiableAt ℝ r.f x ∧ ∀ [Tick], DifferentiableAt ℝ r.w x) :=
  hr.smooth.mono fun _ h => h.mono fun h x hx =>
    ⟨(h.1 x hx).diff le_top, (h.2 x hx).diff le_top⟩

def Raw.d (i : ι) (r : Raw E) : Raw E := ⟨pd i r.f, pd i r.w⟩

theorem Good.d (hr : Good K S r) (i : ι) : Good K S (r.d i) :=
  hr.mono fun _ h => ⟨h.1.pd i, h.2.pd i⟩

theorem Dust.d (hr : Dust K S r) (i : ι) : Dust K S (r.d i) :=
  hr.mono fun _ h => ⟨h.1.pd i, h.2.pd i⟩

private theorem rep_d (hr : Rep r a) (i : ι) :
    Rep (r.d i) (embed K S (a.rep.d i)) := by
  have hd := (hr.good.d i).rep
  have hd' := (a.rel.good.d i).rep
  suffices embed K S (r.d i) - embed K S (a.rep.d i) = 0 by
    rw [← sub_eq_zero.mp this]
    exact hd
  apply (hd.sub hd').eqOn (Stage.rel_zero_iff.mpr ((hr.small a.rel).d i))
  filter_upwards [hr.diff, a.rel.diff] with U h g
  evt [h, g]
  exact ⟨fun x hx => (pd_sub i (h x hx).1 (g x hx).1).symm,
    fun hx => (pd_sub i (h _ hx).2 (g _ hx).2).symm⟩

@[no_expose] def d : Diff ι (A K S) where
  D i a := embed K S (a.rep.d i)
  add i x y := by
    apply (rep_d (x.rel.add y.rel) i).eqOn ((rep_d x.rel i).add (rep_d y.rel i))
    filter_upwards [x.rel.diff, y.rel.diff] with U h g
    evt [h, g]
    exact ⟨fun x hx => pd_add i (h x hx).1 (g x hx).1, fun hx => pd_add i (h _ hx).2 (g _ hx).2⟩
  mul i x y := by
    apply (rep_d (x.rel.mul y.rel) i).eqOn
      (((rep_d x.rel i).mul y.rel).add (x.rel.mul (rep_d y.rel i)))
    filter_upwards [x.rel.diff, y.rel.diff] with U h g
    evt [h, g]
    refine ⟨fun x hx => pd_mul i (h x hx).1 (g x hx).1, ?_⟩
    intro _ z hz
    obtain ⟨h, h'⟩ := h z hz
    obtain ⟨g, g'⟩ := g z hz
    refine (pd_add i (h.fun_mul g') (g.fun_mul h')).trans ?_
    rw [pd_mul i h g', pd_mul i g h']
    simp only [Raw.w_add, Raw.w_mul, Raw.d]
    ring
  swap i j x := by
    apply (rep_d (rep_d x.rel j) i).eqOn (rep_d (rep_d x.rel i) j)
    refine x.rel.smooth.mono fun _ h => h.mono fun h =>
      ⟨fun x hx => pd_comm i j ((h.1 x hx).lower le_top),
       fun hx => pd_comm i j ((h.2 _ hx).lower le_top)⟩

theorem Stage.Rel.d (hr : Rep r a) (i : ι) : Rep (r.d i) (d i a) :=
  rep_d hr i

/-! ### Restriction -/

private theorem respects_id (h : T ⊆ S) : (stage K S).Respects (stage K T) (.id _) where
  ok _ g := along_mono h g
  small _ g := along_mono h g

@[no_expose] def res (h : T ⊆ S) : A K S →+* A K T := (respects_id h).map

theorem Stage.Rel.res (hr : Rep r a) (h : T ⊆ S) : Rep r (res h a) :=
  hr.map (respects_id h)

theorem res_d (h : T ⊆ S) (i) (a : A K S) : res h (d i a) = d i (res h a) :=
  ((a.rel.d i).res h).unique ((a.rel.res h).d i)

@[simp] theorem res_res (g : U ⊆ T) (h : T ⊆ S) (a : A K S) :
    res g (res h a) = res (g.trans h) a :=
  ((a.rel.res h).res g).unique (a.rel.res _)

@[simp] theorem res_self (a : A K S) : res (show S ⊆ S from le_rfl) a = a :=
  (a.rel.res _).unique a.rel

abbrev here {x} (h : x ∈ S) : A K S →+* A K {x} := res (Set.singleton_subset_iff.mpr h)

theorem eq_here (h : ∀ x (hx : x ∈ S), here hx a = here hx b) : a = b := by
  apply (a.rel.eq b.rel).mpr
  intro x hx
  have h' : Dust K {x} (a.rep - b.rep) := ((a.rel.res _).eq (b.rel.res _)).mp (h x hx)
  exact along_point (S := {x}) rfl h'

/-! ### Weak parts -/

/-- A projection. -/
class Split (R : Type) [outParam (CommRing R)] where
  pr : R →+* R
  pr_pr : ∀ x, pr (pr x) = pr x

export Split (pr pr_pr)

attribute [simp] pr_pr

section

variable {R : Type} [CommRing R] [Split R] {x : R}

def wk : R →+ R where
  toFun x := x - pr x
  map_zero' := by simp
  map_add' _ _ := by rw [map_add]; ring

theorem wk_def (x : R) : wk x = x - pr x := rfl

@[simp] theorem pr_wk (x : R) : pr (wk x) = 0 := by simp [wk_def]

theorem wk_of (h : pr x = 0) : wk x = x := by simp [wk_def, h]

def Compatible {ι : Type} (D : Diff ι R) : Prop :=
  ∀ i x, pr (D i x) = D i (pr x)

variable [Algebra ℚ R] {J : Stage R}

abbrev Stage.split (h : J.Respects J pr) : Split J.Out where
  pr := h.map
  pr_pr x := by
    symm; apply (x.rel.map h).unique
    simpa only [pr_pr] using (x.rel.map h).map h

end

instance : Split (Raw E) where
  pr := {
    toFun := fun r => ⟨r.f, 0⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := by intros; apply Raw.ext <;> intros <;> simp
    map_mul' := by intros; apply Raw.ext <;> intros <;> simp
  }
  pr_pr _ := rfl

theorem respects_pr : (stage K S).Respects (stage K S) pr where
  ok _ h := (show Good .. from h).mono fun _ h => ⟨h.1, .zero⟩
  small _ h := (show Dust .. from h).mono fun _ h => ⟨h.1, .zero⟩

instance : Split (A K S) := Stage.split respects_pr

theorem Stage.Rel.project (hr : Rep r a) : Rep (pr r) (pr a) :=
  hr.map respects_pr

theorem Stage.Rel.tangent (hr : Rep r a) : Rep (wk r) (wk a) :=
  hr.sub hr.project

omit ι [Fintype ι] [Room E ι] in
@[simp] theorem Raw.pr_def (r : Raw E) : pr r = ⟨r.f, 0⟩ := rfl

omit ι [Fintype ι] [Room E ι] in
@[simp] theorem Raw.wk_def (r : Raw E) : wk r = ⟨0, r.w⟩ := by
  apply ext <;> intros <;> simp [Beat.wk_def]

theorem compat_d : Compatible (d : Diff ι (A K S)) := by
  intro i x
  have h : pr (x.rep.d i) = (pr x.rep).d i := by
    apply Raw.ext
    · intros; rfl
    · intros; exact (pd_const i 0).symm
  exact ((x.rel.d i).project).unique (h.symm ▸ x.rel.project.d i)

theorem res_pr (h : T ⊆ S) (a : A K S) : res h (pr a) = pr (res h a) :=
  (a.rel.project.res h).unique (a.rel.res h).project

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
