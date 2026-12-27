module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.BoxFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.Melodic
public import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Spaces, projectivity and splitting

Internal to CY-Free: the category of coefficient Banach modules used
in this proof, and splitting of bounded exact complexes of projectives.
Completed tensors from ℚp are projective, by the universal property and
topological bases over ℚp. We work with ultrametric Banach algebras and
modules throughout.

With the cone quasi-isomorphism criterion this allows us e.g. to cross
from an abstract finite free model of a complex into a topological
splitting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP

open Function Trio

variable {p : Nat.Primes}

structure Coeff (p : Nat.Primes) where
  carrier : Type
  [ring : NormedCommRing carrier]
  [alg : NormedAlgebra ℚ_[p] carrier]
  [complete : CompleteSpace carrier]
  [ultra : IsUltrametricDist carrier]

instance : CoeSort (Coeff p) Type := ⟨Coeff.carrier⟩
attribute [instance] Coeff.ring Coeff.alg Coeff.complete Coeff.ultra

structure Space (R : Coeff p) where
  carrier : Type
  [group : NormedAddCommGroup carrier]
  [base : NormedSpace ℚ_[p] carrier]
  [complete : CompleteSpace carrier]
  [ultra : IsUltrametricDist carrier]
  [modl : Module R carrier]
  [bound : IsBoundedSMul R carrier]
  [tower : IsScalarTower ℚ_[p] R carrier]

variable {R : Coeff p}

instance : CoeSort (Space R) Type := ⟨Space.carrier⟩
attribute [instance] Space.group Space.base Space.complete Space.ultra
  Space.modl Space.bound Space.tower

namespace Space

variable (R) (E : Type) [NormedAddCommGroup E] (ι : Type) [Fintype ι]

abbrev box : Space R where
  carrier := Box R E

abbrev free : Space R where
  carrier := ι → R

variable {R}

abbrev prod (X Y : Space R) : Space R where
  carrier := X × Y
  ultra := ⟨fun x y z => by
    rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,max_max_max_comm]
    exact max_le_max (_root_.dist_triangle_max ..) (_root_.dist_triangle_max ..)⟩

variable {X Y Z W : Space R}

/-- Topological projectivity. We ask this in the form needed for
lifting through operators with closed range. -/
def Projective (X : Space R) : Prop :=
  ∀ {Y Z : Space R} (g : X →L[R] Z) (f : Y →L[R] Z),
    IsClosed (Set.range f) → (∀ x, g x ∈ Set.range f) →
    ∃ k : X →L[R] Y, ∀ x, f (k x) = g x

lemma Projective.prod (h : X.Projective) (h' : Y.Projective) : (X.prod Y).Projective := by
  intro _ _ g f cf hg
  obtain ⟨a,ha⟩ := h (g.comp (.inl ..)) f cf fun _ => hg _
  obtain ⟨b,hb⟩ := h' (g.comp (.inr ..)) f cf fun _ => hg _
  refine ⟨a.coprod b, ?_⟩
  rintro ⟨x,y⟩
  change f (a x + b y) = _
  rw [map_add,ha,hb]
  simp [← map_add]

variable (R) in
lemma projective_box [NormedSpace ℚ_[p] E] [IsUltrametricDist E] :
    (box R E).Projective := by
  intro Y Z g f cf hg
  -- Lift continuously over ℚp first.
  let a : E →L[ℚ_[p]] Z := (g.restrictScalars ℚ_[p]).comp (Box.single p)
  let b := f.restrictScalars ℚ_[p]
  have : CompleteSpace (LinearMap.range b.toLinearMap) := cf.completeSpace_coe
  obtain ⟨c,hc,h⟩ := b.rangeRestrict.exists_preimage_norm_le
    b.toLinearMap.surjective_rangeRestrict
  have H (x : E) : ∃ y, b y = a x ∧ ‖y‖ ≤ (c * ‖a‖) * ‖x‖ := by
    obtain ⟨y,e,hy⟩ := h ⟨a x,hg _⟩
    rw [mul_assoc]
    exact ⟨y,congrArg Subtype.val e,
      hy.trans (mul_le_mul_of_nonneg_left (a.le_opNorm x) hc.le)⟩
  obtain ⟨k,hk,-⟩ := exists_lift p a b _ (by positivity) H 2 one_lt_two
  -- Extend.
  refine ⟨Box.extend p k, DFunLike.congr_fun (show f.comp (Box.extend p k) = g from ?_)⟩
  refine Box.ext_R p _ _ fun x => ?_
  rw [ContinuousLinearMap.comp_apply,Box.single_apply,Box.extend_tmul,one_smul]
  exact hk x

variable {ι} in
lemma continuous_free_semi {S : Coeff p} {Y : Space S} {σ : R →+* S}
    (f : free R ι →ₛₗ[σ] Y) (hσ : Continuous σ) : Continuous f := by
  have eq : (f : (ι → R) → Y) =
      fun x => ∑ i, σ (x i) • f (Pi.basisFun R ι i) := by
    ext x
    simpa only [map_sum,map_smulₛₗ,Pi.basisFun_repr] using
      (congrArg f ((Pi.basisFun R ι).sum_repr x)).symm
  rw [eq]
  exact continuous_finsetSum _ fun i _ =>
    (hσ.comp (continuous_apply i)).smul continuous_const

variable {ι} in
lemma continuous_free (f : free R ι →ₗ[R] Y) : Continuous f :=
  continuous_free_semi f continuous_id

variable (R) in
lemma projective_free : (free R ι).Projective := by
  intro Y Z g f _ hg
  let b := Pi.basisFun R ι
  choose s hs using fun i => hg (b i)
  let k : free R ι →ₗ[R] Y := byEar _ b s
  have hk : f.toLinearMap.comp k = g.toLinearMap := by
    refine b.ext fun i => ?_
    change f (byEar _ b s (b i)) = g (b i)
    rw [byEar_basis,hs]
  exact ⟨⟨k,continuous_free k⟩, DFunLike.congr_fun hk⟩

end Space

variable {W X Y Z : Space R}
section
variable (u : W →L[R] X) (v : X →L[R] Y) (w : Y →L[R] Z)

/-- A split (contracted) exact sequence with chosen homotopy. -/
structure Split where
  a : X →L[R] W
  b : Y →L[R] X
  c : Z →L[R] Y
  au (t) : a (u t) = t
  ua (x) : u (a x) + b (v x) = x
  vb (y) : v (b y) + c (w y) = y
  wc (z) : w (c z) = z
  ab (y) : a (b y) = 0
  bc (z) : b (c z) = 0

variable {u v w}

lemma exact_of_contract
    (vu : ∀ x, v (u x) = 0) (wv : ∀ y, w (v y) = 0)
    (a : X →L[R] W) (b : Y →L[R] X) (c : Z →L[R] Y)
    (au : ∀ t, a (u t) = t)
    (ua : ∀ x, u (a x) + b (v x) = x)
    (vb : ∀ y, v (b y) + c (w y) = y)
    (wc : ∀ z, w (c z) = z) :
    ExactFour u.toLinearMap v.toLinearMap w.toLinearMap := by
  refine ⟨(show LeftInverse a u from au).injective, ?_, ?_, fun z => ⟨_,wc z⟩⟩
  · exact fun x => ⟨fun (h : v x = 0) => ⟨a x, by simpa [h] using ua x⟩,
        by rintro ⟨t,rfl⟩; exact vu t⟩
  · exact fun y => ⟨fun (h : w y = 0) => ⟨b y, by simpa [h] using vb y⟩,
        by rintro ⟨x,rfl⟩; exact wv x⟩

private lemma closed_of_exact (ex : Exact u v) : IsClosed (Set.range u) := by
  have : Set.range u = {x | v x = 0} := Set.ext fun x => (ex x).symm
  rw [this]
  exact isClosed_eq v.cont continuous_const

lemma split_of_exact
    (ex : ExactFour u.toLinearMap v.toLinearMap w.toLinearMap)
    (hx : X.Projective) (hy : Y.Projective) (hz : Z.Projective) :
    Nonempty (Split u v w) := by
  have e : Exact u v := ex.head
  have e' : Exact v w := ex.tail
  have surj : Surjective w := ex.surj
  obtain ⟨c,hc⟩ := hz (.id ..) w (by rw [surj.range_eq]; exact isClosed_univ) surj
  change ∀ z, w (c z) = z at hc
  let p : Y →L[R] Y := .id _ _ - c.comp w
  have hp y : w (p y) = 0 := by simp [p,hc]
  obtain ⟨b₀,hb₀⟩ := hy p v (closed_of_exact e') fun y => (e' _).mp (hp y)
  let b := b₀.comp p
  have hb y : v (b y) = y - c (w y) := by simp [b,hb₀,p,hc]
  have bc z : b (c z) = 0 := by simp [b,p,hc]
  let q : X →L[R] X := .id _ _ - b.comp v
  have hq x : v (q x) = 0 := by simp [q,hb,e'.apply_apply_eq_zero]
  obtain ⟨a,ha⟩ := hx q u (closed_of_exact e) fun x => (e _).mp (hq x)
  change ∀ x, u (a x) = x - b (v x) at ha
  have iu : Injective u := ex.inj
  refine ⟨⟨a,b,c,?_,?_,?_,hc,?_,bc⟩⟩
  · intro t
    exact iu (by simp [ha,e.apply_apply_eq_zero])
  · intro x; rw [ha,sub_add_cancel]
  · intro y; rw [hb,sub_add_cancel]
  · intro y
    exact iu (by simp [ha,hb,bc])

/-- Total even terms are isomorphic to total odd terms in the presence
of a splitting. -/
def Split.iso (s : Split u v w) (vu : ∀ t, v (u t) = 0) (wv : ∀ x, w (v x) = 0) :
    (W × Y) ≃L[R] (X × Z) where
  toFun x := (u x.1 + s.b x.2, w x.2)
  map_add' _ _ := by ext <;> simp; exact add_add_add_comm ..
  map_smul' _ _ := by ext <;> simp
  invFun y := (s.a y.1, v y.1 + s.c y.2)
  left_inv x := by simp [vu,s.au,s.ab,s.vb]
  right_inv y := by simp [wv,s.ua,s.bc,s.wc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end

/-- Continuous trio on fixed spaces `X → Y → Z`. -/
structure Grid (X Y Z : Space R) where
  d : X →L[R] Y
  δ : Y →L[R] Z
  sq (x) : δ (d x) = 0

abbrev Grid.trio (G : Grid X Y Z) : Trio R where
  X0 := X
  X1 := Y
  X2 := Z
  d0 := G.d.toLinearMap
  d1 := G.δ.toLinearMap
  sq := G.sq

namespace Lane

/-! The coordinate terms of a finite free model. Using these lets
us stay entirely within the category of Spaces. -/

variable (R) (I : Tracks)

abbrev A := Space.free R I.I0
abbrev B := Space.free R I.I1
abbrev C := Space.free R I.I2

abbrev Model := Grid (A R I) (B R I) (C R I)

variable {R I}

section
variable (M : Music R I)

/-- Coordinate model (definitionally the music `push id`, viewed as
a grid). -/
abbrev model : Model R I where
  d := ⟨(M.push (.id R)).C.d0,
    Space.continuous_free (Y := B R I) (M.push (.id R)).C.d0⟩
  δ := ⟨(M.push (.id R)).C.d1,
    Space.continuous_free (Y := C R I) (M.push (.id R)).C.d1⟩
  sq := (M.push (.id R)).C.sq

def backMusic : Music.Map (.id R) (M.push (.id R)) M :=
  (M.pushMap (.id R)).compare (.id R) M.id (fun _ => rfl)

def back : Hom (model M).trio M.C := (backMusic M).m

lemma quasi_back : (back M).Quasi :=
  (backMusic M).quasi Function.bijective_id

end

variable {G : Grid X Y Z}

lemma exists_model {n} (h : G.trio.Melodic n) :
    ∃ (I : Tracks) (F : Model R I) (f : Hom F.trio G.trio),
      I.charge = n ∧ f.Quasi := by
  obtain ⟨I,M,f,rfl,hf⟩ := h
  exact ⟨I,model M,f.comp (back M),rfl,hf.comp (quasi_back M)⟩

/-! Cone on a map from a model, as a sequence of continuous linear
maps definitionally the same as `Map.cone*`. -/

variable {F : Model R I} (f : Hom F.trio G.trio)

def u : A R I →L[R] X.prod (B R I) :=
  ContinuousLinearMap.prod ⟨f.f0,Space.continuous_free (Y := X) f.f0⟩ (-F.d)

def v : X.prod (B R I) →L[R] Y.prod (C R I) :=
  (G.d.coprod ⟨f.f1,Space.continuous_free (Y := Y) f.f1⟩).prod
    ((-F.δ).comp (.snd ..))

def w : Y.prod (C R I) →L[R] Z :=
  G.δ.coprod ⟨f.f2,Space.continuous_free (Y := Z) f.f2⟩

lemma vu (x) : v f (u f x) = 0 := f.cone1_cone0 x
lemma wv (y) : w f (v f y) = 0 := f.cone2_cone1 y

lemma quasi_iff :
    f.Quasi ↔ ExactFour (u f).toLinearMap (v f).toLinearMap (w f).toLinearMap :=
  f.quasi_iff_exact

lemma split
    (hx : X.Projective) (hy : Y.Projective) (hz : Z.Projective)
    (hf : f.Quasi) :
    Nonempty (Split (u f) (v f) (w f)) :=
  split_of_exact ((quasi_iff f).mp hf)
    (hx.prod (Space.projective_free R I.I1)) (hy.prod (Space.projective_free R I.I2)) hz

end Lane
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP
