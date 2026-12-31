module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Setting
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.CycleData
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.NumbersAPI

/-!
# Rational cycle class

For positive codimension a, use chₐ of O_Z to define the geometric
cycle class kernel used in correspondences. This is a rational theory;
see the manuscript for the convention. We also prove independence of
resolution. Thus the wire syntax covers arbitrary rational correspondences
(codimension-zero case irrelevant in the degrees of interest).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false


variable {F : Type} [Field F]
variable (x y : Piece F)

abbrev land := (Box x.X y.X).left

variable [NumberField F] [Cohomology] [FiniteDimensionality]

namespace Setting

variable {ℓ : ℕ} [Fact ℓ.Prime] (s : Setting F ℓ)

def leafClass (a : ℕ) (E : Leaf (land x y)) : s.T.H (Box x.geo y.geo) (2*a) :=
  s.T.ch _ ((QC.pull (boxBase x y)).obj E.V) E.r a

def IsCycleClass (a : ℕ) (I : QIdeal (land x y)) (z : s.T.H (Box x.geo y.geo) (2*a)) : Prop :=
  ∃ l, Resolved (closedModule I) l ∧ z = euler (s.leafClass x y a) l

/-- Action of a kernel, as in Setting.act (here z can be any cohomology class). -/
def op (a : ℕ) : s.T.H (Box x.geo y.geo) (2*a) →ₗ[ℚ_[ℓ]] x.rep ℓ →ₗ[ℚ_[ℓ]] y.rep ℓ :=
  (LinearMap.llcomp _ _ _ _ (s.here y).symm.toLinearMap |>.comp <|
    LinearMap.llcomp _ _ _ _ |>.flip (s.here x).toLinearMap).comp
    (s.T.opr _ _ x.d _ x.i y.i)

lemma op_leaf {a : ℕ} (ha : a + x.j = x.d + y.j) (E : Leaf (land x y)) :
    s.op x y a (s.leafClass x y a E) =
      s.act (x := x) (y := y) ⟨a,ha,E.V,E.r,E.rank⟩ :=
  rfl

end Setting

namespace Setup

variable (S : Setup F)
variable {ι E : Type} [Finite ι] [Field E] [NumberField E]
variable (X : ι → Piece F)

def cell (v : FinPlace E) (i j : ι) (a : ℕ)
    (z : (S v.p.val).T.H (Box (X i).geo (X j).geo) (2*a)) :
    Module.End v.Comp (Rule.ambient v X) :=
  (Rule.insert _ X j ∘ₗ (S v.p.val).op _ _ a z ∘ₗ Rule.proj _ X i).baseChange _

structure CycleLaw : Prop where
  class_unique (x y : Piece F) (a : ℕ) (I : QIdeal (land x y)) (h : Dense I.good)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃! z, (S ℓ).IsCycleClass x y a I z
  encodes {ι E : Type} [Finite ι] [Field E] [NumberField E]
    (X : ι → Piece F) (i j : ι) (a : ℕ) (ha : a + (X i).j = (X i).d + (X j).j)
    (I : QIdeal (land (X i) (X j))) (h : Dense I.good) (c : E) :
    ∃ M : Matrices E X, ∀ v z,
      (S v.p.val).IsCycleClass _ _ a I z →
      S.rule.eval v M = algebraMap E v.Comp c • S.cell X v i j a z

lemma cell_sub (v : FinPlace E) (i j : ι) (a : ℕ) (x y) :
    S.cell X v i j a (x - y) = S.cell X v i j a x - S.cell X v i j a y := by
  rw [cell,map_sub,LinearMap.sub_comp,LinearMap.comp_sub,
    LinearMap.baseChange_sub]
  rfl

lemma matrix_of_euler (i j : ι) (a : ℕ) (ha : a + (X i).j = (X i).d + (X j).j)
    (l : List (Leaf (land (X i) (X j)))) (c : E) :
    ∃ M : Matrices E X, ∀ v,
      S.rule.eval v M =
        algebraMap E v.Comp c • S.cell X v i j a
          (euler ((S v.p.val).leafClass _ _ a) l) := by
  induction l generalizing c with
  | nil =>
    refine ⟨[],fun v => ?_⟩
    simp [Rule.eval_nil,euler,cell]
  | cons u l ih =>
    obtain ⟨M,eq⟩ := ih (-c)
    refine ⟨⟨i,j,⟨a,ha,u.V,u.r,u.rank⟩,c⟩ :: M, fun v => ?_⟩
    rw [Rule.eval_cons,eq,map_neg,neg_smul,euler,cell_sub,smul_sub]
    rfl

end Setup

variable {K R : Type} [Field K] [Field R]

def ChLaw (T : HTheory K R) : Prop :=
  ∀ (z : Over (spec K)) (d : ℕ), SPD z d →
    ∀ (a : ℕ) (E F H : Leaf z.left) (i : E.V ⟶ F.V) (p : F.V ⟶ H.V), QC.BShort i p →
      T.ch z E.V E.r a + T.ch z H.V H.r a = T.ch z F.V F.r a

omit [NumberField F] [Cohomology] [FiniteDimensionality] in
def Leaf.pull {z w : Space ℤ} (f : z ⟶ w) (E : Leaf w) : Leaf z :=
  ⟨(QC.pull f).obj E.V,E.r,E.rank.pull f⟩

variable [ProjectiveFacts F] [ProjectiveFacts (AlgClosure F)]

lemma Setting.unique {ℓ : ℕ} [Fact ℓ.Prime] (s : Setting F ℓ) (h : ChLaw s.T)
    (res : ResolutionLaw (land x y))
    {a : ℕ} {I : QIdeal (land x y)} {l} (hl : Resolved (closedModule I) l)
    {z} (hz : s.IsCycleClass x y a I z) :
    z = euler (s.leafClass x y a) l := by
  obtain ⟨r,hr,rfl⟩ := hz
  refine res.independent _ ?_ hr hl
  intro E G H i p hip
  exact h _ _ (x.geo_spd.box y.geo_spd) a (E.pull _) (G.pull _) (H.pull _) _ _
    (hip.pull (boxBase x y))

theorem Setup.cycleLaw (S : Setup F)
    (res : ∀ (X : Over (spec F)) d, SPD X d → ResolutionLaw X.left)
    (h : ∀ ℓ [Fact (Nat.Prime ℓ)], ChLaw (S ℓ).T) :
    S.CycleLaw := by
  have r (x y : Piece F) : ResolutionLaw (land x y) :=
    res _ _ (x.spd.box y.spd)
  constructor
  · intro x y a I hd ℓ _
    obtain ⟨l,hl⟩ := (r x y).exists' I hd
    exact ⟨_, ⟨l,hl,rfl⟩, fun _ => (S ℓ).unique x y (h ℓ) (r x y) hl⟩
  · intro ι E _ _ _ X i j a ha I hd c
    obtain ⟨l,hl⟩ := (r _ _).exists' I hd
    obtain ⟨M,eq⟩ := S.matrix_of_euler X i j a ha l c
    refine ⟨M, fun v z hz => ?_⟩
    rw [(S v.p.val).unique _ _ (h _) (r _ _) hl hz, eq]

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

class CycleAPI : Prop where
  resolution {F : Type} [Field F] :
    ∀ (X : Over (spec F)) d, SPD X d → ResolutionLaw X.left
  ch {K R : Type} [Field K] [Field R] [IsAlgClosed K] [CharZero R]
    (T : HTheory K R) : T.EtaleLaws → T.Numerical → ChLaw T

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
