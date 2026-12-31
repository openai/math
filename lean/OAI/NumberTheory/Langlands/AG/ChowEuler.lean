module

public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Op.Post
public import OAI.NumberTheory.Langlands.AG.Cancel

/-!
# Euler class
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {E : QC X} {r : ℕ}

namespace QC.Sec

/-- Section as morphism. -/
def toTotal (s : E.Sec) : X ⟶ E.total :=
  totalLift (𝟙 X) s

lemma toTotal_proj (s : E.Sec) : s.toTotal ≫ E.totalProj = 𝟙 X := rfl

lemma zeros_pb (s : E.Sec) :
    IsPullback s.zeros.ι s.zeros.ι (toTotal (0 : E.Sec)) s.toTotal := by
  refine isPullback_of_app ?_ ?_ ?_
  · apply Space.hom_ext
    rintro A ⟨x,hx⟩
    exact congrArg (Sigma.mk x) ((s.mem_zeros).mp hx).symm
  · exact fun _ _ _ e _ => Subtype.ext e
  · intro A x y e
    obtain ⟨rfl,e⟩ := Sigma.mk.inj e
    exact ⟨⟨x,s.mem_zeros.mpr e.eq.symm⟩,rfl,rfl⟩

/-- Map of zero loci. -/
def zerosMap (s : E.Sec) (f : Y ⟶ X) :
    (s.pull f).zeros.space ⟶ s.zeros.space :=
  s.zeros.preimageMap f

lemma zerosMap_pb (s : E.Sec) (f : Y ⟶ X) :
    IsPullback (zerosMap s f) (s.pull f).zeros.ι s.zeros.ι f :=
  (s.zeros.isPullback_preimage f).flip

/-- Map to a containing support. -/
def zerosIn (s : E.Sec) {S : Set X.Pt} (h : s.zeroSet ⊆ S) :
    s.zeros.space ⟶ locus S :=
  locus.lift s.zeros.ι fun x => h ⟨x,rfl⟩

lemma zerosIn_incl (s : E.Sec) {S : Set X.Pt} (h : s.zeroSet ⊆ S) :
    s.zerosIn h ≫ locus.incl S = s.zeros.ι := rfl

end QC.Sec

variable [ChowBM k] [Biv (Space k)] [Orientation k]

open QC.Sec

/-- Operation on the zero section, inverse to smooth orientation. -/
def zeroEuler (E : QC X) : Op (toTotal (0 : E.Sec)) :=
  (flatOp E.totalProj).divide (toTotal_proj 0) (Op.unit X)

/-- Euler class with support on the zero locus. -/
def euler (s : E.Sec) : Op s.zeros.ι := (zeroEuler E).base s.zeros_pb

open Classical in
/-- Euler class with support in a closed set containing all zeros. -/
def eulerOn (s : E.Sec) (S : Set X.Pt) : Op (locus.incl S) :=
  if h : s.zeroSet ⊆ S then (euler s).post (s.zerosIn h) (s.zerosIn_incl h) else 0

lemma eulerOn_of (s : E.Sec) {S : Set X.Pt} (h : s.zeroSet ⊆ S) :
    eulerOn s S = (euler s).post (s.zerosIn h) (s.zerosIn_incl h) := dite_eq_left h

variable (k) in
/-- Geometry API for total spaces in Chow theory. -/
class TotalChowAPI : Prop where
  smooth {X : Space k} {E : QC X} {r : ℕ} (he : E.HasRank r) :
    BSmooth E.totalProj r

variable (k) in
/-- Euler normalization API. -/
class EulerAPI : Prop extends TotalChowAPI k where
  top {X : Space k} {E : QC X} {r : ℕ} (he : E.HasRank r) (s : E.Sec) :
    (euler s).post s.zeros.ι (Category.comp_id _) = chern E r

variable [FlatAPI k] [TotalChowAPI k]

omit [FlatAPI k] in
lemma QC.HasRank.bsmooth (he : E.HasRank r) : BSmooth E.totalProj r :=
  TotalChowAPI.smooth he

lemma QC.Sec.proper [ProperCancel (Space k)] (s : E.Sec) (he : E.HasRank r) :
    BProper s.toTotal :=
  BProper.of_comp (by rw [toTotal_proj]; exact .id _) (TotalChowAPI.smooth he).rep

lemma QC.Sec.zeros_proper [ProperCancel (Space k)] (s : E.Sec) (he : E.HasRank r) :
    BProper s.zeros.ι :=
  (QC.Sec.proper 0 he).base s.zeros_pb

lemma then_zeroEuler (he : E.HasRank r) :
    (flatOp E.totalProj).thenAs (zeroEuler E) (toTotal_proj 0) = Op.unit X :=
  (TotalChowAPI.smooth he).strong.then_divide
    ((TotalChowAPI.smooth he).rep.of_section (toTotal_proj 0)) _ _

lemma zeroEuler_degree (he : E.HasRank r) : (zeroEuler E).HasDegree r := by
  have h := TotalChowAPI.smooth he
  simpa [zeroEuler] using h.strong.divide_degree (h.rep.of_section (toTotal_proj 0))
    (toTotal_proj 0) (Op.unit_degree X)

lemma euler_degree (he : E.HasRank r) (s : E.Sec) : (euler s).HasDegree r :=
  (zeroEuler_degree he).base _

lemma eulerOn_degree (he : E.HasRank r) (s : E.Sec) (S : Set X.Pt) :
    (eulerOn s S).HasDegree r := by
  unfold eulerOn
  split
  · exact (euler_degree he s).post _
  · exact Op.mem_graded.mp (Submodule.zero_mem _)

lemma euler_base (he : E.HasRank r) (s : E.Sec) (f : Y ⟶ X) :
    (euler s).base (s.zerosMap_pb f) = euler (s.pull f) := by
  let E' := (QC.pull f).obj E
  have a := QC.isPullback_total f E
  have b : IsPullback f (toTotal (0 : E'.Sec)) (toTotal (0 : E.Sec)) (QC.totalPull f E) :=
    .of_bot (.id_vert f) rfl a
  have hs := he.bsmooth
  have h := hs.strong.divide_base (hs.rep.of_section (toTotal_proj 0)) (toTotal_proj 0)
    a b (toTotal_proj 0) (.id_vert f) (Op.unit X)
  rw [flatOp_base hs.flat, Op.unit_base] at h
  change (zeroEuler E).base b = zeroEuler E' at h
  unfold euler
  rw [← h, Op.base_base, Op.base_base]
  rfl

end OAI.NumberTheory.Langlands.AG
