module

public import OAI.NumberTheory.Langlands.AG.EQCPic
public import OAI.NumberTheory.Langlands.AG.QC.Determinant

/-!
# Equivariant exterior powers

Exterior powers and a determinant class for constant-rank bundles, compatible
with forgetting equivariance and pulling back.
-/

@[expose] public section
noncomputable section

open CategoryTheory exteriorPower

namespace OAI.NumberTheory.Langlands.AG.EQC

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
variable {M N P : EQC G} {n : ℕ}
variable {A B : CommAlgCat.{0} k} {x y z : X A} {a : G.arr A}

def exteriorAct (M : EQC G) (n : ℕ) (h : G.Edge a x y) :
    (M.val.exterior n).obj x →ₗ[A] (M.val.exterior n).obj y :=
  Exterior.map n (M.act h)

lemma exteriorAct_wedge (h : G.Edge a x y) (v : Fin n → M.val.obj x) :
    M.exteriorAct n h (M.val.wedge v) = M.val.wedge (M.act h ∘ v) :=
  Exterior.map_ιMulti n _ _

def exterior (M : EQC G) (n : ℕ) : EQC G where
  val := M.val.exterior n
  act h := M.exteriorAct n h
  act_bij h := (Exterior.congr n (LinearEquiv.ofBijective _ (M.act_bij h))).bijective
  act_act h i j e v := by
    induction v using QC.exterior_induction with
    | zero => simp
    | add _ _ u v => simp [u,v]
    | smul _ _ u => simp [u]
    | wedge v =>
      rw [exteriorAct_wedge, exteriorAct_wedge, exteriorAct_wedge]
      congr 1
      exact funext fun _ => M.act_act h i j e _
  map_act φ h h' hx hy e v := by
    induction v using QC.exterior_induction with
    | zero => simp
    | add _ _ u v => simp [u,v]
    | smul _ _ u => simp [u]
    | wedge v =>
      rw [QC.exterior_map_wedge, exteriorAct_wedge, QC.exterior_map_wedge, exteriorAct_wedge]
      congr 1
      exact funext fun _ => M.map_act φ h h' hx hy e _

lemma exterior_val (M : EQC G) (n : ℕ) :
    (M.exterior n).val = M.val.exterior n := rfl

lemma exterior_act_wedge (h : G.Edge a x y) (v : Fin n → M.val.obj x) :
    (M.exterior n).act h (M.val.wedge v) = M.val.wedge (M.act h ∘ v) :=
  exteriorAct_wedge h v

def Hom.exterior (f : M ⟶ N) (n : ℕ) : M.exterior n ⟶ N.exterior n where
  hom := f.hom.exterior n
  app_act h v := by
    change (f.hom.exterior n).app _ (M.exteriorAct n h v) =
      N.exteriorAct n h ((f.hom.exterior n).app _ v)
    induction v using QC.exterior_induction with
    | zero => simp
    | add _ _ u v => simp [u,v]
    | smul _ _ u => simp [u]
    | wedge v =>
      rw [exteriorAct_wedge, QC.Hom.exterior_app_wedge, QC.Hom.exterior_app_wedge,
        exteriorAct_wedge]
      congr 1
      exact funext fun _ => f.app_act h _

lemma Hom.exterior_hom (f : M ⟶ N) (n : ℕ) : (f.exterior n).hom = f.hom.exterior n := rfl

@[simp]
lemma exterior_id (M : EQC G) (n : ℕ) : Hom.exterior (𝟙 M) n = 𝟙 _ :=
  hom_ext (QC.exterior_id ..)

lemma exterior_comp (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    (f ≫ g).exterior n = f.exterior n ≫ g.exterior n :=
  hom_ext (QC.exterior_comp ..)

@[simps]
def exteriorFunctor (G : GD X) (n : ℕ) : EQC G ⥤ EQC G where
  obj M := M.exterior n
  map f := f.exterior n
  map_id _ := exterior_id ..
  map_comp _ _ := exterior_comp ..

variable {g : Y ⟶ X} (F : GD.Map H G g)

lemma pull_exterior (M : EQC G) (n : ℕ) :
    (pull F).obj (M.exterior n) = ((pull F).obj M).exterior n := rfl

lemma pull_exterior_hom (f : M ⟶ N) (n : ℕ) :
    (pull F).map (f.exterior n) = ((pull F).map f).exterior n := rfl

def det (M : EQC G) (h : M.val.HasRank n) : ELine G :=
  ⟨M.exterior n, h.isLine_det⟩

@[simp] lemma det_sheaf (h : M.val.HasRank n) :
    (M.det h).sheaf = M.exterior n := rfl

lemma det_val (h : M.val.HasRank n) :
    (M.det h).val = h.det := rfl

lemma pull_det (h : M.val.HasRank n) :
    (M.det h).pull F = ((pull F).obj M).det (h.pull g) := rfl

lemma det_congr (e : M ≅ N) (hM : M.val.HasRank n) (hN : N.val.HasRank n) :
    (M.det hM).cls = (N.det hN).cls :=
  ELine.cls_eq ((exteriorFunctor G n).mapIso e)

/-- Equivariant determinant isomorphism for split-locally short exact sequences. -/
def exactIso {i : M ⟶ N} {q : N ⟶ P} {m : ℕ}
    (h : QC.RankedSES m n i.hom q.hom) :
    (M.exterior m).tensor (P.exterior n) ≅ N.exterior (m+n) := by
  refine mkIso h.det ?_
  intro A x y _ s t
  induction t using QC.tensor_induction with
  | zero => simp
  | add _ _ u v => simp [u,v]
  | tmul a b =>
    exact (h x).naturality (h y) (M.act s) (N.act s) (P.act s)
      (i.app_act s) (q.app_act s) a b

lemma det_exact (i : M ⟶ N) (q : N ⟶ P) {m : ℕ}
    (h : QC.RankedSES m n i.hom q.hom) :
    (N.det h.middle).cls = (M.det h.left).cls + (P.det h.right).cls :=
  (ELine.cls_eq (exactIso (i:=i) (q:=q) h)).symm

def exteriorZero (M : EQC G) : M.exterior 0 ≅ unit G := by
  refine mkIso M.val.exteriorZero ?_
  intro A x y _ s t
  change M.val.exteriorZero.hom.app _ (M.exteriorAct _ s _) =
    (show A from M.val.exteriorZero.hom.app x _)
  induction t using QC.exterior_induction with
  | zero => simp
  | add _ _ u v => simp [u,v]
  | smul _ _ u => simp [u]
  | wedge v => simp [exteriorAct_wedge]

def exteriorOne (M : EQC G) : M.exterior 1 ≅ M := by
  refine mkIso M.val.exteriorOne ?_
  intro A x y _ s t
  change M.val.exteriorOne.hom.app _ (M.exteriorAct _ s _) = M.act s (M.val.exteriorOne.hom.app _ _)
  induction t using QC.exterior_induction with
  | zero => simp
  | add _ _ u v => simp [u,v]
  | smul _ _ u => simp [u]
  | wedge v => simp [exteriorAct_wedge]

lemma det_zero (h : M.val.HasRank 0) : (M.det h).cls = 0 :=
  ELine.cls_eq M.exteriorZero

lemma det_one (h : M.val.HasRank 1) : (M.det h).cls = EPic.of M h :=
  ELine.cls_eq M.exteriorOne

end OAI.NumberTheory.Langlands.AG.EQC
