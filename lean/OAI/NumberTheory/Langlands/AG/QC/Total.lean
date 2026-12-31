module

public import OAI.NumberTheory.Langlands.AG.QC.Move
public import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Space of vectors
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}

lemma sigma_ext {p q : Σ x : X A, M.obj x}
    (e : p.1 = q.1) (h : M.move e p.2 = q.2) : p = q := by
  obtain ⟨x,m⟩ := p; obtain ⟨y,n⟩ := q
  change x = y at e
  cases e
  change m = n at h
  cases h
  rfl

/-- The space of vectors. -/
def total (M : QC X) : Space k where
  obj A := Σ x : X A, M.obj x
  map φ p := ⟨_, M.map φ rfl p.2⟩
  map_id p := sigma_ext (X.map_id p.1) (by simp)
  map_comp φ ψ p := sigma_ext (X.map_comp φ ψ p.1) (by simp)

@[simp] lemma total_obj : M.total A = (Σ x : X A, M.obj x) := rfl

lemma total_ext {p q : M.total A}
    (e : p.1 = q.1) (h : M.move e p.2 = q.2) : p = q :=
  sigma_ext e h

variable {B : CommAlgCat.{0} k}

@[simp] lemma total_map (φ : A ⟶ B) (p : M.total A) :
    M.total.map φ p = ⟨_, M.map φ rfl p.2⟩ :=
  rfl

lemma total_map_mk (φ : A ⟶ B) {x : X A} {y : X B} (h : X.map φ x = y) (m : M.obj x) :
    M.total.map φ ⟨x,m⟩ = ⟨y,M.map φ h m⟩ := by cases h; rfl


/-- Bundle projection -/
@[simps]
def totalProj (M : QC X) : M.total ⟶ X where
  app p := p.1
  naturality _ _ := rfl

/-- Universal section -/
def taut (M : QC X) : ((pull M.totalProj).obj M).Sec where
  eval p := p.2
  naturality _ h := by cases h; rfl

@[simp] lemma taut_eval (p : M.total A) : M.taut.eval p = p.2 := rfl

/-- Map to total space classified by a section. -/
@[simps app]
def totalLift (f : Y ⟶ X) (s : ((pull f).obj M).Sec) : Y ⟶ M.total where
  app y := ⟨_, s.eval y⟩
  naturality φ y := by
    erw [total_map_mk φ (f.naturality φ y).symm]
    exact congrArg (Sigma.mk _) (s.naturality φ rfl).symm

@[simp] lemma totalLift_proj (f : Y ⟶ X) (s : ((pull f).obj M).Sec) :
    totalLift f s ≫ M.totalProj = f :=
  rfl

lemma totalLift_taut (f : Y ⟶ X) (s : ((pull f).obj M).Sec) :
    M.taut.pull (totalLift f s) = s :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Map of total spaces -/
@[simps app]
def totalMap (g : M ⟶ N) : M.total ⟶ N.total where
  app p := ⟨p.1,g.app p.1 p.2⟩
  naturality _ _ := by simp


/-- Map of total spaces on pullback -/
def totalPull (f : Y ⟶ X) (M : QC X) : ((pull f).obj M).total ⟶ M.total :=
  totalLift (((pull f).obj M).totalProj ≫ f) (((pull f).obj M).taut)

@[simp] lemma totalPull_app (f : Y ⟶ X) (p : ((pull f).obj M).total A) :
    (totalPull f M).app p = ⟨f.app p.1, p.2⟩ :=
  rfl

lemma isPullback_total (f : Y ⟶ X) (M : QC X) :
    IsPullback (totalPull f M) ((pull f).obj M).totalProj M.totalProj f := by
  refine Space.isPullback_of_app rfl ?_ ?_
  · rintro A ⟨y,m⟩ ⟨z,n⟩ e h
    change y = z at h
    subst z
    exact congrArg (Sigma.mk y) (Sigma.mk.inj e).2.eq
  · rintro A ⟨x,m⟩ y h
    change x = f.app y at h
    subst x
    exact ⟨⟨y,m⟩,rfl,rfl⟩

end OAI.NumberTheory.Langlands.AG.QC
