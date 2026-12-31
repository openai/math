module

public import OAI.NumberTheory.Langlands.AG.Frames
public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.QC.QSumRank
public import OAI.NumberTheory.Langlands.AG.QC.Free
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus
public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Frames as an open of tuple space
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace QC

open Space

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}
variable {M : QC X}

lemma freeLift_surj_iff {ι : Type} (s : ι → M.Sec) (x : X A) :
    Function.Surjective ((freeLift s).app x) ↔
    Submodule.span A (Set.range (fun i => (s i).eval x)) = ⊤ := by
  change Function.Surjective ((freeLift s).appL x) ↔ _
  rw [← LinearMap.range_eq_top,freeLift_appL,Module.Basis.constr_range]

abbrev tuples (M : QC X) (n : ℕ) := qsum (fun _ : Fin n => M)

@[simps]
def framesIn (M : QC X) (n : ℕ) : M.frames n ⟶ (M.tuples n).total where
  app p := ⟨p.x,p.v⟩
  naturality _ _ := rfl

@[simp, reassoc]
lemma framesIn_proj (M : QC X) (n : ℕ) :
    M.framesIn n ≫ (M.tuples n).totalProj = M.framesProj n := rfl

instance (M : QC X) (n : ℕ) : Mono (M.framesIn n) := by
  rw [Space.mono_iff_injective]
  rintro A ⟨x,v,hv⟩ ⟨y,w,hw⟩ e
  cases e
  rfl

def tupleSec (M : QC X) (n : ℕ) (i : Fin n) :
    ((pull (M.tuples n).totalProj).obj M).Sec where
  eval p := p.2 i
  naturality φ h := by cases h; rfl

lemma IsFinite.framesIn (h : M.IsFinite) (n : ℕ) :
    OpenImm (M.framesIn n) := by
  have h' := h.pull (M.tuples n).totalProj
  refine OpenImm.of_open _ (h'.isOpen_surjLocus (freeLift (M.tupleSec n))) ?_
  intro A p
  rw [← h'.surj_iff,freeLift_surj_iff]
  constructor
  · rintro ⟨q,rfl⟩
    exact q.span
  · exact fun h => ⟨⟨p.1,p.2,h⟩,rfl⟩

lemma IsBundle.framesIn (h : M.IsBundle) (n : ℕ) :
    OpenImm (M.framesIn n) := h.isFinite.framesIn n

lemma IsBundle.tuples (h : M.IsBundle) (n : ℕ) : (M.tuples n).IsBundle :=
  IsBundle.qsum (fun _ => h)

lemma HasRank.tuples {r} (h : M.HasRank r) (n : ℕ) : (M.tuples n).HasRank (n * r) := by
  simpa using (HasRank.qsum (fun _ : Fin n => h))

variable {Y : Space k} (f : Y ⟶ X) (M : QC X) (n : ℕ)

set_option backward.isDefEq.respectTransparency.types false in
@[simps]
def framesPull : ((pull f).obj M).frames n ⟶ M.frames n where
  app p := ⟨_, p.v, p.span⟩
  naturality φ p := by
    refine Frame.ext (f.naturality φ p.x) ?_
    intro i
    simp

lemma framesPull_isPullback :
    IsPullback (framesPull f M n) (((pull f).obj M).framesProj n) (M.framesProj n) f := by
  refine isPullback_of_app rfl ?_ ?_
  · rintro A ⟨x,v,hv⟩ ⟨y,w,hw⟩ e e'
    change x = y at e'
    cases e'
    cases e
    rfl
  · rintro A ⟨x,v,hv⟩ y e
    change x = _ at e
    subst x
    exact ⟨⟨_,v,hv⟩,rfl,rfl⟩

variable {M} {N : QC X}

set_option backward.isDefEq.respectTransparency.types false in
@[simps]
def framesMap (e : M ≅ N) (n : ℕ) : M.frames n ⟶ N.frames n where
  app p := ⟨p.x, fun i => e.hom.app _ (p.v i), by
    change Submodule.span _ (Set.range (e.hom.appL p.x ∘ p.v)) = _
    rw [Set.range_comp,← Submodule.map_span, p.span, Submodule.map_top,LinearMap.range_eq_top]
    intro u
    exact ⟨e.inv.app _ u,congrArg (fun g : N ⟶ N => g.app p.x u) e.inv_hom_id⟩⟩
  naturality φ p := Frame.ext rfl (by simp)

private lemma framesMap_inv (e : M ≅ N) (n : ℕ) :
    framesMap e n ≫ framesMap e.symm n = 𝟙 _ := by
  refine Space.hom_ext (fun _ p => Frame.ext rfl (fun i => ?_))
  exact congrArg (fun g : M ⟶ M => g.app p.x (p.v i)) e.hom_inv_id

instance (e : M ≅ N) (n : ℕ) : IsIso (framesMap e n) :=
  ⟨_, framesMap_inv e n, framesMap_inv e.symm n⟩

@[simp, reassoc]
lemma framesMap_proj (e : M ≅ N) (n : ℕ) :
    framesMap e n ≫ N.framesProj n = M.framesProj n := rfl

end QC
end OAI.NumberTheory.Langlands.AG
