module

public import OAI.NumberTheory.Langlands.AG.QC.PushDefs
public import OAI.NumberTheory.Langlands.AG.QC.Sec
public import OAI.NumberTheory.Langlands.AG.SpaceBase

/-!
# Small sections
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}

open Space


/-- Evaluation identifies sections on `pt` with an ordinary module. -/
def ptSecEquiv (M : QC (pt k)) : M.Sec ≃ₗ[k] (evalPt k).obj M where
  toFun s := s.eval ()
  invFun m := {
    eval {A} x := M.map (fromBase A) (show (pt k).map _ () = x from rfl) m
    naturality φ h := by erw [map_map]; simp
  }
  left_inv s := Sec.ext fun _ _ => s.naturality _ _
  right_inv m := M.map_id () m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ptSecEquiv_apply (M : QC (pt k)) (s : M.Sec) :
    ptSecEquiv M s = s.eval () :=
  rfl

lemma ptSecEquiv_naturality {M N : QC (pt k)} (g : M ⟶ N) (s : M.Sec) :
    ptSecEquiv N (s.map g) = (evalPt k).map g (ptSecEquiv M s) :=
  rfl

section

variable (f : X ⟶ Y) [HasPush f]


/-- Counit at a module -/
def pushCounit (M : QC X) : (pull f).obj ((push f).obj M) ⟶ M :=
  (pullPushAdj f).counit.app M

lemma pushCounit_naturality (g : M ⟶ N) :
    (pull f).map ((push f).map g) ≫ pushCounit f N = pushCounit f M ≫ g :=
  (pullPushAdj f).counit_naturality g

/-- Linear hom-equivalence -/
def pushHomEquiv (L : QC Y) (M : QC X) :
    ((pull f).obj L ⟶ M) ≃ₗ[k] (L ⟶ (push f).obj M) where
  __ := (pullPushAdj f).homEquiv L M
  map_add' a b := by
    change (pullPushAdj f).homEquiv _ _ _ = (pullPushAdj f).homEquiv _ _ a + _
    simp [Adjunction.homEquiv_unit]
  map_smul' r a := by
    change (pullPushAdj f).homEquiv _ _ _ = r • (pullPushAdj f).homEquiv _ _ a
    simp [Adjunction.homEquiv_unit]

lemma pushHomEquiv_symm {L : QC Y} (a : L ⟶ (push f).obj M) :
    (pushHomEquiv f L M).symm a = (pull f).map a ≫ pushCounit f M :=
  (pullPushAdj f).homEquiv_counit _ _ _

/-- Sections of the pushforward are sections of the original. -/
def pushSecEquiv (M : QC X) : ((push f).obj M).Sec ≃ₗ[k] M.Sec :=
  (Sec.ofHomEquiv _).symm.trans ((pushHomEquiv f (unit Y) M).symm.trans (Sec.ofHomEquiv M))


lemma pushSecEquiv_apply (s : ((push f).obj M).Sec) :
    pushSecEquiv f M s = (s.pull f).map (pushCounit f M) := by
  let g := (pushHomEquiv f (unit Y) M).symm s.hom
  have h : g = ((s.pull f).map (pushCounit f M)).hom :=
    (pushHomEquiv_symm f s.hom).trans (Sec.hom_map (pushCounit f M) (s.pull f)).symm
  exact (congrArg (fun a : unit X ⟶ M => Sec.ofHom a) h).trans (Sec.ofHom_hom _)

lemma pushSecEquiv_naturality (g : M ⟶ N) (s : ((push f).obj M).Sec) :
    pushSecEquiv f N (s.map ((push f).map g)) = (pushSecEquiv f M s).map g := by
  rw [pushSecEquiv_apply, Sec.pull_map, ← Sec.map_comp, pushCounit_naturality,
    Sec.map_comp, pushSecEquiv_apply]

end


variable [HasPush (toPt X)]

/-- The small sections agree with all sections. -/
def secsEquiv (M : QC X) : (secs X).obj M ≃ₗ[k] M.Sec :=
  (ptSecEquiv _).symm.trans (pushSecEquiv (toPt X) M)

lemma secsEquiv_naturality (g : M ⟶ N) (s : (secs X).obj M) :
    secsEquiv N ((secs X).map g s) = (secsEquiv M s).map g := by
  let t := (ptSecEquiv ((push (toPt X)).obj M)).symm s
  have h : (ptSecEquiv _).symm ((evalPt k).map ((push (toPt X)).map g) s) =
      t.map ((push (toPt X)).map g) := by
    apply (ptSecEquiv _).injective
    rw [LinearEquiv.apply_symm_apply, ptSecEquiv_naturality]
    dsimp only [t]
    erw [LinearEquiv.apply_symm_apply]
  exact (congrArg (pushSecEquiv (toPt X) N) h).trans (pushSecEquiv_naturality _ g t)

end OAI.NumberTheory.Langlands.AG.QC
