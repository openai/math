module

public import OAI.NumberTheory.Langlands.AG.Cup.Base

import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Separated
public import OAI.NumberTheory.Langlands.AG.Grass.API

/-!
# A disjoint pair gives a pencil
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace Cup

open Space GD

namespace Degree

variable {k : Type} [Field k]
variable {O X Y Z : Space k} {G : GD O} {H : GD X} {d : ℤ} {f : X ⟶ O}

open QC

def Match {M N : QC X} (s : M.Sec) (t : N.Sec) : Prop :=
  ∃ e : M ≅ N, s.map e.hom = t

lemma Match.zeros {M N : QC X} {s : M.Sec} {t : N.Sec}
    (h : Match s t) : s.zeroSet = t.zeroSet := by
  obtain ⟨e,rfl⟩ := h
  exact (s.zeroSet_iso e).symm

private lemma linear (L : ELine H) (s : Fin 2 → L.sheaf.val.Sec)
    (hs : ∀ i, L.sheaf.InvariantSec (s i)) (g : Generates s) :
    H.src ≫ ProjSpace.lift (toPt X) L.val s g =
    H.tgt ≫ ProjSpace.lift (toPt X) L.val s g := by
  let a : (pull H.src).obj L.sheaf.val ⟶ (pull H.tgt).obj L.sheaf.val :=
    QC.Hom.mk' (fun b => L.sheaf.act (a := b) ⟨rfl,rfl⟩)
      (fun φ e v => (L.sheaf.map_act φ _ _ _ _ e v).symm)
  have : IsIso a := isIso_of_app_bijective a (fun _ _ => L.sheaf.act_bij _)
  let u := asIso a
  erw [← ProjSpace.lift_comp, ← ProjSpace.lift_comp]
  exact ProjSpace.lift_iso _ _ _ _ _ _ _ u
    (fun i => QC.Sec.ext (fun _ b => hs i (a := b) ⟨rfl,rfl⟩))

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
local notation "P" => Space.perfection p (ProjLine (pt k))

variable [ChartedAPI k]

lemma ratio (hx : Charted X) (ha : Charted H.arr) (D E : Stroke H)
    (h : D.L.cls = E.L.cls) (hne : Disjoint D.zeros E.zeros) :
    ∃ q : X ⟶ P, H.src ≫ q = H.tgt ≫ q ∧
      Match (coord q 0) D.s ∧ Match (coord q 1) E.s := by
  obtain ⟨e⟩ := (ELine.cls_eq_iff _ _).mp h
  let b := (EQC.forget H).mapIso e.symm
  let s : Fin 2 → D.L.val.sheaf.Sec := fun i => if i = 0 then D.s else E.s.map b.hom
  have g : Generates s := by
    rw [Line.generates_iff]
    intro x
    by_cases hx : x ∈ D.zeros
    · have : x ∉ (s 1).zeroSet := (E.s.zeroSet_iso b).symm ▸ hne.notMem_of_mem_left hx
      rw [Sec.zeroSet_eq] at this
      exact ⟨1,not_not.mp this⟩
    · exact ⟨0,D.notMem_zeros.mp hx⟩
  have hs i : D.L.sheaf.InvariantSec (s i) := by
    unfold s
    split
    · exact D.invariant
    · intro A x y a h
      exact (e.inv.app_act h _).symm.trans (congrArg _ (E.invariant h))
  have := hx.isPerfect p
  have := ha.isPerfect p
  let a := ProjSpace.liftIso (toPt X) D.L.val s g
  refine ⟨perfection.homLift p (ProjSpace.lift (toPt X) D.L.val s g),?_,
    ⟨a,ProjSpace.liftIso_hom_coord (toPt X) D.L.val s g 0⟩,
    ⟨a ≪≫ b.symm,?_⟩⟩
  · apply perfection.hom_ext p
    rw [Category.assoc,Category.assoc,perfection.homLift_proj]
    exact linear D.L s hs g
  · erw [Iso.trans_hom,Sec.map_comp]
    refine (congrArg _ (ProjSpace.liftIso_hom_coord (toPt X) D.L.val s g 1)).trans ?_
    change (E.s.map b.hom).map b.inv = _
    erw [← Sec.map_comp,b.hom_inv_id,Sec.map_id]

variable {p}

lemma coord_const [Grass.API] (q : X ⟶ P) (i : Fin 2) (r : Y ⟶ X)
    (hy : Charted Y) (hr : Set.range (ptMap r) ⊆ (coord q i).zeroSet) :
    ∃ b : pt k ⟶ P, r ≫ q = toPt Y ≫ b := by
  let c := ProjLine.face (pt k) i
  have hc : ClosedImm c :=
    ClosedImm.of_comp ((ProjLine.face_π (pt k) i).symm ▸ ClosedImm.of_isIso _)
      (Grass.separated_π _ 1 : Separated (ProjLine.π (pt k)))
  have := hy.isPerfect p
  have := (PerfectQP.pt p (k := k)).charted.isPerfect p
  refine ⟨perfection.homLift p c, perfection.hom_ext p ?_⟩
  rw [Category.assoc,Category.assoc,perfection.homLift_proj]
  obtain ⟨l,e⟩ := hc.exists_lift hy.reduced (r ≫ q ≫ perfection.proj p _) (by
    rintro _ ⟨y,rfl⟩
    rw [ptMap_comp]
    rw [coord,Sec.zeroSet_pull] at hr
    obtain ⟨z,ez⟩ := hr (Set.mem_range_self y)
    exact ⟨ptMap (ProjLine.faceZeros _ i).inv z,
      by rw [← ptMap_comp,ProjLine.faceZeros_inv]; exact ez⟩)
  rw [← e]
  congr 1

end Degree
end Cup
end OAI.NumberTheory.Langlands.AG
