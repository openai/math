module
public import OAI.NumberTheory.BSD.C06.Diagonal.Pass
public import OAI.NumberTheory.BSD.C04.Stab.FaceCutGap
import OAI.NumberTheory.BSD.C06.Diagonal.Vanish
import OAI.NumberTheory.BSD.C06.Diagonal.Splice
import OAI.NumberTheory.BSD.C06.Diagonal.TestLink
import OAI.NumberTheory.BSD.C04.Wall.Proj
import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies
import OAI.NumberTheory.BSD.Cat.Ultra.Corr
import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# The first diagonal transfer — descending finite witnesses
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Diagonal

open ShaFiniteness Stage Obj C05 Action
open scoped Corr

namespace Descent

variable {C D : Env} {ι : Type} {u : Ultrafilter ι} {e : C.Ext D u}
  {Y : TensorWall ℚ C.C} {Z : TensorWall ℚ D.C}
  (l : Y.Link e.F Z)
  {M : MarkAlg} {α : Type} [Finite α]
  (d : Scale) (T : Trio α M D.scalars Z)
  {S : ι → C.C.Obj} (x : e.P.Link S (T.X.obj (d.narrow α)))

def y (A : Herm α ℚ) : e.P.Link (fun _ => Y.obj A) (Z.obj A) :=
  e.diag.link (fun _ => .id _) (l.app A)

lemma compat (A : Herm α ℚ) :
    e.diag.Compat (fun _ => .id _) (l.app A) (y l A) :=
  e.diag.compat_link ..

lemma y_wall (p) (A B : Herm α ℚ) :
    (y l A).relHom (y l B) (fun _ => (Y.D p).run A B) ((Z.D p).run A B) :=
  (compat l A).relHom (compat l B) (fun _ => AddFun.Link.id_rel_map _) (l.rel_wall p A B)

lemma y_split (A R : Herm α ℚ) :
    (y l (A.block R)).relIso ((y l A).tens (y l R)) (fun _ => Y.split rfl) (Z.split rfl) := by
  refine (compat l _).relIso (e.diagMonoidal.tens (compat l A) (compat l R)) ?_ (l.rel_split rfl)
  intro
  rw [AddFun.Link.tens_id]
  exact AddFun.Link.id_rel_map _

omit [Finite α] in
lemma unbase {β : Type} (A : Herm β ℚ) :
    ((d.narrow α).block A).reindex (.refl _) = d.base α A :=
  Herm.reindex_refl _

variable {d T}

def q (A : Herm (α ⊕ α) ℚ) :
    e.P.Link (fun i => S i ⊗ₒ Y.obj A) (d.family T.XLR A) :=
  (x.tens (y l A)).relink (T.xLR.iso (unbase d A)).symm

def r (A : Herm α ℚ) :
    e.P.Link (fun i => S i ⊗ₒ Y.obj A) (d.family T.XL A) :=
  (x.tens (y l A)).relink (T.xL.iso (unbase d A)).symm

lemma q_iso (A : Herm (α ⊕ α) ℚ) :
    (q l x A).relIso (x.tens (y l A)) (fun _ => .refl _) (T.xLR.iso (unbase d A)) := by
  simpa [q, r] using ((x.tens (y l A)).rel_relink (T.xLR.iso (unbase d A)).symm).symm

lemma r_iso (A : Herm α ℚ) :
    (r l x A).relIso (x.tens (y l A)) (fun _ => .refl _) (T.xL.iso (unbase d A)) := by
  simpa [q, r] using ((x.tens (y l A)).rel_relink (T.xL.iso (unbase d A)).symm).symm

def wall (S : C.C.Obj) (Y : TensorWall ℚ C.C) :
    WallAct WallPos.weight (pieces α S Y) :=
  Y.D.proj S.tensLeft

lemma wall_eq (S : C.C.Obj) (Y : TensorWall ℚ C.C) (p) (A B : Herm α ℚ) :
    (wall S Y p).run A B = S.id ⊗ₕ (Y.D p).run A B := rfl

lemma square (p) (A B : Herm (α ⊕ α) ℚ)
    (hp : A + WallPos.weight p = B) :
    (T.xLR.iso (unbase d B)).hom ∘ₒ (d.ops T.XLR p).run A B =
      (T.X.obj (d.narrow α)).id ⊗ₕ (Z.D p).run A B ∘ₒ (T.xLR.iso (unbase d A)).hom := by
  have h := T.xLR.wall 0 p (unbase d A) (unbase d B) (by simp) hp
  rw [map_zero, zero_add, WallAct.zero, GOp.run_one] at h
  unfold Scale.ops
  rw [WallAct.slice_run]
  exact h

lemma q_wall (p) (A B : Herm (α ⊕ α) ℚ) :
    (q l x A).relHom (q l x B)
      (fun i => (wall (S i) Y p).run A B) ((d.ops T.XLR p).run A B) := by
  by_cases hp : A + WallPos.weight p = B
  · apply (q_iso l x B).hom.of_comp_injective (Iso.injective _)
    rw [square p A B hp]
    refine ((x.rel_id.tens (y_wall l p A B)).comp (q_iso l x A).hom).congr fun i => ?_
    rw [wall_eq]; rfl
  · rw [GOp.off _ (by rwa [WallAct.deg])]
    refine ((q l x A).rel_zero (q l x B)).congr fun i => ?_
    symm; apply GOp.off; rwa [WallAct.deg]

lemma q_split (A R : Herm α ℚ) :
    (q l x (A.block R)).relIso ((r l x A).tens (y l R))
      (fun i => splitIso (S i) Y A R) (d.spliceIso T R A) := by
  apply ((r_iso l x A).tens (y l R).rel_refl).hom.of_comp_injective (Iso.injective _)
  apply (x.rel_assoc (y l A) (y l R)).hom.of_comp_injective (Iso.injective _)
  have eq := T.assoc (unbase d A) (d.splice_base R A) (unbase d (A.block R)) rfl
  rw [Scale.spliceIso, Iso.tens_hom, Iso.refl_hom, eq]
  refine ((x.rel_id.tens (y_split l A R).hom).comp (q_iso l x _).hom).congr fun i => ?_
  beta_reduce
  rw [splitIso, Iso.trans_hom, Iso.tens_hom, Iso.tens_hom,
    Iso.refl_hom, Iso.refl_hom, Iso.refl_hom, Iso.refl_hom, id_tens_id, Hom.id_comp, ← Hom.assoc,
    Iso.hom_symm_comp, Hom.id_comp, Hom.comp_id]

def join (S : C.C.Obj) (Y : TensorWall ℚ C.C)
    {L L' : Herm α ℚ} (R : Herm α ℚ)
    (t : Corr (S ⊗ₒ Y.obj L) (S ⊗ₒ Y.obj L')) :
    Corr (S ⊗ₒ Y.obj (L.block R)) (S ⊗ₒ Y.obj (L'.block R)) :=
  (splitIso S Y L R).hom.corr ;;ₒ t.tensRight (Y.obj R) ;;ₒ
    (splitIso S Y L' R).symm.hom.corr

def Split (S : C.C.Obj) (Y : TensorWall ℚ C.C)
    (A B : Herm (α ⊕ α) ℚ)
    (t : Corr (S ⊗ₒ Y.obj A) (S ⊗ₒ Y.obj B)) : Prop :=
  ∀ L L' R : Herm α ℚ, A = L.block R → B = L'.block R →
    ∃ t', HEq t (join S Y (L := L) (L' := L') R t')

lemma split_join (S : C.C.Obj) (Y : TensorWall ℚ C.C)
    {L L' : Herm α ℚ} (R : Herm α ℚ)
    (t : Corr (S ⊗ₒ Y.obj L) (S ⊗ₒ Y.obj L')) :
    Split S Y _ _ (join S Y R t) := by
  intro _ _ _ h h'
  obtain ⟨rfl, rfl⟩ := Herm.block_inj.mp h
  obtain ⟨rfl, _⟩ := Herm.block_inj.mp h'
  exact ⟨t, .refl _⟩

lemma lift_rel (A B : Herm (α ⊕ α) ℚ) (a : M.Lbl α)
    (h : A + a.wt.pad (.inl) = B) :
    ∃ t, (q l x A).relCorr (q l x B) t (.ofCut (d.candidates .inl T.XLR a h)) ∧
      ∀ i, Split (S i) Y A B (t i) := by
  by_cases h' : ∃ L L' R : Herm α ℚ, A = L.block R ∧ B = L'.block R
  · obtain ⟨L, L', R, rfl, rfl⟩ := h'
    have g : L + a.wt.pad (.refl _) = L' := by
      rw [Herm.pad_inl, Herm.block_add_block, Herm.block_inj] at h
      rw [Herm.pad_refl]; exact h.1
    obtain ⟨t, ht⟩ := e.ultra.cut_surj ((r l x L).prod (r l x L')) (d.candidates (.refl _) T.XL a g)
    refine ⟨fun i => join _ _ R (.ofCut (t i)), ?_, fun i => split_join _ _ _ _⟩
    rw [d.splice_candidates T R a g h]
    exact (q_split l x L R).hom.corr.trans
      (((Transport.Link.relCut.ofCut ht).tensRight (y l R)).trans (q_split l x L' R).symm.hom.corr)
  · obtain ⟨t, ht⟩ := e.ultra.cut_surj ((q l x A).prod (q l x B)) (d.candidates .inl T.XLR a h)
    exact ⟨fun i => .ofCut (t i), Transport.Link.relCut.ofCut ht,
      fun _ L L' R ha hb => (h' ⟨L, L', R, ha, hb⟩).elim⟩

lemma lift_acts :
    ∃ t : ∀ i, RawActs M (InLeft α) (pieces _ (S i) Y),
      RawActs.Linked (X := fun i => pieces _ (S i) Y) (q l x) t (d.candidates .inl T.XLR) ∧
      ∀ i, SplitGraphs (t i) := by
  choose t ht hs using lift_rel l x
  refine ⟨fun i a A B h => (t A B a h i).cut, fun a A B h => (ht A B a h).cut, ?_⟩
  intro i L L' R a h
  obtain ⟨s, eq⟩ := hs _ _ a h i L L' R rfl rfl
  exact ⟨s, (Corr.ofCut_cut _).trans (eq_of_heq eq)⟩

lemma volume : (T.X.obj (d.narrow α)).vol = d.σ α := by
  rw [T.X.vol, d.narrow_delta, one_mul]; rfl

end Descent

open Descent Scale Filter Topology

public theorem pass [EllipticAction] [FaceCutGap] : Pass where
  witnesses {M} hM hm C hs Y hy {n} hn ts {ε} he := by
    obtain ⟨D, ι, u, e, Z, _, ⟨l⟩, ⟨T⟩⟩ := EllipticAction.trio hM hm C hs Y hy hn
    have small : ∀ᶠ d in edge, ∀ t ∈ ts, error .inl T.XLR d t < ε * d.σ (Fin n) :=
      (eventually_all_finset _).mpr fun t _ => (normal_err .inl T.XLR t).small he
    obtain ⟨d, hd⟩ := small.exists
    obtain ⟨S, ⟨x⟩⟩ := e.ultra.lift (T.X.obj (d.narrow (Fin n)))
    obtain ⟨r, hr, hsplt⟩ := lift_acts (T := T) l x
    have tv := e.tendsto_vol x
    rw [volume] at tv
    have positive := (tendsto_order.mp tv).1 0 (σ_cast _ _)
    have approx : ∀ᶠ i in (u : Filter ι), ∀ t ∈ ts,
        (r i).err (wall (S i) Y) (fun _ c => C.scalars.map _ c) t < ε * (S i).vol :=
      (eventually_all_finset _).mpr fun t ht =>
        (hr.tendsto_unscaled (η' := fun _ c => D.scalars.map _ c)
          (q_wall l x) (fun A => e.rel_scalar _) e.ultra.toLimit t).eventually_lt
            (tv.const_mul ε) (hd t ht)
    obtain ⟨i, hi, ha⟩ := (positive.and approx).exists
    exact ⟨S i, _, r i, hi, wall_eq _ _, hsplt i, ha⟩

end OAI.NumberTheory.BSD.C06.Diagonal
