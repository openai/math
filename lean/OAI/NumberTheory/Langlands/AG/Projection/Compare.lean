module

public import OAI.NumberTheory.Langlands.AG.Projection.Sheet
public import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.QC.PushMate

/-!
# The Tor comparison map

We prove the comparison for affine maps. Also if the coefficient module
is pushed through a flat affine map whose composite is affine.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG


namespace Projection

open Langlands
open Space Function

variable {k : Type} [Field k] {X Y : Space k}
variable {A B : CommAlgCat.{0} k} {x : X A}

open QC hiding Surjective
variable {Z : Space k} {i : ℤ} {f : X ⟶ Y} {p : Z ⟶ X}
variable {P : WPerf Y} {M N : QC X} {L : QC Y} {K : QC Z}

private lemma link {b : (QC.pull p).obj M ⟶ K} (hb : IsPush b)
    (a : (QC.pull f).obj L ⟶ M) :
    (IsPush (f := p ≫ f) (N := L) ((QC.pull p).map a ≫ b)) ↔ IsPush a := by
  apply forall_congr'
  intro R
  exact (hb ((QC.pull f).obj R)).of_comp_iff' (fun a' => (QC.pull f).map a' ≫ a)

variable {S : Sheet P L i} {T : Sheet (P.pull f) M i}
  {U : Sheet ((P.pull f).pull p) K i}

private lemma comp (hp : Flat p)
    {a : (QC.pull f).obj L ⟶ M} {g : (QC.pull f).obj S.obj ⟶ T.obj}
    (ha : S.Tracks T a g)
    {b : (QC.pull p).obj M ⟶ K} {d : (QC.pull p).obj T.obj ⟶ U.obj}
    (hb : T.Tracks U b d) :
    S.Tracks (f := p ≫ f) U ((QC.pull p).map a ≫ b) ((QC.pull p).map g ≫ d) := by
  intro A z hz v
  refine (hb hz (g.app (p.app z) v)).trans ?_
  erw [ha (hp.ofPoint hz)]
  exact run_run ..

variable [QcSepScheme X] [QcSepScheme Y] [QcSepScheme Z]

private lemma affine (hf : Affine f)
    {a : (QC.pull f).obj L ⟶ M} (ha : IsPush a)
    {g : (QC.pull f).obj S.obj ⟶ T.obj}
    (h : S.Tracks T a g) : IsPush g := by
  rw [isPush_iff_chart _ (shortOver f)] at *
  intro A y hy
  obtain ⟨B, φ, j, sq⟩ := hf.exists_sq (ofPoint y)
  let x := j.app (𝟙 B)
  have hx : IsChart x := by
    change OpenImm (ofPoint (j.app (𝟙 B)))
    rw [ofPoint_app_id]
    exact hy.base sq.flip
  let e : Y.map φ y = f.app x := (sq.w_app (𝟙 B)).symm
  have bij : Bijective ((a.appL x).comp (L.mapL φ e)) :=
    (isPushAt_iff_spec sq).mp (ha y hy)
  rw [isPushAt_iff_spec sq]
  apply ((T.bij hx.flat).of_comp_iff' _).mp
  have eq := funext (h.eq hx.flat φ e)
  convert (cross_bijective i (P.cart ⟨e⟩) bij).comp (S.bij hy.flat) using 1
  exact iff_of_eq (congrArg Bijective eq)


section
variable (T) (S : Sheet P ((push f).obj M) i)

def cmp : S.obj ⟶ (push f).obj T.obj :=
  pushHomEquiv f _ _ (S.bridge T (pushCounit f M)).choose

private lemma cmp_tracks :
    S.Tracks T (pushCounit f M) ((pull f).map (cmp T S) ≫ pushCounit _ _) := by
  rw [cmp, pushHomEquiv_counit]
  exact (S.bridge T _).choose_spec

lemma cmp_nat (R : Sheet (P.pull f) N i) (V : Sheet P ((push f).obj N) i)
    (a : M ⟶ N) :
    S.go V ((push f).map a) ≫ cmp R V = cmp T S ≫ (push f).map (T.go R a) := by
  apply push_ext
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    pushCounit_naturality, ← Category.assoc (f := (pull f).map (cmp T S))]
  exact Sheet.Tracks.nat (cmp_tracks T S) (cmp_tracks R V) (pushCounit_naturality ..)

private lemma criterion
    (h : IsPush ((pull f).map (cmp T S) ≫ pushCounit _ _)) :
    IsIso (cmp T S) := by
  obtain ⟨e, he⟩ := h.exists_iso (pushCounit_isPush _ _)
  rw [← push_ext he]
  infer_instance

lemma cmp_affine (hf : Affine f) : IsIso (cmp T S) :=
  criterion T S (affine hf (pushCounit_isPush f M) (cmp_tracks T S))
end

lemma cmp_both (U : Sheet ((P.pull f).pull p) K i)
    (T : Sheet (P.pull f) ((push p).obj K) i)
    (S : Sheet P ((push f).obj ((push p).obj K)) i)
    (flat : Flat p) (hp : Affine p) (hpf : Affine (p ≫ f)) : IsIso (cmp T S) := by
  have hk := pushCounit_isPush p K
  refine criterion T S ((link (affine hp hk (cmp_tracks U T)) _).mp ?_)
  exact affine hpf ((link hk _).mpr (pushCounit_isPush f _))
    (comp flat (cmp_tracks T S) (cmp_tracks U T))

end Projection
end OAI.NumberTheory.Langlands.AG
