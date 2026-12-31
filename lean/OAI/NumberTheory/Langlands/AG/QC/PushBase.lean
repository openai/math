module

public import OAI.NumberTheory.Langlands.AG.QC.PushChart
public import OAI.NumberTheory.Langlands.AG.QC.PullPushMap
public import OAI.NumberTheory.Langlands.AG.FlatDefs
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.IsBCExact

/-! # Base change of pushforward -/

open CategoryTheory Function
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC
open Space

variable {k : Type} [CommRing k] {X Y T W : Space k}
variable {A B : CommAlgCat.{0} k} {f : X ⟶ Y}
variable {M : QC X} {N : QC Y}
variable {y : Y A} {z : Y B}
variable {g : (pull f).obj N ⟶ M}

namespace SecFamily

variable (S : SecFamily f M) (hs : ShortOver f)

include S hs

lemma ascend (h : IsPushAt g y) (φ : A ⟶ B) (e : Y.map φ y = z)
    (flat : φ.hom.toRingHom.Flat) : IsPushAt g z := by
  rw [← S.bijective_iff, ← IsBC.bijective_iff] at h ⊢
  refine (N.isBC φ e).of_comp (ρ := φ.hom.toRingHom) ?_
  have : (S.compare g z).comp (N.mapL φ e) = (S.map φ e).comp (S.compare g y) :=
    LinearMap.ext fun n => (S.map_compare g φ e n).symm
  erw [this]
  exact (S.isBC_flat hs φ e flat).comp h

lemma descend (h : ∀ p : PrimeSpectrum A, ∃ (B : _) (φ : A ⟶ B) (q : PrimeSpectrum B),
    primeMap φ q = p ∧ φ.hom.toRingHom.Flat ∧ IsPushAt g (Y.map φ y)) :
    IsPushAt g y := by
  rw [← S.bijective_iff, ← IsBC.bijective_iff]
  refine IsBC.descend (fun p => ?_)
  obtain ⟨B, φ, q, rfl, flat, hz⟩ := h p
  let z := Y.map φ y
  have e : Y.map φ y = z := rfl
  rw [← S.bijective_iff, ← IsBC.bijective_iff] at hz
  refine ⟨B, _, φ.hom.toRingHom, flat, ⟨q, rfl⟩, _, _, _, S.map φ e,
    S.isBC_flat hs φ e flat, ?_⟩
  change IsBC ((S.map φ e).comp (S.compare g y))
  have : (S.compare g z).comp (N.mapL φ e) = (S.map φ e).comp (S.compare g y) :=
    LinearMap.ext fun n => (S.map_compare g φ e n).symm
  rw [← this]
  exact hz.comp (N.isBC φ e)

end SecFamily

public lemma IsPush.at_flat [IsScheme Y] (h : IsPush g) (hs : ShortOver f)
    (hy : Flat (ofPoint y)) : IsPushAt g y := by
  obtain ⟨S⟩ := SecFamily.nonempty hs M
  apply S.descend hs
  intro p
  obtain ⟨B, z, hz, q, eq⟩ := IsScheme.exists_chart (point y p)
  obtain ⟨C, a, b, r, e, ha, -, fa, fb⟩ := common_flat hy hz.flat eq.symm
  exact ⟨_, a, r, ha, fa, S.ascend hs ((isPush_iff_chart g hs).mp h z hz) b e.symm fb⟩

public lemma sec_pull_fpqc [Mono f] (h : FpqcSurj f) :
    Bijective (fun s : N.Sec => s.pull f) := by
  constructor
  · exact fun _ _ e => h.joint.sec_ext (fun _ => e)
  · intro s
    obtain ⟨t, ht⟩ := h.joint.exists_sec (M := N) (fun _ => s) (by
      intro i j A x y e
      obtain rfl := app_injective f e; rfl)
    exact ⟨t, ht ()⟩

public lemma sec_pull_isIso (f : X ⟶ Y) [IsIso f] :
    Bijective (fun s : N.Sec => s.pull f) :=
  sec_pull_fpqc fun _ _ => FLocal.of_forall fun _ =>
    ((Space.isIso_iff_bijective _).mp (inferInstance : IsIso f) _).2 _

variable {a : W ⟶ X} {b : W ⟶ T} {u : T ⟶ Y}

@[expose] public section

/-- The comparison morphism obtained by pulling back a candidate counit. -/
def pullCounit (sq : CommSq a b f u) (g : (pull f).obj N ⟶ M) :
    (pull b).obj ((pull u).obj N) ⟶ (pull a).obj M :=
  (pullComm sq N).inv ≫ (pull a).map g

end

private def pbLink (sq : IsPullback a b f u) (t : T A) :
    pb b (ofPoint t) ⟶ pb f (ofPoint (u.app t)) :=
  pb.lift (pb.fst _ _ ≫ a) (pb.snd _ _) (by
    rw [Category.assoc, sq.w, ← Category.assoc, pb.condition, Category.assoc, ofPoint_comp])

public lemma isPushAt_pullCounit (sq : IsPullback a b f u) (t : T A) :
    IsPushAt (pullCounit sq.toCommSq g) t ↔ IsPushAt g (u.app t) := by
  have H := (pb.isPullback b (ofPoint t)).paste_horiz sq
  rw [ofPoint_comp] at H
  have hp : IsPullback (pbLink sq t) (pb.snd _ _) (pb.snd _ _) (𝟙 _) :=
    IsPullback.of_right (by rw [Category.id_comp]; exact H) (by rw [Category.comp_id]; rfl)
      (pb.isPullback ..)
  have := hp.isIso_fst_of_isIso
  have e : pushSections (pullCounit sq.toCommSq g) t =
      (fun s => s.pull (pbLink sq t)) ∘ pushSections g (u.app t) := by
    funext n
    apply Sec.ext
    intro B w
    change g.app (a.app w.val.1) (((pullComm sq.toCommSq N).inv).app w.val.1
      (N.map w.val.2 (show Y.map _ (u.app t) = u.app (b.app w.val.1) by
        erw [← u.naturality]; exact congrArg _ w.property.symm) n)) = _
    erw [pullComm_inv_app, move_map]
    rfl
  unfold IsPushAt
  rw [e]
  exact (sec_pull_isIso (pbLink sq t)).of_comp_iff' _

public lemma IsPush.pull_flat [IsScheme Y] [IsScheme T]
    (h : IsPush g) (hs : ShortOver f)
    (sq : IsPullback a b f u) (hs' : ShortOver b) (hu : Flat u) :
    IsPush (pullCounit sq.toCommSq g) :=
  (isPush_iff_chart _ hs').mpr fun _ _ ht =>
    (isPushAt_pullCounit sq _).mpr (h.at_flat hs (hu.ofPoint ht.flat))

public lemma isIso_pullPushMap_of_isPush [HasPush f] [HasPush b]
    (sq : CommSq a b f u)
    (h : IsPush (pullCounit sq (pushCounit f M))) :
    IsIso (pullPushMap sq M) := by
  have h' := pushCounit_isPush b ((pull a).obj M)
  obtain ⟨e, he⟩ := h.exists_iso h'
  have : pullPushMap sq M = e.hom := (h' _).1 ((pullPushMap_counit ..).trans he.symm)
  rw [this]; infer_instance

public lemma isIso_pullPushMap_flat [IsScheme Y] [IsScheme T]
    [HasPush f] [HasPush b] (hs : ShortOver f)
    (sq : IsPullback a b f u) (hs' : ShortOver b) (hu : Flat u) :
    IsIso (pullPushMap sq.toCommSq M) :=
  isIso_pullPushMap_of_isPush _ ((pushCounit_isPush f M).pull_flat hs sq hs' hu)

end OAI.NumberTheory.Langlands.AG.QC
