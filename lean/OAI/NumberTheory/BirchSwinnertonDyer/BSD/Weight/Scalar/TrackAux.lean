module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GraphTrack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full

/-!
# Covers and degree-one classes

Some helpers for the scalar trace proof: connectedness, product splitting
by loops, and recognizing covers as kernel covers.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common BSD.Plate BSD.Plate.Sing
open scoped Analytic

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar


attribute [local instance] PathConnectedSpace.of_locallyPathConnectedSpace

variable {X Y Z : QP K} {M : Type} [AddCommGroup M]

abbrev pts (X : QP K) := X.space.pt cx
abbrev B (X : QP K) (M : Type) [AddCommGroup M] := Betti (pts X) M
abbrev pb (u : X ⟶ Y) : (B Y M).Hom (B X M) :=
  bPull (u.hom.continuous_app cx) M

abbrev PtsK (X : QP K) := X.space.pt (.id K)
abbrev toCx {X : QP K} (x : PtsK X) : pts X := X.space.map cx rfl x

lemma pb_id (a : B X M) : pb (𝟙 X) a = a :=
  congr($(bPull_id (pts X) M) a)

lemma pb_comp (u : X ⟶ Y) (v : Y ⟶ Z) (a : B Z M) :
    pb (u ≫ v) a = pb u (pb v a) :=
  (bPull_bPull (u.hom.continuous_app cx) (v.hom.continuous_app cx) _).symm

lemma pb_inj (u : X ⟶ Y) [IsIso u] :
    Function.Injective (pb (M := M) u) :=
  Function.LeftInverse.injective (g := pb (inv u)) fun a => by
    rw [← pb_comp,IsIso.inv_hom_id,pb_id]

lemma pb_smul {R : Type} [CommRing R] [Module R M] (u : X ⟶ Y) (r : R) (a : B Y M) :
    pb u (r • a) = r • pb u a :=
  bPull_linear (u.hom.continuous_app cx) M R r a

lemma pb_const (X : QP K) (y : PtsK Y) {i : ℤ} {a : B Y M}
    (d : (B Y M).Deg i a) (hi : i ≠ 0) : pb (X.const y) a = 0 := by
  refine (bPull_const (pts X) (toCx y) a).trans ?_
  rw [← d.eq, bAtPt_part, _root_.ite_eq_right hi, map_zero]

lemma conn_iff (X : QP K) :
    ConnectedSpace (pts X) ↔ ConnectedSpace X.space.scheme.left := by
  refine ⟨fun h => ?_,fun h => X.space.connected_pt_algClosed cx⟩
  have hd : DenseRange (X.space.support (f := cx)) :=
    Sch.dense_support.mono (by rintro _ ⟨x,rfl⟩; exact ⟨_, Sch.support_map cx rfl x⟩)
  rw [connectedSpace_iff_univ, ← hd.closure_range]
  exact (isConnected_range (X.space.continuous_support cx)).closure

lemma pts_nonempty [ConnectedSpace (pts X)] : Nonempty (PtsK X) := by
  have := (conn_iff X).mp inferInstance
  obtain ⟨_,x,-⟩ := (Sch.dense_support (X := X.space)).nonempty
  exact ⟨x⟩

lemma prod_conn [ConnectedSpace (pts X)] [ConnectedSpace (pts Y)] :
    ConnectedSpace (pts (X.prod Y)) :=
  (X.space.prodHomeo Y.space cx).connectedSpace_iff.mpr inferInstance

lemma cover_surj [ConnectedSpace (pts X)] [ConnectedSpace (pts Y)]
    {u : X ⟶ Y} (hu : u.hom.IsEtCover) : Surjective u.hom.scheme.left := by
  have := (conn_iff X).mp inferInstance
  have := (conn_iff Y).mp inferInstance
  obtain ⟨_,_⟩ := hu
  refine ⟨Set.range_eq_univ.mp (IsClopen.eq_univ ?_ (Set.range_nonempty _))⟩
  exact ⟨u.hom.scheme.left.isClosedMap.isClosed_range, u.hom.scheme.left.isOpenMap.isOpen_range⟩

lemma split_product [ConnectedSpace (pts X)] [ConnectedSpace (pts Y)]
    (x : PtsK X) (y : PtsK Y) {a : B (X.prod Y) M}
    (d : (B (X.prod Y) M).Deg 1 a) :
    a = pb (QP.prodFst ..) (pb (QP.prodLift (𝟙 X) (X.const y)) a) +
        pb (QP.prodSnd ..) (pb (QP.prodLift (Y.const x) (𝟙 Y)) a) := by
  let e := X.space.prodHomeo Y.space cx
  have h := congrArg (bPull e.continuous M) <|
    bPull_split (toCx x) (toCx y) ((bPull e.symm.continuous M).deg₀ d)
  rw [map_add, bPull_bPull, bPull_congr _ continuous_id M (fun _ => rfl),
    bPull_id, DG.id_apply, bPull_bPull, bPull_bPull (continuous_id.prodMk continuous_const),
    bPull_bPull e.continuous, bPull_bPull (continuous_const.prodMk continuous_id)] at h
  exact h

variable {m : ℕ}

/-- A degree-one class of full order. -/
structure FullChar (a : B X (ZMod m)) : Prop where
  deg : (B X (ZMod m)).Deg 1 a
  order (k : ℕ) : k • a = 0 → m ∣ k

lemma FullChar.of_pb (u : X ⟶ Y) {a : B Y (ZMod m)}
    (d : (B Y (ZMod m)).Deg 1 a) (h : FullChar (pb u a)) : FullChar a :=
  ⟨d,fun k e => h.order k (by rw [← map_nsmul, e, map_zero])⟩

section
variable [NeZero m] [ConnectedSpace (pts X)] {a : B X (ZMod m)}

lemma FullChar.index (h : FullChar a) (x : pts X) :
    (loopHom x a).ker.index = m := by
  let H := (loopHom x a).range
  rw [Subgroup.index_ker]
  change Nat.card H = m
  apply Nat.dvd_antisymm
  · simpa using Subgroup.card_subgroup_dvd_card H
  · apply h.order
    refine evalLoop_ext x (by rw [DG.Deg,map_nsmul,h.deg.eq]) (DG.deg_zero ..) (fun p => ?_)
    rw [map_nsmul, map_zero]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_,p,rfl⟩ : H)))

lemma FullChar.num {u : Y ⟶ X} (h : FullChar a) (t : Tracks u a) (x : pts X) :
    Nat.card (u.hom.app cx ⁻¹' {x}) = m := by
  rw [TracksAll.numSheets t, jointKer_singleton, h.index]

end

lemma track_of_pull [ConnectedSpace (pts X)]
    {a : B X M} {u : Y ⟶ X} (hu : u.hom.IsEtCover)
    (x : pts X) (m : ℕ) [NeZero m]
    (idx : (loopHom x a).ker.index = m)
    (card : Nat.card (u.hom.app cx ⁻¹' {x}) = m)
    (zero : pb u a = 0) :
    Tracks u a := by
  have h : 0 < Nat.card (u.hom.app cx ⁻¹' {x}) := by rw [card]; exact NeZero.pos m
  obtain ⟨⟨y,hy⟩⟩ := (Nat.card_pos_iff.mp h).1
  refine tracks_of_size hu hy ?_ (by rw [idx,card])
  rintro _ ⟨p,rfl⟩
  change evalLoop _ a = 0
  rw [evalLoop_loopPush, show bPull _ _ _ = _ from zero, map_zero]

lemma track_iso {u : Y ⟶ X} {v : Z ⟶ X} {s : Set (B X M)}
    (t : TracksAll u s) (t' : TracksAll v s) {y : pts Y} {z : pts Z}
    (e : u.hom.app cx y = v.hom.app cx z) :
    ∃ i : Y ≅ Z, i.hom ≫ v = u ∧ i.hom.hom.app cx y = z := by
  have := t.connected
  have := t'.connected
  exact QP.iso_of_sheetGroup_eq t.cover t'.cover e rfl
    ((t.sheetGroup e).trans (t'.sheetGroup _).symm)

variable {W : QP K}

lemma square_card {u : Y ⟶ X} {g : Z ⟶ X} {p : W ⟶ Y} {q : W ⟶ Z}
    (h : QP.PB p q u g) (z : pts Z) :
    Nat.card (q.hom.app cx ⁻¹' {z}) = Nat.card (u.hom.app cx ⁻¹' {g.hom.app cx z}) := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun w => ⟨p.hom.app cx w.1, show _ = _ from (congr($(h.w).app cx w.1)).trans
      (congrArg (g.hom.app cx) w.2)⟩) ⟨?_,?_⟩)
  · rintro ⟨w,hw⟩ ⟨w',hw'⟩ e
    exact Subtype.ext (h.ext (congrArg Subtype.val e)
      ((show _ = _ from hw).trans (show _ = _ from hw').symm))
  · rintro ⟨y,hy⟩
    obtain ⟨w,h₁,h₂⟩ := h.lift y z hy
    exact ⟨⟨w,h₂⟩, Subtype.ext h₁⟩

section
variable [NeZero m] [ConnectedSpace (pts X)] [ConnectedSpace (pts Z)]
    {u : Y ⟶ X} {g : Z ⟶ X} {a : B X (ZMod m)}

lemma base_track {p : W ⟶ Y} {q : W ⟶ Z}
    (h : QP.PB p q u g) (t : Tracks u a) (d : (B X (ZMod m)).Deg 1 a)
    (ha : FullChar (pb g a)) :
    Tracks q (pb g a) := by
  obtain ⟨z⟩ : Nonempty (pts Z) := inferInstance
  refine track_of_pull (t.cover.of_ptPullback h) z m (ha.index z)
    ((square_card h z).trans ((FullChar.of_pb g d ha).num t _)) ?_
  have e : pb u a = 0 := t.pull_zero (Set.mem_singleton _) d
  rw [← pb_comp, ← h.comm, pb_comp, e, map_zero]

lemma track_square {q : W ⟶ Z}
    (t : Tracks u a) (d : (B X (ZMod m)).Deg 1 a)
    (ha : FullChar (pb g a)) (t' : Tracks q (pb g a))
    (w : pts W) (y : pts Y) (e : u.hom.app cx y = g.hom.app cx (q.hom.app cx w)) :
    ∃ p, QP.PB p q u g ∧ p.hom.app cx w = y := by
  have := t.cover.etale
  obtain ⟨D,b,c,h⟩ : ∃ (D : QP K) (b : D ⟶ Y) (c : D ⟶ Z), QP.PB b c u g :=
    ⟨_,_,_,QP.fiberSquare (QP.fiberSmooth u g inferInstance)⟩
  obtain ⟨x,hx,hx'⟩ := h.lift _ _ e
  obtain ⟨i,hi,he⟩ := track_iso t' (base_track h t d ha) hx'.symm
  refine ⟨i.hom ≫ b, ?_, (congrArg (b.hom.app cx) he).trans hx⟩
  rw [← hi]
  apply Sch.PtPullback.of
  apply h.pb.of_iso (asIso i.hom.hom).symm (.refl _) (.refl _) (.refl _) <;> simp

end

variable {u : Y ⟶ X} {v : Z ⟶ X} {s : Set (B X M)}

lemma track_transport (i : Z ≅ Y) (e : i.hom ≫ u = v) (t : TracksAll u s) :
    TracksAll v s := by
  subst v
  let f : pts Z ≃ₜ pts Y := {
    toEquiv := Sch.isoPt ((QP.toSch K).mapIso i) cx
    continuous_toFun := i.hom.hom.continuous_app cx
    continuous_invFun := i.inv.hom.continuous_app cx
  }
  refine ⟨Sch.NatHom.IsEtCover.comp (.of_isIso _) t.cover,
    f.connectedSpace_iff.mpr t.connected, fun {x z} ez => ?_⟩
  have h : u.hom.app cx (f z) = x := ez
  exact (loopSub_homeo f (u.hom.continuous_app cx) _ rfl ez h).trans (t.sheetGroup h)

lemma track_factor [ConnectedSpace (pts X)] [ConnectedSpace (pts Z)]
    (t : TracksAll u s) (kill : ∀ a ∈ s, pb v a = 0) :
    ∃ f, f ≫ u = v := by
  have := t.connected
  obtain ⟨z⟩ : Nonempty (pts Z) := inferInstance
  obtain ⟨y,hy⟩ := (t.cover.top cx).isCoveringMap.surjective_of_pathConnected (v.hom.app cx z)
  have h : v.sheetGroup (x := z) rfl ≤ u.sheetGroup hy := by
    rw [t.sheetGroup]
    rintro _ ⟨p,rfl⟩
    rw [mem_jointKer_iff]
    intro a ha
    rw [evalLoop_loopPush, show bPull _ _ _ = _ from kill a ha, map_zero]
  obtain ⟨f,hf,-⟩ := QP.lift_of_sheetGroup_le t.cover rfl hy h
  exact ⟨f,hf⟩

/-- Projected path based at specified endpoints. -/
abbrev along (v : Z ⟶ X) {z z' : pts Z} (p : PathQ z z') {x x' : pts X}
    (hz : v.hom.app cx z = x) (hz' : v.hom.app cx z' = x') :
    PathQ x x' :=
  (p.push (v.hom.continuous_app cx)).cast hz.symm hz'.symm

lemma eval_along {z z' : pts Z} (p : PathQ z z') {x : pts X}
    (hz : v.hom.app cx z = x) (hz' : v.hom.app cx z' = x)
    (f : X ⟶ Y) (a : B Y M) {y : pts Y} (hx : f.hom.app cx x = y) :
    evalLoop (along v p hz hz') (pb f a) =
      evalLoop (along (v ≫ f) p ((congrArg _ hz).trans hx) ((congrArg _ hz').trans hx)) a := by
  subst y
  rw [pb, evalLoop_bPull]
  congr 1
  induction p using Quotient.inductionOn
  rfl

lemma track_same (t : TracksAll u s) {f : Z ⟶ Y} (e : f ≫ u = v)
    {z z' : pts Z} (p : PathQ z z') {x : pts X}
    (hz : v.hom.app cx z = x) (hz' : v.hom.app cx z' = x)
    (h : ∀ a ∈ s, evalLoop (along v p hz hz') a = 0) :
    f.hom.app cx z = f.hom.app cx z' := by
  let y : u.hom.app cx ⁻¹' {x} := ⟨_, (congr($(e).hom.app cx z)).trans hz⟩
  let y' : u.hom.app cx ⁻¹' {x} := ⟨_, (congr($(e).hom.app cx z')).trans hz'⟩
  change y.val = y'.val
  refine congrArg Subtype.val (((t.monodromy y _).mpr h).symm.trans ?_)
  subst v
  refine ((t.cover.top cx).isCoveringMap.monodromy_eq_iff ..).mpr
    ⟨p.push (f.hom.continuous_app cx), ?_⟩
  rw [along,Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl]
  exact (PathQ.push_comp ..).symm

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
