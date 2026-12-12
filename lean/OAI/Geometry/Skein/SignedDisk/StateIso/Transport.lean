import OAI.Geometry.Manifold.OrientedEmbeddings
import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.TangleCategory

/-!
An oriented diffeomorphism transports the generators and relations of the cylinder skein module.
-/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory FramedFamily

variable {n m : ℕ} {A : OpenManifold n} {B : OpenManifold m}

def send (f : Diffeo A B) : Frame A → Frame B := pullFrame B f.symm

lemma return_send (f : Diffeo A B) (w : Frame A) :
    pullFrame A f (send f w) = w := by
  funext x
  rw [send, (localDiffeoAt_diffeo f x).smoothAt.pullFrame_comp
      (localDiffeoAt_diffeo f.symm _).smoothAt,
    show (f.symm : _ → _) ∘ f = id from funext fun y => f.symm_apply_apply y, pullFrame_id]

lemma send_return (f : Diffeo A B) (w : Frame B) :
    send f (pullFrame A f w) = w := return_send f.symm w

lemma send_step {k : ℕ} {C : OpenManifold k} (f : Diffeo A B) (g : Diffeo B C) (w : Frame A) :
    send g (send f w) = send (f.trans g) w := funext fun x =>
  (localDiffeoAt_diffeo g.symm x).smoothAt.pullFrame_comp (localDiffeoAt_diffeo f.symm _).smoothAt w

abbrev standard : Orientation.Field (TangleCategory.Euclidean 4) :=
  Manifold.TangentOrientation.AtlasOrientation.VectorSpace.constant
    (TangleCategory.Euclidean 4).atlas.dim (standardOrientation 4)

structure OrientedDiffeo (M N : Manifold.Collars.OrientedManifold 4) where
  diffeo : Diffeo M.toOpenManifold N.toOpenManifold
  pos : Manifold.Orientation.PreservesOrientation M.orientation N.orientation diffeo

namespace OrientedDiffeo

variable {M N : Manifold.Collars.OrientedManifold 4} (p : OrientedDiffeo M N) {K : BallOperations}

def inv : OrientedDiffeo N M where
  diffeo := p.diffeo.symm
  pos := p.pos.inverse p.diffeo.symm_apply_apply p.diffeo.surjective

def hole (b : InputBall (fillingAmbient M)) : InputBall (fillingAmbient N) where
  c := b.c.trans p.diffeo.toPartialDiffeomorph
  covers _ hx := ⟨b.covers hx, trivial⟩
  pos x hx := by
    have h : Manifold.Orientation.PreservesOrientationAt standard M.orientation b.c x :=
      ⟨(b.pos x hx.1).choose, (b.pos x hx.1).choose_spec⟩
    exact ⟨(h.comp (p.pos.pointwise _)).regular, (h.comp (p.pos.pointwise _)).preserves⟩

private lemma hole_ext {b c : InputBall (fillingAmbient M)}
    (e : b.c.toPartialEquiv = c.c.toPartialEquiv) : b = c := by
  rcases b with ⟨⟨_, _, _, _, _⟩, _, _⟩
  rcases c with ⟨⟨_, _, _, _, _⟩, _, _⟩
  cases e
  rfl

lemma hole_left (b) : p.inv.hole (p.hole b) = b := by
  apply hole_ext
  exact PartialEquiv.ext
    (fun x => p.diffeo.symm_apply_apply (b.c x))
    (fun x => congrArg b.c.symm (p.diffeo.symm_apply_apply x))
    (Set.ext fun _ => ⟨fun h => h.1.1, fun h => ⟨⟨h, trivial⟩, trivial⟩⟩)

def item (i : LabelledBall K (fillingAmbient M)) : LabelledBall K (fillingAmbient N) := ⟨p.hole i.toInputBall, i.lbl⟩

lemma item_left (i : LabelledBall K (fillingAmbient M)) : p.inv.item (p.item i) = i :=
  congrArg (fun h => (⟨h, i.lbl⟩ : LabelledBall K (fillingAmbient M))) (p.hole_left i.toInputBall)

lemma by_item (i : LabelledBall K (fillingAmbient M)) :
    LabelledBall.Reparametrization p.diffeo i (p.item i) :=
  ⟨rfl, fun _ _ => .rfl⟩

lemma through (b : InputBall (fillingAmbient M)) (w : Frame M.toOpenManifold)
    {x} (hx : x ∈ b.c.source) :
    pullFrame (TangleCategory.Euclidean 4) (p.hole b).c (send p.diffeo w) x =
      pullFrame (TangleCategory.Euclidean 4) b.c w x := by
  have e :=
    (localDiffeoAt_partialDiffeo b.c hx).smoothAt.pullFrame_comp
      (localDiffeoAt_diffeo p.diffeo _).smoothAt (send p.diffeo w)
  rwa [return_send, eq_comm] at e

def pushforwardDrawing (a : TangleCategory.Filling K (fillingAmbient M)) :
    TangleCategory.Filling K (fillingAmbient N) where
  w := send p.diffeo a.w
  neat := neat_iff.mpr fun x hx =>
    let h := localDiffeoAt_diffeo p.diffeo.symm x
    h.pull (regularFrameAt_of_neat a.neat _ (h.supp_iff.mp hx))
  list := a.list.map p.item
  pair := List.pairwise_map.mpr <| a.pair.imp fun {i j} hij => by
    rw [LabelledBall.Disjoint, ← (p.by_item i).body, ← (p.by_item j).body]
    exact disjoint_image_of_injective p.diffeo.injective hij
  collar := by
    intro j hj x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    refine .trans ?_ (a.collar i hi x hx)
    filter_upwards [i.c.open_source.mem_nhds (i.covers hx)] with y hy
    exact p.through i.toInputBall a.w hy

variable (a b : TangleCategory.Filling K (fillingAmbient M))

lemma pushforwardDrawing_list : (p.pushforwardDrawing a).list = a.list.map p.item := rfl

lemma back_pushforwardDrawing :
    pullFrame M.toOpenManifold p.diffeo (p.pushforwardDrawing a).w = a.w :=
  return_send _ _

lemma sends : a.Sends p.diffeo (p.pushforwardDrawing a).list := by
  rw [Filling.Sends, pushforwardDrawing_list]
  generalize a.list = l
  induction l with
  | nil => exact .nil
  | cons i l ih => exact .cons (p.by_item i) ih

lemma ext (w : a.w = b.w) (l : a.list = b.list) : a = b := by
  cases a; cases b; congr

lemma pushforwardDrawing_left : p.inv.pushforwardDrawing (p.pushforwardDrawing a) = a :=
  ext _ _ (p.back_pushforwardDrawing a) <| by simp [pushforwardDrawing_list, Function.comp_def, item_left]

lemma exterior (x : M.X) : p.diffeo x ∈ (p.pushforwardDrawing a).exterior ↔ x ∈ a.exterior := by
  rw [Filling.exterior_openings, Filling.exterior_openings, ← openings_map (p.sends a)]
  exact not_congr p.diffeo.injective.mem_set_image

lemma skin (x : M.X) :
    p.diffeo x ∈ (p.pushforwardDrawing a).exteriorSurface ↔ x ∈ a.exteriorSurface :=
  and_congr (p.exterior a x)
    ((localDiffeoAt_diffeo p.diffeo x).same (congrFun (p.back_pushforwardDrawing a) x)).symm

lemma closed : IsClosed (p.pushforwardDrawing a).exteriorSurface ↔ IsClosed a.exteriorSurface := by
  rw [← p.diffeo.toHomeomorph.isClosed_preimage,
    show p.diffeo.toHomeomorph ⁻¹' (p.pushforwardDrawing a).exteriorSurface = a.exteriorSurface from Set.ext (p.skin a)]

open  OAI.Topology.AlexanderSpanier in
lemma pushforwardDrawing_degree : (p.pushforwardDrawing a).degree = a.degree := by
  let e : a.exteriorSurface ≃ₜ (p.pushforwardDrawing a).exteriorSurface :=
    p.diffeo.toHomeomorph.subtype (fun x => (p.skin a x).symm)
  have chi : χ a.exteriorSurface = χ (p.pushforwardDrawing a).exteriorSurface :=
    Complex.euler_equiv (homeomorphEquiv e)
  rw [TangleCategory.Filling.degree, TangleCategory.Filling.degree, chi, pushforwardDrawing_list, List.map_map]
  rfl

lemma insert (h : a.Insert b) : (p.pushforwardDrawing a).Insert (p.pushforwardDrawing b) := by
  obtain ⟨r, l, t, d, L, D, ha, hb, ht, e, c⟩ := h
  refine ⟨r.map p.item, l.map p.item, t.map p.item, p.hole d, L, D, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pushforwardDrawing_list, ha, List.map_append, List.map_cons]
    rfl
  · rw [pushforwardDrawing_list, hb, List.map_append, List.map_append]
  · exact List.forall₂_map_right_iff.mpr (List.Forall₂.imp
      (fun _ _ hi => ⟨hi.1, fun z hz => (hi.2 z hz).fun_comp p.diffeo⟩) ht)
  · intro y hy
    apply pullFrame_mono
    apply e
    rintro ⟨x, hx, ex⟩
    exact hy ⟨x, hx, (congrArg p.diffeo ex).trans (p.diffeo.apply_symm_apply y)⟩
  · intro x hx
    exact (p.through d _ (d.disk_subset hx)).trans (c hx)

lemma reco {i j : LabelledBall K (fillingAmbient M)} (h : i.Reparametrizes j) :
    (p.item i).Reparametrizes (p.item j) := by
  obtain ⟨hb, ho, f, e, l⟩ := h
  refine ⟨?_, ?_, f, (fun z => congrArg p.diffeo (e z)), l⟩
  · rw [← (p.by_item i).body, ← (p.by_item j).body, hb]
  · rw [← (p.by_item i).opening, ← (p.by_item j).opening, ho]

lemma moves (h : a.Isotopic b) : (p.pushforwardDrawing a).Isotopic (p.pushforwardDrawing b) := by
  obtain ⟨g, z, s, ⟨k, hk, e⟩, w, l⟩ := h
  let G (t : ℝ) : Diffeo N.toOpenManifold N.toOpenManifold :=
    p.diffeo.symm.trans ((g t).trans p.diffeo)
  have sq (t) (x) : G t (p.diffeo x) = p.diffeo (g t x) :=
    congrArg (p.diffeo ∘ g t) (p.diffeo.symm_apply_apply x)
  refine ⟨G, ?_, ?_, ⟨_, hk.image p.diffeo.continuous, ?_⟩, ?_, ?_⟩
  · funext y
    obtain ⟨x, rfl⟩ := p.diffeo.surjective y
    exact (sq 0 x).trans (congrArg p.diffeo (congrFun z x))
  · change (R.prod N.toOpenManifold).atlas.SmoothMap _ _
    change (R.prod M.toOpenManifold).atlas.SmoothMap M.atlas _ at s
    apply SmoothAt.global
    intro x
    exact (localDiffeoAt_diffeo p.diffeo _).smoothAt.comp <| (smoothAt_of_global s _).comp <|
      smoothAt_fst.pair ((localDiffeoAt_diffeo p.diffeo.symm _).smoothAt.comp smoothAt_snd)
  · intro t y hy
    obtain ⟨x, rfl⟩ := p.diffeo.surjective y
    exact (sq t x).trans (congrArg _ (e t (fun hx => hy ⟨x, hx, rfl⟩)))
  · funext y
    obtain ⟨x, rfl⟩ := p.diffeo.surjective y
    apply (localDiffeoAt_diffeo p.diffeo x).cancel.mp
    rw [back_pushforwardDrawing, w, (localDiffeoAt_diffeo p.diffeo x).smoothAt.pullFrame_comp
        (localDiffeoAt_diffeo (G 1) _).smoothAt,
      show (G 1 : _ → _) ∘ p.diffeo = p.diffeo ∘ (g 1) from funext (sq 1),
      ← (localDiffeoAt_diffeo (g 1) x).smoothAt.pullFrame_comp (localDiffeoAt_diffeo p.diffeo _).smoothAt, back_pushforwardDrawing]
  · rw [Filling.Sends, pushforwardDrawing_list, pushforwardDrawing_list, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff]
    refine List.Forall₂.imp ?_ l
    intro i j h
    refine ⟨h.1, fun z hz => ?_⟩
    filter_upwards [h.2 z hz] with x hx
    exact (sq 1 (i.c x)).trans (congrArg p.diffeo hx)

def RespectsRelations (P : AdmissibleFamily K (fillingAmbient M)) (Q : AdmissibleFamily K (fillingAmbient N)) : Prop :=
  ∀ a, a ∈ P ↔ p.pushforwardDrawing a ∈ Q

namespace RespectsRelations

variable {p} {P : AdmissibleFamily K (fillingAmbient M)} {Q : AdmissibleFamily K (fillingAmbient N)}
  (h : p.RespectsRelations P Q)

include h in
lemma symm : p.inv.RespectsRelations Q P := by
  intro d
  rw [h, show p.pushforwardDrawing (p.inv.pushforwardDrawing d) =
      d from p.inv.pushforwardDrawing_left d]

def onGenerators : P ≃ Q where
  toFun a := ⟨p.pushforwardDrawing a.1, (h a.1).mp a.2⟩
  invFun a := ⟨p.inv.pushforwardDrawing a.1, (h.symm a.1).mp a.2⟩
  left_inv a := Subtype.ext (p.pushforwardDrawing_left a.1)
  right_inv a := Subtype.ext (p.inv.pushforwardDrawing_left a.1)

def free : (P →₀ ℂ) ≃ₗ[ℂ] (Q →₀ ℂ) := Finsupp.domLCongr h.onGenerators

lemma free_uses (a : P) : h.free (Generator a) = Generator (h.onGenerators a) := by
  simp [free, Generator]

lemma onGenerators_val (a : P) : (h.onGenerators a).val = p.pushforwardDrawing a.val := rfl

lemma rule {r} (hr : Relation P r) : Relation Q (h.free r) := by
  cases hr <;> simp only [map_sub, map_smul, free_uses]
  case move hm => exact .move _ _ (p.moves _ _ hm)
  case insert hi => exact .insert _ _ (p.insert _ _ hi)
  case reparametrizes a b l e =>
    refine .reparametrizes _ _ ?_ ?_ <;> rw [onGenerators_val, onGenerators_val]
    · rw [pushforwardDrawing_list, pushforwardDrawing_list, List.forall₂_map_left_iff,
          List.forall₂_map_right_iff]
      exact l.imp (fun _ _ => p.reco)
    · intro y hy
      obtain ⟨x, rfl⟩ := p.diffeo.surjective y
      apply (localDiffeoAt_diffeo p.diffeo x).cancel.mp
      rw [back_pushforwardDrawing, back_pushforwardDrawing]
      exact e ((p.exterior _ _).mp hy)
  case permute a b l r i j ha hb e =>
    refine .permute _ _ (l.map p.item) (r.map p.item) (p.item i) (p.item j)
      ?_ ?_ (congrArg (send p.diffeo) e)
    · rw [onGenerators_val, pushforwardDrawing_list, ha, List.map_append, List.map_cons,
          List.map_cons]
    · rw [onGenerators_val, pushforwardDrawing_list, hb, List.map_append, List.map_cons,
          List.map_cons]
  case linearity a b c l r d L g x y α β ha hb hc e e' =>
    refine .linearity _ _ _ (l.map p.item) (r.map p.item) (p.hole d) L g x y α β
      ?_ ?_ ?_ (congrArg (send p.diffeo) e) (congrArg (send p.diffeo) e')
    · rw [onGenerators_val, pushforwardDrawing_list, ha, relist, List.map_append, List.map_cons]; rfl
    · rw [onGenerators_val, pushforwardDrawing_list, hb, relist, List.map_append, List.map_cons]; rfl
    · rw [onGenerators_val, pushforwardDrawing_list, hc, relist, List.map_append, List.map_cons]; rfl

def skeinEquiv : SkeinModule P ≃ₗ[ℂ] SkeinModule Q :=
  Submodule.Quotient.equiv _ _ h.free <| by
    rw [relationSpace, relationSpace, Submodule.map_span]
    exact congrArg _ <| Set.Subset.antisymm (image_subset_iff.mpr (fun _ => h.rule))
      fun x hx => ⟨h.free.symm x, h.symm.rule hx, h.free.apply_symm_apply _⟩

lemma skeinEquiv_mkClass (a : P) : h.skeinEquiv (mkClass a) = mkClass (h.onGenerators a) :=
  congrArg (relationSpace Q).mkQ (h.free_uses a)

end RespectsRelations
end OrientedDiffeo

end

end OAI.Geometry.Skein.SignedDisk.StateIso
