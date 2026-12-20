module
import OAI.NumberTheory.BSD.C09.Vol.SectionOps
import OAI.NumberTheory.BSD.C09.Vol.Spokes
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C09.Rect
public import OAI.NumberTheory.BSD.C10.Query.ImposeLaws
public import OAI.NumberTheory.BSD.Cat.TensorRightComm
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.IsoCut

set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj Function
noncomputable section
namespace OAI.NumberTheory.BSD.C10.Query

variable {C : Stage} [C.Tensor]
variable {X Y Z Y' Z' E : C.Obj}

def shuffle (f : X ⟶ₒ Y ⊗ₒ Z) (E : C.Obj) : X ⊗ₒ E ⟶ₒ (Y ⊗ₒ E) ⊗ₒ Z :=
  (Y.rightComm Z E).hom ∘ₒ f ⊗ₕ E.id

theorem pull_eq (f : X ⟶ₒ Y ⊗ₒ Z) (U : (Y ⊗ₒ E).Cut) :
    f.pullR U = (shuffle f E).comap (U ⊗ₛ ⊤) := by
  have h : shuffle f E = (Y.assoc E Z).symm.hom ∘ₒ f.passR E := by
    rw [shuffle, rightComm_hom, Hom.assoc, Hom.assoc]
    rfl
  rw [h, Hom.comp_comap, Hom.pullR, Cut.incR, Iso.symm_hom_comap_eq]

theorem shuffle_post (f : X ⟶ₒ Y ⊗ₒ Z) (i : Y ⟶ₒ Y') (k : Z ⟶ₒ Z') :
    shuffle (i ⊗ₕ k ∘ₒ f) E = (i ⊗ₕ E.id) ⊗ₕ k ∘ₒ shuffle f E := by
  rw [shuffle, shuffle, ← Hom.assoc, ← rightComm_nat, Hom.assoc, Hom.tens_comp_tens,
    Hom.id_comp]

theorem shuffle_injective [C.TensorFlat] {f : X ⟶ₒ Y ⊗ₒ Z}
    (hf : Injective f) (E : C.Obj) : Injective (shuffle f E) :=
  (Y.rightComm Z E).injective.comp (Hom.tens_injective hf injective_id)

theorem pull_cross [C.TensorFlat] (f : X ⟶ₒ Y' ⊗ₒ Z) (g : X ⟶ₒ Y ⊗ₒ Z')
    (i : Y ⟶ₒ Y') (hi : Injective i) (k : Z ⟶ₒ Z')
    (h : i ⊗ₕ Z'.id ∘ₒ g = Y'.id ⊗ₕ k ∘ₒ f) (U : (Y ⊗ₒ E).Cut) :
    (shuffle f E).comap (((i ⊗ₕ E.id).map U).cross k.ker) = g.pullR U := by
  let V := (i ⊗ₕ E.id).map U
  have hv : (i ⊗ₕ E.id).comap V = U :=
    Hom.comap_map_of_injective (Hom.tens_injective hi injective_id) U
  have hj : ((Y'.id ⊗ₕ E.id) ⊗ₕ k).comap (V ⊗ₛ ⊤) = V.cross k.ker := by
    rw [id_tens_id, ← Cut.cross_bot, Hom.comap_cross_id_tens_of_flat]
    · rfl
    · exact TensorFlat.flat _
  rw [← hj, ← Hom.comp_comap, ← shuffle_post, ← h, shuffle_post, Hom.comp_comap,
    Hom.comap_tens_top_of_flat _ _ (TensorFlat.flat _), hv, pull_eq]

end OAI.NumberTheory.BSD.C10.Query

namespace OAI.NumberTheory.BSD.C10.Query

variable (A : AC) [A.Tensor] [A.Ntensor] {Y E X Z : A.N.Obj}

public theorem nG_tens (U : Y.Cut) (V : E.Cut) :
    A.nG.cut (U ⊗ₛ V) = A.nG.cut U ⊗ₛ A.nG.cut V := by
  rw [AddFun.cut_tens, A.nG_tensIso]
  simp
  exact Hom.id_map _

theorem nG_pull (f : X ⟶ₒ Y ⊗ₒ Z) (U : (Y ⊗ₒ E).Cut) :
    A.nG.cut (f.pullR U) = (A.nG.map f).pullR (A.nG.cut U) := by
  rw [pull_eq, pull_eq, AddFun.cut_comap, nG_tens, AddFun.cut_top]
  rfl

end OAI.NumberTheory.BSD.C10.Query

namespace OAI.NumberTheory.BSD.C10.Query

public theorem rightComm_tens {C : Stage} [C.Tensor] {X Y Z : C.Obj}
    (u : X.Cut) (v : Y.Cut) (w : Z.Cut) :
    (X.rightComm Y Z).hom.map ((u ⊗ₛ v) ⊗ₛ w) = (u ⊗ₛ w) ⊗ₛ v := by
  rw [rightComm_hom, Hom.comp_map, Hom.comp_map, map_assoc_tens, Hom.map_tens,
    Hom.id_map, map_braid_tens, map_assoc_symm_tens]

open C09
variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G} {ι : Type}

theorem whisker_sec {B : A.Bundle} (s : Spokes T B ι)
    (Q : A.Bundle) (w : ℝ) (p : ι → Profile G) (U : B.Cut) :
    (s.whisker Q).sec w p (U ⊗ₛ ⊤) =
      (B.fiber.rightComm _ _).hom.map (s.sec w p U ⊗ₛ ⊤) := by
  let R := rectOfIso (B.fiber.rightComm (T.tape w).fiber Q.fiber).symm
  have hr (v) : R.left v = (B.fiber.rightComm _ _).hom.map (v ⊗ₛ ⊤) := by
    rw [show R.left v = _ from rectOfIso_left _ _, Iso.symm_symm]
  have h (u : B.Cut) (v : (T.tape w).Cut) :
      R.left (u ⊗ₛ v) = (u ⊗ₛ ⊤) ⊗ₛ v := (hr _).trans (rightComm_tens ..)
  rw [← hr]
  simp only [Spokes.sec, Spokes.diag, Cut.cross, Spokes.whisker_arm, map_inf, Rect.left_iInf,
    map_sup, h, Cut.top_tens_top]

theorem web_sec [ArenaAPI] [T.Sound] [Finite ι] (a : Arena T ι)
    (Q : A.Bundle) (w : ℝ) (p : ι → Profile G) (P : PGraph G ι)
    {X : A.G.Obj} (f : X ⟶ₒ a.X.fiber ⊗ₒ (T.tape w).fiber)
    (h : f.range = (a.snoc w).sec (P.aug (star p))) :
    a.web Q w p (a.sec P ⊗ₛ ⊤) = (shuffle f Q.fiber).range := by
  rw [Arena.web_eq, whisker_sec, Arena.spokes_sec, shuffle,
    Hom.range_comp, Hom.range_tens, h, Hom.range_id]
  rfl

end OAI.NumberTheory.BSD.C10.Query

namespace OAI.NumberTheory.BSD.C10.Query

open C09

section

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
  {ι κ : Type} [Finite ι] [Finite κ]

theorem sec_pair_single (a : Arena T ι) (b : Arena T κ) {w : ℝ}
    (e : Unit ≃ κ) (g : (b.pull e).Iso (.single T w))
    (P : PGraph G (ι ⊕ κ)) :
    ((a.X.fiber.id) ⊗ₕ g.e.fiber.hom).map ((a.pair b).sec P) =
      (a.snoc w).sec (P.sub (Equiv.sumCongr (.refl ι) e)) := by
  let r : ((a.pair b).pull (Equiv.sumCongr (.refl ι) e)).Iso (a.snoc w) := {
    width := funext (Sum.rec (fun _ => rfl) (congrFun g.width))
    e := (AC.Bundle.Iso.refl a.X).tens g.e
    map_cyl := by
      rintro (i | i) U
      · change (a.X.fiber.id ⊗ₕ g.e.fiber.hom).map (a.cyl i (U _) ⊗ₛ ⊤) =
          (a.cyl i (U _) ⊗ₛ ⊤)
        rw [Hom.map_tens, Hom.id_map, Hom.map_top, Iso.range_hom]
      · change (a.X.fiber.id ⊗ₕ g.e.fiber.hom).map (⊤ ⊗ₛ (b.pull e).cyl i (U _)) =
          (⊤ ⊗ₛ U w)
        rw [Hom.map_tens, Hom.id_map]
        exact congrArg _ (g.map_cyl i U)
  }
  rw [← Arena.pull_sec _ (Equiv.sumCongr (.refl ι) e)]
  exact r.map_sec _

end

end OAI.NumberTheory.BSD.C10.Query

namespace OAI.NumberTheory.BSD.C10.Actual.Mask

open C09 Query

variable {G : PhaseGroup} {D : Deck G} (A : Actual D)
  (c : Cfg) (q : Shot.At c.A) (d : ℝ) (i : Ind)

def each : Unit ≃ (q.s.pack d).Node (spanN i) where
  toFun _ := q.s.node d (spanN i)
  invFun _ := ()
  left_inv _ := rfl
  right_inv x := (q.s.node_unique d (spanN i) x).symm

def w : ℝ := A.engine.a * d + waveCost i (q.waves i)

def p (G : PhaseGroup) (z : c.NodeAll (spanN i)) : Profile G :=
  (q.incoming c i z).profile G

def embedE (E : D.A.N.Obj) := A.embed c i ⊗ₕ E.id

variable [ArenaAPI] {d} (hd : 0 < d)

/-- Identify the detached cabin as the single tape. -/
def single (hd : 0 < d) :
    ((A.player.outArena (q.s.pack d) i).pull (each c q d i)).Iso
      (.single A.player.T (w A c q d i)) :=
  Arena.iso _ _ (funext fun _ => by
    change (q.s.pack d).width A.player.N.a i _ = _
    rw [← (q.face c d).widthAll_detached, q.detached, q.width_node c hd]
    rfl)

def wire (hd : 0 < d) :
    D.A.nG.obj (A.secFin (q.add c d) i) ⟶ₒ
      D.A.nG.obj (A.player.secCabin c i) ⊗ₒ (A.player.T.tape (w A c q d i)).fiber :=
  Obj.id _ ⊗ₕ (single A c q i hd).e.fiber.hom ∘ₒ
    D.A.nG.map (A.player.face (q.face c d) i).hom ∘ₒ
    D.A.nG.map (A.embed (q.add c d) i)

def grab (hd : 0 < d) (x : Portion) :=
  D.A.nG.map (A.take (q.s.exit d x) i) ∘ₒ (single A c q i hd).e.fiber.symm.hom

variable [A.Full]

theorem wire_injective : Injective (wire A c q i hd) :=
  (Hom.tens_injective injective_id (single A c q i hd).e.fiber.injective).comp
    ((D.A.nG.map_injective (A.player.face (q.face c d) i).injective).comp
      (D.A.nG.map_injective (A.embed_injective ..)))

theorem wire_sq (x : Portion) :
    D.A.nG.map (A.embed c i) ⊗ₕ Obj.id _ ∘ₒ
      D.A.nG.map ((A.engine.exit (q.face c d) (q.s.exit d x)).fin i) =
    Obj.id _ ⊗ₕ grab A c q i hd x ∘ₒ wire A c q i hd := by
  have h := congrArg D.A.nG.map (A.embed_exit (q.face c d) (q.s.exit d x) i)
  simp only [AddFun.map_comp, D.A.nG_map_tens, AddFun.map_id] at h
  refine h.trans ?_
  rw [wire, Hom.tens_comp_tens_assoc, Hom.id_comp, grab, Hom.assoc]
  simp

theorem ker_grab (x : Portion) :
    (grab A c q i hd x).ker = A.player.M.mask (w A c q d i) x := by
  rw [grab, Hom.ker_comp, Iso.symm_hom_comap_eq, A.ker_take, Player.curtains,
    ← (each c q d i).surjective.iSup_comp, iSup_unique]
  exact (single A c q i hd).map_cyl () (fun w => A.player.M.mask w x)

theorem wire_range :
    (wire A c q i hd).range =
      ((A.player.secArena c i).snoc (w A c q d i)).sec
        (((c.graph A.player.N.a i).profile G).aug (star (p c q i G))) := by
  have hs : ((q.face c d).nodePartition _).equiv ∘
        Equiv.sumCongr (.refl _) (each c q d i) = q.nodeEquiv c d _ := by
    funext z
    cases z <;> rfl
  have h :=
    A.player.splice_stamp ((q.face c d).nodePartition _)
      ((q.face c d).widthAll_nodeAll A.player.N.a i) ((q.face c d).widthAll_detached _ _)
      ((q.add c d).graph A.player.N.a i)
  rw [Iso.cut_eq_map, AddFun.mapIso_hom] at h
  rw [wire, Hom.range_comp, Hom.range_comp, A.range_embed, Player.face, h]
  refine (sec_pair_single (A.player.secArena c i) _ _ (single A c q i hd) _).trans ?_
  rw [← Edges.profile_sub, Edges.sub_sub, hs, Shot.At.graph_nodeEquiv, Edges.profile_aug]
  simp only [Pi.star_apply, WaveSum.profile_star]
  rfl

def target {E : D.A.N.Obj} (U : (A.secFin c i ⊗ₒ E).Cut) :
    ((A.player.secArena c i).X ⊗ᵦ D.A.nb E).Cut :=
  D.A.nG.cut ((embedE A c i E).map U)

variable {E : D.A.N.Obj}

omit [ArenaAPI] [A.Full] in
theorem target_clear (U : (A.secFin c i ⊗ₒ E).Cut) :
    ((A.player.secArena c i).X ⊗ᵦ D.A.nb E).Clear (target A c i U) :=
  D.A.clear_nG_cut ((embedE A c i E).map U)

omit [ArenaAPI] in
theorem target_top :
    target A c i (E := E) ⊤ = A.player.secStamp c i ⊗ₛ ⊤ := by
  rw [target, Hom.map_top, AddFun.cut_range, embedE, D.A.nG_map_tens, AddFun.map_id,
    Hom.range_tens, Hom.range_id, A.range_embed]
  rfl

theorem wire_pull (U : (A.secFin c i ⊗ₒ E).Cut) (x : Portion) :
    (shuffle (wire A c q i hd) (D.A.nG.obj E)).comap
        ((target A c i U).cross (A.player.M.mask (w A c q d i) x)) =
      D.A.nG.cut (A.engine.pullFin (q.face c d) (q.s.exit d x) i U) := by
  rw [target, AddFun.cut_map, embedE, D.A.nG_map_tens, AddFun.map_id, ← ker_grab A c q i hd]
  exact (pull_cross _ _ _ (D.A.nG.map_injective (A.embed_injective ..)) _
    (wire_sq A c q i hd x) _).trans (nG_pull ..).symm

theorem wire_tags (P : Tags (A.secFin c i ⊗ₒ E).Cut) :
    (shuffle (wire A c q i hd) (D.A.nG.obj E)).comap
      ((P.on (target A c i)).inf (fun x C => C.cross (A.player.M.mask (w A c q d i) x))) =
    D.A.nG.cut (A.engine.maskFin c q d i P) := by
  rw [← Tags.meet_eq_inf, Tags.meet_on, Tags.map_meet _ (Hom.comap_top _) (Hom.comap_inf _),
    Engine.maskFin, Tags.map_meet _ (AddFun.cut_top ..) (AddFun.cut_inf _)]
  exact congrArg P.meet (funext fun x => funext fun U => wire_pull A c q i hd U x)

include hd in
theorem len_mask (P : Tags (A.secFin c i ⊗ₒ E).Cut) :
    len (A.engine.maskFin c q d i P) =
      len ((A.player.secArena c i).web (D.A.nb E) (w A c q d i) (p c q i G)
          (target A c i ⊤) ⊓
        (P.on (target A c i)).inf (fun x C => C.cross (A.player.M.mask (w A c q d i) x))) := by
  have h := web_sec (A.player.secArena c i) (D.A.nb E) _ _ _ _ (wire_range A c q i hd)
  rw [← D.A.nG.len_cut, ← wire_tags A c q i hd,
    ← Hom.len_map_of_injective (shuffle_injective (wire_injective A c q i hd) _),
    Hom.map_comap, target_top, Player.secStamp, Player.stamp, h]
  rfl

theorem via_embed (M : ℝ) :
    (((A.mold c i (q.waves i) M).cyl E).via (embedE A c i E)).cut =
      (A.player.secArena c i).target (D.A.nb E) (p c q i G) (target A c i ⊤) := by
  rw [Mold.via_cut, Mold.cyl_cut, mold_cut, A.impose_eq, Arena.target, target,
    Hom.map_top, AddFun.cut_range, ← Hom.map_comap, embedE,
    D.A.nG_map_tens, AddFun.map_id, Hom.comap_tens_top_of_flat _ _ (TensorFlat.flat _)]
  rfl

end OAI.NumberTheory.BSD.C10.Actual.Mask

namespace OAI.NumberTheory.BSD.C10.Actual

open C09 Mask
open scoped NNReal

variable {G : PhaseGroup} {D : Deck G} [ArenaAPI] (A : Actual D) [A.Full]
  (c : Cfg) (q : Shot.At c.A) {d : ℝ}

public theorem len_maskFin (hd : 0 < d) (i : Ind) (M : ℝ)
    {E : D.A.N.Obj} {P : Tags (A.secFin c i ⊗ₒ E).Cut} (hp : P.Apart) :
    len (A.engine.maskFin c q d i P) =
      ((A.mold c i (q.waves i) M).cyl E).W (A.engine.a * d - M) P.penalty := by
  have hi : Injective (embedE A c i E) :=
    Hom.tens_injective (A.embed_injective ..) injective_id
  rw [len_mask A c q i hd, ← Mold.W_via_push _ hi, Mold.W, via_embed, Penalty.push_push,
    Mold.via_shift, Mold.cyl_shift, mold_shift,
    show waveCost i (q.waves i) + M + (A.engine.a * d - M) = w A c q d i by unfold w; ring]
  rw [A.player.pressure (A.player.secArena c i) _ _ (p c q i G) _ _
      (D.A.nb_neutral _) (fun _ => A.player.regular _)
      (target_clear A c i _) _ (hp.on _), Tags.penalty_on]
  · rfl
  intro x hx
  obtain ⟨y, -, rfl⟩ := (Tags.mem_on ..).mp hx
  exact target_clear A c i _

public theorem len_projectFin_inf (hd : 0 < d)
    (i : Ind) {E : D.A.N.Obj} (P : Penalty (A.secFin c i ⊗ₒ E).Cut)
    (l : ℝ≥0) (M : ℝ) (U : (A.secFin c i ⊗ₒ E).Cut) :
    let W := ((A.mold c i (q.waves i) M).cyl E).W (A.engine.a * d - M)
    len (A.engine.projectFin c q d i P l ⊓ U.incR _) =
      W (Penalty.one l U + P) - W (Penalty.one l ⊥ + P) :=
  Query.len_project_inf (fun x => A.engine.pullFin (q.face c d) (q.s.exit d x) i) _
    (fun _ => A.len_maskFin c q hd i M) l
    (A.engine.exitRFin (q.face c d) (q.s.exit d (.front l)) i E)
    (Cut.incR _) (by simp [Cut.incR]) (fun _ => rfl) P U

end OAI.NumberTheory.BSD.C10.Actual
