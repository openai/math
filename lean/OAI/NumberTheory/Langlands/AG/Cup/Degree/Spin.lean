module

public import OAI.NumberTheory.Langlands.AG.Cup.Degree.Sweep
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.Cup.Use
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.Cup.Slim
import OAI.NumberTheory.Langlands.AG.GD.Action.ActionTuple
import OAI.NumberTheory.Langlands.AG.PQPProper.Proper
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# The image of an equivariant pencil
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

private abbrev fiberAction (G : GD O) (T : Space k) :
    G.Action (prod.fst (Y := T)) :=
  (Action.trivial G).rightConst T

private lemma pairStage [ChartedAPI k] (ho : Charted O) {T : Space k}
    (ht : Charted T) (hp : PQPProper (toPt T))
    (hx : Stage G H f) (q : X ⟶ T) (e : H.src ≫ q = H.tgt ≫ q) :
    Stage G (fiberAction G T).gd prod.fst ∧
    Stage (fiberAction G T).gd H (prod.lift f q) := by
  have pr := hp.base (prod.isPullback O T).flip
  obtain ⟨F,c⟩ := hx.cart
  refine ⟨⟨ho.prod ht,pr,_,Cart.action _⟩,hx.charted,
    .of_comp hx.charted (ho.prod ht) ho hx.proper pr.separated,?_⟩
  let u : Map H (fiberAction G T).gd (prod.lift f q) :=
    { arr := pb.lift F.arr (H.src ≫ prod.lift f q) (Space.hom_ext fun _ => F.src)
      src _ := rfl
      tgt a := Prod.ext (F.tgt _) (congrArg (·.app a) e)
      comp _ _ _ := Subtype.ext (Prod.ext (F.comp ..) (congrArg (prod.lift f q).app (H.src_comp ..))) }
  exact ⟨u,Cart.of_trans (F' := (fiberAction G T).map) c (Cart.action _)⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
local notation "P" => Space.perfection p (ProjLine (pt k))

variable [ChartDimAPI k] [Grass.API]

private lemma geo [AmpleAPI] : Charted P ∧ PQPProper (toPt P) := by
  have h : ProjMap (ProjLine.π (pt k)) := Grass.projMap (by intro A x; rw [QC.free_obj]; infer_instance) 1
  have t := (PerfectQP.pt p (k := k)).charted
  have := t.isPerfect p
  exact ⟨h.charted p (Charted.of_iso (asIso (perfection.proj p _)) t),
    (h.pqpProper p).comp (.of_isIso (perfection.proj p _))⟩

variable {p}

lemma image [AmpleAPI] (ho : Charted O) (ha : G.Airy)
    (hx : Stage G H f) (hd : DimLE X d)
    (q : X ⟶ P) (e : H.src ≫ q = H.tgt ≫ q) :
    ∃ (Z : Space k) (I : GD Z) (i : Z ⟶ O) (r : Z ⟶ P) (a : X ⟶ Z),
      Stage G I i ∧ DimLE Z d ∧ I.src ≫ r = I.tgt ≫ r ∧
      ClosedImm (prod.lift i r) ∧ PQPProper a ∧ Function.Surjective (ptMap a) ∧
      a ≫ i = f ∧ a ≫ r = q := by
  obtain ⟨st,sp⟩ := pairStage ho (geo p).1 (geo p).2 hx q e
  obtain ⟨Z,m,t,em,a,ea⟩ := sp.thin_image st.charted hd
  have sz := stage_restrict t.charted st.charted (ha.action _) t.closed t.stable
  refine ⟨Z,_,_,m ≫ prod.snd,a,sz.comp st,t.dim,?_,t.closed,
    proper_of_factor sp.proper t.closed.mono ea,?_,by rw [← Category.assoc,ea];rfl,
    by rw [← Category.assoc,ea];rfl⟩
  · obtain ⟨F,_⟩ := sz.cart
    ext A b
    simp only [comp_app,← F.src,← F.tgt]
    rfl
  · intro z
    rw [← ea] at em
    obtain ⟨x,ex⟩ := em.le (Set.mem_range_self z)
    exact ⟨x,t.closed.pt.injective (by rwa [ptMap_comp] at ex)⟩

lemma fiber (ha : G.Airy) (hx : Stage G H f)
    (q : X ⟶ P) (e : H.src ≫ q = H.tgt ≫ q)
    (hc : ClosedImm (prod.lift f q)) (i : Fin 2)
    (hy : Charted Y) (hd : DimLE Y d) (g : Y ⟶ X)
    (h : (coord q i).zeroSet ⊆ Set.range (ptMap g)) :
    ∃ (Z : Space k) (j : Z ⟶ X), Fiber G d f (coord q i) j := by
  have c := (coord q i).isClosed_zeroSet
    (((ProjLine.O1 _).isLine.pull _).isBundle)
  have s : H.Stable (coord q i).zeroSet := by
    rw [coord, QC.Sec.zeroSet_pull]
    intro a
    simp only [Set.mem_preimage,← ptMap_comp,← Category.assoc,e]
  obtain ⟨_,cf⟩ := hx.cart
  have z := stage_red hx.charted (cf.airy ha) c s
  let j := (X.red (coord q i).zeroSet).ι
  have hj := hx.charted.red_closed c
  refine ⟨_,j,hj,range_red _,z.charted,
    ((Slim.range hy hx.charted hd g).subset h).dim_red hx.charted c,
    ?_, (z.comp hx).stable⟩
  obtain ⟨b,eb⟩ := coord_const q i j z.charted (range_red _).le
  let t := prod.lift (𝟙 O) (toPt O ≫ b)
  have : Mono t := ⟨fun _ _ eq => congrArg (· ≫ Space.prod.fst) eq⟩
  refine ClosedImm.of_comp ?_ (.of_mono t)
  have w : (j ≫ f) ≫ t = j ≫ prod.lift f q := prod.hom_ext rfl eb.symm
  rw [w]
  exact hj.comp hc

end Degree
end Cup
end OAI.NumberTheory.Langlands.AG
