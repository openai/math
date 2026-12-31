module

public import OAI.NumberTheory.Langlands.AG.Cup.Degree.Anchor
public import OAI.NumberTheory.Langlands.AG.Cup.Degree.Spin
public import OAI.NumberTheory.Langlands.AG.CarrierAPI

import OAI.NumberTheory.Langlands.AG.Pullback
import OAI.NumberTheory.Langlands.AG.ECy.CapGraph
import OAI.NumberTheory.Langlands.AG.ECy.Cap
import OAI.NumberTheory.Langlands.AG.Cup.Slim
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Transfer through the pencil image and extension of mass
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

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] {μ : Degree G d}
variable [CarrierAPI k] [CycleAPI k] [FlatAPI k] [TotalChowAPI k]
  [ChartDimAPI k] [ECyAPI k]

/-- `Y` carries the cut; `W` is the closed fiber in the pencil image `Z`.
Compare masses by working in the pullback of `W`, which carries the
same cut and maps into both `Y` and `W`. -/
private lemma transfer (h : μ.Valid)
    (hx : Charted X) {j : Y ⟶ X} (hj : ClosedImm j)
    {I : GD Y} (hy : Stage G I (j ≫ f)) (dy : DimLE Y d)
    (hz : Charted Z) {i : Z ⟶ O} {a : X ⟶ Z}
    (ha : PQPProper a) (e : a ≫ i = f)
    {L : QC Z} (l : L.IsLine) (s : L.Sec)
    {W : Space k} {r : W ⟶ Z} (hr : Fiber G d i s r)
    (sub : (s.pull a).zeroSet ⊆ Set.range (ptMap j)) (z : ECy X (d+1)) :
    μ.broad.mass (j ≫ f) (ECy.cap (eulerAt (s.pull a) j) d z) =
      μ.mass (r ≫ i) (ECy.cap (eulerAt s r) d (ECy.push a z)) := by
  let v := pb.fst r a
  let g := pb.snd r a
  have p : IsPullback v g r a := pb.isPullback r a
  have t := hr.thin
  have hb := t.charted.pb hx hz r a
  have cg := ChartedAPI.closed_base hr.closed p
  obtain ⟨b,eb⟩ := hj.exists_lift hb.reduced g (by
    rintro _ ⟨x,rfl⟩
    apply sub
    rw [QC.Sec.zeroSet_pull,← hr.range]
    exact ⟨ptMap v x, by rw [← ptMap_comp,p.w,ptMap_comp]⟩)
  have pj := PQPProper.of_closedImm hy.charted hx hj
  have cb : ClosedImm b := .of_comp (by rw [eb]; exact cg) pj.separated
  have bp := PQPProper.of_closedImm hb hy.charted cb
  have db := (Slim.of_dim dy _).dimLE hb hy.charted cb.immersion
  have pr := PQPProper.of_closedImm t.charted hz hr.closed
  have dg : (eulerAt s r).HasDegree (d+1-d) := by
    simpa using eulerAt_degree l s hr.closed.carries hr.range.ge
  rw [ECy.cap_push hz t.charted hx hb pr.rep t.dim db dg ha p]
  have ix : v ≫ r ≫ i = b ≫ j ≫ f := by
    rw [← Category.assoc, p.w,Category.assoc,e,← Category.assoc b,eb]
  rw [← h.broad_eq ⟨_,_,t,v,ix,ha.base p.flip⟩,← h.broad_push hy dy bp]
  congr 1
  have graph := (ECy.cap_graph hx hb (pr.base p).rep db (dg.base p) z)
  have carr := hr.closed.carries.base p
  have small : (s.pull a).zeroSet ⊆ ptMap a ⁻¹' Set.range (ptMap r) := by
    rw [hr.range,QC.Sec.zeroSet_pull]
  have post : ((eulerAt s r).base p).post b eb = eulerAt (s.pull a) j := by
    rw [eulerAt_base l s hr.closed.carries hr.range.ge p,
      eulerAt_post (l.pull a) _ carr small hj.carries sub]
  have pushed := graph.post hx hy.charted hb pj.rep bp eb
  rw [post] at pushed
  exact ECy.CapGraph.unique hx hy.charted pj.rep dy
    (ECy.cap_graph hx hy.charted pj.rep dy (by
      simpa using eulerAt_degree (l.pull a) _ hj.carries sub) z) pushed

variable [EulerOnAPI k] [Grass.API]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
local notation "P" => Space.perfection p (ProjLine (pt k))

variable {p}

private lemma viaFiber (h : μ.Valid)
    (hx : Charted X) {j : Y ⟶ X} (hj : ClosedImm j)
    {I : GD Y} (hy : Stage G I (j ≫ f)) (dy : DimLE Y d)
    {J : GD Z} {i : Z ⟶ O} (hz : Stage G J i)
    (q : Z ⟶ P) (eqn : J.src ≫ q = J.tgt ≫ q)
    (hc : ClosedImm (prod.lift i q))
    {a : X ⟶ Z} (ha : PQPProper a) (sur : Function.Surjective (ptMap a))
    (e : a ≫ i = f)
    (z : ECy X (d+1)) (b : Fin 2) (D : Stroke H)
    (hm : Match (coord (a ≫ q) b) D.s) (sub : D.zeros ⊆ Set.range (ptMap j)) :
    ∃ (W : Space k) (r : W ⟶ Z), Fiber G d i (coord q b) r ∧
      μ.broad.mass (j ≫ f) (ECy.cap (eulerAt D.s j) d z) =
        μ.mass (r ≫ i) (ECy.cap (eulerAt (coord q b) r) d (ECy.push a z)) := by
  change Match ((coord q b).pull a) D.s at hm
  have s := hm.zeros.le.trans sub
  obtain ⟨W,r,hr⟩ := fiber h.fresh.toAiry hz q eqn hc b hy.charted dy (j ≫ a) (by
    intro w hw
    obtain ⟨x,rfl⟩ := sur w
    obtain ⟨y,rfl⟩ := s (by rw [QC.Sec.zeroSet_pull]; exact hw)
    exact ⟨y,by rw [ptMap_comp]⟩)
  have l := (ProjLine.O1 _).isLine.pull (q ≫ perfection.proj p _)
  refine ⟨W,r,hr,?_⟩
  obtain ⟨u,eu⟩ := hm
  rw [← eu,eulerAt_iso (l.pull a) D.L.isLine _ hj.carries s u]
  exact transfer h hx hj hy dy hz.charted ha e l (coord q b) hr s z

variable (k p) in
include p in
lemma api [AmpleAPI] : DegreeBaseAPI k := by
  constructor
  intro O G d μ h
  refine ⟨μ.broad,h.broad_thin,fun hx hd hy _ => h.broad_push hx hd hy.proper,
    h.broad_nonneg,?_⟩
  intro X Y f j H I hx dx hi hy dy hj _ D E hD hE dis hL z
  obtain ⟨q,eqn,mD,mE⟩ := ratio p hx.charted ((hx.fresh h.fresh).arr hx.charted).1 D E hL dis
  obtain ⟨Z,J,i,r,a,hz,dz,er,hc,ha,sur,e,rfl⟩ :=
    image h.charted h.fresh.toAiry hx dx q eqn
  obtain ⟨_,_,u,eu⟩ := viaFiber h hx.charted hj (hy.comp hx) dy hz r er hc ha sur e z 0 D mD hD
  obtain ⟨_,_,v,ev⟩ := viaFiber h hx.charted hj (hy.comp hx) dy hz r er hc ha sur e z 1 E mE hE
  rw [eu,ev]
  exact h.pencil p hz dz (sur.irreducibleSpace (continuous_ptMap a)) r er hc u v _

end Degree
end Cup
end OAI.NumberTheory.Langlands.AG
