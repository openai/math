module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Targets
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.Durable
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Spark

/-! Local verification of resolution properties. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space QIdeal HTheory

variable {K : Type} [Field K] {Y Z : Over (spec K)} {d : ℕ}

structure Bravo (S : Scene Y) (s : Stamp S.B.left) : Prop where
  spark : Spark S.B.hom s.ideal
  durable : S.Durable

structure Badge (S : Scene Y) (d : ℕ) (s : Stamp S.B.left) : Prop extends Bravo S s where
  trunk : S.X.left.Pt →
    ∃ q, IsPullback q S.p.left (proj K d).hom S.X.hom ∧
      Pic.pull S.j.left s.L.cls = Pic.pull q (projO K d)

structure Bond (S : Scene Y) (d : ℕ) (s : Stamp S.B.left) : Prop extends Bravo S s where
  pb : IsPB d S.p (Pic.pull S.j.left s.L.cls)

variable {S : Scene Y} {s : Stamp S.B.left}

lemma bond [Entree] (r : Representable S.B.hom)
    (h : ∀ y, ∃ (Z : Over (spec K)) (f : Z ⟶ Y) (T : Scene Z) (c : Cart S T f),
      OpenImm f.left ∧ y ∈ Set.range (ptMap f.left) ∧ Badge T d (s.pull c.b.left)) :
    Bond S d s := by
  refine ⟨⟨Spark.of_local r fun x => ?_,durable_local fun y => ?_⟩,fun x => ?_⟩
  · obtain ⟨Z,f,T,c,o,k,b⟩ := h (ptMap S.π.left x)
    refine ⟨_,c.b.left,o.base c.total,?_,?_⟩
    · rw [c.total.flip.range_ptMap]
      exact k
    · rw [Over.w]; exact b.spark
  · obtain ⟨Z,f,T,c,o,k,b⟩ := h y
    exact ⟨Z,f,T,o,k,⟨c⟩,b.durable⟩
  · obtain ⟨Z,f,T,c,o,k,b⟩ := h (ptMap S.i.left x)
    have g : x ∈ Set.range (ptMap c.x.left) := by rw [c.center.flip.range_ptMap]; exact k
    obtain ⟨q,p,l⟩ := b.trunk g.choose
    refine ⟨_,_,_,_,_,q,o.base c.center,g,c.ep.flip,by rwa [Over.w],?_⟩
    change Pic.pull (c.e.left ≫ S.j.left) s.L.cls = _
    rw [← c.ej.w]
    exact l

lemma Bond.smooth [Grass.API] (b : Bond S d s) (r : Representable S.p.left) :
    Smooth S.p.left := by
  apply Locally.of_local r
  intro x
  obtain ⟨U,V,i,p,j,q,o,k,a,g,_⟩ := b.pb (ptMap S.p.left x)
  refine ⟨_,i,o.base a.flip,?_,?_⟩
  · rw [a.range_ptMap]; exact k
  · rw [a.w]
    exact ((Model.p_smooth K d).base g).comp o.etale.smooth

lemma Durable.transfer [QcSepScheme Y.left] (h : S.Durable) : Transfer S.i S.π S.j S.p :=
  fun a => Cx.Edge.Map.transfer (u:=S.map (tail a)) (h.pass _)

lemma badge_model [Entree] [CartierAPI] [Grass.API] {f : Y ⟶ Over.mk (Model.base K d)}
    (c : Cart (Model.scene K d) S f)
    (a : Smooth f.left) (e : s.ideal = (Model.stamp K d).ideal.pull c.b.left) :
    Badge S d s := by
  have k : Spark S.B.hom s.ideal := by
    rw [e,← Over.w c.b]
    exact (Model.spark K d).pull (a.base c.total)
  have u : s.L.cls = ((Model.stamp K d).pull c.b.left).L.cls :=
    (QC.Line.cls_eq (k.regular.iso (t:=(Model.stamp K d).pull c.b.left) e.symm)).symm
  refine ⟨⟨k,(Model.printed K d).smooth c a⟩,fun _ => ⟨c.e.left,?_,?_⟩⟩
  · rw [← Over.w c.x]
    exact c.ep.flip
  · rw [u]
    change Pic.pull (S.j.left ≫ c.b.left) (Model.stamp K d).L.cls = _
    rw [c.ej.w]
    rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene
