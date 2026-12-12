import OAI.Geometry.Skein.BallGerm.LabeledBalls

/-!
Pullback and replacement of local diagrams preserve marked points under changes of charts.
-/

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

structure PointedManifold where
  n : ℕ
  P : OpenManifold n
  base : P.X

variable {k m n : ℕ}

structure SmoothProbe (d : PointedManifold) (A : OpenManifold k) where
  f : d.P.X → A.X
  smoothAt : SmoothAt d.P A f d.base

namespace SmoothProbe
variable {d : PointedManifold} {A : OpenManifold k} {B : OpenManifold m} {C : OpenManifold n}

abbrev imagePoint (x : SmoothProbe d A) := x.f d.base

abbrev pullbackAt (x : SmoothProbe d A) (a : Field A) := gaugePull d.P x.f 1 a d.base

abbrev via (x : SmoothProbe d A) {f : A.X → B.X} (h : SmoothAt A B f x.imagePoint) :
    SmoothProbe d B := ⟨f ∘ x.f, h.comp x.smoothAt⟩

abbrev localDiffeoAt (d : PointedManifold) : SmoothProbe d d.P := ⟨id, smoothAt_id⟩

abbrev self (A : OpenManifold k) (x : A.X) : SmoothProbe ⟨k, A, x⟩ A := localDiffeoAt _

abbrev fixed (d : PointedManifold) (A : OpenManifold k) (a : A.X) : SmoothProbe d A :=
  ⟨fun _ => a, smoothAt_const a⟩

abbrev pair (x : SmoothProbe d A) (y : SmoothProbe d B) : SmoothProbe d (A.prod B) :=
  ⟨fun z => (x.f z, y.f z), x.smoothAt.pair y.smoothAt⟩

abbrev fst (x : SmoothProbe d (A.prod B)) : SmoothProbe d A := x.via smoothAt_fst

abbrev snd (x : SmoothProbe d (A.prod B)) : SmoothProbe d B := x.via smoothAt_snd

lemma self_framePhase (a : Field A) (x : A.X) : (self A x).pullbackAt a = a x :=
  congrFun (gaugePull_id _) _

variable (x : SmoothProbe d A)

lemma tendsto_base : Tendsto x.f (𝓝 d.base) (𝓝 x.imagePoint) := x.smoothAt.continuous

lemma germ (y : SmoothProbe d A) (e : x.f =ᶠ[𝓝 d.base] y.f) (a : Field A) :
    x.pullbackAt a = y.pullbackAt a := gaugePull_germ a e rfl

lemma change {a b : Field A} (e : a x.imagePoint = b x.imagePoint) :
    x.pullbackAt a = x.pullbackAt b :=
  gaugePull_mono e

variable {f : A.X → B.X}

lemma pullbackAt_comp (hf : SmoothAt A B f x.imagePoint) (b : Field B) :
    x.pullbackAt (gaugePull A f 1 b) = (x.via hf).pullbackAt b := by
  rw [pullbackAt, gaugePull_comp x.smoothAt hf, mul_one]
  rfl

variable {a : Field A} {b : Field B}

/-- Going down a chart. -/
lemma read_eq (hf : SmoothAt A B f x.imagePoint)
    (e : gaugePull A f 1 b x.imagePoint = a x.imagePoint) :
    (x.via hf).pullbackAt b = x.pullbackAt a :=
  (x.pullbackAt_comp hf b).symm.trans (x.change e)

/-- Going between charts. -/
lemma across {g : A.X → C.X} {c : Field C}
    (hf : SmoothAt A B f x.imagePoint) (hg : SmoothAt A C g x.imagePoint)
    (e : gaugePull A f 1 b x.imagePoint = gaugePull A g 1 c x.imagePoint) :
    (x.via hf).pullbackAt b = (x.via hg).pullbackAt c :=
  (x.read_eq hf e).trans (x.pullbackAt_comp hg c)

lemma recover (hf : LocalDiffeoAt d.P A x.f d.base) {c : Field A}
    (e : x.pullbackAt a = x.pullbackAt c) : a x.imagePoint = c x.imagePoint :=
  (gaugePull_cancel hf.bij.2).mp e

lemma lift (y : SmoothProbe d B) {z} (hf : LocalDiffeoAt A B f z) (e : f z = y.imagePoint) :
    ∃ x : SmoothProbe d A, x.imagePoint = z ∧ f ∘ x.f =ᶠ[𝓝 d.base] y.f := by
  have hsmooth : SmoothAt B A hf.inv y.imagePoint := e ▸ hf.localDiffeoAt_inv.smoothAt
  have germ : f ∘ hf.inv =ᶠ[𝓝 y.imagePoint] id := e ▸ hf.right
  refine ⟨y.via hsmooth, ?_, y.tendsto_base.eventually germ⟩
  show hf.inv y.imagePoint = z
  rw [← e]
  exact hf.left.eq_of_nhds

end SmoothProbe

end

end OAI.Geometry.Skein.PrismEvaluation

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle
open BallGerm Skein

variable {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}

structure Overlay (f : U.X → W.X) (a₀ : Field U.toOpenManifold)
    (a : GermDiagram K U) (b c : GermDiagram K W) : Prop where
  before : gaugePull U.toOpenManifold f 1 b.field = a₀
  after : gaugePull U.toOpenManifold f 1 c.field = a.field
  marks : c.labeledGerms = a.labeledGerms.map (LabeledGerm.map _ f) ++ b.labeledGerms
  out : EqOn c.field b.field (range f)ᶜ

namespace Overlay

variable {f : U.X → W.X} {a₀ : Field U.toOpenManifold}
variable {a : GermDiagram K U} {b c : GermDiagram K W}

lemma changes (o : Overlay f a₀ a b c)
    (hf : ∀ x, LocalDiffeoAt U.toOpenManifold W.toOpenManifold f x)
    {y} (h : c.field y ≠ b.field y) :
    ∃ x, f x = y ∧ a.field x ≠ a₀ x := by
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    refine ⟨x, rfl, ?_⟩
    rw [← o.after, ← o.before, Ne, gaugePull_cancel (hf x).bij.2]
    exact h
  · exact (h (o.out hy)).elim

lemma nest (o : Overlay f a₀ a b c)
    (hf : ∀ x, LocalDiffeoAt U.toOpenManifold W.toOpenManifold f x)
    {g : V.X → U.X} {d₀ : Field V.toOpenManifold} {d : GermDiagram K V}
    (hg : ∀ x, SmoothAt V.toOpenManifold U.toOpenManifold g x)
    (s : Overlay g d₀ d ⟨a₀,[]⟩ a) :
    Overlay (f ∘ g) d₀ d b c where
  before := funext fun x => by
    let k := (SmoothProbe.self V.toOpenManifold x).via (hg x)
    calc
      _ = k.pullbackAt (gaugePull _ f 1 b.field) := (k.pullbackAt_comp (hf _).smoothAt b.field).symm
      _ = k.pullbackAt a₀ := by rw [o.before]
      _ = _ := congrFun s.before x
  after := funext fun x => by
    let k := (SmoothProbe.self V.toOpenManifold x).via (hg x)
    calc
      _ = k.pullbackAt (gaugePull _ f 1 c.field) := (k.pullbackAt_comp (hf _).smoothAt c.field).symm
      _ = k.pullbackAt a.field := by rw [o.after]
      _ = _ := congrFun s.after x
  marks := by
    rw [o.marks, s.marks, LabeledGerm.map_comp]
    simp
  out := by
    intro y hy
    by_contra h
    obtain ⟨x, rfl, hx⟩ := o.changes hf h
    exact hx (s.out (fun ⟨v, e⟩ => hy ⟨v, congrArg _ e⟩))

private lemma germ_mark {i : LabeledGerm K U} {w} (h : i.Fits w)
    {g : U.X → W.X} (e : f =ᶠ[𝓝 i.center] g) :
    LabeledGerm.map W f i = LabeledGerm.map W g i := by
  obtain ⟨c, hc, p, -⟩ := h
  refine LabeledGerm.ext ?_ rfl
  show ChartGerm.map f i.chartGerm = ChartGerm.map g i.chartGerm
  rw [← hc]
  have eq : c 0 = i.center := congrArg ChartGerm.center hc
  have l : LocalDiffeoAt (TangleCategory.Euclidean 4) U.toOpenManifold c 0 := p.regular
  exact (ChartGerm.mk_eq (c := f ∘ c) (d := g ∘ c)).mpr
    ((show Tendsto c (𝓝 0) (𝓝 i.center) from eq ▸ l.continuous).eventually e)

lemma switch (o : Overlay f a₀ a b c)
    (hf : ∀ x, LocalDiffeoAt U.toOpenManifold W.toOpenManifold f x)
    {h L} (ha : Admissible h L a)
    {g : U.X → W.X} (hg : Injective g)
    (before : gaugePull U.toOpenManifold g 1 b.field = a₀)
    (germ : ∀ x, a.field x ≠ a₀ x ∨ x ∈ a.centers → f =ᶠ[𝓝 x] g) :
    Overlay g a₀ a b c where
  before := before
  after := funext fun x => by
    by_cases k : a.field x = a₀ x
    · rw [k, ← before]
      apply gaugePull_mono
      by_contra h
      obtain ⟨z, e, hz⟩ := o.changes hf h
      obtain rfl := hg ((germ z (.inl hz)).self_of_nhds.symm.trans e)
      exact hz k
    · rw [← o.after]
      exact gaugePull_germ c.field (germ x (.inl k)).symm rfl
  marks := by
    have p : a.labeledGerms.map (LabeledGerm.map W f) = a.labeledGerms.map (LabeledGerm.map W g) :=
      List.map_congr_left (fun i hi =>
        germ_mark (ha.fits i hi) (germ i.center (.inr ⟨i, hi, rfl⟩)))
    rw [o.marks, p]
  out := by
    intro y hy
    by_contra h
    obtain ⟨z, rfl, hz⟩ := o.changes hf h
    exact hy ⟨z, (germ z (.inl hz)).self_of_nhds.symm⟩

private lemma mark_inj {g : V.X → W.X} (hg : Injective g) :
    Injective (LabeledGerm.map (K := K) (U := V) W g) := by
  intro i j e
  obtain ⟨u, hu⟩ := ChartGerm.surj i.chartGerm
  obtain ⟨v, hv⟩ := ChartGerm.surj j.chartGerm
  have p : ChartGerm.map g i.chartGerm = ChartGerm.map g j.chartGerm :=
    congrArg LabeledGerm.chartGerm e
  rw [← hu, ← hv] at p
  have k : g ∘ u =ᶠ[𝓝 0] g ∘ v := ChartGerm.mk_eq.mp p
  have q := congrArg LabeledGerm.label e
  refine LabeledGerm.ext ?_ q
  rw [← hu, ← hv, ChartGerm.mk_eq]
  exact k.mono fun _ h => hg h

/-- Transfer to coordinates in target. -/
lemma pull {g : V.X → W.X} {f : U.X → V.X}
    (o : Overlay (g ∘ f) a₀ a b c)
    (hg : ∀ x, SmoothAt V.toOpenManifold W.toOpenManifold g x)
    (gi : Injective g) (hf : ∀ x, SmoothAt U.toOpenManifold V.toOpenManifold f x)
    {b' c' : GermDiagram K V}
    (hb : Placed g 1 [] [] b' b)
    (hc : Placed g 1 [] [] c' c) :
    Overlay f a₀ a b' c' where
  before := funext fun x => by
    let k := (SmoothProbe.self U.toOpenManifold x).via (hf x)
    rw [← hb.field]
    exact (k.pullbackAt_comp (hg _) b.field).trans (congrFun o.before x)
  after := funext fun x => by
    let k := (SmoothProbe.self U.toOpenManifold x).via (hf x)
    rw [← hc.field]
    exact (k.pullbackAt_comp (hg _) c.field).trans (congrFun o.after x)
  marks := by
    apply (mark_inj gi).list_map
    have p := o.marks
    rw [hc.labeledGerms, hb.labeledGerms, LabeledGerm.map_comp] at p
    simpa using p
  out := by
    rw [← hb.field, ← hc.field]
    intro y hy
    apply gaugePull_mono
    exact o.out (fun ⟨x, e⟩ => hy ⟨x, gi e⟩)

end Overlay

end

end OAI.Geometry.Skein.PrismEvaluation
