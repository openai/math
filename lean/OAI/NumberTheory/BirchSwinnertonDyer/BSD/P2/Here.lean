module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-!
# Local diagrams over support rings

Over a given support we can evaluate in the corresponding RawOver.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}

variable {G : Layout A P S r} {L : Plot R} {M : Support A R}

section
omit [PartialOrder P]

structure Layout.On (G : Layout A P S r) (s : Set A) (D : Twist A P S) : Prop where
  good : G.Good D
  span : D.live r ⊆ s

variable {s : Set A} {D : Twist A P S}

lemma Layout.On.enlarge (d : G.On s D) {t} (h : s ⊆ t) : G.On t D :=
  ⟨d.good, d.span.trans h⟩

lemma Layout.On.spot (d : G.On s D) :
    G.Fits spotBudget (fun _ => s) (fun _ => D) :=
  Layout.spot d.good d.span

lemma Layout.On.inc (d : G.On s D) {H} (h : G ≤ H) : H.On s D :=
  ⟨h.good d.good, d.span⟩

lemma Layout.on_base (G : Layout A P S r) (s) : G.On s (.base r) :=
  ⟨G.base, by simp⟩

lemma Layout.on_self (G : Layout A P S r) (hD : G.Good D) : G.On (D.live r) D :=
  ⟨hD, subset_rfl⟩

lemma Layout.Fits.on {ι : Type} {b : Budget ι} {Ω D}
    (h : G.Fits b Ω D) (i : ι) : G.On (Ω i) (D i) :=
  ⟨h.good i, h.span i⟩

end

/-- Twists at a specified support. -/
abbrev Layout.At (G : Layout A P S r) (s : Set A) :=
  {D // G.On s D}

namespace ScalarCore

variable (W : ScalarCore G L M) {D E F : Twist A P S} {s : Set A}

/-- Evaluate pointwise over a specified support. -/
@[instance_reducible]
def here (d : G.On s D) : RawOver (M s) :=
  RawOver.lift (W.raw d.good) (fun i j => M.mono d.span (W.over d.good i j))

lemma here_raw (d : G.On s D) : (W.here d).raw = W.raw d.good := rfl

def hereMap (d : G.On s D) (e : G.On s E) (h : D ≤ E) : W.here d ⟶ W.here e :=
  RawOver.liftHom (W.rawMap d.good e.good h) (W.rawMap_over _ _ _ d.span e.span)

variable (d : G.On s D) (e : G.On s E) (h : D ≤ E)

@[simp] lemma raw_hereMap :
    (W.hereMap d e h).raw = W.rawMap d.good e.good h := rfl

@[simp] lemma hereMap_id : W.hereMap d d le_rfl = 𝟙 _ := by
  apply Proj.Hom.raw_ext
  rw [Proj.Hom.raw_id, raw_hereMap]
  exact W.rawMap_id _

@[reassoc (attr := simp)]
lemma hereMap_comp (f : G.On s F) (k : E ≤ F) :
    W.hereMap d e h ≫ W.hereMap e f k =
      W.hereMap d f (h.trans k) := by
  apply Proj.Hom.raw_ext
  simp only [Proj.Hom.raw_comp, raw_hereMap]
  exact W.rawMap_comp ..

instance : IsSplitMono (W.hereMap d e h) := by
  let f := W.map d.spot e.spot (fun _ => h)
  obtain ⟨⟨g, hg⟩⟩ := IsSplitMono.exists_splitMono (f := f)
  refine ⟨⟨⟨RawOver.liftHom (g.raw ()) (g.over ()), ?_⟩⟩⟩
  apply Proj.Hom.raw_ext
  rw [Proj.Hom.raw_comp, Proj.Hom.raw_id, raw_hereMap, RawOver.raw_liftHom]
  exact congrArg (fun k => k.raw ()) hg

@[instance_reducible]
def localDiagram (s : Set A) : G.At s ⥤ RawOver (M s) where
  obj D := W.here D.property
  map f := W.hereMap _ _ (leOfHom f)
  map_id _ := W.hereMap_id _
  map_comp _ _ := (W.hereMap_comp ..).symm

instance {D E} (f : D ⟶ E) : IsSplitMono ((W.localDiagram s).map f) := by
  change IsSplitMono (W.hereMap _ _ _)
  infer_instance

namespace Eqv

variable {W} {V : ScalarCore G L M}

def hereApp (g : Eqv W V) (d : G.On s D) :
    W.here d ⟶ V.here d :=
  RawOver.liftHom (g.rawApp d.good) (g.rawApp_over _ d.span)

@[simp] lemma raw_hereApp (g : Eqv W V) :
    (g.hereApp d).raw = g.rawApp d.good := rfl

instance (g : Eqv W V) : IsIso (g.hereApp d) := by
  refine ⟨⟨g.symm.hereApp d, ?_, ?_⟩⟩
  · apply Proj.Hom.raw_ext
    rw [Proj.Hom.raw_comp, Proj.Hom.raw_id, raw_hereApp, raw_hereApp]
    exact IsIso.hom_inv_id _
  · apply Proj.Hom.raw_ext
    rw [Proj.Hom.raw_comp, Proj.Hom.raw_id, raw_hereApp, raw_hereApp]
    exact IsIso.inv_hom_id _

@[reassoc]
lemma hereApp_naturality (g : Eqv W V) :
    W.hereMap d e h ≫ g.hereApp e =
      g.hereApp d ≫ V.hereMap d e h := by
  apply Proj.Hom.raw_ext
  simp only [Proj.Hom.raw_comp, raw_hereMap, raw_hereApp]
  exact g.naturality ..

def localDiagramIso (g : Eqv W V) (s : Set A) : W.localDiagram s ≅ V.localDiagram s :=
  NatIso.ofComponents (fun _ => asIso (g.hereApp _)) (fun _ => g.hereApp_naturality ..)

end Eqv
end ScalarCore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
