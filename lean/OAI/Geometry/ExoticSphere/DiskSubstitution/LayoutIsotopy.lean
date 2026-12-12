import OAI.Geometry.ExoticSphere.DiskSubstitution.NestedSlots

/-!
Moving a disk layout preserves the induced evaluation.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching

namespace SlotDiagram
variable {J : Type} {p : J → Ends} {q : Ends} {c d : J → Inset} {w v : BarrelFrame}
variable (h : SlotDiagram p q c w) (k : SlotDiagram p q d v)

structure ColorContraction (f : Solid → Solid) : Prop where
  ct : ContinuousOn f h.exteriorSupport
  maps : MapsTo f h.exteriorSupport k.exteriorSupport
  surj : SurjOn f h.exteriorSupport k.exteriorSupport
  seals (s i) : f (q.endpoint s i) = q.endpoint s i
  maps_endpoints (j s i) : f ((c j).f ((p j).endpoint s i)) = (d j).f ((p j).endpoint s i)
  solid : ∀ (a : LocallyConstantColor h.exteriorSupport), ∀ x ∈ h.exteriorSupport, ∀ y ∈ h.exteriorSupport, f x = f y → a.color x = a.color y

lemma reduce_id (e : h.exteriorSupport = k.exteriorSupport)
    (u : ∀ j s i, (c j).f ((p j).endpoint s i) = (d j).f ((p j).endpoint s i)) :
    h.ColorContraction k id :=
  ⟨continuousOn_id,by rw [e]; exact mapsTo_id _,
    by rw [e]; exact surjOn_id _, fun _ _ => rfl,u,
    fun a _ _ _ _ r => congrArg a.color r⟩

namespace ColorContraction

variable {h k} {f : Solid → Solid} (m : h.ColorContraction k f)
variable {I : J → Type} {b : ∀ j, Disk.Matching.Coloring (I j)}

def pull (m : h.ColorContraction k f) (a : (k.palette b).color) : (h.palette b).color :=
  ⟨a.pull m.ct m.maps, a.spot, fun j s =>
    (a.lip j s).trans (List.ofFn_inj.mpr (funext fun i =>
      (congrArg a.color (m.maps_endpoints j s i).symm).trans
        (a.pull_eq _ _ (h.boundary_in_skin ..)).symm))⟩

lemma pull_eq (a : (k.palette b).color) {x} (g : x ∈ h.exteriorSupport) :
    (m.pull a).color x = a.color (f x) :=
  a.pull_eq m.ct m.maps g

lemma bijective : Bijective (m.pull (b := b)) := by
  constructor
  · intro a d e
    refine Coloring.ext ?_ (fun j => congrArg (fun x : (h.palette b).color => x.spot j) e)
    intro y g
    obtain ⟨x, u, rfl⟩ := m.surj g
    rw [← m.pull_eq _ u, e, m.pull_eq _ u]
  · intro a
    obtain ⟨d, s⟩ := colorPatch_dab (fun _ : Unit =>
      ⟨_, h.compact_exteriorSupport, _, m.ct, m.maps, a.toLocallyConstantColor⟩)
      (fun _ t => ⟨(), m.surj t⟩) (fun _ _ => m.solid _)
    let z : (k.palette b).color :=
      ⟨d, a.spot, fun j t => (a.lip j t).trans
        (List.ofFn_inj.mpr (funext fun i =>
          (s () _ (h.boundary_in_skin ..)).symm.trans (congrArg d.color (m.maps_endpoints j t i))))⟩
    exact ⟨z, Coloring.ext (fun _ u => (m.pull_eq z u).trans (s () _ u)) (fun _ => rfl)⟩

lemma edge (a : (k.palette b).color) (s) :
    boundaryLabels (h.palette b) (m.pull a) s = boundaryLabels (k.palette b) a s := by
  rw [SlotDiagram.edge, SlotDiagram.edge]
  exact List.ofFn_inj.mpr (funext fun i =>
    (m.pull_eq _ (h.seal_exteriorSupport s i)).trans (congrArg _ (m.seals ..)))

include m in
lemma similar (b : ∀ j, Disk.Matching.Coloring (I j)) :
    (h.palette b).Similar (k.palette b) :=
  Coloring.Similar.symm ⟨⟨Equiv.ofBijective _ m.bijective,
    fun a => m.edge a false, fun a => m.edge a true, fun _ _ => rfl⟩⟩

end ColorContraction
end SlotDiagram

def reparametrize (f : ℝ → ℝ) (x : Solid) : Solid :=
  ((f (axisCoord x), x.1.2), x.2)

namespace reparametrize

lemma continuous {f} (c : Continuous f) : Continuous (reparametrize f) :=
  ((c.comp continuous_axisCoord).prodMk continuous_fst.snd).prodMk continuous_snd

variable {f : ℝ → ℝ} {s t : Set Solid} {p : Solid → Solid} {l r : ℝ}

lemma solid (hp : Continuous p) (hf : Monotone f)
    (h : ∀ x, p x ∈ s ↔ axisCoord x ∈ Icc l r ∧ reparametrize f x ∈ t)
    (a : LocallyConstantColor s) {x y} (i : p x ∈ s) (j : p y ∈ s)
    (e : reparametrize f x = reparametrize f y) :
    a.color (p x) = a.color (p y) := by
  wlog o : axisCoord x ≤ axisCoord y generalizing x y
  · exact (this j i e.symm (le_of_not_ge o)).symm
  rw [h] at i j
  have E : f (axisCoord x) = f (axisCoord y) := congrArg axisCoord e
  let g := fun z : ℝ => ((z, x.1.2), x.2)
  have c : Continuous g :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  have m : MapsTo (p ∘ g) (Icc (axisCoord x) (axisCoord y)) s := by
    intro z hz
    have b : f z = f (axisCoord x) :=
      le_antisymm ((hf hz.2).trans_eq E.symm) (hf hz.1)
    have b' : reparametrize f (g z) = reparametrize f x :=
      Prod.ext (Prod.ext b rfl) rfl
    exact (h _).mpr ⟨⟨i.1.1.trans hz.1, hz.2.trans j.1.2⟩, b'.symm ▸ i.2⟩
  have e₁ := congrArg (fun z : Solid => z.1.2) e
  have e₂ := congrArg Prod.snd e
  have q : g (axisCoord y) = y := Prod.ext (Prod.ext rfl e₁) e₂
  exact (isPreconnected_Icc.constant
    (a.continuousOn.comp (hp.comp c).continuousOn m) ⟨le_rfl, o⟩ ⟨o, le_rfl⟩).trans
    (congrArg (a.color ∘ p) q)

end reparametrize
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching

variable {J : Type}

/-- Smooth 1-parameter family. -/
structure SlotMotion (p : J → Ends) (q : Ends)
    (d : ℝ → J → Inset) (w : ℝ → BarrelFrame) : Prop
    extends ConfigurationFamily R univ p q d w where
  maps (t j) : MapsTo (d t j).f barrel barrel
  inside (t j) : MapsTo (d t j).f bore bore
  disjoint (t) : Pairwise fun i j => Disjoint (d t i).area (d t j).slot

namespace SlotMotion

variable {p : J → Ends} {q : Ends} {d : ℝ → J → Inset} {w : ℝ → BarrelFrame}

variable (g : SlotMotion p q d w)

lemma slotDiagram (g : SlotMotion p q d w) (t) : SlotDiagram p q (d t) (w t) where
  boundaryGerm := g.boundaryGerm.mono fun _ e => e t trivial
  regular x b := (g.regular (t, x) trivial b).slice trivial
  maps := g.maps t
  inside := g.inside t
  disjoint := g.disjoint t
  hems j := (g.hems j).mono fun _ e => e t trivial

include g in
lemma slot (j) : TangleFamily R univ (p j) (fun t => (d t j).read (w t)) where
  boundaryGerm := g.hems j
  regular z m b :=
    (g.regular («over» (fun x => (d x.1 j).f x.2) z) trivial
      (g.maps _ _ b)).pull_submersion m
      (g.charts j _ trivial _ b) ((d z.1 j).regular b).bij.2

variable [Finite J]

lemma wide : InsertionFamilyOn R univ (fun t => (g.slotDiagram t).op) := by
  refine InsertionSmooth.familyOn ?_ (fun t j => ((g.slotDiagram t).jig j).actual)
    (fun j => (g.slot j).actual _) ?_
  · intro j z m
    have u :=
      LocalDiffeoAt.smoothAt (positive_chamberPoint (g.inside z.1 j
            (chamberCoords_mem z.2))).regular
    exact u.compOn (A := R.prod (Inner Manifold.Collars.planeCylinder)) (B := ambientSpace)
      (f := fun y => (d y.1 j).f (chamberCoords y.2))
      ((g.charts j).chamberCoords (z := z) m) m
  simp_rw [SlotDiagram.hit]
  exact g.toTangleFamily.actual _

lemma family :
    InsertionFamily R (s := unitInterval) (fun t => (g.slotDiagram t.val).op) :=
  have h : SmoothChangeOn R R unitInterval univ id :=
    ⟨fun _ _ => trivial, fun _ _ => smoothAt_id.smoothGermWithin⟩
  (g.wide.reparam h).family

lemma quote {c v} (h : SlotDiagram p q c v) (e : d 0 = c) (m : w 0 = v)
    {f} (r : (g.slotDiagram 1).ColorContraction h f)
    {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F} {a}
    (z : (g.slotDiagram 1).HasEvaluation Q P a) :
    h.HasEvaluation Q P a := by
  subst c v
  obtain ⟨s, b, u⟩ := z
  exact ⟨s, fun hx => ((b hx).similar (r.similar _)).copy
    (P.path_dotted (indices p) q.index _ g.family _).symm, u⟩

end SlotMotion
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
