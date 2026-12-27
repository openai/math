module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniversalCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs

/-!
# Lines, geometric desks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped Topology
namespace BSD.P4.Passport

open Common TruncPath
open scoped Analytic

/-- Finite palette of edges. -/
structure Lines where
  Vertex : Type
  Edge : Type
  [edges : Finite Edge]
  src : Edge → Vertex
  tgt : Edge → Vertex
  start : Vertex
  finish : Vertex

attribute [instance] Lines.edges

/-- Itinerary. Repeats allowed. -/
structure Lines.Trail (L : Lines) (n : ℕ) where
  along : Fin (n+1) → L.Vertex
  edge : Fin n → L.Edge
  src (i : Fin n) : L.src (edge i) = along i.castSucc
  tgt (i : Fin n) : L.tgt (edge i) = along i.succ
  start : along 0 = L.start
  finish : along (Fin.last n) = L.finish

abbrev em (γ : ArchSector) := γ.emb.toRingHom

theorem near_em (γ : ArchSector) (z : Ω) : ∀ᶠ τ in 𝓝 γ, em γ z = em τ z :=
  (ArchSector.eval z).isLocallyConstant.eventually_eq γ |>.mono fun _ h => h.symm

/-- Pointed affine curve in a field seen by all our sectors. -/
structure Desk where
  k : Type
  [field : Field k]
  toΩ : k →+* Ω
  fixed (γ : ArchSector) : (em γ).comp toΩ = baseEmb.comp toΩ
  X : Sch k
  [curve : X.IsAffineCurve]
  a : X.pts k
  b : X.pts k
  d : ℕ

attribute [instance] Desk.field Desk.curve

namespace Desk

variable (D : Desk)

abbrev inc := baseEmb.comp D.toΩ
abbrev Pt := D.X.pt D.inc
abbrev src := D.X.geometric D.inc D.a
abbrev tgt := D.X.geometric D.inc D.b
abbrev XΩ := D.X.bc D.toΩ
abbrev aΩ : D.XΩ.pts Ω := D.X.geometric D.toΩ D.a
abbrev bΩ : D.XΩ.pts Ω := D.X.geometric D.toΩ D.b

lemma pathConnected : PathConnectedSpace D.Pt := curve_pathConnected D.X D.inc

lemma fp_X : D.X.FP := Sch.fp_of_ft _
lemma fp : D.XΩ.FP := D.fp_X.bc _

variable (γ : ArchSector)

/-- Identification with the sector curve. -/
def sect : D.Pt ≃ₜ D.XΩ.pt (em γ) where
  toEquiv := D.X.transport (D.fixed γ).symm
  continuous_toFun := D.X.continuous_map _ _ continuous_id
  continuous_invFun := D.X.continuous_map _ _ continuous_id

/-- Sector realization of an algebraic point. -/
def spot (v : D.XΩ.pts Ω) : D.Pt :=
  (D.sect γ).symm (D.XΩ.geometric (em γ) v)

@[simp] lemma sect_spot (v : D.XΩ.pts Ω) :
    D.sect γ (D.spot γ v) = D.XΩ.geometric (em γ) v :=
  (D.sect γ).apply_symm_apply _

lemma spot_eq (v : D.XΩ.pts Ω) :
    D.spot γ v = D.X.map (em γ) (D.fixed γ) v :=
  D.X.map_map _ _ _ _ _

@[simp] lemma spot_a : D.spot γ D.aΩ = D.src := by
  rw [spot_eq]
  exact D.X.map_map_eq (D.fixed γ) D.a

@[simp] lemma spot_b : D.spot γ D.bΩ = D.tgt := by
  rw [spot_eq]
  exact D.X.map_map_eq (D.fixed γ) D.b

lemma sect_src : D.sect γ D.src = D.XΩ.geometric (em γ) D.aΩ := by
  rw [← D.spot_a γ, sect_spot]

lemma sect_tgt : D.sect γ D.tgt = D.XΩ.geometric (em γ) D.bΩ := by
  rw [← D.spot_b γ, sect_spot]

end Desk

section Drift

-- Arch-sector forms of the naturality of drift (cf [`Sync`](../Interp/Propagation/Sync.lean)).
variable {I : Type*} {l : Filter I} {γ τ : I → ArchSector}
  (h : ∀ z, ∀ᶠ i in l, em (γ i) z = em (τ i) z)
  {X Y : Sch Ω}

def slide {σ σ' : ArchSector} (e : X.Close (em σ) (em σ')) :
    X.pt (em σ) ≃ₜ X.pt (em σ') where
  toEquiv := Sch.isoPt e.iso (.id ℂ)
  continuous_toFun := e.hom.continuous_app _
  continuous_invFun := e.symm.hom.continuous_app _

include h

lemma slide_nat (hx : X.FP) (hy : Y.FP) (f : X ⟶ Y) :
    ∀ᶠ i in l, ∀ (e : X.Close (em (γ i)) (em (τ i)))
      (e' : Y.Close (em (γ i)) (em (τ i))) x,
      f.app _ (slide e x) = slide e' (f.app _ x) := by
  filter_upwards [Sch.eventually_close_naturality f hx hy h] with i hi e e' x
  exact congrArg (fun g => g.onPts ℂ x) (hi e e').symm

lemma slide_pt (hx : X.FP) (x : X.pts Ω) :
    ∀ᶠ i in l, ∀ (e : X.Close (em (γ i)) (em (τ i))),
      slide e (X.geometric _ x) = X.geometric _ x := by
  let f : Sch.trivial Ω ⟶ X := {
    app := fun r _ => X.map r rfl x
    naturality := fun u hr _ => (X.map_map_eq hr x).symm }
  filter_upwards [slide_nat h (Sch.fp_trivial _) hx f, (Sch.fp_trivial _).eventually_close h]
    with _ hf e j
  exact (hf e j ()).symm

lemma slide_bc {K : Type} [CommRing K] {Z : Sch K} (hz : Z.FP)
    {b : K →+* ℂ} {a : K →+* Ω} (e : ∀ σ, (em σ).comp a = b) :
    ∀ᶠ i in l, ∀ (j : (Z.bc a).Close (em (γ i)) (em (τ i))) x,
      slide j (Z.transport (e (γ i)).symm x) = Z.transport (e (τ i)).symm x := by
  have key {c d : K →+* ℂ} (p : b = c) (q : b = d) (r : Z.Close c d) (x : Z.pt b) :
      r.hom.onPts ℂ (Z.transport p x) = Z.transport q x := by
    cases p
    cases q
    rw [Sch.Close.hom_refl]
    rfl
  filter_upwards [hz.eventually_close_bc a h] with i hi j x
  have r : Z.Close ((em (γ i)).comp a) ((em (τ i)).comp a) := by
    rw [e, e]; exact .refl ..
  change j.hom.onPts ℂ _ = _
  rw [hi j r]
  exact key ..

lemma Desk.slide_sect (D : Desk) :
    ∀ᶠ i in l, ∀ (j : D.XΩ.Close (em (γ i)) (em (τ i))) x,
      slide j (D.sect _ x) = D.sect _ x :=
  slide_bc h D.fp_X D.fixed

end Drift

namespace Desk
variable (D : Desk)

/-- Projection of a chart (or other morphism) onto the fixed target. -/
def project {Y : Sch Ω} (f : Y ⟶ D.XΩ) (γ : ArchSector) : C(Y.pt (em γ), D.Pt) :=
  ⟨(D.sect γ).symm ∘ f.app _, (D.sect γ).symm.continuous.comp (f.continuous_app _)⟩

@[simp] lemma sect_project {Y : Sch Ω} (f : Y ⟶ D.XΩ) (γ : ArchSector) (x) :
    D.sect γ (D.project f γ x) = f.app _ x :=
  (D.sect γ).apply_symm_apply _

lemma project_geometric {Y : Sch Ω} (f : Y ⟶ D.XΩ) (γ : ArchSector) (p : Y.pts Ω) :
    D.project f γ (Y.geometric _ p) = D.spot γ (f.onPts Ω p) := by
  apply (D.sect γ).injective; rw [sect_spot, sect_project]
  exact f.naturality _ _ _

lemma project_slide {I : Type*} {l : Filter I} {γ τ : I → ArchSector}
    (h : ∀ z, ∀ᶠ i in l, em (γ i) z = em (τ i) z)
    {Y : Sch Ω} (hy : Y.FP) (f : Y ⟶ D.XΩ) :
    ∀ᶠ i in l, ∀ (j : Y.Close (em (γ i)) (em (τ i))) y,
      D.project f (τ i) (slide j y) = D.project f (γ i) y := by
  filter_upwards [D.slide_sect h, slide_nat h hy D.fp f, D.fp.eventually_close h]
    with i hs hn k j y
  apply (D.sect (τ i)).injective
  rw [sect_project, hn j k, ← hs k, sect_project]

lemma lc_spot (v : D.XΩ.pts Ω) : IsLocallyConstant (D.spot · v) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun γ => ?_
  filter_upwards [D.slide_sect (near_em γ), slide_pt (near_em γ) D.fp v,
    D.fp.eventually_close (near_em γ)] with τ hs hv j
  apply (D.sect τ).injective
  rw [sect_spot, ← hs j, sect_spot, hv j]


abbrev Way := Arc D.src D.tgt
abbrev Pose := Univ D.src

abbrev root : D.Pose := ⟨D.src, .refl D.src⟩

abbrev tip (p : D.Way) : D.Pose := ⟨D.tgt, p⟩

lemma root_spot (γ : ArchSector) : D.root.proj = D.spot γ D.aΩ :=
  (D.spot_a γ).symm

lemma tip_spot (p : D.Way) (γ : ArchSector) : (D.tip p).proj = D.spot γ D.bΩ :=
  (D.spot_b γ).symm
end Desk
end BSD.P4.Passport

end OAI.NumberTheory.BirchSwinnertonDyer
