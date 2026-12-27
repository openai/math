module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Construction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Vista
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

/-!
# Metric matching on the sheet

Choose Fubini–Study metric on the pericarp. It admits a global strict
potential on the sheet: Picard trivial there (principal open of affine).
Patch on each nearby fiber using this potential on the glade, which is
projective principal open by Stem. Can impose deck symmetry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open Plate Common CategoryTheory
open scoped Common.Analytic

section Pic

variable {k I : Type} [Field k] [Fintype I]

lemma frame {R : Type} [CommRing R] [UniqueFactorizationMonoid R]
    (M : LineMod R) : Nonempty M.Frame := by
  rcases subsingleton_or_nontrivial R with h | h
  · have := Module.subsingleton R M
    exact ⟨0, fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  have : IsDomain R := {}
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free R M)
  exact ⟨LineMod.Frame.ofEquiv e.symm⟩

lemma ufd (g : Poly I k) : UniqueFactorizationMonoid (U g).space.Func := by
  let := (U.eval g).toRingHom.toAlgebra
  have : IsLocalization (Submonoid.powers g.val) (U g).space.Func := U.localization g
  exact UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers g.val) _

lemma hol_coords {J : Type} [Fintype J] (g : Poly I k)
    (u : (U g).space ⟶ PS k J) (s : k →+* ℂ) :
    ∃ z, ((U g).scene s).Hol (Salon (J → ℂ)) z ∧
      ∀ x, PS.Point.Coords (u.app s x) (z x) := by
  have := ufd g
  let y := u.app _ (U g).space.gpt
  obtain ⟨e⟩ := frame (PS.Point.line y)
  let v i := e.coord (PS.Point.coord y i)
  have hv : PS.Point.Coords y v := PS.Point.coords_frame y e
  refine ⟨fun x i => (U g).space.eval x (v i),
    fun x => Scene.HolAt.pi (fun i => (U g).space.hol_eval s _ x), fun x => ?_⟩
  have h := u.naturality _ (Sch.eval_over x) (U g).space.gpt
  rw [Sch.map_eval_gpt] at h
  rw [h]
  exact hv.map _

end Pic

namespace Pericarp
variable {k : Type} [Field k] {A : QP k} {s : k →+* ℂ}
  (P : Pericarp A s)

instance : AlgebraicGeometry.IsOpenImmersion P.j.hom.scheme.left := P.good.isOpen

lemma bij (x) :
    Function.Bijective ((A.scene s).D (P.X.scene s) (P.j.pt s) x) := by
  obtain ⟨_, h⟩ := P.j.hom.localIso_app x
  exact h.toLocalIso.bijective

structure Gloss where
  g : Kahler (P.X.scene s)
  φ : A.pt s → ℝ
  strict (x) : (A.scene s).StrictPSH φ x
  curv : (A.scene s).pull (P.X.scene s) (P.j.pt s) g.ω = (A.scene s).curvature φ

lemma exists_gloss {I : Type} [Fintype I] {p : Poly I k}
    (P : Pericarp (U p) s) : Nonempty P.Gloss := by
  obtain ⟨J, fin, u, hu⟩ := P.X.qp
  let := Fintype.ofFinite J
  have : Mono u := (Sch.mono_scheme_iff u).mp inferInstance
  have : Mono P.j.hom := (Sch.mono_scheme_iff P.j.hom).mp inferInstance
  obtain ⟨z, hz, hc⟩ := hol_coords p (P.j.hom ≫ u) s
  refine ⟨u.fs s, VK.logSq z, fun x =>
    (P.j.hom ≫ u).strict_coords (hz x) (.of_forall hc), funext fun x => ?_⟩
  rw [Sch.NatHom.fs_omega]
  exact u.pull_fsForm (P.j.hol_pt s x) (hz x) (.of_forall hc)

end Pericarp

open TopologicalSpace

section Patch

variable {X : Type} [TopologicalSpace X] {C : Scene X} {W : Opens X}

lemma strict_of_cut {ψ : X → ℝ} {x : W}
    (h : (C.cut W).StrictPSH (fun x => ψ x) x) : C.StrictPSH ψ x := by
  have hs := (C.smoothAt_fromCut_iff W (Room ℝ)).mp h.smooth
  have e := (C.hol_cut W x).pull_curvature hs
  erw [Stage.pull_cut] at e
  refine ⟨hs, fun v hv => ?_⟩
  rw [show C.curvature ψ x = (C.cut W).curvature (fun x => ψ x) x from e]
  exact h.pos v hv

lemma invariant_patch {ψ : X → ℝ} (hs : ∀ x ∈ W, C.StrictPSH ψ x)
    {σ : X → X} (hm : MapsTo σ W W)
    (he : ∀ x ∈ W, ψ (σ x) = ψ x)
    (hσ : C.Hol C σ) (hi : Function.Involutive σ)
    (patch : ∀ K, IsCompact K → K ⊆ W →
      ∃ g : Kahler C, ∀ x ∈ K, g.ω x = C.curvature ψ x)
    {K} (hk : IsCompact K) (hw : K ⊆ W) :
    ∃ g : Kahler C, C.pull C σ g.ω = g.ω ∧
      ∀ x ∈ K, g.ω x = C.curvature ψ x := by
  obtain ⟨g, hg⟩ := patch _ (hk.union (hk.image hσ.continuous))
    (union_subset hw (image_subset_iff.mpr (hw.trans hm)))
  obtain ⟨g', hg', h⟩ := g.exists_invariant hσ hi
  refine ⟨g', hg', fun x hx => (h x ?_).trans (hg x (.inl hx))⟩
  rw [C.pull_eq C.toStage (hg (σ x) (.inr (mem_image_of_mem _ hx))),
    hg x (.inl hx), (hσ x).pull_curvature (hs _ (hm (hw hx))).smooth]
  apply C.curvature_congr
  filter_upwards [W.isOpen.mem_nhds (hw hx)] with y hy using he y hy

end Patch

section Match

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Can match any prescribed psh curvature via invariant metric. -/
structure Match (C : Scene X) (D : Scene Y) (σ : Y → Y) (V : Opens X)
    (f : V → Y) : Prop where
  hol : (C.cut V).Hol D f
  window : (C.cut V).toStage.Window D f
  metric (φ : X → ℝ) (hφ : ∀ x, C.StrictPSH φ x) (K : Set V) (hK : IsCompact K) :
    ∃ g : Kahler D, D.pull D σ g.ω = g.ω ∧
      ∀ x ∈ K, (C.cut V).pull D f g.ω x = C.curvature φ x

variable {C : Scene X} {D : Scene Y}
    {V : Opens X} {W : Opens Y} {σ : Y → Y}

lemma match_fork (hσ : D.Hol D σ) (hi : Function.Involutive σ)
    (hm : MapsTo σ W W)
    (patch : ∀ ψ, (∀ y ∈ W, D.StrictPSH ψ y) →
      ∀ K, IsCompact K → K ⊆ W →
      ∃ g : Kahler D, ∀ y ∈ K, g.ω y = D.curvature ψ y)
    {u : W → X} (hu : (D.cut W).Hol C u)
    (hb : ∀ y, Function.Bijective ((D.cut W).D C u y))
    (he : ∀ y : W, u ⟨σ y, hm y.2⟩ = u y)
    {v : V → W} (hv : (C.cut V).Hol (D.cut W) v)
    (e : ∀ x, u (v x) = x.val) :
    Match C D σ V (fun x => v x) := by
  have h := hv.trans (D.hol_cut W)
  refine ⟨h, ?_, ?_⟩
  · have w : (C.cut V).toStage.Window C (fun x => u (v x)) := by
      rw [funext e]
      exact C.window_cut V
    apply Stage.Window.trans _ (D.window_cut W)
    refine ⟨fun _ _ eq => w.inj (congrArg u eq), fun x => (hv x).smooth.localIso ?_⟩
    have b := w.bijective x
    rw [(hv x).smooth.D_trans (hu _).smooth] at b
    exact ((hb _).of_comp_iff' _).mp b
  · intro φ hφ K hK
    classical
    let ψ y := if h : y ∈ W then φ (u ⟨y, h⟩) else 0
    have hs y (hy : y ∈ W) : D.StrictPSH ψ y := by
      apply strict_of_cut (x := (⟨y, hy⟩ : W))
      rw [show (fun y : W => ψ y) = fun y => φ (u y) from funext fun y => _root_.dite_eq_left y.2]
      exact (hφ _).comp (hu _) (hb _).1
    have he' y (hy : y ∈ W) : ψ (σ y) = ψ y := by
      rw [show ψ (σ y) = _ from _root_.dite_eq_left (hm hy), show ψ y = _ from _root_.dite_eq_left hy]
      exact congrArg φ (he ⟨y, hy⟩)
    obtain ⟨g, gσ, ge⟩ := invariant_patch hs hm he' hσ hi (patch ψ hs) (hK.image h.continuous)
      (by rintro _ ⟨x, -, rfl⟩; exact (v x).2)
    refine ⟨g, gσ, fun x hx => ?_⟩
    rw [(C.cut V).pull_eq D.toStage (ge _ (mem_image_of_mem _ hx)),
      (h x).pull_curvature (hs _ (v x).2).smooth]
    have eqn : (fun x => ψ (v x)) = (fun x : V => φ x) :=
      funext fun x => (_root_.dite_eq_left (v x).2).trans (congrArg φ (e x))
    rw [eqn, ← (C.hol_cut V x).pull_curvature (hφ _).smooth]
    erw [Stage.pull_cut]

end Match

section Stem

open Ad.Door

variable {d : ℕ}

lemma match_glade {p : Specimen d ℂ} (g : p.Good) (b : BaseLeaf d ℂ)
    [CompactSpace (g.Y.space.pt (.id ℂ))]
    {V : Opens ((U b.g).pt (.id ℂ))}
    {v : V → g.glade b}
    (hv : (((U b.g).scene (.id ℂ)).cut V).Hol (g.view.cut (g.glade b)) v)
    (e : ∀ x, g.peek b (v x) = x.val) :
    Match ((U b.g).scene (.id ℂ)) g.view (g.deck.pt (.id ℂ)) V (fun x => v x) := by
  refine match_fork (g.deck.hol_pt _) ?_ (fun _ h => g.glade_deck b h) ?_
    (g.peek_hol b) (g.peek_bij b) (g.peek_deck b) hv e
  · exact fun y => congr($(g.deck_squared).hom.app (.id ℂ) y)
  · obtain ⟨I, fin, u, i, hu, hw⟩ := g.glade_embed b
    let := Fintype.ofFinite I
    have : Mono u.hom := (Sch.mono_scheme_iff u.hom).mp inferInstance
    exact fun ψ hs _ hk hkw => u.hom.exists_kahler_patch hk
      (fun _ hy => (hw _).mp (hkw hy)) (fun _ hy => hs _ ((hw _).mpr hy))

variable {L : Latch} {F : Flower L d} {b : BaseLeaf d L.K}
    {h : F.Splits b} {R : ℝ} (f : h.Flask R) (z : L.U)

/-- Visit domain for the metric match. -/
def visit : Opens ((U b.g).pt L.σ) :=
  ⟨_, f.tube.isOpen_domain z⟩

/-- Metric matching on any compact within tube. -/
lemma match_visit [hc : CompactSpace (F.Y.pt (L.minus.atPoint z))] :
    Match ((U b.g).scene L.σ) (F.Y.scene (L.minus.atPoint z))
      (F.deck.pt (L.minus.atPoint z)) (visit f z) (f.u z) := by
  have : CompactSpace ((F.spec_good z).Y.space.pt (.id ℂ)) := hc
  exact (match_glade (F.spec_good z) (b.bc L.σ) (f.fork_hol z) (f.peek z) :)

end Stem

end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
