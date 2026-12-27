module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Metric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.Polarize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PollenLocal

/-!
# Testing through a common open set

A linear functional realized by a compactly supported test form.
Evaluate using a Hodge representative on the support only,
with matching metrics; obtain an estimate via energy of
the complementary-type projection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open Plate Plate.Sing TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Scene X} {D : Scene Y}

section Iso

lemma L2_pull (g : Kahler D)
    {f : X → Y} (hf : C.Hol D f) (w : C.toStage.Window D f)
    {a : D.Form} (ha : D.Test a) (hs : D.supp a ⊆ range f) :
    (g.pull hf (fun x => (w.bijective x).1)).L2 (C.pull D f a) = g.L2 a := by
  apply Kahler.L2_change _ g isOpen_univ w.inj.injOn (fun x _ => hf x)
    (fun x _ => w.bijective x) (w.test_pull ha hs) (subset_univ _)
    (fun x _ => Kahler.iso _ (hf x) (w.bijective x) rfl) ha _ (fun _ _ => rfl)
  simpa using hs

lemma L2_left_pull (g : Kahler D)
    {f : X → Y} (hf : C.Hol D f) (w : C.toStage.Window D f)
    {a : D.Form} (ha : D.Test a) (hs : D.supp a ⊆ range f) (q : ℤ) :
    (g.pull hf (fun x => (w.bijective x).1)).L2 (C.left q (C.pull D f a)) =
      g.L2 (D.left q a) := by
  rw [← hf.pull_left]
  exact L2_pull g hf w (Stage.test_of_subset ha.compact (D.supp_left ..)
    (fun y _ => (ha.good y).left q)) ((D.supp_left ..).trans hs)

end Iso

/-- A compactly supported test realizing a functional on Betti. -/
structure Tests (C : Scene X) (d : ℤ) (L : Betti X ℂ →ₗ[ℂ] ℂ) (a : C.Form) : Prop where
  test : C.Test a
  closed : C.d a = 0
  deg : C.Deg d a
  integral b h : L (C.per (C.dR.cl b h)) = C.integral (a * b.val)

namespace Tests

variable {d : ℤ} {L : Betti X ℂ →ₗ[ℂ] ℂ} {a : C.Form}
    (h : Tests C d L a) {V : Opens X}
include h

lemma local_integral (hs : C.supp a ⊆ V)
    {f : V → Y} (hf : (C.cut V).toStage.Smooth D f)
    {v : Betti X ℂ}
    (b : D.dR) (hb : D.dR.Cycle b)
    (eqn : bRes V ℂ v = bPull hf.continuous ℂ (D.per (D.dR.cl b hb))) :
    L v = (C.cut V).integral
      ((C.cut V).pull C Subtype.val a * (C.cut V).pull D f b.val) := by
  obtain ⟨x, rfl⟩ := C.per_bijective.2 v
  obtain ⟨c, hc, rfl⟩ := C.dR.exists_cl x
  rw [h.integral]
  erw [Stage.pull_cut]
  refine C.integral_of_local V h.test h.closed hs hc
    (((C.cut V).dRPull D.toStage hf).cycle hb) ?_
  rw [← DG.Hom.H_cl]
  apply (C.cut V).per_bijective.1
  rw [Stage.per_dRPull, Stage.per_dRPull]
  exact eqn

lemma estimate (hs : C.supp a ⊆ V)
    (g : Kahler C) {φ : X → ℝ} (hφ : ∀ x, C.StrictPSH φ x)
    (hg : g.ω = C.curvature φ)
    [CompactSpace Y] {σ : Y → Y} {f : V → Y} (hm : Match C D σ V f)
    {v : Betti X ℂ} {w : Betti Y ℂ}
    (eqn : bRes V ℂ v = bPull hm.hol.continuous ℂ w)
    {p q : ℤ} (hd : d = p + q)
    (hw : ∀ k : Kahler D, D.pull D σ k.ω = k.ω →
      ∃ u, D.per u = w ∧ k.Prim p q u ∧ k.L2 (k.rep u).val = 1) :
    ‖L v‖ ≤ g.L2 (C.left q a) := by
  subst d
  have win : (C.cut V).toStage.Window C Subtype.val := C.window_cut V
  have sub : C.supp a ⊆ range (Subtype.val (p := fun x => x ∈ V)) := fun x hx =>
    ⟨⟨x, hs hx⟩, rfl⟩
  let g' := g.pull (C.hol_cut V) (fun x => (win.bijective x).1)
  have test := win.test_pull h.test sub
  obtain ⟨k, inv, local_iso⟩ := hm.metric φ hφ _ test.compact
  obtain ⟨u, rfl, prim, one⟩ := hw k inv
  rw [h.local_integral hs hm.window.smooth (k.rep u) (k.cycle_rep u)
    (by rwa [k.cl_rep]), ← L2_left_pull g (C.hol_cut V) win h.test sub]
  refine (prim.estimate g' test (h.deg.pull ..) isOpen_univ (subset_univ _)
    hm.window.inj.injOn (fun x _ => hm.hol x) (fun x _ => hm.window.bijective x)
    ?_).trans_eq (by rw [one, mul_one])
  intro x hx
  apply Kahler.iso _ (hm.hol x) (hm.window.bijective x)
  unfold g'
  rw [local_iso x hx, Kahler.pull_omega, hg]
  erw [Stage.pull_cut]

end Tests

lemma closed_pull {a : D.Form} (ha : ∀ y, D.Good a y) (hd : D.d a = 0)
    {f : X → Y} (hf : C.toStage.Smooth D f) :
    C.d (C.pull D f a) = 0 := by
  funext x
  rw [(ha _).d_pull (hf x), hd, map_zero]

namespace Pericarp
open scoped Common.Analytic

variable {k : Type} [Field k] {A : QP k} {s : k →+* ℂ}
    (P : Pericarp A s)

lemma window : (A.scene s).toStage.Window (P.X.scene s) (P.j.pt s) :=
  ⟨(P.j.hom.isOpenEmbedding_app s).injective, fun x =>
    (P.j.hol_pt s x).smooth.localIso (P.bij x)⟩

def Gloss.metric {P : Pericarp A s} (G : P.Gloss) : Kahler (A.scene s) :=
  G.g.pull (P.j.hol_pt s) (fun x => (P.bij x).1)

def restr (a : (P.X.scene s).Form) : (A.scene s).Form :=
  (A.scene s).pull (P.X.scene s) (P.j.pt s) a

lemma L2_restr (G : P.Gloss)
    {a : (P.X.scene s).Form} (ha : (P.X.scene s).Test a)
    (hs : (P.X.scene s).supp a ⊆ range (P.j.pt s)) (q : ℤ) :
    G.metric.L2 ((A.scene s).left q (P.restr a)) =
      G.g.L2 ((P.X.scene s).left q a) :=
  L2_left_pull _ (P.j.hol_pt s) P.window ha hs q

/-- Relative test data, to which we will apply collapse. -/
def Dual (d p : ℤ) (L : Betti (A.pt s) ℂ →ₗ[ℂ] ℂ) : Prop :=
  let C := P.X.scene s
  ∃ a : C.Form, (∀ x, C.Good a x) ∧ C.d a = 0 ∧ C.Deg d a ∧ C.High p a ∧
    (∀ i, Relative C (edge P.D s i) a) ∧
    ∀ f, Program C (edge P.D s) f →
      C.supp (C.pull C f a) ⊆ range (P.j.pt s) →
      ∀ b h, L ((A.scene s).per ((A.scene s).dR.cl b h)) =
        (A.scene s).integral (P.restr (C.pull C f a) * b.val)

/-- Collar budget. Collapse the dual form, producing compact test forms with
quantitative bounds on support and on type defect. -/
theorem collar [CompactSpace (P.X.space.pt s)]
    (G : P.Gloss) {d p : ℤ} {L : Betti (A.pt s) ℂ →ₗ[ℂ] ℂ} (h : P.Dual d p L) :
    ∃ (N : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ a, Tests (A.scene s) d L a ∧
        (∀ x ∈ (A.scene s).supp a, r ^ N ≤ P.ρ (P.j.pt s x)) ∧
        ∀ q < p, G.metric.L2 ((A.scene s).left q a) ≤ B * r := by
  obtain ⟨a, ha, cl, deg, high, rel, formula⟩ := h
  obtain ⟨N, B, b, h⟩ := collapse P.system P.nonneg G.g ha high rel
  refine ⟨N, B, b, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with r hr (pos : 0 < r)
  obtain ⟨f, hf, support, energy⟩ := hr
  let C := P.X.scene s
  let w := C.pull C f a
  have sub : C.supp w ⊆ range (P.j.pt s) :=
    fun x hx => P.inside x ((pow_pos pos N).trans_le (support x hx))
  have test : C.Test w := C.test_compact (fun x => (ha _).pull (hf.smooth x))
  refine ⟨P.restr w, ⟨P.window.test_pull test sub, ?_, (deg.pull ..).pull ..,
    formula f hf sub⟩, ?_, ?_⟩
  · exact closed_pull test.good (closed_pull ha cl hf.smooth) P.window.smooth
  · unfold restr
    rw [P.window.supp_pull]
    exact fun _ hx => support _ hx
  · intro q hq
    rw [P.L2_restr G test sub]
    exact energy q hq

end Pericarp
end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
