module

public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.Splitting
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Gauge.Spectator
import OAI.NumberTheory.Langlands.ED.Scalar.GenericTarget
import OAI.NumberTheory.Langlands.ED.Gauge.Box
import OAI.NumberTheory.Langlands.ED.PencilBasic
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Horizontal realization of lattice arrays
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory.Langlands

open ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {R : Arith} {k : Type} [Field k] [Algebra K0 k]
variable {d e : Type} [Fintype d] [Fintype e]
variable {X Y : R.Bundle}
variable {C D F : Type} [CommRing C] [CommRing D] [CommRing F]
variable [Algebra k C] [Algebra k D] [Algebra k F]

@[expose] public def Scalar.Fabric (s : Scalar R) {r : k →+* R.k}
    (X : R.Bundle) (p : Framed k d C) (ρ : C →ₐ[k] R.End r X.gen)
    (L : Width d → Arith.Form X.gen) : Prop :=
  ∃ (A : Diagram d R.B) (g : Gauge A X), s.Horizontal A ∧ g.Based ∧
    g.Reads p (fun c => KEnd.hom (ρ c)) ∧ g.lat = L

variable {s : Scalar R} {r : k →+* R.k}
variable {p : Framed k d C} {ρ : C →ₐ[k] R.End r X.gen}
variable {q : Framed k e D} {σ : D →ₐ[k] R.End r Y.gen}
variable {j : Framed k (d ⊕ e) F}
variable {L : Width d → Arith.Form X.gen}
variable {M : Width e → Arith.Form Y.gen}


public lemma Scalar.Fabric.map (h : s.Fabric X p ρ L) (f : C →ₐ[k] D)
    {σ : D →ₐ[k] R.End r X.gen} (hf : ∀ c, σ (f c) = ρ c) :
    s.Fabric X (p.map f) σ L := by
  obtain ⟨A, g, ha, hb, hg, hl⟩ := h
  refine ⟨A, g, ha, hb, ?_, hl⟩
  intro W V a
  dsimp only
  rw [Framed.eval_map, hf, hg]

public lemma Scalar.Fabric.spect (h : s.Fabric X p ρ L) (hs : s.Valid)
    {Y : R.Bundle} (hy : 0 < Y.rank) :
    s.Fabric (X.tensor Y) p ((KEnd.left _ X.gen Y.gen).comp ρ) (fun W => (L W).tensor Y.form) := by
  obtain ⟨A, g, ha, hb, hg, rfl⟩ := h
  refine ⟨_, g.spect Y, ha.spect hs hy, hb.spect Y, ?_, funext (g.lat_spect Y)⟩
  intro W V a
  rw [g.op_spect, hg]
  rfl

variable [Division.Laws] [PencilExtension.{0}]
variable {u : C →ₐ[k] F} {v : D →ₐ[k] F} {τ : F →ₐ[k] R.End r (X.tensor Y).gen}
variable (hs : s.Valid) (hr : ∀ a, R.kEnd (r (algebraMap K0 k a)) = s a)
variable (hj : j.Splits (p.map u) (q.map v))
variable (hu : ∀ c, τ (u c) = KEnd.left _ _ Y.gen (ρ c))
variable (hv : ∀ c, τ (v c) = KEnd.right _ X.gen _ (σ c))

include hs hr hj hu hv


public lemma exists_weave {A A' E}
    {g : Gauge A X} {g' : Gauge A' Y}
    (hg : g.Reads p (fun c => KEnd.hom (ρ c))) (hg' : g'.Reads q (fun c => KEnd.hom (σ c)))
    (z : Splitting (tensorBi R.B) Set.univ Set.univ A A' E) (he : s.Horizontal E) :
    ∃ f : Gauge E (X.tensor Y), f.Reads j (fun c => KEnd.hom (τ c)) ∧
      (∀ W V, f.e (Width.sum W V) =
        (R.gen.iso (z.iso trivial trivial)).trans ((g.e W).tensor (g'.e V))) ∧
      (∀ W V, f.lat (Width.sum W V) = (g.lat W).tensor (g'.lat V)) := by
  have hs' a : KEnd.hom (τ (algebraMap k F (algebraMap K0 k a))) = s.generic.scalar a _ := by
    rw [τ.commutes, KEnd.hom_algebraMap, Arith.genericScalar, hr]
    rfl
  obtain ⟨f, hf, hf'⟩ := g.extend_box (Z := X.tensor Y) g' z (.refl _) hs.effective_generic
    (he.pencil.post hs.effective_generic s.preserves_gen) j
    (KEnd.hom.toRingHom.comp τ.toRingHom) hs' (by
      intro W W' V V' a b
      rw [hg, hg', hj a b, Framed.eval_map, Framed.eval_map]
      change _ ≫ₐ aid _ = aid _ ≫ₐ KEnd.hom (τ _)
      erw [Mor.seq_aid, Mor.aid_seq, map_mul τ, hu, hv]
      exact (KEnd.hom_left_mul_right (ρ _) (σ _)).symm)
  refine ⟨f, hf, fun W V => ?_, fun W V => ?_⟩
  · simp [hf', Gauge.box]
  · erw [Gauge.lat, hf', Gauge.box_lat, Arith.Form.reframe_refl]

public theorem Scalar.Fabric.product (h : s.Fabric X p ρ L) (h' : s.Fabric Y q σ M) :
    ∃ N, s.Fabric (X.tensor Y) j τ N ∧ ∀ W V, N (Width.sum W V) = (L W).tensor (M V) := by
  obtain ⟨A, g, ha, hb, hg, rfl⟩ := h
  obtain ⟨A', g', ha', hb', hg', rfl⟩ := h'
  have hp := ha.product_cross hs ha'
  obtain ⟨z⟩ := hp.splits
  have he := ha.product ha' hp
  obtain ⟨f, hf, _, hl⟩ := exists_weave hs hr hj hu hv hg hg' z he
  refine ⟨_, ⟨_, f, he, ?_, hf, rfl⟩, hl⟩
  rw [Gauge.Based, ← Width.sum_zero_zero, hl]
  exact Gauge.tensor_finite hb hb'

end OAI.NumberTheory.Langlands.ED
