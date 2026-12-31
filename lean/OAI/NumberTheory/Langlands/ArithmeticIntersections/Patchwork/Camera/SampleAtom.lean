module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera.Rushing
public import OAI.NumberTheory.Langlands.Jensen.Tests
import OAI.NumberTheory.Langlands.Charts.Price.PilotEnvelope
import OAI.NumberTheory.Langlands.LMS.GradingRules
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-! # Sample tests for global camera atoms

Tensor words are themselves atoms. Each static anchor test is
implemented by an arrow (addition from a sum) on a still run.
Price the projection of a shear to get rank of the join. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera

open scoped Ac
open Measurements CameraEye Reel BLine Charts.Price Filter Set

variable {p : ℕ} [Fact p.Prime]
variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {S : Specs I}
variable {L : LabelCat C S.sensors} [L.Law]
variable {A B : Row L.cat}
variable {c : Camera p L} {R : c.film.price.Recovery} {T : StudyOf p} {V : Region p}
variable {g f : c.Flashes}

open Jensen

/-- Global generators. -/
def wideScreen (c : Camera p L) (R : c.film.price.Recovery) (T : StudyOf p)
    (V : Region p) : Rack.Gens R.S (Ground p) :=
  fun _ => {u | c.IsAtom R T V u}
section

variable [Literal.Helpers] (hc : c.Good) {u : Ground p → R.S A}
include hc

lemma word_atom (h : Word R.S (c.wideScreen R T V) u) :
    c.IsAtom R T V u := by
  induction h with
  | var h => exact h
  | mul _ _ i j => exact i.mul hc j

variable [IsAlgClosed (Ground p)]

private lemma stable_anchor (h : Runs R T V g u) {x}
    (hx : Anchor (pt ⁻¹' V) .pos u x) :
    ∃ (B : Row L.cat) (e : B.Same A) (f : Mor B.obj A.obj) (w : R.S B),
      Runs R T V g (fun _ => w) ∧ ∀ z, R.S.Stable e w f z ↔ x ≤ z := by
  induction hx with
  | sample hz a =>
    exact ⟨A,.rfl,aid _,_,(h.still hc hz).shift hc (harmOn_const a)
      (fun _ _ => le_refl |a|),fun _ => R.S.stable_aid _ _⟩
  | bound _ _ i j =>
    obtain ⟨B,e,f,w,r,k⟩ := i
    obtain ⟨B',e',f',w',r',k'⟩ := j
    have a := e.trans e'.symm
    refine ⟨a.sum,a.left.symm.trans e,bip.desc f f',_,r.sum hc r' a,fun z => ?_⟩
    rw [LMS.stable_from_sum,bip.inl_desc,bip.inr_desc,k,k']
    exact sup_le_iff.symm

variable [Template.BillInterpolation]

theorem sample_test (ht : T.Admissible) (hv : IsOpen V) (hs : V ⊆ T.region) :
    SampleTestOn R.S V (c.wideScreen R T V) := by
  intro A u hu x hx q hq t ht'
  obtain ⟨g,h⟩ := (word_atom hc hu).runs
  obtain ⟨B,e,f,w,r,k⟩ := stable_anchor hc h hx
  obtain ⟨M,hM⟩ := ht'.boundedAt
  obtain ⟨D,d,i⟩ := hM
  obtain ⟨N,n,o,p⟩ := mem_nhds_iff.mp (inter_mem (hv.mem_nhds hq) (inter_mem d ht'.eventually))
  have nv : N ⊆ V := fun _ hz => (n hz).1
  have run := (h.mono nv).shift hc (fun _ hz => (n hz).2.2)
    (M := M) (fun _ hz => i (n hz).2.1)
  obtain ⟨_,l,b,tie⟩ :=
    (((r.mono nv).sum hc run e).act hc (.shear e f)).act hc (.sumComm e)
  have psi := b.shines.light.projection hc.results.good o
    (b.reflects hc ht o (nv.trans hs))
  refine WPSHAt.congr ((psi.add (wpshOn_const (-rk x))) q p) ?_
  filter_upwards [(tendsto_pt_cn q).eventually (o.mem_nhds p)] with z hz
  let y := BT.shift (u z) (t z)
  change rk (R.S.proj e.symm (R.map (l.x z))) + -rk x = gap y x
  have eq : R.S.proj e.symm (R.map (l.x z)) = x ⊔ y := by
    rw [tie z hz]
    refine eq_of_forall_ge_iff fun a => ?_
    rw [LMS.proj_swap_le, LMS.stable_act_left_iff, LMS.stable_from_sum, sup_le_iff]
    simp [Row.Iso.shear, Mor.seq_add, k, y]
  rw [eq, gap_eq, sup_comm, sub_eq_add_neg]

end

open scoped Topology

private lemma expr_small {q} (hq : q ∈ V) {u : Ground p → R.S A}
    (h : Expr R.S (HarmAt q) (c.atoms R T V) u) :
    ∃ N ∈ 𝓝 q, ∀ W ⊆ N, Expr R.S (HarmAt q) (c.wideScreen R T W) u := by
  induction h with
  | var h =>
    obtain ⟨N,o,t,a⟩ := h q hq
    exact ⟨N,o.mem_nhds t,fun _ i => .var (a.mono i)⟩
  | const z => exact ⟨_,univ_mem,fun _ _ => .const z⟩
  | act e _ i =>
    obtain ⟨N,t,a⟩ := i
    exact ⟨N,t,fun _ i => .act e (a _ i)⟩
  | sum s _ _ i j =>
    obtain ⟨N,t,a⟩ := i
    obtain ⟨M,v,b⟩ := j
    exact ⟨_,inter_mem t v, fun _ h => .sum s
      (a _ (h.trans inter_subset_left)) (b _ (h.trans inter_subset_right))⟩
  | mul _ _ i j =>
    obtain ⟨N,t,a⟩ := i
    obtain ⟨M,v,b⟩ := j
    exact ⟨_,inter_mem t v, fun _ h => .mul
      (a _ (h.trans inter_subset_left)) (b _ (h.trans inter_subset_right))⟩
  | shift l _ i =>
    obtain ⟨N,t,a⟩ := i
    exact ⟨N,t,fun _ i => .shift l (a _ i)⟩

lemma joint_of_global (hv : IsOpen V)
    (h : ∀ W ⊆ V, IsOpen W → On R.S W (c.wideScreen R T W)) :
    On R.S V (c.atoms R T V) where
  reg hx :=
    { cont := fun z hz => by
        obtain ⟨W,o,t,a⟩ := hx _ hz
        exact ((h (V ∩ W) inter_subset_left (hv.inter o)).reg
          (a.mono inter_subset_right)).cont z ⟨hz,t⟩
      bounded := fun q hq => by
        obtain ⟨W,o,t,a⟩ := hx _ hq
        exact ((h (V ∩ W) inter_subset_left (hv.inter o)).reg
          (a.mono inter_subset_right)).bounded q ⟨hq,t⟩ }
  rank hx q hq := by
    obtain ⟨W,o,t,a⟩ := hx _ hq
    exact (h (V ∩ W) inter_subset_left (hv.inter o)).rank (a.mono inter_subset_right) q ⟨hq,t⟩
  test hq _ _ hx y := by
    obtain ⟨N,t,w⟩ := expr_small hq hx
    obtain ⟨W,i,o,q⟩ := mem_nhds_iff.mp (inter_mem (hv.mem_nhds hq) t)
    exact (h W (i.trans inter_subset_left) o).test q (w W (i.trans inter_subset_right)) y

lemma IsAtom.rank (hv : IsOpen V) [IsAlgClosed (Ground p)] {u : Ground p → R.S A}
    (hx : c.IsAtom R T V u) : HarmOn V (fun z => rk (u z)) := by
  obtain ⟨_,_,l,h,-,f⟩ := hx
  apply h.shines.light.harm.congr
  intro q hq
  filter_upwards [(tendsto_pt_cn q).eventually (hv.mem_nhds hq)] with z hz
  exact congrArg rk (f z hz)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera
