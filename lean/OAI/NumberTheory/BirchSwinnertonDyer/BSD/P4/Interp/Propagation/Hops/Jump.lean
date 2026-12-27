module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops.Loops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops.Disk
import Mathlib.Topology.Homotopy.Lifting

/-!
# Jumps on any cover
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops

open Common Scene Ad.RS Set Metric Filter
open scoped BSD.Common.Analytic Topology

open TruncPath
open Path.Homotopic.Quotient

section Hop

variable {D X Y : Type} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {f : D → X} {g : Y → X} (hf : IsCoveringMap f) (hg : IsCoveringMap g) {p : D}

lemma commute (h : C(D, Y)) (e : g ∘ h = f) {x : X} (l : Arc x x)
    (hx : f p = x) :
    (hg.monodromy l ⟨h p, (congrFun e p).trans hx⟩).val =
      h (hf.monodromy l ⟨p, hx⟩) := by
  subst f
  let y := hf.monodromy l ⟨p, hx⟩
  apply congrArg Subtype.val (a₂ := (⟨h y, y.prop⟩ : g ⁻¹' {x}))
  apply hg.monodromy_eq_of_map_eq ((hf.liftPathQuotient l ⟨p, hx⟩).map h)
  rw [← map_comp]
  exact hf.map_liftPathQuotient l _

lemma transitive [PathConnectedSpace Y] {x : X} (u v : g ⁻¹' {x}) :
    ∃ l : Loop x, hg.monodromy (Loop.arc l) u = v := by
  let γ : Arc u.val v.val := .mk (PathConnectedSpace.somePath _ _)
  let l := γ.map ⟨_, hg.continuous⟩
  refine ⟨Loop.arc.symm (l.cast (Eq.symm u.prop) (Eq.symm v.prop)),
    hg.monodromy_eq_of_map_eq γ ?_⟩
  simp [Path.Homotopic.Quotient.cast_cast, l]

def stop (l : Loop (f p)) : D := (hf.monodromy (Loop.arc l) ⟨p, rfl⟩).val

include hg in
lemma jumps {s : Set (Loop (f p))} (hs : Submonoid.closure s = ⊤)
    [PathConnectedSpace Y] {I : Type} (b : I → C(D, Y)) (e : ∀ i, g ∘ b i = f)
    (through : ∀ y, g y = f p → ∃ i, b i p = y)
    (r : I → I → Prop) (trans : ∀ i j k, r i j → r j k → r i k)
    (jump : ∀ q ∈ insert p (stop hf '' s), ∀ i j, b i q = b j p → r i j) :
    ∀ i j, r i j := by
  let o (i) : g ⁻¹' {f p} := ⟨b i p, congrFun (e i) p⟩
  suffices ∀ l : Loop (f p), ∀ i j, hg.monodromy (Loop.arc l) (o i) = o j → r i j by
    intro i j
    obtain ⟨l, hl⟩ := transitive hg (o i) (o j)
    exact this l i j hl
  intro l
  have : l ∈ Submonoid.closure s := by rw [hs]; trivial
  induction this using Submonoid.closure_induction with
  | mem l h =>
    intro i j hij
    exact jump _ (.inr ⟨_, h, rfl⟩) i j ((commute hf hg _ (e i) _ rfl).symm.trans
      (congrArg Subtype.val hij))
  | one =>
    intro i j hij
    rw [Loop.arc_one, hg.monodromy_refl] at hij
    exact jump p (.inl rfl) i j (congrArg Subtype.val hij)
  | mul l m _ _ hl hm =>
    intro i k hik
    obtain ⟨j, hj⟩ := through _ (hg.monodromy (Loop.arc l) (o i)).prop
    have e' : hg.monodromy (Loop.arc l) (o i) = o j := Subtype.ext hj.symm
    rw [Loop.arc_mul, hg.monodromy_trans_apply, e'] at hik
    exact trans i j k (hl i j e') (hm j k hik)

end Hop

variable {T : Tower} {C : Scene T}

/-- Endpoints of lifts of a fixed set of low loops suffice for jumping between
any rides at any level, with the embedding changed by any link. -/
@[expose] public def JumpSet (p : C.D) (S : Set C.D) : Prop :=
  ∀ (σ : Emb) (L : Link T C.τ σ) (n : ℕ+)
    (r : Ride C L n → Ride C L n → Prop),
    (∀ i j k, r i j → r j k → r i k) →
    (∀ q ∈ S, ∀ i j, i.g q = j.g p → r i j) →
    ∀ i j, r i j

public lemma jump_set (hc : IsCoveringMap C.π) (p : C.D) :
    ∃ S, JumpSet p S ∧ S.Finite ∧ p ∈ S ∧ ∀ q ∈ S, C.π q = C.π p := by
  have := loop_fg hc p
  obtain ⟨s, hs, hf⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG (Loop (C.π p)))
  refine ⟨insert p (stop hc '' s), ?_, (hf.image _).insert _, .inl rfl, ?_⟩
  swap
  · rintro q (rfl|⟨l, -, rfl⟩)
    · rfl
    · exact (hc.monodromy (Loop.arc l) ⟨p, rfl⟩).prop
  intro σ L n r trans jump i j
  let Y := (Sch.fiberProd (T.p n) T.j).pt σ
  let e := (link_homeo L).homeomorph
  let v := Sch.fiberFst (T.p n) T.j
  let w := Sch.fiberSnd (T.p n) T.j
  let b (G : Ride C L n) : C(C.D, Y) := ⟨Tower.pair G.lifts, Tower.continuous_pair _⟩
  have := open_path (b i p)
  have hw : IsCoveringMap (w.app σ) := T.cov σ n
  refine jumps hc (hw.homeomorph_comp e.symm) hs b
    (fun G => funext fun x => e.symm_apply_apply _) ?_ r trans
    (fun q hq G H h => jump q hq G H (congrArg (v.app σ) h)) i j
  intro y h
  have e' : (L.access C).π p = w.app σ y := (congrArg e h.symm).trans (e.apply_symm_apply _)
  obtain ⟨z, ⟨hz, hz'⟩, -⟩ := hw.existsUnique_continuousMap_lifts
    ⟨_, (L.access C).cont⟩ p y e'.symm
  let G : Ride C L n := ⟨v.app σ ∘ z, (v.continuous_app σ).comp z.continuous,
    fun x => (z x).prop.trans (congrArg _ (congrFun hz' x))⟩
  exact ⟨G, Subtype.ext (Prod.ext (congrArg (v.app σ) hz) e')⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops
