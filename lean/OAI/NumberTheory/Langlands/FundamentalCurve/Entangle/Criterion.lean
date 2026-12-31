module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Polish
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Probes.PairTest

/-!
# Weak chain criterion implies the charged axiom

Apply the Lorentz certificate at pairs of interior tests. The weak
assumption starts the certificate at a null axial test. Timelike tests
are always interior and closed, so charging retains genuine degrees
there, and we can always use the scalar mesh input.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open Filter Topology Ledger

universe u

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Packet

variable {α : Type*} [Fintype α]
  {ok : ∀ {n}, FlagChain L n → Prop} {reg : L → Prop} {P : Packet L α}

lemma Certified.rect (hc : Certified ok reg P)
    (hs : Safe ok reg P) (hg : ok FlagChain.one)
    (ha : Warm reg P.a) (hb : Warm reg P.b) : P.Rect reg := by
  intro t ht
  have hδ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun δ : ℝ => 2*(t-δ)*P.e) (𝓝[>] 0) (𝓝 (2*t*P.e)) := by
    simpa using ((hδ.const_sub t).const_mul 2).mul_const P.e
  refine le_of_tendsto ((ha.ray hb).add hlim) ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
  have hl := hc.line hs hg hδ.1 hδ.2.le
  rwa [total,total,one_fuel (ha.add (hb.smul hδ.1.le)).base,
    one_fuel (ha.add (hb.smul ht.le)).base] at hl

end Packet

/-- A scalar model whose usable chains are exactly a specified class. -/
structure Fresh (ok : ∀ {n}, FlagChain L n → Prop)
    (p : L → Prop) (d : L → ℝ) : Prop where
  model : ∃ D, Models p d D
  iff {n} (G : FlagChain L n) : Usable G p d ↔ ok G

namespace Fresh

variable {ok : ∀ {n}, FlagChain L n → Prop}
  {p : L → Prop} {d : L → ℝ}

lemma add_ticket (h : Fresh ok p d) (x : L) {s : ℝ} (hs : 0 ≤ s) :
    Fresh ok p (d + s • ticket x) := by
  obtain ⟨D,hm⟩ := h.model
  exact ⟨⟨_,hm.add_ticket ⟨s,hs⟩ x⟩,
    fun G => ((Bonus.of_ticket x hs).usable_iff hm.goodRaw).trans (h.iff G)⟩

lemma trusted [ScalarMesh.{u}] (h : Fresh ok p d) : Trusted ok p d where
  usable := (h.iff _).mpr
  refine hg _ hε := by
    obtain ⟨_,hm⟩ := h.model
    have hu := (h.iff _).mpr hg
    obtain ⟨m,F,_,hp⟩ := polish_mesh hm hu hε
    exact ⟨m,F,(h.iff _).mp ⟨hu.raw,hp.all,hp.exact.trans_ne hu.finite⟩,hp⟩

end Fresh

open Packet Lor Chart

namespace WeakAX

variable {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}

def ok (c : Chart L ι) {n} (G : FlagChain L n) : Prop :=
  ∀ X ∈ interior (tests ι), Usable G c.reg (c.d X)

variable (h : WeakAX c κ e)
include h

omit [CutOK L] in
lemma fresh {X} (hx : X ∈ interior (tests ι)) :
    Fresh (ok c) c.reg (c.d X) where
  model := h.closed X hx
  iff G := ⟨fun hu Y hy => ⟨c.goodRaw (interior_subset hy),hu.all,
    h.propagate G hu.all X hx hu.finite Y hy⟩, fun hg => hg X hx⟩

lemma ok_one : ok c FlagChain.one :=
  fun _ hx => one_usable (h.toBaseAX.warm (interior_subset hx))

variable {I J : Type} [Fintype I] [Fintype J]
  {X : Probes ι I} {Y : Probes ι J}
  [ScalarMesh.{u}]

lemma safe (hx : X.test ∈ interior (tests ι)) {R}
    (hr : (c.packet κ e X Y).Reach (Permit c.reg) R) :
    Safe (ok c) c.reg R := by
  intro p hp
  apply Fresh.trusted
  induction hr with
  | refl =>
    rw [show (c.packet κ e X Y).dot p = c.d (X.pairTest Y κ p) from
      funext fun _ => X.pair_val Y p _]
    exact h.fresh (X.pairTest_int Y h.coeff hx hp)
  | one _ ha ih =>
    rw [dot_one]
    exact ih.add_ticket _ (hp.1.pair_nonneg ha.2)

lemma certified (hx : X.test ∈ interior (tests ι)) (hy : Y.test ∈ interior (tests ι)) :
    Certified (ok c) c.reg (c.packet κ e X Y) := by
  have he : (c.packet κ e X Y).dot (0,1,0) = c.d X.test := by
    rw [dot_line,zero_smul,add_zero]; rfl
  refine Weak.certified ?_ (causal_axial (s:=0) le_rfl zero_le_one) ?_ ?_
    (h.safe hx .refl)
  · obtain ⟨C,hC⟩ := h.bound _ hx _ hy
    refine ⟨C,?_⟩
    intro n G hg
    rw [he,c.balance_packet G κ e X Y h.toBaseAX.nonneg]
    exact hC G (hg _ hx).all (hg _ hx).finite
  · intro hh
    exact one_ne_zero (congrArg (fun p => p.2.1) hh)
  · rw [he]
    exact (h.fresh hx).trusted

lemma ax : AX c κ e := by
  apply ofPD h.toBaseAX
  intro I J _ _ X Y hx hy
  rw [rect_iff_reach]
  intro R hr
  obtain ⟨ha,hb⟩ := warm_reach (h.toBaseAX.warm X.mem) (h.toBaseAX.warm Y.mem) hr
  have hp : (c.packet κ e X Y).Reach (Permit c.reg) R := by
    obtain ⟨_,_,_,_,hh,rfl⟩ := hr.exists_charge
    exact Reach.refl.charge (fun i => ⟨(hh i).1,(hh i).2.causal⟩)
  exact ((h.certified hx hy).reach (h.safe hx) hp).rect (h.safe hx hp) h.ok_one ha hb

end WeakAX

theorem EnergyTheory.of_mesh [ScalarMesh.{u}] : EnergyTheory.{u} where
  criterion h := h.ax
  ofPD := Chart.ofPD
  good h _ _ _ hg hx := h.good_of_finite hg hx
  grade h := h.grade
  centerGrade h := h.centerGrade
  legal h := h.legal
  refine h hc := h.refinement hc
