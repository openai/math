module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Copy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Strip.Concert
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Recipe

/-! Motion through recipes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology Thin Desk Strip
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens]

/-! File responses as motion notes. Independence of realizations. -/

section
variable [VerticalSystem] {V : Venue}

namespace File
variable {F : File V} {r : Rod V F.A.C F.L} {o : Pole} {e : ℝ}

lemma response_limit (ρ : F.A.C → ℕ) (d : ℝ) :
    Tendsto (rise F.q r false (d*o.sign)) (flow ρ) (𝓝 (d*e)) ↔
      Tendsto (fun σ ↦
        (F.q.moved r (σ ∘ ρ) (d*o.sign)).rate - (F.pad ρ σ).rate) through (𝓝 (d*e)) := by
  simp only [flow, tendsto_map'_iff, Function.comp_def, rise, solo_no]
  rfl

lemma Response.move (h : F.Response r o e)
    {ρ} (hr : F.A.Realizes ρ) (d) :
    Note F.q (flow ρ) r false (d*o.sign) (d*e) := by
  have up (d) := (response_limit ρ d).mpr (h.tends _ hr d)
  exact ⟨up d, by simpa using up (-d)⟩

lemma Response.copy (h : F.Response r o e)
    (back : F.Back false (F.q - {r}) r o) {ρ} (hr : F.A.Realizes ρ)
    (d : ℝ) (hd : 0 ≤ d) :
    Note F.q (flow ρ) r true (d*o.sign) (d*e) := by
  refine ⟨?_, (h.move hr d).undo⟩
  simp only [flow, tendsto_map'_iff, Function.comp_def, rise, h.slot.solo_yes]
  exact h.tends_copy back tsub_le_self hr d hd

end File

instance {C : Type} (ρ : C → ℕ) : (flow ρ).NeBot := by unfold flow; infer_instance

namespace File

lemma Smooth.edged [Kit V] {F : File V} (h : F.Smooth) : F.Edged where
  sep := h.sep
  deficit_tends := h.loss
  summable := h.summable
  sends f b l := fun {_} hr {_} hd {_} high ↦ (f.tends_copy b l hr _ hd).eventually (gt_mem_nhds high)
  response_of_one := by
    intro r o e m a t ρ hr lim
    obtain ⟨_, u⟩ := h.slope
    refine ⟨m, a, t, fun τ ht d ↦ (response_limit _ _).mp ?_⟩
    have k : Slot F.q r := ⟨⟨a, t⟩, m⟩
    simpa using k.transfer h.sep (f := LinearMap.id) (u hr) (u ht)
      (by simpa using (response_limit _ _).mpr (lim d))

end File
end

/-! Price of a solo pass at idle tail. -/

section
variable [VerticalSystem] {V : Venue}

namespace Strip
variable {C D L M : Type} [Finite L] [Finite M]
  {q : Quiver V C L} {v : Rod V C L}

lemma pitch_send (v : Rod V C L) (f : C → D) (g : M → L) (d x z) :
    pitch (v.send f g d) x z = ((pitch v (x ∘ f) z).pull g).vert (d x) := by
  simp only [pitch, Rod.code_send, Rod.y_send, LinearMap.add_apply, Dial.wire_apply]
  rw [axis, axis, pull_record, ← axis, ← axis, vert_axis, add_right_comm]

lemma Slot.solo_send (h : Slot q v) (f : C → D) (g : M → L) (d k x z) :
    solo (q.send f g d) (v.send f g d) k x z =
      ((solo q v k (x ∘ f) z).pull g).vert (d x) := by
  rw [solo, ← Quiver.send_singleton, ← Quiver.send_sub _ _ _ h.sub, Quiver.board_send, solo]
  cases k <;> simp [part, pitch_send]

lemma solo_add (m : v ∈ q) (b : Quiver V C L) (k x z) :
    solo (q + b) v k x z = b.board x ⊔ solo q v k x z := by
  rw [solo, solo, ← tsub_add_eq_add_tsub (by simpa : ({v} : Quiver V _ _) ≤ q),
    Quiver.board_add, sup_comm _ (b.board x), sup_assoc]

end Strip

namespace Step

variable {I : Type} [Finite I] {u : I → Bundle V} (s : Step u)
  {i : I} {v : Rod V (u i).file.A.C (u i).file.L}

private lemma ports_disjoint
    (h : ({v} + {(u i).port} : Quiver V _ _) ≤ (u i).file.q) :
    {s.pass i v} + s.ports ≤ s.incoming := by
  unfold ports incoming
  rw [finsum_split _ i, ← add_assoc]
  conv_rhs => rw [finsum_split _ i]
  apply add_le_add
  · unfold pass
    rw [← Quiver.send_singleton, ← Quiver.send_singleton, ← Quiver.send_add]
    exact Quiver.send_mono _ _ _ _ _ h
  · cases nonempty_fintype I
    simp only [finsum_eq_sum_of_fintype]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Multiset.singleton_le]
    exact Quiver.mem_send _ _ _ _ (u _).mem

private lemma solo_idle [Kit V] (m : v ∈ (u i).file.q) (free : s.Free i v)
    (k x z) :
    solo s.file.q (s.pass i v) k (s.seed x) z =
      solo s.incoming (s.pass i v) k (s.seed x) z := by
  rw [s.file_q, solo_add (s.pass_incoming i m)]
  refine sup_eq_right.mpr ?_
  rcases free with nil|h
  · simp [s.outputs_eq, nil]
  refine (s.outputs_idle (s.seed_extra x)).trans (le_sup_of_le_left ?_)
  exact Quiver.board_mono _ _ (disjoint_sub (s.ports_disjoint h)) _

private lemma solo_gather (h : Slot (u i).file.q v) {k x z}
    (g : ∀ j, Pad V (u j).file.L)
    (here : g i = solo (u i).file.q v k (x ∘ s.slot i) z)
    (there : ∀ j, j ≠ i → g j = (u j).file.q.board (x ∘ s.slot j)) :
    solo s.incoming (s.pass i v) k x z = s.gather x g := by
  rw [incoming, finsum_split _ i, pass, solo_add (Quiver.mem_send _ _ _ _ h.mem),
    h.solo_send, Quiver.board_finsum]
  rw [gather, stacked]
  conv_rhs => rw [Strip.iSup_split _ i, here]
  congr 1
  · exact iSup_congr (fun j ↦ by rw [there _ j.prop, Quiver.board_send, Pad.vert_pull]; rfl)
  · exact Pad.vert_pull ..

private lemma gather_sub (x) (i : I) (f g : ∀ j, Pad V (u j).file.L)
    (hf : ∀ j, (f j).Nice) (hg : ∀ j, (g j).Nice)
    (same : ∀ j, j ≠ i → f j = g j) :
    (s.gather x f).rate - (s.gather x g).rate = (f i).rate - (g i).rate := by
  rw [s.gather_rate x f hf, s.gather_rate x g hg, finsum_split _ i,
    finsum_split (fun j ↦ (g j).rate) i]
  rw [finsum_congr (fun j : {j // j ≠ i} ↦ congrArg Pad.rate (same j j.prop)),
    add_sub_add_right_eq_sub]

lemma gather_change [Kit V] (sm : ∀ j, (u j).file.Smooth)
    (x) (i : I) (a : Pad V (u i).file.L) (ha : a.Nice)
    (b : Pad V s.L)
    (changeOne : ∀ f : ∀ j, Pad V (u j).file.L, f i = a →
      (∀ j, j ≠ i → f j = (u j).file.q.board (sap u j x)) →
      b = s.gather (s.seed x) f) :
    b.rate - (s.file.q.board (s.seed x)).rate = a.rate - ((u i).file.q.board (sap u i x)).rate := by
  let g := fun j ↦ (u j).file.q.board (sap u j x)
  let f := Function.update g i a
  have here : f i = a := Function.update_self ..
  have same : ∀ j, j ≠ i → f j = g j :=
    fun _ hj ↦ Function.update_of_ne hj _ _
  have hg : ∀ j, (g j).Nice := fun j ↦ Kit.nice (sm j).sep _
  have hf : ∀ j, (f j).Nice := by
    intro j
    by_cases e : j = i
    · subst j
      rw [here]
      exact ha
    rw [same j e]
    exact hg _
  rw [s.board_seed, changeOne f here same, s.gather_sub _ _ f g hf hg same, here]

lemma rise_pass [Kit V] (sm : ∀ j, (u j).file.Smooth)
    (h : Slot (u i).file.q v) (free : s.Free i v) (k z x) :
    rise s.file.q (s.pass i v) k z (s.seed x) =
      rise (u i).file.q v k z (sap u i x) := by
  rw [rise, s.solo_idle h.mem free, rise]
  refine s.gather_change sm x i _ ?_ _ ?_
  · exact h.nice (sm i).sep ..
  · intro f here same
    exact s.solo_gather h (k := k) (x := s.seed x) (z := z) f here same

end Step
end

/-! Responses passing through a step. -/

variable [VerticalSystem] {V : Venue}

namespace Step

variable {I : Type} [Finite I] {u : I → Bundle V} (s : Step u)
  {i : I} {v : Rod V (u i).file.A.C (u i).file.L}

lemma pass_slot (h : Slot (u i).file.q v) :
    Slot s.file.q (s.pass i v) :=
  ⟨⟨by simp [pass, h.axial], by simp [pass, h.free]⟩, s.pass_mem i h.mem⟩

def fringe (ρ : s.frame.C → ℕ) := flow (ρ ∘ Sum.inl)

instance (ρ : s.frame.C → ℕ) : (s.fringe ρ).NeBot := by
  unfold fringe
  infer_instance

variable [Kit V] (sm : ∀ j, (u j).file.Smooth)
include sm

/-- A solo note in just the input passes to a note in the recipe
at zero fresh scales, along the input scale filter. -/
lemma pass_note (h : Slot (u i).file.q v) (free : s.Free i v)
    (ρ : s.frame.C → ℕ)
    {k z p} (n : Note (u i).file.q (flow (ρ ∘ s.slot i)) v k z p) :
    Note s.file.q ((s.fringe ρ).map s.seed) (s.pass i v) k z p := by
  constructor
  · simp only [fringe, flow, tendsto_map'_iff, Function.comp_def, s.rise_pass sm h free]
    exact tendsto_map'_iff.mp n.go
  · simp only [fringe, flow, tendsto_map'_iff, Function.comp_def, s.rise_pass sm h free]
    exact tendsto_map'_iff.mp n.undo

lemma fringe_flat {ρ} (r : s.frame.Realizes ρ) :
    ∃ m, Flat (s.file.q.sheet none ∘ s.seed) m (s.fringe ρ) := by
  obtain ⟨m, hm⟩ := s.seed_span sm
  exact ⟨m, hm (s.root_realizes r)⟩

lemma pass_limit (h : Slot (u i).file.q v) (free : s.Free i v)
    {ρ} (r : s.frame.Realizes ρ)
    {k z p} (n : Note (u i).file.q (flow (ρ ∘ s.slot i)) v k z p) :
    Tendsto (rise s.file.q (s.pass i v) k z) (flow ρ) (𝓝 p) := by
  obtain ⟨m, a⟩ := s.fringe_flat sm r
  intro H hH
  change ∀ᶠ σ in through, rise s.file.q (s.pass i v) k z (project ρ σ) ∈ H
  rw [eventually_stitch (seam (ρ ∘ Sum.inl))]
  simp only [s.seed_cut r]
  exact Eventually.of_forall fun τ ↦
    (s.pass_slot h).concert (s.sep_smooth sm) a (s.pass_note sm h free ρ n)
      (s.sprout (project _ τ)) hH

lemma passes {o e} (h : (u i).file.Response v o e) (free : s.Free i v) :
    s.file.Response (s.pass i v) o e := by
  have slot := s.pass_slot h.slot
  exact ⟨slot.mem, slot.axial, slot.free, fun _ r d ↦ (File.response_limit _ _).mp
    (s.pass_limit sm h.slot free r (h.move (s.realizes_slot r i) d))⟩

end Step

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
