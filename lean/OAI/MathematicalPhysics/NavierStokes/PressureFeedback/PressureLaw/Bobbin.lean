module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.RouterAndNodalStability


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale] {ι κ α : Type} [Index ι] [Index κ]

/-! ## Convenience for sum indices -/

section
variable {X E : Type} {X₀ E₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

theorem Select.sum_cases {f : ι ⊕ κ → α}
    (hl : Select (fun i => f (.inl i))) (hr : Select (fun j => f (.inr j))) : Select f := by
  rw [← Sum.elim_comp_inl_inr f]
  exact hl.sum_elim hr

theorem Varies.sum_cases {f : ι ⊕ κ → E}
    (hl : Varies (fun i => f (.inl i))) (hr : Varies (fun j => f (.inr j))) : Varies f := by
  rw [← Sum.elim_comp_inl_inr f]
  exact hl.sum_elim hr

theorem Bill.sum_cases {b : Box X} {f : ι ⊕ κ → X → E} {A : ℝ}
    (hl : Bill b (fun i => f (.inl i)) A) (hr : Bill b (fun j => f (.inr j)) A) : Bill b f A := by
  rw [← Sum.elim_comp_inl_inr f]
  exact hl.sum_elim hr

end

namespace Spool
open Scatter

variable {b : Box AsymptoticVector3} {Q : Set AsymptoticVector3} {B : ℝ}

/-! ## Operations on varying wires -/

namespace Thread
variable {f : ι → Wire}

theorem pull (h : Thread b Q B f) {u : κ → ι} (hu : Change u) :
    Thread b Q B (fun i => f (u i)) where
  src := h.src.pull hu
  dst := h.dst.pull hu
  axis := h.axis.pull hu
  degree := h.degree.pull hu
  pre := ⟨h.pre.bill.pull hu, fun _ => h.pre.inside _⟩
  post := ⟨h.post.bill.pull hu, fun _ => h.post.inside _⟩

theorem turn (h : Thread b Q B f) : Thread b Q B (fun i => (f i).turn) where
  src := h.dst.map Terminal.flip
  dst := h.src.map Terminal.flip
  axis := h.axis.ni.neg
  degree := h.degree
  pre := h.post
  post := h.pre

theorem relax (h : Thread b Q B f) {b' B'} (hb : b.Gives b') (hB : B ≤ B') :
    Thread b' Q B' f :=
  ⟨h.src, h.dst, h.axis, h.degree,
    ⟨(h.pre.bill.restrict hb).mono hB, fun i x hx => h.pre.inside i x (hb.sub hx)⟩,
    ⟨(h.post.bill.restrict hb).mono hB, fun i x hx => h.post.inside i x (hb.sub hx)⟩⟩

theorem sum {g : ι ⊕ κ → Wire}
    (hl : Thread b Q B (fun i => g (.inl i))) (hr : Thread b Q B (fun j => g (.inr j))) :
    Thread b Q B g where
  src := .sum_cases hl.src hr.src
  dst := .sum_cases hl.dst hr.dst
  axis := .sum_cases hl.axis hr.axis
  degree := .sum_cases hl.degree hr.degree
  pre := ⟨.sum_cases hl.pre.bill hr.pre.bill,
    fun | .inl _ => hl.pre.inside _ | .inr _ => hr.pre.inside _⟩
  post := ⟨.sum_cases hl.post.bill hr.post.bill,
    fun | .inl _ => hl.post.inside _ | .inr _ => hr.post.inside _⟩

theorem select {d : ι → α} (hd : Select d) {g : α → ι → Wire} (h : ∀ a, Thread b Q B (g a)) :
    Thread b Q B (fun i => g (d i) i) where
  src := hd.select fun a => (h a).src
  dst := hd.select fun a => (h a).dst
  axis := hd.branch fun a => (h a).axis
  degree := hd.select fun a => (h a).degree
  pre := ⟨hd.bill fun a => (h a).pre.bill, fun _ => (h _).pre.inside _⟩
  post := ⟨hd.bill fun a => (h a).post.bill, fun _ => (h _).post.inside _⟩

end Thread

/-! ## Paths and prefixes -/

theorem wire_in {w : Pathway} {k : ℕ} (hk : k < w.length) : wire w k = w[k] := by
  simp [wire, hk]

theorem wire_out {w : Pathway} {k : ℕ} (hk : w.length ≤ k) : wire w k = dummy := by
  simp [wire, hk]

theorem wire_turn (w : Pathway) (k : ℕ) :
    wire w.turn k = (wire w (if k < w.length then w.length - 1 - k else k)).turn := by
  split_ifs with h
  · rw [wire_in (by simpa), wire_in (by omega)]
    simp [Way.turn, List.getElem_reverse]
  · rw [wire_out (by simpa using le_of_not_gt h), wire_out (le_of_not_gt h)]
    unfold dummy Edge.turn
    simp

/-- Taking one more wire; used for exact and perturbed runs. -/
theorem take_succ {w : Pathway} {k : ℕ} (hk : k < w.length) :
    w.take (k + 1) = w.take k ++ [wire w k] := by
  rw [wire_in hk]
  exact List.take_succ_eq_append_getElem hk

/-- Terminal reached after k wires, counting the initial boundary p. -/
def boundary (p : Terminal) (w : Pathway) : ℕ → Terminal
  | 0 => p
  | k + 1 => (wire w k).dst

section
variable {D : (AsymptoticVector3 → Duo) → Prop} {p q : Terminal} {w : Pathway}

private theorem boundary_cons (e : Wire) (k : ℕ) :
    boundary p (e :: w) (k + 1) = boundary e.dst w k := by
  cases k with
  | zero => rfl
  | succ k => simp [boundary, wire]

theorem wire_spec (h : w.OK D p q) {k} (hk : k < w.length) :
    (wire w k).src = boundary p w k ∧ (wire w k).OK D := by
  induction w generalizing k p with
  | nil => simp at hk
  | cons e w ih => cases k with
    | zero => exact ⟨h.1.symm, h.2.1⟩
    | succ k =>
      rw [boundary_cons]
      simpa [wire] using ih h.2.2 (k := k) (by simpa using hk)

theorem boundary_end (h : w.OK D p q) : boundary p w w.length = q := by
  induction w generalizing p with
  | nil => exact h
  | cons e w ih => rw [List.length_cons, boundary_cons]; exact ih h.2.2

private theorem upgrade (h : w.OK (fun _ => True) p q)
    (hw : ∀ k, D (wire w k).pre ∧ D (wire w k).post) : w.OK D p q := by
  induction w generalizing p with
  | nil => exact h
  | cons e w ih =>
    obtain ⟨rfl, t, tail⟩ := h
    exact ⟨rfl, ⟨t.lower, t.upper, t.degree, t.gain, t.axis, (hw 0).1, (hw 0).2⟩,
      ih tail fun k => by simpa [wire] using hw (k + 1)⟩

end

/-! ## Varying paths -/

namespace Strand
variable {p q : ι → Terminal} {w : ι → Pathway}

theorem pull (h : Strand b Q B p q w) {u : κ → ι} (hu : Change u) :
    Strand b Q B (fun i => p (u i)) (fun i => q (u i)) (fun i => w (u i)) where
  ok _ := h.ok _
  length _ := h.length _
  varies := h.varies.pull hu
  fees k := (h.fees k).pull hu

theorem fees_at (h : Strand b Q B p q w) {k : ι → ℕ} (hk : Select k) :
    Thread b Q B (fun i => wire (w i) (k i)) :=
  Thread.select hk h.fees

theorem turn (h : Strand b Q B p q w) :
    Strand b Q B (fun i => (q i).flip) (fun i => (p i).flip) (fun i => (w i).turn) where
  ok i := (h.ok i).turn
  length i := by simpa using h.length i
  varies := by simpa using h.varies
  fees k := by
    simp only [wire_turn]
    exact (h.fees_at (h.varies.map fun n => if k < n then n - 1 - k else k)).turn

theorem relax (h : Strand b Q B p q w) {b' B'} (hb : b.Gives b') (hB : B ≤ B') :
    Strand b' Q B' p q w :=
  ⟨h.ok, h.length, h.varies, fun k => (h.fees k).relax hb hB⟩

theorem sum {p q : ι ⊕ κ → Terminal} {w : ι ⊕ κ → Pathway}
    (hl : Strand b Q B (fun i => p (.inl i)) (fun i => q (.inl i)) (fun i => w (.inl i)))
    (hr : Strand b Q B (fun j => p (.inr j)) (fun j => q (.inr j)) (fun j => w (.inr j))) :
    Strand b Q B p q w where
  ok := fun | .inl _ => hl.ok _ | .inr _ => hr.ok _
  length := fun | .inl _ => hl.length _ | .inr _ => hr.length _
  varies := .sum_cases hl.varies hr.varies
  fees k := .sum (hl.fees k) (hr.fees k)

theorem source (h : Strand b Q B p q w) (hq : KSet Q) (sq : Q ⊆ b.U) (i) :
    (w i).OK (Source b.U) (p i) (q i) :=
  upgrade (h.ok i) fun k => by
    have s := h.fees k
    exact ⟨⟨(s.pre.bill.tab i).reg, Q, hq, sq, s.pre.inside i⟩,
      ⟨(s.post.bill.tab i).reg, Q, hq, sq, s.post.inside i⟩⟩

theorem edge (h : Strand b Q B p q w) (i) (k : ℕ) :
    (wire (w i) k).OK (fun _ => True) := by
  rcases lt_or_ge k (w i).length with hk | hk
  · exact (wire_spec (h.ok i) hk).2
  rw [wire_out hk]
  constructor <;> simp [dummy, hub]

open Loom

/-- Run the paths in parallel, only advancing active paths at each step.
This preserves joint regularity in index and space. -/
theorem run_store [Params] [Projection] [Loom] {P}
    (h : Strand (Box.jet Ω P) v.Q B p q w)
    {d} (hd : Change d)
    {f} (hf : Store Ω f) :
    Store Ω (fun i => (w i).run (g.shot (time (d i))) Ω (f i)) := by
  let apply (n : ℕ) i := Way.run ((w i).take n) (g.shot (time (d i))) Ω (f i)
  suffices h' : ∀ n, Store Ω (apply n) from
    (h' 4).congr fun i _ _ => by simp [apply, List.take_of_length_le (h.length i).2]
  intro n
  induction n with
  | zero => simpa [apply] using hf
  | succ n ih =>
    have s := h.fees n
    have next : Store Ω (fun i => (wire (w i) n).run (g.shot (time (d i))) Ω (apply n i)) :=
      vie.store_gate board (time_varies.pull hd) (fun i => time_mem (d i))
        (s.src.varies (fun p => fixed p.station)).store
        (s.dst.varies (fun p => fixed p.station)).store
        s.pre.bill.store s.post.bill.store venue.law QΩ
        s.pre.inside s.axis s.degree ih
    refine ((h.varies.map (n < ·)).store_ite next ih).congr ?_
    intro i x _
    dsimp [apply]
    split
    · next hn => rw [take_succ hn, Way.run_append]; rfl
    · next hn => rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

end Strand
end Spool

/-! ## Rack operations -/

theorem Store.dot3 {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {U : Set X} {u v : ι → X → AsymptoticVector3} (hu : Store U u) (hv : Store U v) :
    Store U (fun i x => u i x ⬝ᵥ v i x) :=
  RegularOn.sum (fun k _ => (hu.joint.apply k).mul (hv.joint.apply k))

namespace Spool
open Scatter

lemma station_natural [Params] {v : Venue} {g : Vie}
    (day : Day v g) {t : 𝓡} (ht : t ∈ v.b.U) (w : Station) :
    Natural v.b t (g.L.cmd t (fun _ => fixed w)) :=
  Performs.cmd.natural day.venue.board ht (z := (g.L, fun _ => fixed w))
    (day.vie.regL.prod (.const _))

open Loom
variable [Params] [Loom] {r : Rack ι} {K : Set AsymptoticVector3} {when_ : Node → 𝓡 → Prop}

theorem Rack.OK.emitStore [Projection] (h : r.OK K when_)
    {f} (hf : Store Ω f) :
    Store Ω (fun i => (r i).emit i.1 (f i)) :=
  h.path.run_store Change.id.fst (h.source.store.dot3 hf)

namespace Rack.OK
variable (h : r.OK K when_) {t : 𝓡} (ht : t ∈ b.U)
include h ht

theorem commandStore : Store b.dom (fun i => (r i).command t) :=
  h.tip.store (fun w => (station_natural day ht w.station).store h.profile.store)

theorem commandHolds (i) : b.Holds v.R ((r i).command t) :=
  (station_natural day ht _).holds (h.support i)

end Rack.OK
end Spool
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
