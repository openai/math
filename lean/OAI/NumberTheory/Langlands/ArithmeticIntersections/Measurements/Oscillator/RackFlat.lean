module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers

/-!
# Rearranging bundle pairs. Quotes with empty rack.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {L : Type}

/-- Interchange law to combine parallel port isomorphisms. -/
lemma cross_ports {A B A₁ A₂ B₁ B₂ : Bundle s}
    (u : Iso A (A₁ ⊗ᵦ A₂)) (v : Iso B (B₁ ⊗ᵦ B₂)) :
    ∃ w : Iso (A ⊗ᵦ B) ((A₁ ⊗ᵦ B₁) ⊗ᵦ (A₂ ⊗ᵦ B₂)), ∀ i x,
      w.row i x =
        (((u.row i x.1).1, (v.row i x.2).1), ((u.row i x.1).2, (v.row i x.2).2)) := by
  let m : Iso (A₂ ⊗ᵦ B₁ ⊗ᵦ B₂) (B₁ ⊗ᵦ A₂ ⊗ᵦ B₂) :=
    ((Iso.assoc ..).symm.trans (.pair (.comm ..) (.refl _))).trans (.assoc ..)
  exact ⟨(((u.pair v).trans (.assoc ..)).trans (.pair (.refl _) m)).trans
    (Iso.assoc ..).symm, fun _ _ => rfl⟩

private lemma unpair {A B : Bundle s} (h : Nonempty (Iso B .one)) :
    ∃ u : Iso A (A ⊗ᵦ B), ∀ i x, (u.row i x).1 = x := by
  obtain ⟨v⟩ := h
  exact ⟨(Iso.right _).symm.trans (.pair (.refl _) v.symm), fun _ _ => rfl⟩

namespace Frame

variable {N : Type} (f : Frame s) (M : Osc p L) (d : Penalty) (c : Caps)
variable (T : Stamp s p N L) (G : Gate s p L)

/-- Entries when there is no rack. -/
def entries₀ (l : L) (t : T.tag.Val) (i : s.ι)
    (y : f.Indices M.dom c.2 i) (x : f.Indices M.dom c.1 i) :=
  f.kernel M c l i y x (T.val l t i)

def entriesGate₀ (l : L) (t : T.tag.Val × G.I) (i : s.ι)
    (y : f.Indices M.dom c.2 i × G.dst.Row i)
    (x : f.Indices M.dom c.1 i × G.src.Row i) :=
  f.kernel M c l i y.1 x.1 (T.val l t.1 i * G.val l t.2 i y.2 x.2)

lemma src_flat (hn : T.rack = .nil) :
    ∃ u : Iso (f.lhs M d c) (f.src M d c T), ∀ i x, (u.row i x).1 = x := by
  apply unpair
  rw [hn]
  exact ⟨Rack.src_nil⟩

lemma dst_flat (hn : T.rack = .nil) :
    ∃ u : Iso (f.rhs M d c) (f.dst M d c T), ∀ i x, (u.row i x).1 = x := by
  apply unpair
  rw [hn]
  exact ⟨Rack.dst_nil⟩

variable {f M T G} [Finite L] [Process] [Helpers]
variable {D : ProbeData.{1}} {r : Reader s (QpBar p) N D}
variable (law : r.Law (localBudget f p)) (hm : M.Valid) (ht : T.Legal M)
include law hm ht

lemma cap_flat (hn : T.rack = .nil) :
    Valid (localBudget f p) (f.lhs M d c) (f.rhs M d c) T.tag (f.entries₀ M c T) ∧
    r.read (f.lhs M d c) (f.rhs M d c) T.tag (f.entries₀ M c T) =
      f.cap r M d c T := by
  obtain ⟨u, a⟩ := f.src_flat M d c T hn
  obtain ⟨v, b⟩ := f.dst_flat M d c T hn
  refine Helpers.iso law (Process.valid f d c hm ht) u v (.refl _)
    (fun _ _ _ => .rfl) (fun _ => rfl) (fun _ _ => .of_forall fun _ _ _ => ?_)
  rw [entries, T.tile_nil hn, a, b]
  rfl

lemma capGate_flat (hg : G.Legal M) (hn : T.rack = .nil) :
    Valid (localBudget f p) (f.lhs M d c ⊗ᵦ G.src) (f.rhs M d c ⊗ᵦ G.dst)
      (T.tag ⊗ₜₛ G.tag) (f.entriesGate₀ M c T G) ∧
    r.read (f.lhs M d c ⊗ᵦ G.src) (f.rhs M d c ⊗ᵦ G.dst)
      (T.tag ⊗ₜₛ G.tag) (f.entriesGate₀ M c T G) = f.capGate r M d c T G := by
  obtain ⟨u, a⟩ := f.src_flat M d c T hn
  obtain ⟨v, b⟩ := f.dst_flat M d c T hn
  refine Helpers.iso law (Process.validGate f d c hm ht hg)
    (u.pair (.refl _)) (v.pair (.refl _)) (.refl _)
    (fun _ _ _ => .rfl) (fun _ => rfl) (fun _ _ => .of_forall fun _ _ _ => ?_)
  simp [entriesGate₀, entriesGate, T.tile_nil hn, Iso.pair, Iso.refl, a, b]

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
