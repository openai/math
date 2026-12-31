module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Band
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Reel

/-!
# From the negative Tate to the primary band

Assumption `Encore` on the primary band marks a seam in the
argument: this summarizes the result of erasure.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

variable {s : Theater K p}
  {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I}
  {x y z : ℕ}
open Gazette

/-- Candidate chambers for erasure. Vertex or edge. -/
def Balcony (x z : ℕ) (k : Set (Paint K)) : Prop :=
  x ≠ z ∧ (k = ∅ ∨ ∃ y H, x ≠ y ∧ y ≠ z ∧ Postcard H ∧ k = {seam x y H})

theorem balcony (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {H : Seam K} (hp : Postcard H) :
    Balcony x z {seam x y H} :=
  ⟨xz,.inr ⟨_,_,xy,yz,hp,rfl⟩⟩

theorem Balcony.tree {k : Set (Paint K)} (h : Balcony x z k) :
    ∃ J, Tree J k ∧ x ∈ J ∧ z ∉ J := by
  rcases h with ⟨xz,rfl | ⟨y,H,xy,yz,hp,rfl⟩⟩
  · exact ⟨_,LoomTree.nil x,by simp,by simp [Ne.symm xz]⟩
  · exact ⟨_,tree_edge xy hp,by simp,by simp [Ne.symm xz,Ne.symm yz]⟩

namespace Band

/-- Plays, and erases faint signals. -/
structure Encore (b : Band s S) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (t : s.g.Medium MonoT) : Prop extends b.Plays ρ where
  seat {x z : ℕ} {k} : Balcony x z k →
    ∀ a c, s.g.Seating s.T t z (b.hall x a c) k

variable {b : Band s S} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
    {t : s.g.Medium MonoT}

theorem Encore.seat_right (h : b.Encore ρ t) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {H : Seam K} (hp : Postcard H) (a c) :
    s.g.Seating s.T t z (b.hall y a c) {seam x y H} := by
  rw [← H.seam_flip]
  exact h.seat (balcony xy.symm yz xz hp.flip) a c

variable {V : Shader p Unit} {d : Band s V} {u : Rib d.staff b.staff}

theorem feed_view (inj : u.Injected d.coat b.coat)
    (x) {r} (a) {c} (h : c ≤ r) (i m) :
    View (d.hall x 0 r) (b.hall x a c)
      ((u.feed x r a c i).op m) (s.g.tune ∅ i () m) := by
  unfold View tune tone listen
  rw [look_empty, look_empty, Ghost.assoc, ← hush_putR, ← hush_putL, ← hush_putL]
  exact (inj.feed x a h i m).hush rfl

theorem Plays.encore (h : b.Plays ρ) (inj : u.Injected d.coat b.coat)
    (erase : ∀ {x z : ℕ} {k}, Balcony x z k →
      ∀ {r}, 0 < r → s.g.Seating s.T t z (d.hall x 0 r) k) :
    b.Encore ρ t where
  toPlays := h
  seat := by
    intro x z k hp a c
    obtain ⟨_,tr,hx,_⟩ := hp.tree
    have hpos : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact (erase hp hpos).reel h.pin tr hx (h.lit ..)
      (fun i => ⟨(),_,feed_view inj x a (le_max_left ..) i⟩)

end Band

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
