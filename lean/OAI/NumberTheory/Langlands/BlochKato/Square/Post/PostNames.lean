module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Post
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.MPMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# Packet pair support; fresh pairs of arbitrary widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Post

open Langlands

open Section Langlands.ArithmeticIntersections.Packet

open scoped Pointwise

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {X : Type*} [MulAction Sym X] {x : X} {s : Set Wire}
variable (P : Post G ι)

theorem wires_finite : P.wires.Finite := Set.finite_range _
theorem wires_local : Local P.wires := .of_finite P.wires_finite
theorem supported : Supported P := P.supports.supported P.wires_local

@[simp] theorem wires_smul (g : Sym) : (g • P).wires = g • P.wires :=
  Set.range_comp (g • ·) (fun i => (P.get i).wire)

@[simp] theorem wires_swap : P.swap.wires = P.wires := by
  ext w
  constructor
  · rintro ⟨i,rfl⟩; exact P.wire_mem (!i)
  · rintro ⟨i,rfl⟩; exact ⟨!i,by simp⟩

@[simp] theorem wires_reindex {κ : Type} (σ : ι → κ) :
    (P.reindex σ).wires = P.wires := rfl

theorem supports_iff (hs : Local s) : Supports s P ↔ P.wires ⊆ s :=
  ⟨fun h => (hs.supports_iff P.wires_local).mp (h.map wires P.wires_smul), P.supports.mono⟩

theorem wires_apart : Apart P.wires x ↔ Apart P x :=
  ⟨fun h => (h.symm.of_support P.wires_local P.supports).symm,
    fun h => (h.symm.map wires P.wires_smul).symm⟩

theorem apart_wires : Apart x P.wires ↔ Apart x P := by
  rw [apart_comm,wires_apart,apart_comm]

theorem apart_iff :
    Apart P x ↔ ∃ s, Local s ∧ Supports s x ∧ Disjoint s P.wires := by
  rw [← wires_apart, apart_comm, P.wires_local.apart_set]

theorem apart_post (Q : Post G ι) : Apart P Q ↔ Disjoint P.wires Q.wires := by
  rw [← wires_apart, ← Q.apart_wires, P.wires_local.apart_iff Q.wires_local]

theorem apart_ne {P Q : Post G ι} (h : Apart P Q) (i j) :
    (P.get i).wire ≠ (Q.get j).wire :=
  fun e => Set.disjoint_left.mp ((P.apart_post Q).mp h) (P.wire_mem i) (e ▸ Q.wire_mem j)

theorem cut_apart (f) : Apart (P.cut f) x ↔ Apart P x := by
  rw [← wires_apart, wires_cut, wires_apart]

theorem apart_cut (f) : Apart x (P.cut f) ↔ Apart x P := by
  rw [apart_comm, cut_apart, apart_comm]

theorem move_apart (h : Supported x) : ∃ g : Sym, Apart (g • P) x := by
  obtain ⟨_,hs,hx⟩ := h
  obtain ⟨g,hg⟩ := P.wires_local.relocate hs
  exact ⟨g, (apart_iff _).mpr ⟨_, hs,hx,by rw [wires_smul]; exact hg.symm⟩⟩



variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [T2Space G]

variable (G)

theorem exists_mp (j : ι) {a : ℝ} (ha : 0 ≤ a) :
    ∃ f : MP G ι, f.mass = a ∧ f.Jordan ∧ ∀ k ≠ j, f k = 0 := by
  obtain ⟨p,hp,e⟩ := exists_jordan_mass (G := G) ha
  exact ⟨Finsupp.single j p, by simp [e], by simp [hp], by intro k h; simp [h.symm]⟩

theorem exists_fine (w : Width) (j : ι) :
    ∃ P : Post G ι, P.w = w ∧
      ∀ i, (P.get i).base.Jordan ∧ ∀ k ≠ j, (P.get i).base k = 0 := by
  have aux (i : Bool) (c : Copy) :
      ∃ R : Chart G ι, R.wire.copy = c ∧ R.width = w i ∧ R.base.Jordan ∧
      ∀ k ≠ j, R.base k = 0 := by
    obtain ⟨n,hn⟩ := exists_nat_gt (w i)
    let p : Pack := ⟨n+1,c⟩
    have hp : w i ≤ p.size := hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))
    obtain ⟨f,e,h⟩ := exists_mp G j (sub_nonneg.mpr hp)
    exact ⟨⟨p,f⟩, rfl, by show p.size - f.mass = _; rw [e,sub_sub_cancel], h⟩
  obtain ⟨R,eR,wR,hR⟩ := aux false ∅
  obtain ⟨T,eT,wT,hT⟩ := aux true Set.univ
  have ne : R.wire ≠ T.wire := by
    intro e
    rw [e,eT] at eR; exact Set.univ_nonempty.ne_empty eR
  refine ⟨pair R T ne, funext ?_, ?_⟩
  · rintro (_|_)
    · exact wR
    · exact wT
  · rintro (_|_)
    · exact hR
    · exact hT

variable (ι) [Nonempty ι]

theorem exists_w (w : Width) : ∃ P : Post G ι, P.w = w :=
  (exists_fine G w (Classical.ofNonempty : ι)).imp fun _ => And.left

theorem exists_apart (w : Width) (hx : Supported x) :
    ∃ P : Post G ι, P.w = w ∧ Apart P x := by
  obtain ⟨P,rfl⟩ := exists_w G ι w
  obtain ⟨g,h⟩ := P.move_apart hx
  exact ⟨g • P,rfl,h⟩

end OAI.NumberTheory.Langlands.BlochKato.Square.Post
