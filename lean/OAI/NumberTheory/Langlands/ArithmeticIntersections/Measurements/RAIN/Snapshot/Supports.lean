module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Soundness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Tokens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackFlat

/-!
# Uniform support through replication
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L'] [Fintype J]

lemma finite (x : Snapshot c B τ L) (a : B) (s t : ℝ) :
    ∃ W, (0,s) ∈ W ∧ (0,t) ∈ W ∧ x.On a W := by
  classical
  let i := Set.finite_range (fun r => ((0,x.src.time r) : Book N))
  let j := Set.finite_range (fun r => ((0,x.dst.time r) : Book N))
  refine ⟨{(0,s),(0,t)} ∪
    (i.toFinset ∪ (j.toFinset ∪ (x.tag a).fmt.support)),
    Finset.mem_union_left _ (Finset.mem_insert_self ..),
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
  exact ⟨fun k => Finset.mem_union_right _ (Finset.mem_union_left _
    (i.mem_toFinset.mpr ⟨k,rfl⟩)),
    fun k => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (j.mem_toFinset.mpr ⟨k,rfl⟩))),
    Tensor.Format.on_iff.mpr fun _ h => Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ h))⟩

variable {W : Finset (Book N)} {s : Scale} {A D : Bundle s}
variable {x y : Snapshot c B τ L} {a : B}

private lemma on_iso (e : Iso A D) (h : D.On W) : A.On W := by
  intro i
  obtain ⟨j,rfl⟩ := e.slot.surjective i
  rw [e.time]
  exact h j

private lemma on_pair (h : A.On W) (k : D.On W) : (A ⊗ᵦ D).On W :=
  fun | .inl i => h i | .inr j => k j

lemma On.pull (hx : x.On a W) (f : L' → L) : (x.pull f).On a W :=
  ⟨hx.src,hx.dst,hx.tag⟩

lemma On.rename (hx : x.On a W) (e : Equiv.Perm Var) : (x.rename e).On a W := by
  obtain ⟨u,v,_⟩ := c.frame.kernel_rename x.osc noPenalty (x.rename e).cap e
  exact ⟨on_iso (u.pair (.refl _)) hx.src, on_iso (v.pair (.refl _)) hx.dst, hx.tag⟩

lemma On.blend (hx : x.On a W) (hy : y.On a W) (wx : x.WF) (wy : y.WF)
    (hd : Disjoint x.osc.dom y.osc.dom) : (x.blend y).On a W := by
  obtain ⟨u,v,_⟩ := c.frame.kernel_union noPenalty (wx.valid a) (wy.valid a) hd
    (a := x.cap) (b := y.cap) Caps.merge_left (Caps.merge_right hd)
  obtain ⟨u',v',_⟩ := x.theme.plate.tile_pair y.theme.plate
  obtain ⟨U,_⟩ := cross_ports u u'
  obtain ⟨V,_⟩ := cross_ports v v'
  refine ⟨on_iso U (on_pair hx.src hy.src), on_iso V (on_pair hx.dst hy.dst), ?_⟩
  intro z hz t u
  rw [split_eqAt]
  exact ⟨hx.tag hz _ _, hy.tag hz _ _⟩

lemma Replica.on {n : ℕ} {z : Snapshot c B τ L'}
    (h : Replica x n z) (wx : x.WF) (hx : x.On a W) : z.On a W := by
  induction h with
  | single => exact hx
  | pull f _ ih => exact ih.pull f
  | rename e _ ih => exact ih.rename e
  | blend h k hd ih ik => exact ih.blend ik (h.wf wx) (k.wf wx) hd

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
