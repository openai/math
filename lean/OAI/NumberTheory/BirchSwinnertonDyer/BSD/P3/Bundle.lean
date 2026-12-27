module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Hub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PGuard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Complete

/-! # Building a hub

To build a hub it suffices to construct actions on the base family of
windows and prove the simultaneous approximation property there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Topology Filter

namespace BSD.P3
open Marker SharedCat

namespace Marker.Ops

variable {K : Type*} {ι : Type*} {S : ι → Type*}

def pi (O : ∀ i, Ops K (S i)) : Ops K (∀ i, S i) where
  proj u I i := (O i).proj u I
  repl u a I i := (O i).repl u a I

variable [Zero K] [Inv K] {U : K → Prop} [∀ i, Ring (S i)]

lemma Laws.pi {O : ∀ i, Ops K (S i)} (h : ∀ i, (O i).Laws U) : (Ops.pi O).Laws U where
  proj_eq _ _ := funext fun i => (h i).proj_eq ..
  proj_span _ := funext fun i => (h i).proj_span _
  proj_flip _ _ := funext fun i => (h i).proj_flip ..
  tay_zero _ _ := funext fun i => (h i).tay_zero ..
  tay_absorb _ _ _ _ hd := funext fun i => (h i).tay_absorb _ _ hd
  proj_repl hd hc := funext fun i => (h i).proj_repl hd hc
  repl_proj hd hc := funext fun i => (h i).repl_proj hd hc
  repl_tay hd hc := funext fun i => (h i).repl_tay hd hc
  tay_repl hd hc := funext fun i => (h i).tay_repl hd hc
  repl_flip hd hc := funext fun i => (h i).repl_flip hd hc

  tay_absorb' _ _ _ _ hd := funext fun i => (h i).tay_absorb' _ _ hd
  repl_comm hn _ _ _ _ := funext fun i => ((h i).repl_comm hn ..).eq

end Marker.Ops


namespace Marker.Ops

variable {K R S : Type*} [Ring R] [Ring S] [TopologicalSpace R] [TopologicalSpace S]
  [IsTopologicalRing R] [IsTopologicalRing S]

lemma mem_closure_genRing_of_map (φ : R →+* S) (he : IsClosedEmbedding φ) (N : ℕ)
    (O : Ops K R) {x : R} (hx : φ x ∈ ((O.map φ).genRing N).topologicalClosure) :
    x ∈ (O.genRing N).topologicalClosure := by
  let B := (O.genRing N).topologicalClosure.map φ
  have hB : IsClosed (B : Set S) := he.isClosedMap _ isClosed_closure
  have hs : (O.map φ).genRing N ≤ B :=
    (genRing_le ..).mpr fun u hu a I => ⟨_,subset_closure (O.repl_mem hu a I),rfl⟩
  obtain ⟨y,hy,hxy⟩ := closure_minimal hs hB hx
  exact he.injective hxy ▸ hy

lemma mem_lateRing_of_map (φ : R →+* S) (he : IsClosedEmbedding φ)
    (O : Ops K R) {x : R} (hx : φ x ∈ (O.map φ).lateRing) : x ∈ O.lateRing :=
  Subring.mem_iInf.mpr fun N =>
    mem_closure_genRing_of_map φ he N O ((lateRing_le ..) hx)

end Marker.Ops

namespace WindowActions

variable {p : Nat.Primes} {ι : Type*} {S : ι → Type*} [∀ i, Ring (S i)]
  (A : ∀ i, WindowActions p (S i))

def pi : WindowActions p (∀ i, S i) where
  marker := Ops.pi fun i => (A i).marker
  place s i := (A i).place s
  time := Events.pi fun i => (A i).time
  t := RingHom.pi fun i => (A i).t


lemma pi_eval (i : ι) (k) : (pi A).eval k i = (A i).eval k := by cases k <;> rfl

lemma pi_map (i : ι) : (pi A).map (Pi.evalRingHom _ i) = A i := rfl

lemma Laws.pi (h : ∀ i, (A i).Laws) : (pi A).Laws where
  marker := Ops.Laws.pi fun i => (h i).marker
  place_top := funext fun i => (h i).place_top
  place_inf _ _ := funext fun i => (h i).place_inf ..
  place_compl _ := funext fun i => (h i).place_compl ..
  time_range := funext fun i => (h i).time_range
  place_comm s k := funext fun i => by simp only [Pi.mul_apply,pi_eval]; exact ((h i).place_comm s _).eq
  time_comm B k := funext fun i => by simp only [Pi.mul_apply,pi_eval]; exact ((h i).time_comm B _).eq
  t_comm x k := funext fun i => by simp only [Pi.mul_apply,pi_eval]; exact ((h i).t_comm x _).eq

end WindowActions

namespace WindowActions

variable {p : Nat.Primes} {R S : Type*} [Ring R] [Ring S]

lemma Laws.of_injective {A : WindowActions p R} (φ : R →+* S)
    (hi : Function.Injective φ) (h : (A.map φ).Laws) : A.Laws where
  marker := Ops.Laws.of_injective φ hi h.marker
  place_top := hi (by rw [map_one]; exact h.place_top)
  place_inf _ _ := hi (by rw [map_mul]; exact h.place_inf ..)
  place_compl _ := hi (by rw [map_sub,map_one]; exact h.place_compl ..)
  time_range := hi (by rw [map_one]; exact h.time_range)
  place_comm _ _ := hi (by rw [map_mul,map_mul,←map_eval]; exact h.place_comm ..)
  time_comm _ _ := hi (by rw [map_mul,map_mul,←map_eval]; exact h.time_comm ..)
  t_comm _ _ := hi (by rw [map_mul,map_mul,←map_eval]; exact h.t_comm ..)

variable [TopologicalSpace R] [TopologicalSpace S]

lemma Late.of_closedEmbedding [IsTopologicalRing R] [IsTopologicalRing S]
    {A : WindowActions p R} (φ : R →+* S) (he : IsClosedEmbedding φ)
    (h : (A.map φ).Late) : A.Late where
  place _ := Ops.mem_lateRing_of_map φ he _ (h.place _)
  time _ := Ops.mem_lateRing_of_map φ he _ (h.time _)
  t _ := Ops.mem_lateRing_of_map φ he _ (h.t _)

end WindowActions


namespace WindowActions

universe u

variable {p : Nat.Primes} {R : Type u} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

lemma exists_hub {A : WindowActions p R} (h : A.Laws)
    (hc : A.time.IsCountablyAdditive) (hl : A.Late) :
    ∃ H : WindowHub.{u} p, H.Rep A := by
  let B := (A.marker.genRing 0).topologicalClosure
  have he : IsClosedEmbedding B.subtype :=
    IsClosed.isClosedEmbedding_subtypeVal (show IsClosed (B : Set R) from isClosed_closure)
  have hble : A.marker.lateRing ≤ B := A.marker.lateRing_le 0
  let A' : WindowActions p B := {
    marker := {
      repl := fun u a I => ⟨_,subset_closure (A.marker.repl_mem (Nat.zero_le u.marker.tag) a I)⟩
      proj := fun u I => ⟨_,subset_closure (h.marker.proj_mem (Nat.zero_le u.marker.tag) I)⟩
    }
    place := fun s => ⟨_,hble (hl.place s)⟩
    time := {
      toFun := fun t => ⟨_,hble (hl.time t)⟩
      not_measurable' := fun h => Subtype.ext (A.time.not_measurable h)
      univ' := Subtype.ext A.time.univ
      compl' := fun h => Subtype.ext (A.time.compl h)
      inter' := fun h k => Subtype.ext (A.time.inter h k)
    }
    t := A.t.codRestrict B fun x => hble (hl.t x)
  }
  have e : A'.map B.subtype = A := rfl
  rw [← e] at h hc hl
  have hc' : A'.time.IsCountablyAdditive :=
    fun _ i j => he.tendsto_nhds_iff.mpr (hc i j)
  have hd : Dense (A'.marker.genRing 0 : Set B) :=
    fun x => Ops.mem_closure_genRing_of_map B.subtype he 0 A'.marker x.2
  let H : WindowHub p := {
    ring := B
    acts := A'
    laws := .of_injective _ he.injective h
    late := .of_closedEmbedding _ he hl
    countable := hc'
    dense := hd
  }
  exact ⟨H,B.subtype,he.continuous,e⟩

end WindowActions

end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
