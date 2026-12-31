module

public import OAI.NumberTheory.Langlands.DG.Cell.Limit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


/-- Prescribed edges. -/
structure Base (K : Shape) where
  fix {i j} (a : K.edge i j) : Prop
  point (i) : fix (K.point i)

variable {C : DGCat} {x y : K.Obj → C.Obj}

def Base.In (B : Base K) (S : Zone K) : Prop :=
  ∀ ⦃i j⦄ ⦃a : K.edge i j⦄, B.fix a → a ∈ S i j

abbrev Band (x y : K.Obj → C.Obj) := ∀ i j, Submodule ℚ (C.hom (x i) (y j))

/-- Coefficient constraint. -/
def InBand (T : Band x y) (p : K.Co C x y) : Prop :=
  ∀ ⦃i j⦄ (a : K.edge i j), val p a ∈ T i j

structure Holds (B : Base K) (T : Band x y) (m : ℤ) (o p : K.Co C x y) : Prop where
  deg : Deg m p
  fixed {i j} {a : K.edge i j} : B.fix a → val p a = val o a
  band : InBand T (p - o)

variable {B : Base K} {T : Band x y} {m : ℤ} {o p : K.Co C x y}

theorem Holds.start (h : Deg m o) : Holds B T m o o :=
  ⟨h,fun _ => rfl, fun _ _ _ => by rw [sub_self,map_zero,LinearMap.zero_apply]; exact zero_mem _⟩

theorem Holds.pt (h : Holds B T m o p) (i) : val p (K.point i) = val o (K.point i) :=
  h.fixed (B.point _)

theorem Holds.sub (h : Holds B T m o p) {S} (s : B.In S)
    {q} (hq : Deg m q) (nq : Null S q) (tq : InBand T q) :

    Holds B T m o (p-q) := by
  refine ⟨h.deg.sub hq, ?_, ?_⟩
  · intro _ _ _ e
    rw [map_sub,LinearMap.sub_apply,nq (s e),sub_zero,h.fixed e]
  · intro _ _ a
    rw [sub_right_comm,map_sub,LinearMap.sub_apply]
    exact sub_mem (h.band a) (tq a)

theorem Arrives.holds {p : ℕ → K.Co C x y} {P}
    (h : Arrives m p P) (t : ∀ k, Holds B T m o (p k)) : Holds B T m o P := by
  refine ⟨h.deg,?_,?_⟩
  · intro _ _ a e
    obtain ⟨k,hk⟩ := (h.atEdge a).exists
    rw [← hk]
    exact (t k).fixed e
  · intro _ _ a
    obtain ⟨k,hk⟩ := (h.atEdge a).exists
    rw [map_sub,LinearMap.sub_apply,← hk,← LinearMap.sub_apply,← map_sub]
    exact (t k).band a

theorem InBand.of_pure
    (h : ∀ {i j} (a : K.edge i j) (r), Deg r a → val p a ∈ T i j) : InBand T p := by
  intro i j a
  induction a using Gr.induction with
  | pure _ _ ha => exact h _ _ ha
  | add _ _ h k => rw [map_add]; exact add_mem h k

inductive IsPt : ∀ {i j}, K.edge i j → Prop where
  | point (i) : IsPt (K.point i)

abbrev Base.points (K : Shape) : Base K := ⟨IsPt,IsPt.point⟩

end Cell
end OAI.NumberTheory.Langlands.DG
