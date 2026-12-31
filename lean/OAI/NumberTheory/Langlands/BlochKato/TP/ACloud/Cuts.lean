module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Tests

/-! Restricted gauge by tests. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

/-- Predicate on ambient vectors cutting out a subspace with
induced gauge and actual membership on tame elements. -/
structure Cuts (p : X → Prop) : Prop where
  zero : p 0
  sub {r s x y} : x ∈ A.ball r → y ∈ A.ball s →
    p x → p y → p (x-y)
  desmul {r x} {n : ℕ} : 0 < n → x ∈ A.ball r → p (n • x) → p x
  compact (r) : E.Compact (A.ball r ∩ {x | p x})
  move {x} : x ∈ A.tame → p x → ∀ m : E.M, p (m • x)
  reflect {x} : x ∈ A.tame → E.cost {m : E.M | p (m • x)} = 0 → p x

variable {A} {p : X → Prop}

theorem Cuts.neg (c : A.Cuts p) {x r} (hx : x ∈ A.ball r) (hp : p x) : p (-x) := by
  simpa using c.sub (A.zero 0) hx c.zero hp

def Cuts.space (c : A.Cuts p) : ACloud E X where
  ball r := A.ball r ∩ {x | p x}
  stone := A.stone
  torsion := A.torsion
  mono _ _ h _ hx := ⟨A.mono h hx.1,hx.2⟩
  right {x r} h := ⟨A.right fun s w => (h s w).1, (h _ (lt_add_one r)).2⟩
  sep := by simp [A.sep, c.zero]
  compact := c.compact
  neg hx := ⟨A.neg hx.1,c.neg hx.1 hx.2⟩
  add hx hy := ⟨A.add hx.1 hy.1, by
    simpa using c.sub hx.1 (A.neg hy.1) hx.2 (c.neg hy.1 hy.2)⟩
  root hn hx := by
    obtain ⟨y,w,rfl⟩ := A.root hn hx.1
    exact ⟨y,⟨w,c.desmul hn w hx.2⟩,rfl⟩

theorem Cuts.ball (c : A.Cuts p) {x r} :
    x ∈ c.space.ball r ↔ x ∈ A.ball r ∧ p x := Iff.rfl

theorem Cuts.tame (c : A.Cuts p) {x} :
    x ∈ c.space.tame ↔ x ∈ A.tame ∧ p x := by
  constructor
  · intro h
    have hx : x ∈ A.tame := by
      intro d hd
      obtain ⟨r,w⟩ := h d hd
      exact ⟨r,E.payMono w fun _ e => e.1⟩
    refine ⟨hx,c.reflect hx ?_⟩
    refine nonpos_iff_eq_zero.mp (le_of_forall_pos_le_add fun d hd => ?_)
    rw [zero_add]
    obtain ⟨_,w⟩ := h d hd
    exact E.payMono w fun _ e => e.2
  · rintro ⟨hx,hp⟩ d hd
    obtain ⟨r,w⟩ := hx d hd
    exact ⟨r,E.payMono w fun m e => ⟨e,c.move hx hp m⟩⟩

def Cuts.incl (c : A.Cuts p) : c.space.tame →ₗ[E.R] A.tame :=
  Submodule.inclusion (fun _ h => (c.tame.mp h).1)

variable (A)

theorem cuts_all {ι : Sort*} (q : ι → X → Prop) (c : ∀ i, A.Cuts (q i)) :
    A.Cuts (fun x => ∀ i, q i x) where
  zero i := (c i).zero
  sub w z h k i := (c i).sub w z (h i) (k i)
  desmul hn w h i := (c i).desmul hn w (h i)
  compact r := A.compact_criterion _ (A.compact r) q fun i => (c i).compact _
  move w h m i := (c i).move w (h i) m
  reflect w h i := (c i).reflect w (nonpos_iff_eq_zero.mp <|
    E.payMono h.le fun _ k => k i)

theorem cuts_kernel {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (B : ACloud E Y) (f : A.tame →ₗ[E.R] B.tame) :
    A.Cuts (fun x => ∃ h : x ∈ A.tame, (f ⟨x,h⟩:Y) = 0) where
  zero := ⟨A.tame.zero_mem, by change (f 0:Y) = 0; rw [map_zero]; rfl⟩
  sub _ _ := by
    rename_i x y _ _
    rintro ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨A.tame.sub_mem u v, ?_⟩
    change (f (⟨x,u⟩ - ⟨y,v⟩) : Y) = 0
    simp [hu,hv]
  desmul {r x n} hn w h := by
    refine ⟨A.bounded w,B.torsion hn ?_⟩
    obtain ⟨_,h⟩ := h
    change (f (n • ⟨x,A.bounded w⟩) : Y) = 0 at h
    rw [map_nsmul] at h
    simpa using h
  compact := A.compact_linearTest B f E.compact_zero
  move {x} w h m := by
    refine ⟨A.tame.smul_mem (E.of m) w, ?_⟩
    change (f (E.of m • ⟨x,w⟩) : Y) = 0
    obtain ⟨_,h⟩ := h
    rw [f.map_smul]
    simp [h]
  reflect {x} w h := by
    refine ⟨w,show (f ⟨x,w⟩ : Y) ∈ ({0}:Set Y) from E.valid.reflect B.stone E.compact_zero ?_⟩
    refine nonpos_iff_eq_zero.mp <| E.payMono h.le ?_
    rintro m ⟨_,k⟩
    change (f (E.of m • ⟨x,w⟩) : Y) = 0 at k
    rw [f.map_smul] at k
    exact k
end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
