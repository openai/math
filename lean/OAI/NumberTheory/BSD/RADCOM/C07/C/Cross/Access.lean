module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Wire
import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-!
# Access preorder

On a given tile set, X reads no more than Y if an epic encoder to Y
lets one recover every packet component of X using the corresponding
component of Y. This relation composes, tensors, and permits swapping.
Only the encoder needs to be uniform over all tiles and sites and natural.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory Filter

namespace Wire

variable {T : Tower} {C : Sheet} {J : Type} {c : Widths}

def Via (X : Wire T C J) (b : ℚ) (D : Set Tile) (Y : Wire T C J) : Prop :=
  1 ≤ b → ∃ q, X.src.Epic Y.src b q ∧
    ∀ ⦃c⦄, Above b c → ∀ m ∈ D, ∀ j,
      ∃ p, (p :ₒ (Y.pkt j).obj c ⟶ (X.pkt j).obj c) ∧
        p ⊚ Y.f m j c ⊚ q c = X.f m j c

namespace Via

variable {X Y Z : Wire T C J} {b : ℚ} {D : Set Tile}

theorem trans (h : X.Via b D Y) (k : Y.Via b D Z) : X.Via b D Z := by
  intro hb
  obtain ⟨q, hq, h⟩ := h hb
  obtain ⟨s, hs, k⟩ := k hb
  refine ⟨_, hs.comp hq, ?_⟩
  intro c hc m hm j
  obtain ⟨p, hp, e⟩ := h hc m hm j
  obtain ⟨r, hr, f⟩ := k hc m hm j
  refine ⟨_, hp.comp hr, ?_⟩
  rw [← e, ← f]
  simp only [Arr.comp_assoc]

theorem refl : X.Via b D X := by
  intro hb
  refine ⟨_, X.src.epic_id _, ?_⟩
  intro c hc m hm j
  have a := (X.hom m j).on (hc.mono hb)
  exact ⟨((X.pkt j).obj c).id, ⟨rfl,rfl⟩, by rw [Cable.id, Arr.comp_id a.src, Arr.id_comp a.tgt]⟩

theorem source : X.Via b D (all X.src) := by
  intro hb
  refine ⟨_, X.src.epic_id _, ?_⟩
  intro c hc m hm j
  have a := (X.hom m j).on (hc.mono hb)
  exact ⟨_, a, by simp [all, Cable.id, a.src]⟩

theorem node {M : Cable T C} (hb : 1 ≤ b) :
    X.Via b D (all M) ↔
      ∃ q, X.src.Epic M b q ∧ ∀ ⦃c⦄, Above b c → ∀ m ∈ D, ∀ j,
        (q c).ker ≤ (X.f m j c).ker := by
  simp only [Via, hb, true_implies, all, Cable.id]
  apply exists_congr; intro q
  apply and_congr_right; intro hq
  refine forall_congr' fun c => forall_congr' fun hc => forall_congr' fun m =>
    forall_congr' fun _ => forall_congr' fun j => ?_
  have a := (X.hom m j).on (hc.mono hb)
  simp only [Arr.id_comp (hq.on hc).tgt]
  rw [← Arr.exists_eq_comp_iff (hq.epi hc) (a.src.trans (hq.on hc).src.symm), (hq.on hc).tgt, a.tgt]

variable [C.Tensor] [C.RightExact]

theorem mul {U : Wire T C J} (h : X.Via b D Y) (k : Z.Via b D U) :
    (X * Z).Via b D (Y * U) := by
  intro hb
  obtain ⟨q, hq, h⟩ := h hb
  obtain ⟨s, hs, k⟩ := k hb
  refine ⟨_, hq.mul hs, ?_⟩
  intro c hc m hm j
  obtain ⟨p, hp, e⟩ := h hc m hm j
  obtain ⟨r, hr, f⟩ := k hc m hm j
  refine ⟨_, hp.mul hr, ?_⟩
  have a := (Y.hom m j).on (hc.mono hb)
  have a' := (U.hom m j).on (hc.mono hb)
  simp only [f_mul, Pi.mul_apply]
  rw [← e, ← f,
    Arr.comp_mul_comp ((a.comp (hq.on hc)).tgt.trans hp.src.symm)
      ((a'.comp (hs.on hc)).tgt.trans hr.src.symm),
    Arr.comp_mul_comp ((hq.on hc).tgt.trans a.src.symm) ((hs.on hc).tgt.trans a'.src.symm)]

theorem swap : (X * Y).Via b D (Y * X) := by
  intro hb
  refine ⟨_, X.src.epic_swap _ _, ?_⟩
  intro c hc m hm j
  have a := (X.hom m j).on (hc.mono hb)
  have a' := (Y.hom m j).on (hc.mono hb)
  refine ⟨_, Ob.swap_on ((Y.pkt j).obj c) ((X.pkt j).obj c), ?_⟩
  simp only [f_mul, Pi.mul_apply, Cable.swap]
  rw [← Ob.swap_nat_on a a', ← Arr.comp_assoc, Ob.swap_swap, Arr.id_comp (a.mul a').tgt]

theorem add_spectator {M : Cable T C} (h : X.Via b D (all M)) :
    (X * Y).Via b D (all (M * Y.src)) := by rw [all_mul]; exact h.mul source

theorem interleave {U : Wire T C J} :
    (X * Y * (Z * U)).Via b D (X * Z * (Y * U)) := by
  rw [mul_assoc X Y, ← mul_assoc Y, mul_assoc X Z, ← mul_assoc Z]
  exact refl.mul (swap.mul refl)

/-- Reordering used to place any vertical-horizontal link first. -/
theorem arrange {A B S : Wire T C J}
    (h : X.Via b D (A * Z)) (k : Y.Via b D (B * S)) :
    (X * Y).Via b D (A * B * (Z * S)) := (h.mul k).trans interleave

theorem assoc : (X * Y * Z).Via b D (X * (Y * Z)) := by rw [mul_assoc]; exact refl
theorem middle : (X * Y * Z).Via b D (Y * (X * Z)) := (swap.mul refl).trans assoc

end Via
end Wire
end OAI.NumberTheory.BSD.RADCOM.Braid
