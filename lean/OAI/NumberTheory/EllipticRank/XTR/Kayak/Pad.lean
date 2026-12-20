module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Slot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

open scoped Classical
abbrev Mask := HFinset Col
/-- Input randomness and shared padding randomness. -/
abbrev World := Vertex ×ᵢ Vertex

/-- Read the input columns on S; fill remainder from aligned dummy slots. -/
@[internal] def pad (S : Mask) : World ⟶ᵢ Vertex :=
  ★(fun z r i => if i ∈ S then z.1 r i else z.2 r (Core.slot S i))

private theorem core_balance {n : ℕ} {R : Type} (S : Finset (Fin n)) :
    Std.Balanced (fun z : (R → Fin n → Bool) × (R → Fin n → Bool) =>
      fun r i => if i ∈ S then z.1 r i else z.2 r (Core.slot S i)) := by
  let A := R → Fin n → Bool
  let l : A × A ≃ A × A :=
    ⟨fun z => (z.1, fun r i => z.2 r (Core.slot S i)),
     fun z => (z.1, fun r i => z.2 r ((Core.slot S).symm i)),
     by intro; simp, by intro; simp⟩
  let k := Function.Involutive.toPerm (α := A × A) (fun z =>
    (fun r i => if i ∈ S then z.1 r i else z.2 r i,
     fun r i => if i ∈ S then z.2 r i else z.1 r i)) (by
       intro; dsimp; ext r i <;> by_cases u : i ∈ S <;> simp [u])
  exact ⟨_,l.trans k,by intro; rfl⟩

theorem pad_balanced (S : Mask) : Balanced (pad S) := by
  standardize; exact core_balance _

@[internal] def act (g : HPerm Vertex) : HPerm World :=
  ★(Equiv.prodCongr g (Equiv.refl _))

theorem pad_reads (S : Mask) (x x' y : Vertex)
    (h : ∀ r i, i ∈ S → x r i = x' r i) :
    pad S (ipair x y) = pad S (ipair x' y) := by
  standardize with h; funext r i; dsimp; split <;> simp_all

theorem pad_relabel {S T : Mask} (p : HPerm Col) (h : himage p S ⊆ T) :
    ∃ q : HPerm Col, ∀ z r i, i ∉ T \ himage p S →
      ren q (pad S z) r i = pad T (act (ren p) z) r i := by
  simp only [HFinset.mem_sdiff]
  unfold ren
  standardize with h
  obtain ⟨q,m,k⟩ := Core.relabel S T p h
  refine ⟨q.symm,fun z r i e => ?_⟩
  simp [Equiv.arrowCongr_apply]
  by_cases a : i ∈ T
  · obtain ⟨j,b,w⟩ := Finset.mem_map.mp (not_not.mp (fun c => e ⟨a,c⟩))
    change p j = i at w
    subst i
    simp [m j b,a,b]
  · simp [a,(k i a).1,(k i a).2]

theorem pad_gate (S : Mask) (g : HPerm (Packet Col)) (h : Pure g S) :
    (∀ z, pad S (act (align g) z) = pad S z) ∨
    (∀ z, pad S (act (align g) z) = align g (pad S z)) := by
  unfold Pure Preserves at h
  standardize with h
  rcases h with ⟨p,q|q⟩
  · left; intro; funext r i; by_cases e : i ∈ S <;> simp [e,Equiv.arrowCongr_apply,q]
  right; intro z; funext r i
  simp [Equiv.arrowCongr_apply]
  split
  · next a => exact (p _ _).mpr (by simp +contextual) _ a
  · next a => rw [q _ _ a]; simp [a]
