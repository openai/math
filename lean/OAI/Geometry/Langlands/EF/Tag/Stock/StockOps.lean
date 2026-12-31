module

public import OAI.Geometry.Langlands.EF.Tag.StepAPI
public import OAI.Geometry.Langlands.EF.TBox
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.DSLOps

/-!
# Operations with stock

A stock is just one tensor that can combine with a trivalent tensor
to make other tensors, tracking also a height bound on the trivalent part.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tag.Stock

variable {α β : Type} [Bits α] [Bits β] {T U : α → ℤ} {R S : Stock} {v w h k : ℕ}

/-- Repeated stock. -/
def copies (R : Stock) (ι : Type) [Finite ι] : Stock where
  Port := ι → R.Port
  value x := ∏ᶠ i, R.value (x i)

lemma makes_iff :
    R.Makes v h T ↔ ∃ F : α × R.Port → ℤ, TBox v h F ∧
      ∀ x, T x = ∑ᶠ p, F (x, p) * R.value p := by
  constructor
  · rintro ⟨F, hF, hb, he⟩
    exact ⟨F, ⟨hF, hb⟩, he⟩
  · rintro ⟨F, ⟨hF, hb⟩, he⟩
    exact ⟨F, hF, hb, he⟩

namespace Makes

lemma mono (ht : R.Makes v h T) (hv : v ≤ w) (hh : h ≤ k) : R.Makes w k T := by
  obtain ⟨F, hF, he⟩ := makes_iff.mp ht
  exact makes_iff.mpr ⟨F, hF.mono hv hh, he⟩

lemma congr (ht : R.Makes v h T) (e : ∀ x, T x = U x) : R.Makes v h U :=
  funext e ▸ ht

lemma rewire {f : β → α} (ht : R.Makes v h T) (hf : Rewire f) :
    R.Makes v h (fun x => T (f x)) := by
  obtain ⟨F, hF, he⟩ := makes_iff.mp ht
  exact makes_iff.mpr ⟨_, hF.rewire ((hf.comp .fst).pair .snd), fun x => he (f x)⟩

lemma mul_left (hu : R.Makes w k U) (ht : TBox v h T) :
    R.Makes (v + w) (h + k) (fun x => T x * U x) := by
  obtain ⟨F, hF, he⟩ := makes_iff.mp hu
  refine makes_iff.mpr ⟨_, (ht.rewire .fst).mul hF, fun x => ?_⟩
  simp only [he, mul_finsum, mul_assoc]

lemma trace {H : α × β → ℤ} (ht : R.Makes v h H) :
    R.Makes (v + width β) (h + width β) (fun x => ∑ᶠ y, H (x, y)) := by
  obtain ⟨F, hF, he⟩ := makes_iff.mp ht
  refine makes_iff.mpr ⟨_, (hF.rewire (((Rewire.fst.comp .fst).pair .snd).pair
    (Rewire.snd.comp .fst))).trace, fun x => ?_⟩
  simp only [he, finsum_mul]
  exact FS.sum_comm _

/-- Substitute for the stock. -/
lemma plug (ht : R.Makes v h T) (hr : S.Makes w k R.value) :
    S.Makes (v + w + width R.Port) (h + k + width R.Port) T := by
  obtain ⟨F, hF, he⟩ := makes_iff.mp ht
  exact ((hr.rewire .snd).mul_left hF).trace.congr fun x => (he x).symm

lemma tv (ht : R.Makes v h T) (hr : TV w R.value) :
    TV (v + w + width R.Port) T := by
  obtain ⟨F, hF, he⟩ := makes_iff.mp ht
  rw [funext he]
  exact (hF.mul (hr.box.rewire .snd)).trace.tv

/-- Changing interface on the stock. -/
lemma equiv (ht : R.Makes v h T) (e : S.Port ≃ R.Port) (re : Rewire e)
    (he : ∀ x, S.value x = R.value (e x)) : S.Makes v h T := by
  obtain ⟨F, hF, h⟩ := makes_iff.mp ht
  refine makes_iff.mpr ⟨_, hF.rewire (Rewire.fst.pair (re.comp .snd)), fun x => ?_⟩
  rw [h]
  exact (FS.sum_equiv e fun _ => congrArg (_ * ·) (he _)).symm

/-- Use the stock directly (pays full interface width in TV). -/
lemma refl (R : Stock) : R.Makes (width R.Port) 0 R.value := by
  refine makes_iff.mpr ⟨fun x => iv (x.1 = x.2), TV.ibox TV.eq, fun x => ?_⟩
  rw [finsum_eq_single _ x]
  · simp
  · intro y h
    simp [Ne.symm h]

variable {ι : Type} [Finite ι]

lemma copies' (ι : Type) [Finite ι] (ht : R.Makes v h T) :
    (R.copies ι).Makes (Nat.card ι * v) (Nat.card ι * h) (fun x : ι → α => ∏ᶠ i, T (x i)) := by
  obtain ⟨F, hF, he⟩ := makes_iff.mp ht
  refine makes_iff.mpr ⟨fun x => ∏ᶠ i, F (x.1 i, x.2 i),
    TBox.finprod₀ (fun i => hF.rewire (((Rewire.eval i).comp .fst).pair
      ((Rewire.eval i).comp .snd))), fun x => ?_⟩
  simp only [he, FS.prod_sum, FS.prod_mul]
  rfl

variable {κ σ : Type} [Finite κ] [Finite σ]

lemma flatten (ht : ((R.copies κ).copies ι).Makes v h T)
    (e : (ι × κ) ≃ σ) : (R.copies σ).Makes v h T := by
  refine ht.equiv ((Equiv.arrowCongr e.symm (Equiv.refl R.Port)).trans
    (Equiv.curry _ _ _)) ?_ ?_
  · exact Rewire.pi fun i => .pi fun j => .eval (e (i, j))
  · intro x
    change (∏ᶠ i, R.value (x i)) = _
    rw [← finprod_comp_equiv e, FS.prod_prod_type]
    rfl

end Makes

end OAI.Geometry.Langlands.EF.Tag.Stock
