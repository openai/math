module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Due
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Probe.BillPacking
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Mixing marker crops

Combine many crops by direct sum and tensor with a spectator, with rank formula and
cost formula against any wire.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

open scoped Ac
open Finset

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C]

/-- Forms the sum over `s` with spectator of length `r`. -/
structure Mix (X : C) {ι : Type} (s : Finset ι) (r : ℝ) where
  obj : C
  sub : (ι → Sb X) → Sb obj
  bot : sub (fun _ => ⊥) = ⊥
  sup (f g) : sub (fun i => f i ⊔ g i) = sub f ⊔ sub g
  inf (f g) : sub (fun i => f i ⊓ g i) = sub f ⊓ sub g
  rank (f) : rk (sub f) = (∑ i ∈ s, rk (f i)) * r
  fee {H : Type} [Fintype H] {Y : C} (y : Node H → Sb Y) (x : Node H → ι → Sb X) :
    due y (fun j => sub (x j)) = (∑ i ∈ s, due y (fun j => x j i)) * r

theorem Mix.sub_mono {X : C} {ι : Type} {s : Finset ι} {r} (m : Mix X s r) :
    Monotone m.sub :=
  fun _ _ h => sup_eq_right.mp ((m.sup _ _).symm.trans (by simp [sup_eq_right.mpr (h _)]))

variable [TensorMeasured C]

theorem due_prod {H : Type} [Fintype H] {X Y Z : C} (x : Node H → Sb X)
    (y : Node H → Sb Y) (z : Node H → Sb Z) :
    due x (fun i => (y i).prod (z i)) = due x y + due x z := by
  have ml : (bip.inl (X:=Y) (Y:=Z)).Monic :=
    Mor.Monic.of_seq (g:=bip.fst) (by rw [bip.inl_fst]; exact (IsoA.refl _).hom_monic)
  have mr : (bip.inr (X:=Y) (Y:=Z)).Monic :=
    Mor.Monic.of_seq (g:=bip.snd) (by rw [bip.inr_snd]; exact (IsoA.refl _).hom_monic)
  have l (t : Sb Y) : bip.inl.push t = t.prod (⊥ : Sb Z) :=
    eq_of_forall_ge_iff fun _ => by simp [Sb.prod_le, Mor.push_le_iff]
  have r (t : Sb Z) : bip.inr.push t = (⊥ : Sb Y).prod t :=
    eq_of_forall_ge_iff fun _ => by simp [Sb.prod_le, Mor.push_le_iff]
  rw [← due_push x y ml, ← due_push x z mr]
  simp only [l, r]
  symm
  have d : Disjoint
      ((⊤ : Sb X).tensor ((⊤ : Sb Y).prod (⊥ : Sb Z)))
      ((⊤ : Sb X).tensor ((⊥ : Sb Y).prod (⊤ : Sb Z))) := by
    simp [disjoint_iff, ← tensor_inf, ← Sb.prod_inf]
  exact Probe.split d
    (fun _ _ => Sb.tensor_mono le_top (Sb.prod_mono le_top le_rfl))
    (fun _ _ => Sb.tensor_mono le_top (Sb.prod_mono le_rfl le_top))
    (fun _ _ => by simp [toProbe, ← Sb.tensor_sup, ← Sb.prod_sup])
    (Sb.rk_bot _)

theorem mix_exists (X : C) {ι : Type} (s : Finset ι) (Z : C) :
    Nonempty (Mix X s (len C Z)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{
      obj := X
      sub _ := ⊥
      bot := rfl
      sup _ _ := (sup_idem _).symm
      inf _ _ := (inf_idem _).symm
      rank _ := by simp [Sb.rk_bot]
      fee _ _ := by
        rw [sum_empty,zero_mul,due,Probe.cost,gap_eq_zero,Probe.corners]
        simp [toProbe]
    }⟩
  | @insert i s hi ih =>
    obtain ⟨m⟩ := ih
    exact ⟨{
      obj := bip (X ⊗ₒ Z) m.obj
      sub f := ((f i).tensor ⊤).prod (m.sub f)
      bot := by simp [m.bot]
      sup f g := by rw [Sb.sup_tensor, m.sup, Sb.prod_sup]
      inf f g := by rw [m.inf, ← Sb.prod_inf, ← tensor_inf, inf_idem]
      rank f := by
        rw [Sb.rk_eq, (len C).sb_prod, ← Sb.rk_eq, ← Sb.rk_eq, rk_tensor, m.rank,
            Sb.rk_top, sum_insert hi, add_mul]
      fee y x := by rw [due_prod, due_spectator, Sb.rk_top, m.fee, sum_insert hi, add_mul]
    }⟩

theorem mix_exists_length [AllLengths C] (X : C) {ι : Type} (s : Finset ι) {r} (h : 0 ≤ r) :
    Nonempty (Mix X s r) := by
  obtain ⟨Z,rfl⟩ := AllLengths.exists_len (C:=C) _ h
  exact mix_exists X s Z

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
