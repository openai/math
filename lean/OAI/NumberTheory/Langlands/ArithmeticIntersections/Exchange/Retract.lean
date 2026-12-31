module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange.Law.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange.Limit
public import OAI.NumberTheory.Langlands.Active.ActiveMore
public import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Single retraction from battery lemma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {B S X X' Y Y' : C}

local notation "sw" x:arg y:arg z:arg => IsoA.hom (tSwapRight x y z)
local notation "α" x:arg y:arg z:arg => IsoA.hom (tAssoc x y z)

open Active (spectate assoc_spectate_wr)

private theorem through_wl (g : Mor (B ⊗ₒ Y) (B ⊗ₒ Y')) (S : C) :
    α _ _ _ ≫ₐ (spectate B).wl S g = carry g S ≫ₐ α _ _ _ := by
  unfold Active.wl carry
  rw [tBraid_inv]
  change α B S Y ≫ₐ B ◁ₐ (tBraid S Y).hom ≫ₐ
    (spectate B).wr g S ≫ₐ B ◁ₐ (tBraid Y' S).hom = _
  rw [← raₐ% tSwapRight_assoc, raₐ% assoc_spectate_wr]
  simp only [Mor.seq_assoc, tSwapRight_assoc]

private theorem comm_iff (f : Mor (B ⊗ₒ X) (B ⊗ₒ X'))
    (g : Mor (B ⊗ₒ Y) (B ⊗ₒ Y')) :
    (spectate B).Commute f g ↔
      f ▷ₐ Y ≫ₐ carry g X' = carry g X ≫ₐ f ▷ₐ Y' := by
  unfold Active.Commute
  rw [← (tAssoc B X Y).hom_isIso.cancel_left]
  rw [raₐ% assoc_spectate_wr, through_wl, raₐ% through_wl, assoc_spectate_wr,
    ← Mor.seq_assoc, ← Mor.seq_assoc, (tAssoc B X' Y').hom_isIso.cancel_right]

private theorem carry_twice (g : Mor (B ⊗ₒ Y) (B ⊗ₒ Y')) (S T : C) :
    carry (carry g S) T ≫ₐ α B S T ▷ₐ Y' =
      α B S T ▷ₐ Y ≫ₐ carry g (S ⊗ₒ T) := by
  unfold carry
  simp only [wr_seq, Mor.seq_assoc]
  rw [tSwapRight_mul, raₐ% sw_assoc, raₐ% tAssoc_nat, tMap_aid]

private theorem comm_carry
    (g : Mor (B ⊗ₒ Y) (B ⊗ₒ Y'))
    {f : Mor ((B ⊗ₒ S) ⊗ₒ X) ((B ⊗ₒ S) ⊗ₒ X')}
    (f' : Mor (B ⊗ₒ (S ⊗ₒ X)) (B ⊗ₒ (S ⊗ₒ X')))
    (h : α _ _ _ ≫ₐ f' = f ≫ₐ α _ _ _)
    (hc : (spectate B).Commute f' g) :
    (spectate (B ⊗ₒ S)).Commute f (carry g S) := by
  rw [comm_iff] at *
  have t : (α B S X' ▷ₐ Y').IsIso := ((tRight Y').iso (tAssoc B S X')).hom_isIso
  apply t.cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, carry_twice, ← raₐ% wr_seq, ← wr_seq,
    ← h, wr_seq, wr_seq]
  rw [Mor.seq_assoc, hc, raₐ% carry_twice]

private theorem fresh_self (B X Y : C) :
    (spectate (B ⊗ₒ bip X Y)).Commute (fresh B X Y) (fresh B X Y) := by
  have z : cross (fresh B X Y) (fresh B X Y) = 0 := by
    unfold fresh
    rw [← Mor.seq_assoc, cross_adj, Mor.seq_assoc, ← raₐ% wr_seq,
      ← wl_seq, bip.inl_snd]
    simp [cross]
  unfold cross at z
  rw [comm_iff]
  unfold carry
  rw [raₐ% z, Mor.zero_seq, Mor.seq_assoc, Mor.seq_assoc, z, Mor.seq_zero]

private theorem fresh_carry (e : Mor (B ⊗ₒ X) (B ⊗ₒ Y)) :
    (spectate (B ⊗ₒ bip X Y)).Commute (fresh B X Y) (carry e (bip X Y)) := by
  let p : Mor (bip X Y ⊗ₒ X) (bip X Y ⊗ₒ Y) :=
    bip.snd ▷ₐ X ≫ₐ (tBraid Y X).hom ≫ₐ bip.inl ▷ₐ Y
  apply comm_carry e (B ◁ₐ p)
  · unfold fresh p
    simp only [wl_seq, Mor.seq_assoc]
    rw [tAssoc_nat, raₐ% tSwapRight_assoc, raₐ% tAssoc_nat]
  · exact Active.Commute.passive_left (spectate B) p e

theorem exchange_comm (X Y : C) (n : ℕ) :
    (spectate (acc X Y n)).Commute (exchange X Y n) (exchange X Y n) := by
  induction n with
  | zero => exact Active.Commute.zero_left
  | succ n ih =>
    rw [exchange]
    change (spectate (acc X Y n ⊗ₒ bip X Y)).Commute _ _
    have t := fresh_carry (exchange X Y n)
    exact ((comm_carry _ _ (through_wl ..) (ih.wl_left _)).add_right t.symm).add_left
      (t.add_right (fresh_self ..))

theorem retract_law [Battery.Law] : Law where
  retract {C} _ _ _ _ _ {Y X} i hi := by
    obtain ⟨D, t, a, m, tm, F, g, hF, hlen, hinv⟩ :=
      Battery.Law.arrow i Y rfl (fun ε hε => by
        obtain ⟨n, h⟩ := exists_exchange i hi ε hε
        exact ⟨_, _, exchange_comm X Y n, h⟩)
    obtain ⟨j, h⟩ := hinv
    exact ⟨D, t, a, m, tm, F, g ≫ₐ j, hF, hlen, by rw [← Mor.seq_assoc, h.1]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange
