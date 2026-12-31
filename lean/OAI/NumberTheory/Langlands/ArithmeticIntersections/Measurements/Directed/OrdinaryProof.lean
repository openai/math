module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Transfer.Transport
public import OAI.NumberTheory.Langlands.OCTransport
public import OAI.NumberTheory.Langlands.OC.BaseAPI
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SepAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.CategoryTheory.Langlands.RibbonGr.GradeFull
import OAI.CategoryTheory.Langlands.RibbonGr.GrRibbon

/-! # Remove the ribbon hypothesis -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open CategoryTheory.Langlands

open Arith OC

variable {B : Base} (F : LField)

private theorem not_coprime_self {R : Arith} (v : R.Place) : ¬v.Coprime v := by
  intro h
  have z := R.deg_eq_zero_of (h.isZero (v.isLocal_window 0 1) (v.isLocal_window 0 1))
  exact v.weight_pos.ne' (by simpa [width] using z)

public theorem inj_placesOf [B.Regular] : Function.Injective (B.place F) := by
  intro x y h
  by_contra ne
  have hc := Base.Regular.coprime (B := B) F ne
  dsimp only at hc
  rw [h] at hc
  exact not_coprime_self _ hc

private theorem many [BaseAPI] (ho : B.Ordinary) :
    ∃ x : ℕ → B.R.Place, Pairwise (fun i j => (x i).Coprime (x j)) := by
  obtain ⟨_, ⟨r⟩⟩ := ho
  exact BaseAPI.many (r.good ⊥)

private theorem coprime [BaseAPI] (ho : B.Ordinary) :
    (placesOf B F).Pairwise Arith.Place.Coprime := by
  let := BaseAPI.regular ho
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ne
  exact Base.Regular.coprime F (fun h => ne (congrArg _ h))

private theorem central [PathAPI] (ho : B.Ordinary) :
    Nonempty (∀ v : placesOf B F, v.val.Central) := by
  apply Classical.nonempty_pi.mpr
  rintro ⟨_, x, rfl⟩
  exact ho.central x

private theorem along_sep [SeparationTransport] {R S : Arith}
    [Full R] [Full S] {m : Map R S} (hm : m.Strong)
    (h : ∃ _ : LengthComplete R.N, Separating R.N) :
    ∃ _ : LengthComplete S.N, Separating S.N := by
  obtain ⟨_, h⟩ := h
  obtain ⟨D, hD⟩ := exists_separatesAbove h
  have hs := SeparationTransport.along hD hm
  let := hs.complete
  exact ⟨this, hs.separating⟩

open RibbonGr in
private theorem grade (R : Arith) [Full R] :
    ∃ (S : Arith) (_ : Full S) (m : Map R S), m.Strong ∧ ∃ J : Ribbon S.B, J.Valid :=
  ⟨extn R, full R, emb R, emb_strong R, _, valid R⟩

public theorem ordinaryPrices_of [PricesAPI] [BaseAPI] [PathAPI] [Transport]
    [EvalMPAPI] [SeparationTransport]
    (slope : ∀ R : Arith, Full R → SlopeTensor R)
    (sing : ∀ (R : Arith) [Full R], SingAPI R.G)
    (lsing : ∀ R : Arith, Full R → LocalSingAPI R) :
    OrdinaryPricesAPI where
  equipment ho F := ⟨slope _ inferInstance, coprime F ho, central F ho⟩
  partialPrices {B} _ ho sep F V sub N _ _ _ _ := by
    obtain ⟨S, fullS, m, hm, rib⟩ := grade B.R
    have hs := ho.push hm
    let W := m.place '' V
    have img : m.place '' placesOf B F = placesOf (B.push m) F := by
      rw [placesOf, ← Set.range_comp]
      rfl
    have sub' : W ⊆ placesOf (B.push m) F := by
      rw [← img]
      exact Set.image_mono sub
    let : (w : W) → w.val.Central := fun w => (central F hs).some ⟨_, sub' w.prop⟩
    let := slope S fullS
    let := sing B.R
    let := sing S
    let := lsing B.R inferInstance
    let := lsing S fullS
    have hi : PriceInput W := {
      coprime := (coprime F hs).mono sub'
      many := many hs
      ribbon := rib
      separation := along_sep hm sep
    }
    have inj : (placesOf B F).InjOn m.place := by
      let := BaseAPI.regular hs
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
      exact congrArg _ (inj_placesOf (B := B.push m) F h)
    exact Transfer.restrict m hm rfl (inj.mono sub) (PricesAPI.prices hi N)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
