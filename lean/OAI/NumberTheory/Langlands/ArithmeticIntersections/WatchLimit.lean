module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HubLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-!
# Spectator limits
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
variable {ι : Type} {U : UFrame ι} {R : ι → Arith} {S : Arith} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}

theorem exists_clear (b : Bridge p A B) {x : ∀ i, (A i).Cut} (ha : ∀ᶠ i in U.f, (A i).Neutral)
    (hc : ∀ᶠ i in U.f, (A i).Clear (x i)) :
    ∃ y, b.Cut x y ∧ B.Clear y := by
  have le := hc.mono (fun i (h : (A i).d (x i) = 0) =>
    show ↑(0 : ℝ) ≤ (A i).d (x i) by rw [h, EReal.coe_zero])
  obtain ⟨y,hy⟩ := b.exists_Cut_of_tight (tight_of_bdd _ _ le)
  exact ⟨y,hy,((b.neutral ha).nonpos _).antisymm (hy.le_d (hc.mono fun _ h => (le_of_eq h.symm)))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac
open Arith

variable {O : Arith} {ι : Type} {U : UFrame ι} {h : ι → Hub O} {k : Hub O}

theorem HubLimit.spectator (l : HubLimit U h k) (H : ∀ i, (h i).R.Spectator) :
    ∃ K : k.R.Spectator, Nonempty (Bridge l.core.pass (fun i => (H i).obj) K.obj) := by
  have neu : ∀ᶠ i in U.f, (H i).obj.Neutral := .of_forall fun i => (H i).neutral
  let b := l.core.bridge (UI.of_neutral ⟨1,.of_forall fun i => (H i).rank.le⟩ neu)
  have rank := tendsto_nhds_unique b.tendsto_rank
    (tendsto_const_nhds.congr (fun i => (H i).rank.symm))
  exact ⟨⟨_, rank, b.neutral neu⟩, ⟨b⟩⟩

namespace PlateLimit

variable {H : ∀ i, (h i).R.G} {K : k.R.G} (L : PlateLimit U h H k K)
  {A : O.B} {x y : ∀ i, (h i).Cut (H i) A} {p q : k.Cut K A}

theorem mono' (hx : L.rel x p) (hy : L.rel y q) (le : ∀ᶠ i in U.f, x i ≤ y i) : p ≤ q := by
  rw [← gap_eq_zero]
  exact tendsto_nhds_unique ((L.rank hx).sub (L.rank (L.inf hx hy)))
    (tendsto_const_nhds.congr' (le.mono fun _ e => (gap_eq_zero.mpr e).symm))

theorem eq' (hx : L.rel x p) (hy : L.rel y q) (e : ∀ᶠ i in U.f, x i = y i) : p = q :=
  (L.mono' hx hy (e.mono fun _ eq => eq.le)).antisymm (L.mono' hy hx (e.mono fun _ eq => eq.ge))

end PlateLimit

namespace Hub

variable (O) [Full O] [Trimmed O]

/-- The initial arithmetic itself as hub. -/
@[expose, instance_reducible]
def home : Hub O := ⟨O,Map.id O,Map.id_strong O⟩

variable {O} {A B : O.B}

theorem home_map (f : Mor A B) :
    (home O).F.map f = O.gen.map f :=
  (Map.id O).bundle_map A B f

theorem home_mul (A B : O.B) :
    ((home O).F.mul A B).hom = aid (O.gen (A ⊗ₒ B)) :=
  (Mor.aid_seq _).trans ((Map.id O).mul_hom A B)

theorem home_plates_map {H : O.G} (f : Mor A B) (x : (home O).Cut H A) :
    ((home O).plates H).map f x = (H ◁ₐ O.gen.map f).push x := by
  rw [← home_map]
  rfl

theorem home_cyl {H : O.G} (B : O.B) (x : (home O).Cut H A) :
    ((home O).ten H).cyl B x =
      (tAssoc ..).hom.push ((tRight (O.gen B)).sub x) := by
  change (H ◁ₐ ((home O).F.mul A B).hom).push _ = _
  erw [home_mul, tMap_aid, Mor.aid_push]
  rfl

theorem home_old (H : O.G) (A : O.B) (x : Bundle.Cut A) :
    (home O).old H A x = (tLeft H).sub x := by
  change (TensorPP.ofCategory O.G).lcyl H ((AF.id O.G).sub x) = _
  rw [TensorPP.ofCategory_lcyl]
  simp

theorem home_clear (H : O.Bundle) (A : O.B) (x : (home O).Cut H.gen A) :
    ((home O).obj H A).Clear x ↔ (H.tensor A).Clear x := by
  let A' : O.Bundle := A
  let pred (i : IsoA (O.η A'.obj) A'.gen) :=
    (H.tensor ⟨_,_,i,A'.isBundle⟩).Clear x
  exact iff_of_eq (congrArg pred (Map.id_bundle_iso A))

end Hub
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
