module
public import OAI.NumberTheory.EllipticRank.Oracle.Spec
public import OAI.NumberTheory.EllipticRank.Particle.Response
import OAI.NumberTheory.EllipticRank.FQ.ShelfSpace

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

open ShelfModel Oracle

abbrev Request := Query Oracle.Reader

private theorem fits_finset {n} {X : Type} (h : FQ.Space n X) : FQ.Space n (Finset X) :=
  FQ.Space.inj Finset.val h.multiset Finset.val_injective

private theorem fits : FQ.Space 34 Request := by
  have t : FQ.Space 32 Ticket :=
    FQ.Space.inj Ticket.code le_rfl (by rintro ⟨_⟩ ⟨_⟩ h; congr)
  have i : FQ.Space 33 Oracle.Reader := (fits_finset t).arrow FQ.Space.real
  exact ((fits_finset i).mono (by decide : 33 ≤ 34)).prod (fits_finset i.set)

theorem exists_decode : ∃ f : Letter → Request, Function.Surjective f := by
  obtain ⟨g⟩ : Nonempty (Request ↪ Alphabet 34) := fits
  have inj : Function.Injective (fun q => (⟨34,g q⟩ : Letter)) :=
    fun _ _ e => g.injective (by simpa using e)
  exact ⟨_,(Function.leftInverse_invFun inj).surjective⟩

def decode := exists_decode.choose

theorem decode_onto : Function.Surjective decode := exists_decode.choose_spec

def smallMail (n : ℕ) (l : Scroll) :=
  (l.map decode).toFinset.filter (·.Below n)

def bundle (n : ℕ) (l : Scroll) : Request :=
  ((smallMail n l).biUnion Prod.fst, (smallMail n l).biUnion Prod.snd)

theorem bundle_contains {n} {l : Scroll} {a} (ha : a ∈ l) (h : (decode a).Below n) :
    decode a ≤ bundle n l := by
  have m : decode a ∈ smallMail n l :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ha),h⟩
  exact ⟨subset_biUnion_of_mem _ m,subset_biUnion_of_mem _ m⟩

theorem bundle_below {n} {l : Scroll} (h : l.length ≤ n) :
    (bundle n l).Below (n*n) := by
  have w : (smallMail n l).card ≤ n :=
    (card_filter_le ..).trans ((List.toFinset_card_le ..).trans (by simpa))
  have m : ∀ q ∈ smallMail n l, q.Below n := fun _ hq => (mem_filter.mp hq).2
  exact ⟨(card_biUnion_le_card_mul _ _ _ (fun q hq => (m q hq).1)).trans
    (Nat.mul_le_mul_right _ w),
    (card_biUnion_le_card_mul _ _ _ (fun q hq => (m q hq).2)).trans
    (Nat.mul_le_mul_right _ w)⟩
