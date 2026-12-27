module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Tally
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sloop

/-!
# Reading out strict and local costs
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury

set_option autoImplicit false
open BSDSpec.Ports.Treasury BSDSpec.Samples P6.SampleSpec Common ZWeight

variable {I : Type} {β : ℚ} {w : Nat.Primes → ℚ} {p : Nat.Primes}

/-- Transfer from the actual cost calculations on our Selmer complexes. -/
public lemma pieces [Finite I] {Y : Primary} {S : Finset Nat.Primes}
    {M : I → Marking Y}
    {f : Y.obj.Flow} {hp : p ∈ S} {h : Y.obj.Small S p}
    (stamp : (Y.obj.sloop h).Stamp (fun i => (M i).xi f hp h) (padicValRat p β))
    {t : Module.Basis I ℚ_[p] (Y.obj.tangent p)} {x : I → (Y.obj.localRep p).V.Z1}
    (hx : ∀ i, Y.obj.bub p (t i) = CRep.H1.mk (x i))
    (here : weight p (Y.obj.raftInc p p) (Y.obj.bub p ∘ t) = padicValRat p (w p))
    (away : ∀ q ≠ p, (alog p (Y.obj.raft p q) : ℤ) = padicValRat p (w q)) :
    Pieces atlas (profile Y.obj) β w p (fun i => (M i).z p) (fun i g => x i g) := by
  refine ⟨?_, fun _ => (fee_same f t x hx _).trans (by rw [here]),
    fun q hq _ => (fee_away f hq _).trans (by rw [away q hq])⟩
  obtain ⟨hf, ht, hb⟩ :=
    (f.stamp_iff hp h _ (fun i => (M i).z p) (fun i => (M i).xi_unfurl ..) _).mp stamp
  have hc := (Module.finrank_eq_nat_card_basis t).symm
  obtain ⟨_, hm, hi⟩ := (f.based_boat_iff h hc).mp ht
  rw [hb]
  exact beta_iff f h hf hc hm hi

lemma val_prod (hw : ∀ q, 0 < w q) (S : Finset Nat.Primes) :
    padicValRat p (∏ q ∈ S, w q) = ∑ q ∈ S, padicValRat p (w q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h,
      padicValRat.mul (hw q).ne' (Finset.prod_pos (fun q _ => hw q)).ne', ih]

open BSDSpec.Ports BSDSpec.Laurent

variable {a : Atlas} {V : Profile}

lemma tally {z : I → Cochain V p G} {u : I → Cochain V p (localGal p)}
    (hb : 0 < β) (hw : ∀ q, 0 < w q) (pieces : Pieces a V β w p z u)
    {δ : ℚ} {S : Finset Nat.Primes} (e : p ∉ S → w p = δ) (m : ℤ) :
    Tally a V p S δ z u m ↔ m = index β w S p := by
  let v q := padicValRat p (w q)
  have r : index β w S p =
      padicValRat p β + v p + ∑ q ∈ S.erase p, v q -
        (if p ∈ S then 0 else padicValRat p δ) := by
    rw [index, padicValRat.mul hb.ne' (Finset.prod_pos (fun q _ => hw q)).ne', val_prod hw]
    split
    · rw [sub_zero, add_assoc, Finset.add_sum_erase _ v ‹_›]
    · rw [Finset.erase_eq_of_notMem ‹_›, ← e ‹_›]
      dsimp [v]; abel
  constructor
  · rintro ⟨_, _, _, Hb, Hp, Hq, rfl⟩
    rw [r, (pieces.beta _).mp Hb, (pieces.here _).mp Hp, Finset.sum_congr rfl
      (fun q hq => (pieces.away q (Finset.mem_erase.mp hq).1 _).mp (Hq q hq))]
  · rintro rfl
    exact ⟨_, _, v, (pieces.beta _).mpr rfl, (pieces.here _).mpr rfl,
      fun q hq => (pieces.away q (Finset.mem_erase.mp hq).1 _).mpr rfl, r⟩

public lemma punctured {z : ∀ p, I → Cochain V p G}
    {u : ∀ p, I → Cochain V p (localGal p)}
    {P : ℝ} {δ : Nat.Primes → ℚ}
    {adm : Finset Nat.Primes → Prop} {target : Finset Nat.Primes → ℝ}
    (positive : 0 < P ∧ 0 < β ∧ ∀ p, 0 < w p ∧ 0 < δ p)
    (pieces : ∀ p, Pieces a V β w p (z p) (u p))
    (deRham : ∀ p, Low a V p (Nat.card I))
    (cancels : ∀ {S}, adm S → ∀ p ∉ S, CrisDet a V p (δ p) ∧ w p = δ p)
    (support : ∀ S, (Function.support (index β w S)).Finite)
    (volume : ∀ {S}, adm S → P * ∏' p, (p.val : ℝ) ^ index β w S p = target S) :
    Punctured a V β w δ z u P adm target :=
  ⟨positive, pieces, deRham, cancels,
    fun h p => tally positive.2.1 (fun q => (positive.2.2 q).1) (pieces p)
      (fun hp => (cancels h p hp).2),
    support, volume⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury
