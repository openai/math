module

public import OAI.Combinatorics.Langlands.TCProof.TwoChainSlots

/-!
Assembling consecutive fragments. Each fragment represents a layer of the group,
with index sets of hidden digits indexed by bodies.
-/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.TCProof

open NumberTheory.Langlands

open scoped Pointwise Classical
open Finset
open Body (subgroup)

variable {W : Type} [AddCommGroup W]

structure Bundle (W : Type) [AddCommGroup W] where
  I : Type
  [fin : Fintype I]
  Letter : I → Type
  hid : Body W → Set I

attribute [instance] Bundle.fin

namespace Bundle
variable (b c : Bundle W)

abbrev Word := (i : b.I) → b.Letter i

def mass (A : Body W) : ℝ :=
  ∑ i, if i ∈ b.hid A then Real.log (Nat.card (b.Letter i)) else 0

def Agree (A : Body W) (x y : b.Word) : Prop := ∀ i ∉ b.hid A, x i = y i

theorem agree_none {A : Body W} (h : b.hid A = ∅) (x y : b.Word) :
    b.Agree A x y ↔ x = y := by simp [Agree, h, funext_iff]

theorem agree_all {A : Body W} (h : b.hid A = Set.univ) (x y : b.Word) :
    b.Agree A x y := by simp [Agree, h]

def prod : Bundle W where
  I := b.I ⊕ c.I
  Letter := Sum.elim b.Letter c.Letter
  hid A := {i | Sum.elim (· ∈ b.hid A) (· ∈ c.hid A) i}

def split : (b.prod c).Word ≃ b.Word × c.Word :=
  Equiv.sumPiEquivProdPi (Sum.elim b.Letter c.Letter)

theorem prod_agree (A : Body W) (x y : (b.prod c).Word) :
    (b.prod c).Agree A x y ↔
      b.Agree A (b.split c x).1 (b.split c y).1 ∧
      c.Agree A (b.split c x).2 (b.split c y).2 :=
  ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩, by
    rintro ⟨h₁,h₂⟩ (i|i)
    · exact h₁ i
    · exact h₂ i⟩

theorem prod_mass (A : Body W) : (b.prod c).mass A = b.mass A + c.mass A := by
  exact Fintype.sum_sum_type (fun i : b.I ⊕ c.I =>
    if i ∈ (b.prod c).hid A then Real.log (Nat.card ((b.prod c).Letter i)) else 0)

theorem prod_mono (hb : Monotone b.hid) (hc : Monotone c.hid) :
    Monotone (b.prod c).hid := by
  rintro A A' h (i|i)
  · exact fun hi => hb h (show i ∈ b.hid A from hi)
  · exact fun hi => hc h (show i ∈ c.hid A from hi)

theorem prod_none {A : Body W} (hb : b.hid A = ∅) (hc : c.hid A = ∅) :
    (b.prod c).hid A = ∅ := by
  ext (i|i) <;> simp [prod,hb,hc] <;> rfl

theorem prod_all {A : Body W} (hb : b.hid A = Set.univ) (hc : c.hid A = Set.univ) :
    (b.prod c).hid A = Set.univ := by
  ext (i|i) <;> simp [prod,hb,hc]

end Bundle

namespace Slots

variable (P : Slots W)

/-- Part of the score of A below a subgroup cut. -/
def pot (H : AddSubgroup W) (A : Body W) : ℝ :=
  ∑ i ∈ P.inside (subgroup H), if i ∈ P.inside A then logSize (P.U i) else 0

@[simp] theorem pot_top (A : Body W) : P.pot ⊤ A = P.score A := by
  simp [pot, score]

@[simp] theorem pot_bot (A : Body W) : P.pot ⊥ A = 0 := by
  rw [pot, Body.subgroup_bot]
  exact sum_eq_zero (fun i hi => by simp [P.zero_weight hi])

def slack (H : AddSubgroup W) := (subgroup H).vol - P.score (subgroup H)

end Slots

/-- A fragment representing the layer from `H` to `K`, at cost accounted against `t`
atomic steps. -/
structure Fragment (P : Slots W) (S : Set (Body W)) (D : ℝ) (H K : AddSubgroup W) (t : ℕ) where
  b : Bundle W
  f : b.Word → W
  E : Set W
  mono : Monotone b.hid
  lo : b.hid (subgroup H) = ∅
  hi : b.hid (subgroup K) = Set.univ
  mem : ∀ x, f x ∈ K
  onto : ∀ w ∈ K, ∃ x, w - f x ∈ H
  iff_sub : ∀ J, subgroup J ∈ S → H ≤ J → J ≤ K → ∀ x y,
    b.Agree (subgroup J) x y ↔ f x - f y ∈ J
  diff : ∀ A x y, b.Agree A x y → f x - f y ∈ (↑((t * P.count * 8) • A) : Set W) + E
  cost : logSize E ≤ 2000 * (t * (P.count + 1 : ℝ) * D + (P.slack K - P.slack H))
  mass : ∀ A, P.pot K A - P.pot H A - t * P.count * D ≤ b.mass A

namespace Fragment
variable {P : Slots W} {S : Set (Body W)} {D : ℝ} {H J K : AddSubgroup W} {t t' : ℕ}

theorem none (u : Fragment P S D H K t) {A : Body W} (h : A ≤ subgroup H) :
    u.b.hid A = ∅ := Set.subset_empty_iff.mp ((u.mono h).trans u.lo.le)

theorem all (u : Fragment P S D H K t) {A : Body W} (h : subgroup K ≤ A) :
    u.b.hid A = Set.univ := Set.univ_subset_iff.mp (u.hi.ge.trans (u.mono h))

theorem trivial : Nonempty (Fragment P S D H H 0) := by
  let b : Bundle W := ⟨Empty, Empty.elim, fun _ => ∅⟩
  exact ⟨⟨b, fun _ => 0, {0}, monotone_const, rfl, Set.ext fun i => i.elim,
    fun _ => H.zero_mem,
    fun w hw => ⟨fun i => i.elim, by simpa⟩,
    fun _ _ _ _ _ _ => ⟨fun _ => by simp, fun _ i => i.elim⟩,
    fun _ _ _ _ => by simp,
    by simp, fun A => by simp [Bundle.mass,b]⟩⟩

private theorem iff_add (u : Fragment P S D H J t) (v : Fragment P S D J K t')
    (hj : subgroup J ∈ S) (hjk : J ≤ K)
    {M} (hm : subgroup M ∈ S) (hl : H ≤ M) (hr : M ≤ K) (ht : M ≤ J ∨ J ≤ M)
    (x y x' y') :
    u.b.Agree (subgroup M) x y ∧ v.b.Agree (subgroup M) x' y' ↔
      (u.f x + v.f x') - (u.f y + v.f y') ∈ M := by
  rw [add_sub_add_comm]
  have hmem := J.sub_mem (u.mem x) (u.mem y)
  rcases ht with h|h
  · rw [v.b.agree_none (v.none (show subgroup M ≤ subgroup J from h)),
      u.iff_sub _ hm hl h]
    constructor
    · rintro ⟨hx,rfl⟩
      simpa
    · intro hx
      have hy := J.sub_mem (h hx) hmem
      rw [add_sub_cancel_left] at hy
      rw [← v.iff_sub _ hj le_rfl hjk, v.b.agree_none v.lo] at hy
      subst y'
      exact ⟨by simpa using hx, rfl⟩
  · rw [and_iff_right (u.b.agree_all (u.all (show subgroup J ≤ subgroup M from h)) x y),
      v.iff_sub _ hm h hr]
    exact (M.add_mem_cancel_left (h hmem)).symm

theorem append [Finite W] (hs : IsChain (· ≤ ·) S)
    (u : Fragment P S D H J t) (v : Fragment P S D J K t')
    (hj : subgroup J ∈ S) (hhj : H ≤ J) (hjk : J ≤ K) :
    Nonempty (Fragment P S D H K (t+t')) := by
  let s := u.b.split v.b
  refine ⟨⟨u.b.prod v.b, fun x => u.f (s x).1 + v.f (s x).2, u.E + v.E,
    Bundle.prod_mono _ _ u.mono v.mono,
    Bundle.prod_none _ _ u.lo (v.none hhj), Bundle.prod_all _ _ (u.all hjk) v.hi,
    fun _ => K.add_mem (hjk (u.mem _)) (v.mem _), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w hw
    obtain ⟨y,hy⟩ := v.onto _ hw
    obtain ⟨x,hx⟩ := u.onto _ hy
    refine ⟨s.symm (x,y), ?_⟩
    rw [s.apply_symm_apply, add_comm, ← sub_sub]
    exact hx
  · intro M hm hl hr x y
    rw [Bundle.prod_agree]
    exact iff_add u v hj hjk hm hl hr (hs.total hm hj) ..
  · intro A x y h
    rw [Bundle.prod_agree] at h
    rw [add_sub_add_comm, add_mul, add_mul, add_smul, Body.coe_add, add_add_add_comm]
    exact Set.add_mem_add (u.diff _ _ _ h.1) (v.diff _ _ _ h.2)
  · apply (logSize_add_le ..).trans
    push_cast
    linarith [u.cost, v.cost]
  · intro A
    rw [Bundle.prod_mass]
    push_cast
    linarith [u.mass A, v.mass A]

/-- Gap in the chain of subgroups. -/
def Gap (S : Set (Body W)) (H K : AddSubgroup W) : Prop :=
  subgroup H ∈ S ∧ subgroup K ∈ S ∧ H < K ∧
    ∀ J, subgroup J ∈ S → H ≤ J → J ≤ K → J = H ∨ J = K

theorem assemble [Finite W] (hs : IsChain (· ≤ ·) S) (h0 : 0 ∈ S) (h1 : ⊤ ∈ S)
    (h : ∀ H K, Gap S H K → Nonempty (Fragment P S D H K 1)) :
    ∃ t ≤ S.ncard, Nonempty (Fragment P S D ⊥ ⊤ t) := by
  let seg (K : AddSubgroup W) := {A | A ∈ S ∧ A ≤ subgroup K}
  let r K := (seg K).ncard
  suffices main : ∀ K, subgroup K ∈ S → ∃ t ≤ r K, Nonempty (Fragment P S D ⊥ K t) by
    simpa [r, seg] using main ⊤ (by simpa)
  intro K
  induction K using (measure r).wf.induction with
  | h K ih =>
    intro hk
    rcases (bot_le : ⊥ ≤ K).eq_or_lt with hb|hb
    · subst K
      exact ⟨0, Nat.zero_le _, trivial⟩
    have : Finite (AddSubgroup W) := Finite.of_injective _ SetLike.coe_injective
    let T := {H | subgroup H ∈ S ∧ H < K}
    have hT : T.Nonempty := ⟨⊥, by simpa, hb⟩
    obtain ⟨J, ⟨hj,hjk⟩, hm⟩ := T.toFinite.exists_maximalFor id T hT
    have hr : r J < r K := by
      have hs : seg J ⊂ seg K :=
        ⟨fun _ hx => ⟨hx.1, hx.2.trans (show subgroup J ≤ subgroup K from hjk.le)⟩,
          fun hx => hjk.not_ge (hx (show subgroup K ∈ seg K from ⟨hk,le_rfl⟩)).2⟩
      exact Set.ncard_lt_ncard hs
    obtain ⟨t, ht, ⟨u⟩⟩ := ih J hr hj
    obtain ⟨v⟩ := h J K ⟨hj,hk,hjk, by
      intro H hH hl hr
      rcases hr.eq_or_lt with he|hlt
      · exact .inr he
      · exact .inl (le_antisymm (hm (show H ∈ T from ⟨hH,hlt⟩) hl) hl)⟩
    exact ⟨t+1, by omega, append hs u v hj bot_le hjk.le⟩

end Fragment
end OAI.Combinatorics.Langlands.TCProof
