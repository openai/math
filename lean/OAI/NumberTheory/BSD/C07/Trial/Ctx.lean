module

public import OAI.NumberTheory.BSD.C07.Trial.Dial
public import OAI.NumberTheory.BSD.C07.Pair.BoxLaw
public import OAI.NumberTheory.BSD.C07.Melt.Lattice
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open Set MeasureTheory HeckeWeil.AR

structure PairEq (d : Dial) (e : ℝ) (d' : Dial) (e' : ℝ)
    (ρ : ℝ) (b : Box) (m : Sig → Sig → ℝ) : Prop where
  J (q q' : Fin 4) : ∑ σ, ∑ σ', m (q, σ) (q', σ') =
    4 * ρ * ∫ z, d.A e z.1 z.2 * d'.A e' z.1 z.2 ∂b.vol
  V : ∑ q, ∑ σ, ∑ σ', (sign σ * sign σ' * m (q, σ) (q, σ')) =
    16 * d.b * d'.b * ρ * ∫ z, Real.exp z.1 * d.D e z.1 z.2 * d'.D e' z.1 z.2 ∂b.vol

namespace PairEq

variable {d d' : Dial} {e e' ρ : ℝ} {b : Box} {m : Sig → Sig → ℝ}

lemma swap (h : PairEq d e d' e' ρ b m) :
    PairEq d' e' d e ρ b (fun k k' ↦ m k' k) where
  J q q' := by
    rw [Finset.sum_comm, h.J]
    simp_rw [mul_comm (d.A _ _ _)]
  V := by
    calc ∑ q, ∑ σ, ∑ σ', (sign σ * sign σ' * m (q, σ') (q, σ))
       = ∑ q, ∑ σ, ∑ σ', (sign σ * sign σ' * m (q, σ) (q, σ')) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp [mul_comm]
     _ = _ := by rw [h.V]; simp [mul_comm,mul_left_comm,mul_assoc]

lemma scale (h : PairEq d e d' e' ρ b m) (r : ℝ) :
    PairEq d e d' e' (r * ρ) b (fun k k' ↦ r * m k k') where
  J q q' := by simp_rw [← Finset.mul_sum, h.J]; ring
  V := by simp_rw [mul_left_comm (_ * _) r, ← Finset.mul_sum, h.V]; ring

lemma congr_m (h : PairEq d e d' e' ρ b m) {m' : Sig → Sig → ℝ}
    (he : ∀ k k', m k k' = m' k k') :
    PairEq d e d' e' ρ b m' :=
  (funext fun k ↦ funext <| he k) ▸ h

end PairEq

/-- A trial context on a box in an ambient rank lattice (dual convention). -/
structure Ctx (B : Box) (L : Type*) where
  slot : Box → L
  I : Type
  dial : I → Dial
  batch : Index → I
  hit : I → ℝ → Sig → L

namespace Ctx

variable {B : Box} {L M : Type*}
variable (C : Ctx B L)

/-- Context consisting of permanent readings. -/
def permanent (B : Box) (slot : Box → L) (hit : Index → ℝ → Sig → L) : Ctx B L where
  slot := slot
  I := Index
  dial i := i.1.1
  batch := id
  hit := hit

/-- Extend by an extra trial on a possibly amplified context. -/
def augment (f : L → M) (d : Dial) (hit : ℝ → Sig → M) : Ctx B M where
  slot b := f (C.slot b)
  I := Option C.I
  dial o := Option.elim o d C.dial
  batch p := some (C.batch p)
  hit o := Option.elim o hit (fun i e k ↦ f (C.hit i e k))

def gens : Set L :=
  C.slot '' Iic B ∪ {x | ∃ i e, (C.dial i).Good B e ∧ ∃ k, C.hit i e k = x}

lemma slot_gen {b : Box} (hb : b ≤ B) : C.slot b ∈ C.gens := .inl ⟨_, hb, rfl⟩

lemma hit_gen {i : C.I} {e : ℝ} (h : (C.dial i).Good B e) (k : Sig) :
    C.hit i e k ∈ C.gens := .inr ⟨_, _, h, k, rfl⟩

lemma gens_augment (f : L → M) (d : Dial) (hit : ℝ → Sig → M) :
    (C.augment f d hit).gens =
      f '' C.gens ∪ {x | ∃ e, d.Good B e ∧ ∃ k, hit e k = x} := by
  ext x
  constructor
  · rintro (⟨b,hb,rfl⟩ | ⟨i,e,h,k,rfl⟩)
    · exact .inl ⟨_, C.slot_gen hb, rfl⟩
    · cases i with
      | none => exact .inr ⟨_, h, k, rfl⟩
      | some i => exact .inl ⟨_, C.hit_gen (i := i) h k, rfl⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨e,h,k,rfl⟩)
    · rcases hx with ⟨b,hb,rfl⟩ | ⟨i,e,h,k,rfl⟩
      · exact (C.augment f d hit).slot_gen hb
      · exact (C.augment f d hit).hit_gen (i := some i) h k
    · exact (C.augment f d hit).hit_gen (i := none) h k

variable [RankLat L] [RankLat M]

/-- Inputs for the probability step. -/
structure OK : Prop where
  batch_inj : Function.Injective C.batch
  dial_batch (p : Index) : C.dial (C.batch p) = p.1.1
  slot : BoxLaw B C.slot
  dist : FlatSpec id C.gens
  J₁ {i : C.I} {e : ℝ} (h : (C.dial i).Good B e) {b : Box} (hb : b ≤ B) (q : Fin 4) :
    ∑ σ, len (C.slot b ⊓ C.hit i e (q, σ)) =
      2 * (total L / B.m) * ∫ z, (C.dial i).A e z.1 z.2 ∂b.vol
  pair {i j : C.I} {e e' : ℝ} (hne : i ≠ j)
      (h : (C.dial i).Good B e) (h' : (C.dial j).Good B e') {b : Box} (hb : b ≤ B) :
    PairEq (C.dial i) e (C.dial j) e' (total L / B.m) b
      (fun k k' ↦ len (C.slot b ⊓ (C.hit i e k ⊓ C.hit j e' k')))

namespace OK

variable {C}

lemma dial_index (h : C.OK) {d : Dial} (hd : d.Rational) (n : ℕ) :
    C.dial (C.batch (index d hd n)) = d := h.dial_batch _

lemma augment (hok : C.OK)
    {f : L → M} {d : Dial} {hit : ℝ → Sig → M}
    {r : ℝ} (hs : Scales f r) (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hdist : FlatSpec id (C.augment f d hit).gens)
    (hnew : ∀ {e}, d.Good B e → ∀ {b}, b ≤ B → ∀ q : Fin 4,
      ∑ σ, len (f (C.slot b) ⊓ hit e (q, σ)) =
        2 * (total M / B.m) * ∫ z, d.A e z.1 z.2 ∂b.vol)
    (hpair : ∀ (j : C.I) {e e'}, d.Good B e → (C.dial j).Good B e' →
      ∀ {b}, b ≤ B → PairEq d e (C.dial j) e' (total M / B.m) b
        (fun k k' ↦ len (f (C.slot b) ⊓ (hit e k ⊓ f (C.hit j e' k'))))) :
    (C.augment f d hit).OK := by
  have ht : total M = r * total L := by simpa only [hs.top,total] using hs.len_eq ⊤
  refine ⟨Option.some_injective _ |>.comp hok.batch_inj, hok.dial_batch, ?_, hdist, ?_, ?_⟩
  · change BoxLaw B (fun b => f (C.slot b))
    refine ⟨fun h h' => hs.mono (hok.slot.mono h h'), ?_, ?_⟩
    · intro b b' hb hb' h
      rw [disjoint_iff, ← hi, (hok.slot.apart hb hb' h).eq_bot, hs.bot]
    · intro b hb
      rw [hs.len_eq, hok.slot.law hb, ht, mul_assoc]
  · intro i e h b hb q
    cases i with
    | none => exact hnew h hb q
    | some i =>
      change ∑ σ, len (f (C.slot b) ⊓ f (C.hit i e (q, σ))) =
        2 * (total M / B.m) * ∫ z, (C.dial i).A e z.1 z.2 ∂b.vol
      simp_rw [← hi, hs.len_eq, ← Finset.mul_sum, hok.J₁ (i := i) h hb q, ht]
      ring
  · intro i j e e' hne h h' b hb
    cases i <;> cases j
    · exact (hne rfl).elim
    · exact hpair _ h h' hb
    · rename_i i
      refine (hpair i h' h hb).swap.congr_m fun k k' ↦ ?_
      rw [inf_comm (hit _ _)]
      rfl
    · rename_i i j
      rw [ht, mul_div_assoc]
      refine ((hok.pair (i := i) (j := j) (fun he ↦ hne (congrArg some he)) h h' hb).scale r).congr_m
        fun k k' ↦ ?_
      rw [← hs.len_eq, hi, hi]
      rfl

end OK
end Ctx
end OAI.NumberTheory.BSD.C07.Trial
