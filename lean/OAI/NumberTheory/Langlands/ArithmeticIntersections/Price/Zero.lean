module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Grid
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.StepInduction

/-!
# Zero aperture across orbits
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
open Set

section

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {v : FinPlace K}
  {a b c d : Profile Gal(K/ℚ)}

lemma Away.mono (h : Away v a b) (ha : c ≤ a) (hb : d ≤ b) :
    Away v c d := fun x y ho => le_antisymm
  ((mul_le_mul (ha x) (hb y) (d.nonneg y) (a.nonneg x)).trans_eq (h x y ho))
  (mul_nonneg (c.nonneg x) (d.nonneg y))

lemma Away.add_left (h : Away v a c) (k : Away v b c) : Away v (a+b) c := by
  intro x y ho
  rw [Profile.add_apply, add_mul, h x y ho,k x y ho,zero_add]

lemma Away.add_right (h : Away v a b) (k : Away v a c) : Away v a (b+c) :=
  (h.symm.add_left k.symm).symm

omit [IsGalois ℚ K] in
lemma TimeAway.symm (h : TimeAway v a b) : TimeAway v b a := by
  intro p q t ht
  rw [mul_comm]
  exact h q p t ht

end

namespace Setup

variable {F : GField} {C : Cellar F} {v : FinPlace F}
  {R : Setup C v} {a b c d : Profile F.G}

lemma paid_zero (ho : Away v a b)
    (h : ∀ f : Profile F.G, f.Step → R.ok (f+a+b) →
      ∀ H, 0 ≤ H → C.excess C.sector H f a b ≤ 0) : R.Paid a b 0 := by
  refine ⟨le_rfl, ?_⟩
  intro f hf hw H hk e
  rw [ho.overlap_zero,mul_zero,Cellar.excess,C.inf_of_zero (h f hf hw H hk),sub_self]

lemma Paid.add_left_zero (h : R.Paid a b 0) (k : R.Paid c b 0) (ha : a.Step) :
    R.Paid (a+c) b 0 := by simpa using h.add_left k ha

lemma reduce_zero (ha : a.Step)
    (h : ∀ x ℓ i u, 0 < ℓ → ℓ ≤ logPrime v.p → 0 < u → leg x ℓ i u ≤ a →
      R.Paid (leg x ℓ i u) b 0) : R.Paid a b 0 := by
  refine ha.induction (fun c => R.Paid c b 0) (logPrime_pos v.p) (.zero ..) ?_ ?_
  · intro x y hxy hl i he
    let u := a (Multiplicative.ofAdd y,i)
    rw [show Profile.colored x y {i} u = leg x (y-x) i u by rw [leg,add_sub_cancel]]
    rcases (show 0 ≤ u from a.nonneg _).eq_or_lt with hu|hu
    · rw [← hu, leg_zero]; exact .zero ..

    · refine h x _ i u (sub_pos.mpr hxy) hl.le hu (fun z => ?_)
      rw [leg_apply,add_sub_cancel,max_eq_left hu.le]
      split
      · rename_i hz
        exact (he z hz).ge
      · exact a.nonneg z
  · intro c d hc _ _ _ hz h₁ h₂
    have e : c ⊔ d = c+d := by
      ext z
      rw [Profile.sup_apply, Profile.add_apply]
      rcases hz z with h|h
      · rw [h, sup_eq_right.mpr (d.nonneg_apply z), zero_add]
      · rw [h, sup_eq_left.mpr (c.nonneg_apply z), add_zero]
    rw [e]
    exact h₁.add_left_zero h₂ hc

variable (R) in
lemma paid_timeAway (ha : a.Step) (hb : b.Step) (ho : TimeAway v a b) : R.Paid a b 0 := by
  refine reduce_zero ha ?_
  intro x ℓ i u h₁ hl hu hia
  apply Paid.symm
  refine reduce_zero hb ?_
  intro y k j t h₂ hk ht hjb
  apply Paid.symm
  have ho' := ho.mono hia hjb
  apply paid_zero ho'.away
  intro f hf hw H h
  have ht := R.apex.separated _ _ _ _ i j u t h₁ hl h₂ hk (ho'.separated hu ht) hu.le ht.le
  simpa only [mul_zero] using C.excess_upper h (R.base hw) (ht f hf (R.enlarge hw) H h)

lemma paid_slab (s t : Finset (Lane v)) (x y : ℝ) (u w : Lane v → ℝ)
    (D : Lane v → Lane v → ℝ)
    (h : ∀ p ∈ s, ∀ q ∈ t, R.Paid (p.band ⊥ x y (u p)) (q.band ⊥ x y (w q)) (D p q)) :
    R.Paid (slab s x y u) (slab t x y w) (∑ p ∈ s, ∑ q ∈ t, D p q) := by
  refine Paid.sum_left _ _ _ (fun p _ => p.step_band ..) (fun p hp => Paid.symm ?_)
  exact Paid.sum_left _ _ _ (fun q _ => q.step_band ..) (fun q hq => (h p hp q hq).symm)

variable (R)

lemma paid_band_away {p q : Lane v} {x y u w : ℝ}
    (hxy : x < y) (hl : y-x ≤ logPrime v.p) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (ho : Away v (p.band ⊥ x y u) (q.band ⊥ x y w)) :
    R.Paid (p.band ⊥ x y u) (q.band ⊥ x y w) 0 := by
  rcases hu.eq_or_lt with rfl|hu'
  · rw [Lane.band_zero]; exact .zero ..
  rcases hw.eq_or_lt with rfl|hw'
  · rw [Lane.band_zero]; exact (Paid.zero ..).symm
  have ht := right_mem_Ioc.mpr hxy
  have hn : ¬Orbit v (p.point y) (q.point y) :=
    ho.not_orbit ((p.band_point ⊥ ht hu).trans_ne hu'.ne')
      ((q.band_point ⊥ ht hw).trans_ne hw'.ne')

  have hd : p.Apart ⊥ q := by
    rw [Lane.apart_bot]
    rintro rfl; exact hn (.refl ..)
  apply paid_zero ho
  intro f hf hok H h
  simpa [Lane.touch_bot, contact_off hn] using R.gate_bot.upper hxy hl hd hu hw hf hok h

lemma paid_away (ha : a.Step) (hb : b.Step) : Away v a b → R.Paid a b 0 := by
  refine GridClosed.induction (v := v) (P := fun a b => Away v a b → R.Paid a b 0) ⟨?_,?_⟩ ha hb
  · intro s x y u w hx hxy hy hu hw ho
    have hle (u : Lane v → ℝ) (p) (hp : p ∈ s) : p.band ⊥ x y (u p) ≤ slab s x y u :=
      Finset.single_le_sum (f := fun q => q.band ⊥ x y (u q)) (fun _ _ => bot_le) hp
    simpa using paid_slab s s x y u w (fun _ _ => 0)
      (fun p hp q hq => R.paid_band_away hxy (by linarith) (hu p) (hw q)
        (ho.mono (hle u p hp) (hle w q hq)))
  · intro a b c d ha hb hc hd h k hx ho
    have l (a b : Profile F.G) : a ≤ a+b := le_add_of_nonneg_right bot_le
    have r (a b : Profile F.G) : b ≤ a+b := le_add_of_nonneg_left bot_le
    refine Paid.add_left_zero (Paid.symm ?_) (Paid.symm ?_) ha
    · exact (h (ho.mono (l _ _) (l _ _))).symm.add_left_zero
        (R.paid_timeAway hd ha (hx.mono (l _ _) (r _ _)).symm) hb
    · exact (R.paid_timeAway hb hc (hx.mono (r _ _) (l _ _))).add_left_zero
        (k (ho.mono (r _ _) (r _ _))).symm hb

variable {H : ℝ} {f : Profile F.G}

lemma excess_away (ha : a.Step) (hb : b.Step) (ho : Away v a b)
    (hf : f.Step) (hw : R.ok (f+a+b)) (h : 0 ≤ H) :
    C.excess C.sector H f a b ≤ 0 := by
  rw [(R.paid_away ha hb ho).eq hf hw h,ho.overlap_zero,mul_zero]

lemma sup_away (ha : a.Step) (hb : b.Step) (ho : Away v a b)
    (hf : f.Step) (hw : R.ok (f+a+b)) (h : 0 ≤ H) :
    C.S H (f+a) ⊔ C.S H (f+b) = C.S H (f+a+b) :=
  C.sup_of_zero h (R.fit hw) (R.excess_away ha hb ho hf hw h)

lemma parallel (e : C.E) (ha : a.Step) (hb : b.Step) (hc : c.Step) (hd : d.Step)
    (ho : Away v (a+b) (c+d)) (hf : f.Step) (hw : R.ok (f+(a+c)+(b+d))) (h : 0 ≤ H) :
    C.excess e H f (a+c) (b+d) = C.excess e H f a b + C.excess e H f c d := by
  refine C.excess_parallel e h (R.fit hw) (R.excess_away (ha.add hb) (hc.add hd) ho hf ?_ h)
  rwa [show f+(a+b)+(c+d) = f+(a+c)+(b+d) by ac_rfl]

variable {R} in
lemma Paid.parallel {D : ℝ} (h₁ : R.Paid a b D) (h₂ : R.Paid c d D)
    (ha : a.Step) (hb : b.Step) (hc : c.Step) (hd : d.Step)
    (ho : Away v (a+b) (c+d)) :
    R.Paid (a+c) (b+d) D := by
  refine ⟨h₁.nonneg, ?_⟩
  intro f hf hw H h e
  have l (a b : Profile F.G) : a ≤ a+b := le_add_of_nonneg_right bot_le
  have r (a b : Profile F.G) : b ≤ a+b := le_add_of_nonneg_left bot_le
  rw [R.parallel e ha hb hc hd ho hf hw (h₁.nonneg.trans h),
    h₁.eq hf (R.down (add_le_add (add_le_add le_rfl (l a c)) (l b d)) hw) h,
    h₂.eq hf (R.down (add_le_add (add_le_add le_rfl (r a c)) (r b d)) hw) h,
    overlap_add_left, overlap_add_right, overlap_add_right,
    (ho.mono (l a b) (r c d)).overlap_zero, (ho.mono (r a b) (l c d)).symm.overlap_zero,
    add_zero,zero_add,mul_add]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Setup
