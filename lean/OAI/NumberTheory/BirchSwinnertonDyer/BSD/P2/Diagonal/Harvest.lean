module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Offers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Prism.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Prism.Panorama

/-!
## Arbitrarily high simultaneous contacts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal

variable {P : Pencil} {a : ℚ}

/-- Contact of width ≥ H. -/
structure Overlap (x y : P.Point) (H : ℝ) (g : Pole) : Prop where
  fee : g.IsFee
  wide : H ≤ g.width
  high (v) : 0 < g (.inl v) → P.Sound v ∧ P.chord v x y ≤ Real.exp (-g (.inl v))

structure Constellation (S : Finset P.Point) (y : P.Point)
    (H : ℝ) (g : P.Point → Pole) : Prop where
  overlap : ∀ x ∈ S, Overlap x y H (g x)
  disjoint : (S : Set P.Point).Pairwise fun x z => g x ⊓ g z = 0

structure Harvest (P : Pencil) (a : ℚ) where
  edge : ℚ
  edge_pos : 0 < edge
  slope : ℝ
  slope_nonneg : 0 ≤ slope
  find (S : Finset P.Point) (ne : S.Nonempty) :
    ∃ e : ℝ, ∀ B, ∃ H ≥ B, ∃ y g, Constellation S y H g ∧
      ∀ u : ℚ, 0 ≤ u → u ≤ edge → ∃ k : Card P a, k.x = y ∧ k.t = u ∧
        k.fee.width ≤ (a + slope * u) * H + e

open Pencil Pencil.Prism Filter Real

lemma harvest (h : P.IsGeom) (ha : 0 < a) : Nonempty (Harvest P a) := by
  obtain ⟨k,hk,p,hf⟩ := panorama h 0
  let t := edge P k a
  let d := slope P k
  have nd : 0 ≤ d := slope_nonneg ..
  refine ⟨⟨t,edge_pos P hk ha,d,nd,?_⟩⟩
  intro M _
  obtain ⟨F,f,b⟩ := (hf.and ((eventually_all_finset M).mpr
    (fun x _ => P.eventually_based x))).exists
  obtain ⟨r,bn,m,rates⟩ := f M b
  obtain ⟨E,s,C,roll⟩ := bn.roll.exists
  obtain ⟨e,find⟩ := rates.high ha
  have D : (0:ℝ) < r.Q.deg := by exact_mod_cast r.Q.deg_pos
  refine ⟨(a+d*(t:ℝ))*C + e, fun B => ?_⟩
  obtain ⟨n,huge⟩ := (((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp s.tends)).atTop_div_const D).eventually
      (eventually_ge_atTop (B+C))).exists
  let z := s.term n
  obtain ⟨y,hy⟩ := (r.at_U z).zeros_support_nonempty (r.ne_U _) hk
  let R := log z / r.Q.deg
  refine ⟨R-C, le_sub_iff_add_le.mpr huge,y,P.crop E y,⟨?_,?_⟩,?_⟩
  · intro x hx
    refine ⟨⟨?_,crop_pin _ _ _⟩,?_,?_⟩
    · rintro (v|w)
      · simp only [Pole.zero_apply,crop_inl]
        split; exact le_rfl; exact P.contact_nonneg ..
      · exact (crop_pin _ _ _ w).ge
    · rw [sub_le_comm]
      exact le_trans ((le_abs_self _).trans (abs_sub_comm ..).le) (roll.est n x hx y hy)
    · intro v
      rw [crop_inl]
      split; simp
      intro _
      refine ⟨(roll.openAt v ‹_›).sound,?_⟩
      rw [chord]; split; positivity; exact le_rfl
  · intro x hx x' hx' ne
    apply Pole.ext'
    · intro v
      simp only [Pole.inf_apply,Pole.zero_apply,crop_inl]
      split; simp
      apply le_antisymm _ (le_min (P.contact_nonneg ..) (P.contact_nonneg ..))
      by_contra! high
      obtain ⟨px,px'⟩ := lt_min_iff.mp high
      have o := roll.openAt v ‹_›
      exact ne (o.apart_contacts (AbsPlace.abs_natCast_le_one o.sound.nonarch z) hy hx hx' px px')
    · intro w; simp [fun x => crop_pin E y x w]
  intro u hu le
  have mem {x} (hx : x ∈ r.roots z) : r.point x ∈ r.Q.affineFiber z := by
    rwa [← r.Q.zeros_linearForm_support, Finset.mem_coe,Finsupp.mem_support_iff,← r.zeros_U,
      ← Finsupp.mem_support_iff]
  have clean : r.Q.Clean z := by
    refine le_antisymm (r.Q.ncard_affineFiber_le _) ?_
    rw [r.deg,← (roll.round n).simple.card,← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn _ (fun _ => mem) r.point.injective.injOn
      (r.Q.finite_affineFiber _)
  obtain ⟨j,jx,jt,w⟩ := find _ clean y (mem hy) u hu le
  refine ⟨j,jx,jt,w.trans ?_⟩
  rw [hgt_natCast, mul_sub, ← add_assoc]
  apply add_le_add_left
  rw [sub_add]
  apply le_sub_iff_add_le.mpr
  apply add_le_of_nonpos_right
  have := roll.nonneg
  rw [sub_nonpos]
  gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
