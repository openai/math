module
public import OAI.NumberTheory.BSD.C11.G.Stall
public import OAI.NumberTheory.BSD.C11.G.Receipt
public import OAI.NumberTheory.BSD.C11.Mural.Prod
public import OAI.NumberTheory.BSD.C11.GradeColumn.Grades

/-!
# Anchor for the modified filtration

An anchor is a relation R⊂W×H (in fact a partial function onto H).
Given the W filtration, we take G to be its direct images under R.
Use modified filtration C on H as in Stall.
Grade R as a relation (W's filtration with C),
and H with degree modified by grading by C. Compute the kernel
and image of the new relation cell-by-cell, and obtain a Receipt.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage Obj

variable {I : Type} [LinearOrder I]
variable {C : Stage} {W H V X : C.Obj}

structure Anchor (R : (W ×ₒ H).Cut) : Prop where
  single : (inr ..).comap R = ⊥
  onto : (snd ..).map R = ⊤

def lead (R : (W ×ₒ H).Cut) (U : W.Cut) : H.Cut :=
  (snd ..).map (R ⊓ U.prod ⊤)

theorem mem_lead {R : (W ×ₒ H).Cut} {U} {y} :
    y ∈ lead R U ↔ ∃ w ∈ U, (w,y) ∈ R := by
  rw [lead, Hom.mem_map]
  refine ⟨?_, fun ⟨w,hw,h⟩ => ⟨(w,y), ⟨h,hw,Cut.mem_top⟩, rfl⟩⟩
  rintro ⟨⟨w,y⟩,⟨h,hw,_⟩,rfl⟩
  exact ⟨w,hw,h⟩

lemma lead_bot (R : (W ×ₒ H).Cut) : lead R ⊥ = (inr ..).comap R := by
  ext; simp [mem_lead]

lemma lead_top (R : (W ×ₒ H).Cut) : lead R ⊤ = (snd ..).map R := by
  simp [lead]

variable [C.Full] [Fintype I]

def Anchor.net {R : (W ×ₒ H).Cut} (a : Anchor R) (m : Mural I W V) : Net I H.Cut :=
  netMk (fun s => lead R (m.net s))
    (fun _ _ h => Hom.map_mono _ (inf_le_inf le_rfl (Cut.prod_mono (m.net.mono h) le_rfl)))
    (by rw [map_bot, lead_bot, a.single])
    (by rw [map_top, lead_top, a.onto])

variable (m : Mural I W V) (n : Mural I H X) (R : (W ×ₒ H).Cut)

lemma lead_split {T} (h : m.Split T) :
    n.Split (lead ((m.prod n).linear R) T) := by
  intro i
  refine Hom.map_le.mpr fun x hx => ?_
  obtain ⟨v,hv,hx⟩ := mem_lead.mp hx
  have hs := (((m.prod n).split_linear R).stable i).mem hx
  rw [Mural.pin_prod] at hs
  exact mem_lead.mpr ⟨_,(h.stable i).mem hv,hs⟩

lemma back_lead {T} (h : m.Split T) (i) :
    n.back i (lead ((m.prod n).linear R) T) =
      n.net.lo i ⊔ (n.net.hi i ⊓ lead R (m.back i T)) := by
  have e := (m.prod n).map_pin_linear_eq i R
  rw [((m.prod n).split_linear R).map_pin, Mural.piece_prod] at e
  rw [← n.back_apply]
  have piece : n.piece i ⊓ lead ((m.prod n).linear R) T =
      n.apply i (lead R (m.back i T)) := by
    ext x
    rw [Cut.mem_inf, mem_lead, n.mem_apply]
    constructor
    · rintro ⟨px, v, hv, rel⟩
      have t : (m.pin i v, n.pin i x) ∈ (m.prod n).apply i R := by
        rw [← (m.prod n).map_pin_linear_eq, Mural.pin_prod]
        exact Hom.mem_map.mpr ⟨(v,x),rel,rfl⟩
      rw [n.pin_of_mem px] at t
      obtain ⟨⟨w,y⟩, hR, ink⟩ := (m.prod n).mem_apply.mp t
      obtain ⟨s,t⟩ := (m.ink_prod n ..).mp ink
      exact ⟨y, mem_lead.mpr ⟨w,m.mem_back.mpr ⟨_,(h.stable i).mem hv,s⟩,hR⟩, t⟩
    · rintro ⟨y,hy,t⟩
      obtain ⟨w, hw, hR⟩ := mem_lead.mp hy
      obtain ⟨v,hv,s⟩ := m.mem_back.mp hw
      have r : (v,x) ∈ (m.prod n).apply i R :=
        (m.prod n).mem_apply.mpr ⟨(w,y),hR,(m.ink_prod n ..).mpr ⟨s,t⟩⟩
      rw [← e] at r
      exact ⟨t.mem_piece,v,hv,r.2⟩
  rw [← piece, ← n.apply_back, n.back_apply,
    inf_eq_right.mpr (n.back_le_hi ..), sup_eq_right.mpr (n.lo_le_back ..)]

variable {m n R}

omit [C.Full] in
private lemma gap_sum {U T} (h : n.Split U) (g : n.Split T) :
    gap U T = ∑ i, gap (n.back i U) (n.back i T) := by
  rw [gap_eq, h.len_eq_sum, (h.inf g).len_eq_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [n.back_inf, gap_eq, sub_sub_sub_cancel_right]

private lemma sum_le_one (c : ℝ) (hc : 0 ≤ c) (f : I → ℝ)
    (g : I → LowerSet I) (s : LowerSet I) [DecidablePred fun i => g i = s]
    (h : Function.Injective g)
    (le : ∀ i, f i ≤ if g i = s then c else 0) :
    ∑ i, f i ≤ c := by
  refine (Finset.sum_le_sum (fun i _ => le i)).trans ?_
  by_cases r : ∃ j, g j = s
  · obtain ⟨j, rfl⟩ := r
    simp [h.eq_iff]
  · push Not at r
    simpa [r]


omit [Fintype I] in
private lemma iio_injective : Function.Injective (LowerSet.Iio (α := I)) := by
  intro i j e
  have neq (a : I) : a ∉ LowerSet.Iio a := lt_irrefl a
  exact le_antisymm (le_of_not_gt (by simpa only [← LowerSet.mem_Iio_iff,e] using neq j))
    (le_of_not_gt (by simpa only [← LowerSet.mem_Iio_iff,← e] using neq i))

theorem receipt {D : Degree H.Cut} {E : Degree X.Cut}
    (a : Anchor R) {k K} (stall : Stalled D k K (a.net m) n.net)
    (h : D.Grades E n 0) :
    Receipt D E ((inr ..).comap ((m.prod n).linear R)) ((snd ..).map ((m.prod n).linear R)) k K := by
  classical
  have d {x} (hx : E.reg x) :
      E.d x = ∑ i, (D.d (n.back i x) - D.d (n.net.lo i)) := by simpa using h.d hx
  rw [← lead_bot, ← lead_top]
  refine ⟨stall.nn, stall.le, ?_, ?_⟩
  · intro t ht x hx
    obtain ⟨s, r⟩ := (h.reg x).mp hx
    rw [d hx, s.len_eq_sum, gap_sum s (lead_split m n R m.split_bot),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine sum_le_one _ (D.call_nonneg _) _ LowerSet.Iio ⊥ iio_injective fun i => ?_
    rw [back_lead m n R m.split_bot, m.back_bot]
    exact stall.up ht i (r i) (n.lo_le_back ..) (n.back_le_hi ..)
  · intro t ht x hx
    obtain ⟨s, r⟩ := (h.reg x).mp hx
    rw [d hx, d E.reg_top, ← HeckeWeil.AR.len_top, n.split_top.len_eq_sum, s.len_eq_sum,
      gap_sum (lead_split m n R m.split_top) s, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine sum_le_one _ (D.put_nonneg _) _ LowerSet.Iic ⊤ LowerSet.Iic_injective fun i => ?_
    rw [back_lead m n R m.split_top, m.back_top, n.back_top, sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right]
    exact stall.down ht i (r i) (n.lo_le_back ..) (n.back_le_hi ..)

end OAI.NumberTheory.BSD.C11.G
