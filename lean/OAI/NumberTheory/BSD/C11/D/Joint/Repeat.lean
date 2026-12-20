module

public import OAI.NumberTheory.BSD.Cat.CutPi
public import OAI.NumberTheory.BSD.Prob.Degree.Splits

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Degree

variable {G : Stage} [G.Full] {V : G.Obj} {ι : Type} [Fintype ι] {X : ι → G.Obj}

/-- Rectangular compatibility of scalar degrees. -/
structure PiSplit (D : Degree V.Cut) (E : ∀ i, Degree (X i).Cut)
    (e : V ≅ₒ G.pi X) : Prop where
  extd (A : ∀ i, (X i).Cut) :
    D.extd (e.symm.hom.map (Cut.pi A)) = ∑ i, (E i).extd (A i)

/-- Interval call is unchanged under a degree-compatible embedding. -/
theorem callBetween_map {Y : G.Obj} {f : Y ⟶ₒ V} {D : Degree V.Cut} {E : Degree Y.Cut}
    (hf : Function.Injective f) (he : ∀ x, D.extd (f.map x) = E.extd x)
    (a b : Y.Cut) (s : ℝ) :
    D.callBetween (f.map a) (f.map b) s = E.callBetween a b s := by
  have hr x : D.reg (f.map x) ↔ E.reg x := by
    rw [← D.extd_ne_bot, he, E.extd_ne_bot]
  have hd x : D.d (f.map x) = E.d x := by
    by_cases hx : E.reg x
    · rw [← WithBot.coe_eq_coe, ← E.extd_eq hx, ← D.extd_eq ((hr x).mpr hx), he]
    · rw [D.d_eq_zero (mt (hr x).mp hx), E.d_eq_zero hx]
  unfold callBetween
  congr 1
  ext t
  constructor
  · rintro ⟨y, ⟨hy, hlo, hhi⟩, rfl⟩
    have er : y ≤ f.range := hhi.trans (f.map_mono le_top)
    have : ∃ x, f.map x = y := ⟨f.comap y, by rw [Hom.map_comap, inf_eq_right.mpr er]⟩
    obtain ⟨x, rfl⟩ := this
    rw [Hom.gc, Hom.comap_map_of_injective hf] at hlo hhi
    exact ⟨x, ⟨(hr x).mp hy, hlo, hhi⟩, by simp [hd, Hom.len_map_of_injective hf]⟩
  · rintro ⟨x, ⟨hx, hlo, hhi⟩, rfl⟩
    exact ⟨f.map x, ⟨(hr x).mpr hx, f.map_mono hlo, f.map_mono hhi⟩,
      by simp [hd, Hom.len_map_of_injective hf]⟩

namespace PiSplit

variable {D : Degree V.Cut} {E : ∀ i, Degree (X i).Cut} {e : V ≅ₒ G.pi X}
variable {A B : ∀ i, (X i).Cut}

theorem reg (h : D.PiSplit E e) :
    D.reg (e.symm.hom.map (Cut.pi A)) ↔ ∀ i, (E i).reg (A i) := by
  rw [← D.extd_ne_bot, h.extd, ne_eq, WithBot.sum_eq_bot_iff]
  simp

theorem d (h : D.PiSplit E e) (ha : ∀ i, (E i).reg (A i)) :
    D.d (e.symm.hom.map (Cut.pi A)) = ∑ i, (E i).d (A i) := by
  rw [← WithBot.coe_eq_coe, ← D.extd_eq (h.reg.mpr ha), h.extd, WithBot.coe_sum]
  exact Finset.sum_congr rfl fun i _ => (E i).extd_eq (ha i)

theorem of (reg : ∀ A, D.reg (e.symm.hom.map (Cut.pi A)) ↔ ∀ i, (E i).reg (A i))
    (degree : ∀ A, (∀ i, (E i).reg (A i)) →
      D.d (e.symm.hom.map (Cut.pi A)) = ∑ i, (E i).d (A i)) :
    D.PiSplit E e where
  extd A := by
    by_cases ha : ∀ i, (E i).reg (A i)
    · rw [D.extd_eq ((reg A).mpr ha), degree A ha, WithBot.coe_sum]
      exact Finset.sum_congr rfl fun i _ => ((E i).extd_eq (ha i)).symm
    · rw [D.extd_not (mt (reg A).mp ha)]
      symm
      rw [WithBot.sum_eq_bot_iff]
      simpa using ha

omit [G.Full] in
private theorem map_pi_top (e : V ≅ₒ G.pi X) :
    e.symm.hom.map (Cut.pi fun _ => ⊤) = ⊤ := by
  rw [Cut.pi_top, Hom.map_top]
  exact Hom.range_eq_top.mpr e.symm.bijective.2

theorem extd_top (h : D.PiSplit E e) :
    D.extd ⊤ = ∑ i, (E i).extd ⊤ := by rw [← map_pi_top e, h.extd]

theorem d_top (h : D.PiSplit E e) :
    D.d ⊤ = ∑ i, (E i).d ⊤ := by
  rw [← map_pi_top e]
  exact h.d fun i => (E i).reg_top

theorem splits (h : D.PiSplit E e) {p : Cell V.Cut} {q : ∀ i, Cell (X i).Cut}
    (hy : p.yes = e.symm.hom.map (Cut.pi fun i => (q i).yes))
    (hn : p.no = e.symm.hom.map (Cut.pi fun i => (q i).no))
    (hs : ∀ i, (E i).Splits (q i)) :
    D.Splits p := by
  rw [Splits, hy, hn, h.extd, h.extd, h.extd_top, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hs i

section
variable [DecidableEq ι]

theorem extd_single (h : D.PiSplit E e) (i : ι) (x : (X i).Cut) :
    D.extd (e.symm.hom.map ((single X i).map x)) = (E i).extd x := by
  rw [Cut.single_map_eq_pi, h.extd, Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne]
  · simp

theorem callBetween_single (h : D.PiSplit E e) (i : ι) (a b : (X i).Cut) (s : ℝ) :
    D.callBetween (e.symm.hom.map ((single X i).map a))
        (e.symm.hom.map ((single X i).map b)) s =
      (E i).callBetween a b s := by
  rw [← Hom.comp_map, ← Hom.comp_map]
  apply callBetween_map
  · have hl : Function.LeftInverse (eval X i) (single X i) := fun _ => single_apply_same ..
    exact e.symm.bijective.1.comp hl.injective
  · intro x; rw [Hom.comp_map, h.extd_single]
end

section step
variable [DecidableEq ι]

-- Isolate one rectangle factor. Splitting by this one coordinate gives
-- a complementary pair, preserved by the endpoints; calls add.
private theorem callBetween_step (h : D.PiSplit E e)
    (ha : ∀ i, (E i).reg (A i)) (hab : ∀ i, A i ≤ B i) (s : ℝ) (i : ι) :
    D.callBetween (e.symm.hom.map (Cut.pi A)) (e.symm.hom.map (Cut.pi B)) s =
      (E i).callBetween (A i) (B i) s +
        D.callBetween (e.symm.hom.map (Cut.pi (Function.update A i ⊥)))
          (e.symm.hom.map (Cut.pi (Function.update B i ⊥))) s := by
  let R (U : ∀ j, (X j).Cut) := e.symm.hom.map (Cut.pi U)
  have hs U W : R U ⊔ R W = R fun j => U j ⊔ W j := by
    unfold R
    rw [Cut.pi_sup, Hom.map_sup]
  have hi U W : R U ⊓ R W = R fun j => U j ⊓ W j := by
    unfold R
    rw [Cut.pi_inf, ← Hom.map_inf_comap,
      Hom.comap_map_of_injective e.symm.bijective.1]
  let q (j : ι) : Cell (X j).Cut := if j = i then ⊤ else ⊥
  let p : Cell V.Cut :=
    { yes := R fun j => (q j).yes
      no := R fun j => (q j).no
      inf_eq_bot := by rw [hi]; simp [R, Cell.inf_eq_bot]
      sup_eq_top := by rw [hs]; simpa [R, Cell.sup_eq_top] using map_pi_top e }
  have hsplit : D.Splits p := h.splits (q := q) rfl rfl (by intro j; unfold q; split <;> simp)
  have hp U : p.Preserves (R U) := by
    simp only [p, Cell.Preserves, hi, hs]
    apply congrArg R
    funext j
    by_cases hji : j = i <;> simp [q, hji]
  have hy U : R U ⊓ p.yes = e.symm.hom.map ((single X i).map (U i)) := by
    simp only [p, hi, Cut.single_map_eq_pi]
    apply congrArg R
    funext j
    obtain rfl|hne := eq_or_ne j i
    · simp [q]
    · simp [q, hne]
  have hn U : R U ⊓ p.no = R (Function.update U i ⊥) := by
    simp only [p, hi]
    apply congrArg R
    funext j
    obtain rfl|hne := eq_or_ne j i
    · simp [q]
    · simp [q, hne]
  have hlo : R A ≤ R B := e.symm.hom.map_mono (Cut.pi_mono hab)
  change D.callBetween (R A) (R B) s = _
  rw [hsplit.callBetween_eq (h.reg.mpr ha) hlo (hp A) (hp B), hy, hy, hn, hn,
    h.callBetween_single]

end step

/-- Interval call formula; only lower endpoint must be regular. -/
theorem callBetween (h : D.PiSplit E e)
    (ha : ∀ i, (E i).reg (A i)) (hab : ∀ i, A i ≤ B i) (s : ℝ) :
    D.callBetween (e.symm.hom.map (Cut.pi A)) (e.symm.hom.map (Cut.pi B)) s =
      ∑ i, (E i).callBetween (A i) (B i) s := by
  classical
  let r (t : Finset ι) (U : ∀ i, (X i).Cut) (i : ι) := if i ∈ t then U i else ⊥
  suffices ∀ t : Finset ι,
      D.callBetween (e.symm.hom.map (Cut.pi (r t A))) (e.symm.hom.map (Cut.pi (r t B))) s =
        ∑ i ∈ t, (E i).callBetween (A i) (B i) s by
    simpa [r] using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp [r]
    apply le_antisymm _ (D.callOn_nonneg _ _)
    apply D.callOn_le
    intro x _ hx
    simp [le_bot_iff.mp hx]
  | insert i t hi ih =>
    have hr U : Function.update (r (insert i t) U) i ⊥ = r t U := by
      funext j
      obtain rfl|hne := eq_or_ne j i
      · simp [r, hi]
      · simp [r, hne]
    rw [Finset.sum_insert hi, callBetween_step h _ _ s i, hr, hr, ih]
    · simp [r]
    · intro j; unfold r; split; exact ha j; simp
    · intro j; unfold r; split; exact hab j; exact le_rfl

theorem callOn (h : D.PiSplit E e) (B : ∀ i, (X i).Cut) (s : ℝ) :
    D.callOn (e.symm.hom.map (Cut.pi B)) s = ∑ i, (E i).callOn (B i) s := by
  simpa using h.callBetween (B := B) (fun i => (E i).reg_bot) (fun _ => bot_le) s

theorem call (h : D.PiSplit E e) (s : ℝ) :
    D.call s = ∑ i, (E i).call s := by
  simpa only [map_pi_top, callOn_top] using h.callOn (fun _ => ⊤) s

theorem putBetween (h : D.PiSplit E e)
    (ha : ∀ i, (E i).reg (A i)) (hb : ∀ i, (E i).reg (B i))
    (hab : ∀ i, A i ≤ B i) (s : ℝ) :
    D.putBetween (e.symm.hom.map (Cut.pi A)) (e.symm.hom.map (Cut.pi B)) s =
      ∑ i, (E i).putBetween (A i) (B i) s := by
  simp only [Degree.putBetween, h.callBetween ha hab, h.d ha, h.d hb,
    Hom.len_map_of_injective e.symm.bijective.1, Cut.len_pi,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem putOn (h : D.PiSplit E e) (hb : ∀ i, (E i).reg (B i)) (s : ℝ) :
    D.putOn (e.symm.hom.map (Cut.pi B)) s = ∑ i, (E i).putOn (B i) s := by
  simpa using h.putBetween (fun i => (E i).reg_bot) hb (fun _ => bot_le) s

theorem put (h : D.PiSplit E e) (s : ℝ) :
    D.put s = ∑ i, (E i).put s := by
  simpa only [map_pi_top, putOn_top] using h.putOn (fun i => (E i).reg_top) s

theorem optBetween (h : D.PiSplit E e) (ha : ∀ i, (E i).reg (A i))
    {U : ∀ i, (X i).Cut} {s : ℝ}
    (ho : ∀ i, (E i).OptBetween (A i) (B i) s (U i)) :
    D.OptBetween (e.symm.hom.map (Cut.pi A)) (e.symm.hom.map (Cut.pi B)) s
      (e.symm.hom.map (Cut.pi U)) where
  reg := h.reg.mpr fun i => (ho i).reg
  lo := e.symm.hom.map_mono (Cut.pi_mono fun i => (ho i).lo)
  hi := e.symm.hom.map_mono (Cut.pi_mono fun i => (ho i).hi)
  eqBetween := by
    rw [h.callBetween ha (fun i => (ho i).lo.trans (ho i).hi), h.d (fun i => (ho i).reg), h.d ha]
    simp only [Hom.len_map_of_injective e.symm.bijective.1, Cut.len_pi,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (ho i).eqBetween

theorem opt (h : D.PiSplit E e) {s : ℝ} (ho : ∀ i, (E i).Opt s (A i)) :
    D.Opt s (e.symm.hom.map (Cut.pi A)) := by
  have q := h.optBetween (fun i => (E i).reg_bot) ho
  rw [map_pi_top, Cut.pi_bot, Hom.map_bot] at q
  exact q

theorem scale (h : D.PiSplit E e) (c : ℝ) :
    (D.scale c).PiSplit (fun i => (E i).scale c) e := by
  refine .of (fun _ => h.reg) fun _ ha => ?_
  simp only [d_scale_eq, h.d ha, Finset.mul_sum]

theorem shift (h : D.PiSplit E e) (c : ℝ) :
    (D.shift c).PiSplit (fun i => (E i).shift c) e := by
  refine .of (fun _ => h.reg) fun _ ha => ?_
  rw [D.d_shift (h.reg.mpr ha), h.d ha, Hom.len_map_of_injective e.symm.bijective.1,
    Cut.len_pi, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ((E i).d_shift (ha i) c).symm

end PiSplit
end OAI.NumberTheory.BSD.Degree
