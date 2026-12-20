module

public import OAI.NumberTheory.BSD.C04.G.B.Passage
import OAI.NumberTheory.HeckeWeil.AR.Strike

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.G

open ShaFiniteness HeckeWeil.AR Filter

variable {N I : Type} {L : N → Type 1}
variable [∀ n, RankLat (L n)]
variable {u : Ultrafilter I} {π : I → N}
section
variable {f g : ∀ n, F (L n)}

lemma test_const (a : ℝ) : IsTest (L := L) u π (fun _ => anchor a) :=
  ⟨a, a, .of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩

lemma test_zero : IsTest (L := L) u π (fun _ => 0) := by
  simpa only [anchor_zero] using (test_const (L := L) (u := u) (π := π) 0)

lemma IsTest.shift (hf : IsTest u π f) (t : ℝ) :
    IsTest u π (fun n => shift (f n) t) := by
  obtain ⟨a, b, h⟩ := hf
  exact ⟨_, _, h.mono fun _ h => h.shift _⟩

lemma IsTest.caps (hf : IsTest u π f) (hg : IsTest u π g) (t : ℝ) :
    ∃ a b, a < t ∧ t < b ∧
      (∀ᶠ i in u, InCap a b (f (π i))) ∧
      (∀ᶠ i in u, InCap a b (g (π i))) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨c, d, k⟩ := hg
  exact ⟨min (min a c) (t-1), max (max b d) (t+1),
    (min_le_right ..).trans_lt (sub_one_lt _),
    (lt_add_one _).trans_le (le_max_right ..),
    h.mono fun _ h => h.mono (by simp) (by simp),
    k.mono fun _ h => h.mono (by simp) (by simp)⟩

lemma IsTest.sup (hf : IsTest u π f) (hg : IsTest u π g) :
    IsTest u π (fun n => f n ⊔ g n) := by
  obtain ⟨a, b, _, _, h, k⟩ := hf.caps hg 0
  exact ⟨_, _, h.mp (k.mono fun _ hk hf => hf.sup hk)⟩

lemma IsTest.dil (hf : IsTest u π f) (t : ℝ) :
    IsTest u π (fun n => dil t (f n)) := by
  rcases le_total t 0 with h|h
  · simp_rw [dil_nonpos h]
    exact test_zero
  obtain ⟨a, b, k⟩ := hf
  exact ⟨_, _, k.mono fun _ k => k.dil h⟩

lemma IsTest.cadd (hf : IsTest u π f) (hg : IsTest u π g) :
    IsTest u π (fun n => cadd (f n) (g n)) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨c, d, k⟩ := hg
  refine ⟨a + c, b + d, ?_⟩
  filter_upwards [h, k] with i h k
  constructor
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono h.1 k.1
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono h.2 k.2

lemma IsTest.congr (hf : IsTest u π f)
    (he : ∀ᶠ i in u, f (π i) = g (π i)) : IsTest u π g := by
  obtain ⟨a, b, h⟩ := hf
  refine ⟨a, b, ?_⟩
  filter_upwards [h, he] with _ h e using e ▸ h

end

variable {X Y : Type 1} [RankLat X] [RankLat Y]

section
variable (u π)

/-- Two assignments on the test sequences. Properties hold on tests
(`IsTest`, i.e. uniform bounds). -/
structure ComparableTests (T : (∀ n, F (L n)) → F X)
    (S : (∀ n, F (L n)) → F Y) : Prop where
  mass : total Y = total X
  T_congr {f g} : IsTest u π f → (∀ᶠ i in u, f (π i) = g (π i)) → T f = T g
  T_cap {a b f} : (∀ᶠ i in u, InCap a b (f (π i))) → InCap a b (T f)
  T_shift {f} : IsTest u π f → ∀ a, T (fun n => shift (f n) a) = shift (T f) a
  T_dil {f} : IsTest u π f → ∀ a, T (fun n => dil a (f n)) = dil a (T f)
  S_congr {f g} : IsTest u π f → (∀ᶠ i in u, f (π i) = g (π i)) → S f = S g
  S_cap {a b f} : (∀ᶠ i in u, InCap a b (f (π i))) → InCap a b (S f)
  S_shift {f} : IsTest u π f → ∀ a, S (fun n => shift (f n) a) = shift (S f) a
  S_dil {f} : IsTest u π f → ∀ a, S (fun n => dil a (f n)) = dil a (S f)
  T_sup {f g} : IsTest u π f → IsTest u π g → T (fun n => f n ⊔ g n) = T f ⊔ T g
  T_cadd {f g} : IsTest u π f → IsTest u π g →
    T (fun n => cadd (f n) (g n)) = cadd (T f) (T g)
  super {f g} : IsTest u π f → IsTest u π g →
    cadd (S f) (S g) ≤ S (fun n => cadd (f n) (g n))
  two {f g} : IsTest u π f → IsTest u π g →
    len (S f ⊓ 0) + gap (S g) 0 ≤ len (T f ⊔ T g)

end

namespace ComparableTests

variable {T : (∀ n, F (L n)) → F X} {S : (∀ n, F (L n)) → F Y}
variable (c : ComparableTests u π T S)

/-- Law and lower-order properties. -/
structure Good (_c : ComparableTests u π T S) (f : ∀ n, F (L n)) : Prop where
  test : IsTest u π f
  law (a : ℝ) : gap (S f) (anchor a) = gap (T f) (anchor a)
  lower {g} : IsTest u π g → (∀ᶠ i in u, f (π i) ≤ g (π i)) → S f ≤ S g

variable {f g : ∀ n, F (L n)}

include c

lemma T_const (a : ℝ) : T (fun _ => anchor a) = anchor a := by
  obtain ⟨h, k⟩ := c.T_cap (f := fun _ => anchor a) (.of_forall fun _ => ⟨le_rfl, le_rfl⟩)
  exact le_antisymm k h

lemma T_zero : T (fun _ => 0) = 0 := by simpa only [anchor_zero] using c.T_const 0

lemma S_const (a : ℝ) : S (fun _ => anchor a) = anchor a := by
  obtain ⟨h, k⟩ := c.S_cap (f := fun _ => anchor a) (.of_forall fun _ => ⟨le_rfl, le_rfl⟩)
  exact le_antisymm k h

lemma S_zero : S (fun _ => 0) = 0 := by simpa only [anchor_zero] using c.S_const 0

lemma rate_eq : rate (F Y) = rate (F X) := by rw [rate_F, rate_F, c.mass]

lemma len_le (hf : IsTest u π f) : len (S f) ≤ len (T f) := by
  simpa only [gap_eq, sup_idem, add_sub_cancel] using c.two hf hf

lemma call_le (hf : IsTest u π f) (a : ℝ) :
    gap (S f) (anchor a) ≤ gap (T f) (anchor a) := by
  have h := c.two test_zero (hf.shift (-a))
  rw [c.S_zero, c.S_shift hf, c.T_zero, c.T_shift hf, inf_idem, len_zero, zero_add,
    sup_comm, ← sub_zero (len _), ← len_zero (X := F X), ← gap_eq_sup,
    gap_shift_left, gap_shift_left, neg_neg] at h
  exact h

lemma good_zero : c.Good (fun _ => 0) where
  test := test_zero
  law a := by
    rw [c.S_zero, c.T_zero]
    exact (call_self _ a).trans (by rw [c.rate_eq]; exact (call_self _ a).symm)
  lower hg he := by
    obtain ⟨a, b, h⟩ := hg
    rw [c.S_zero, ← anchor_zero]
    refine (c.S_cap (b := b) ?_).1
    filter_upwards [h, he] with i h e using ⟨by rw [anchor_zero]; exact e, h.2⟩

variable {c}

lemma Good.congr (hf : c.Good f) (he : ∀ᶠ i in u, f (π i) = g (π i)) : c.Good g where
  test := hf.test.congr he
  law a := by rw [← c.S_congr hf.test he, ← c.T_congr hf.test he, hf.law]
  lower hk h := by
    rw [← c.S_congr hf.test he]
    apply hf.lower hk
    filter_upwards [he, h] with _ e h using e.le.trans h

lemma Good.shift (hf : c.Good f) (t : ℝ) : c.Good (fun n => shift (f n) t) where
  test := hf.test.shift t
  law a := by rw [c.S_shift hf.test, c.T_shift hf.test, gap_shift_left, gap_shift_left,
    shift_anchor, hf.law, shift_anchor]
  lower {g} hg he := by
    rw [c.S_shift hf.test, ← shift_le_shift_iff (s := -t),
      shift_shift, add_neg_cancel, shift_zero, ← c.S_shift hg]
    apply hf.lower (hg.shift _)
    filter_upwards [he] with _ h
    rw [← shift_le_shift_iff (s := t), shift_shift, neg_add_cancel, shift_zero]
    exact h

lemma Good.dil (hf : c.Good f) (t : ℝ) : c.Good (fun n => dil t (f n)) := by
  rcases le_or_gt t 0 with ht|ht
  · simp_rw [dil_nonpos ht]
    exact c.good_zero
  refine ⟨hf.test.dil t, ?_, ?_⟩
  · intro a
    have e : t * (a / t) = a := mul_div_cancel₀ a ht.ne'
    rw [c.S_dil hf.test, c.T_dil hf.test, ← e, ← dil_anchor ht.le,
      ← dil_anchor ht.le, gap_dil ht.le, gap_dil ht.le, hf.law]
  · intro g hg he
    rw [c.S_dil hf.test, ← dil_le_dil_iff (inv_pos.mpr ht), inv_dil_dil ht,
      ← c.S_dil hg]
    apply hf.lower (hg.dil _)
    filter_upwards [he] with _ h
    rw [← dil_le_dil_iff ht, dil_inv_dil ht]
    exact h

variable (c)

lemma good_const (a : ℝ) : c.Good (fun _ => anchor a) := c.good_zero.shift a

variable {c}

section Strike
attribute [local instance] strikeAPI

lemma Good.displ_eq (hf : c.Good f) : displ 0 (S f) = displ 0 (T f) :=
  strike_ext (displ_int ..) (displ_int ..) fun a => by
    rw [displ_call, displ_call]
    exact hf.law a

lemma Good.size_sq (hf : c.Good f) : size (S f)^2 = size (T f)^2 := by
  rw [← dist_origin_left, ← dist_origin_left, ← area_bt, ← area_bt, ← displ_area,
      ← displ_area, hf.displ_eq]

lemma Good.len_eq (hf : c.Good f) : len (S f) = len (T f) := by
  have h := @LawTheory.displ_mean (F Y) (by infer_instance) _ 0 (S f)
  rw [hf.displ_eq, displ_mean, len_zero, len_zero, sub_zero, sub_zero] at h
  exact h.symm

variable (c)

private lemma strict (x₁ x₂ : F X) (y₁ y₂ : F Y)
    (h₁ : len y₁ = len x₁) (h₂ : len y₂ = len x₂)
    (h : ∀ a, call y₁ y₂ a ≤ call x₁ x₂ a) :
    dist y₁ y₂ ^ 2 ≤ dist x₁ x₂ ^ 2 ∧
    (dist x₁ x₂ ^ 2 ≤ dist y₁ y₂ ^ 2 → displ y₁ y₂ = displ x₁ x₂) := by
  have h' := strike_dominance (displ_sq y₁ y₂) (displ_sq x₁ x₂)
    (by rw [displ_mass, displ_mass, c.rate_eq])
    (by rw [displ_mean, displ_mean, h₂, h₁])
    (fun a => by rw [displ_call, displ_call]; exact h a)
  rw [← area_bt, ← area_bt, ← displ_area, ← displ_area]
  rcases h' with e|l
  · exact ⟨by rw [e], fun _ => e⟩
  · exact ⟨l.le, fun k => False.elim (l.not_ge k)⟩

end Strike

lemma Good.lower_sup (hf : c.Good f) (hg : c.Good g) :
    S f ⊔ S g ≤ S (fun n => f n ⊔ g n) :=
  sup_le
    (hf.lower (hf.test.sup hg.test) (.of_forall fun _ => le_sup_left))
    (hg.lower (hf.test.sup hg.test) (.of_forall fun _ => le_sup_right))

lemma Good.gap_le (hf : c.Good f) (hg : c.Good g) :
    gap (S f) (S g) ≤ gap (T f) (T g) := by
  rw [gap_eq_sup, gap_eq_sup, hg.len_eq, ← c.T_sup hf.test hg.test]
  exact sub_le_sub ((len_mono (hf.lower_sup hg)).trans (c.len_le (hf.test.sup hg.test))) le_rfl

lemma Good.displ_pair (hf : c.Good f) (hg : c.Good g) :
    displ (S f) (S g) = displ (T f) (T g) := by
  apply (c.strict _ _ _ _ hf.len_eq hg.len_eq _).2
  · have call (a) : call 0 (cadd (S f) (S g)) a ≤ call 0 (cadd (T f) (T g)) a := by
      rw [← c.T_cadd hf.test hg.test]
      exact (gap_mono_left (c.super hf.test hg.test) _).trans
        (c.call_le (hf.test.cadd hg.test) a)
    have k := (c.strict _ _ _ _
      (by rw [len_zero, len_zero]) (by rw [len_cadd, len_cadd, hf.len_eq, hg.len_eq]) call).1
    rw [dist_origin_left, dist_origin_left, size_sq_cadd, size_sq_cadd,
      hf.size_sq, hg.size_sq] at k
    rw [dist_sq_eq, dist_sq_eq, hf.size_sq, hg.size_sq]
    linarith only [k]
  · intro a
    rw [call, call, ← c.S_shift hf.test, ← c.T_shift hf.test]
    exact hg.gap_le (hf.shift a)

lemma Good.gap_match (hf : c.Good f) (hg : c.Good g) :
    gap (S f) (S g) = gap (T f) (T g) := by
  rw [← call_zero, ← call_zero, ← displ_call, ← displ_call, hg.displ_pair hf]

lemma Good.len_sup (hf : c.Good f) (hg : c.Good g) :
    len (S f ⊔ S g) = len (T f ⊔ T g) := by
  have h := hf.gap_match hg
  rw [gap_eq_sup, gap_eq_sup, hg.len_eq] at h
  exact sub_left_inj.mp h

lemma Good.sup_eq (hf : c.Good f) (hg : c.Good g) :
    S (fun n => f n ⊔ g n) = S f ⊔ S g := by
  apply Eq.symm
  apply eq_of_len_eq (hf.lower_sup hg)
  apply le_antisymm (len_mono (hf.lower_sup hg))
  rw [hf.len_sup hg, ← c.T_sup hf.test hg.test]
  exact c.len_le (hf.test.sup hg.test)

lemma Good.lower_join (hf : c.Good f) (hg : c.Good g) {k}
    (hk : IsTest u π k) (hle : ∀ᶠ i in u, f (π i) ⊔ g (π i) ≤ k (π i)) :
    S (fun n => f n ⊔ g n) ≤ S k := by
  rw [hf.sup_eq hg]
  exact sup_le (hf.lower hk (hle.mono fun _ h => le_sup_left.trans h))
    (hg.lower hk (hle.mono fun _ h => le_sup_right.trans h))

lemma Good.floor_const (hf : c.Good f) (a : ℝ) :
    c.Good (fun n => f n ⊔ anchor a) := by
  have hg := c.good_const a
  refine ⟨hf.test.sup hg.test, fun t => ?_, hf.lower_join hg⟩
  rw [hf.sup_eq hg, c.T_sup hf.test hg.test, c.T_const, c.S_const]
  change call 0 (S f ⊔ HeckeWeil.AR.shift 0 a) t = call 0 (T f ⊔ HeckeWeil.AR.shift 0 a) t
  rw [← displ_call, ← displ_call, displ_sup, displ_sup, hf.displ_eq]

lemma Good.sup (hf : c.Good f) (hg : c.Good g) :
    c.Good (fun n => f n ⊔ g n) := by
  refine ⟨hf.test.sup hg.test, fun a => ?_, hf.lower_join hg⟩
  rw [hf.sup_eq hg, c.T_sup hf.test hg.test, gap_eq_sup, gap_eq_sup, len_anchor, len_anchor,
      c.rate_eq, sup_assoc, sup_assoc]
  have h := hf.len_sup (hg.floor_const a)
  rw [hg.sup_eq (c.good_const a), c.T_sup hg.test (test_const a),
      c.T_const, c.S_const] at h
  rw [h]

variable (c)

lemma specified {γ : Type*} {eval : ∀ n, γ → F (L n)}
    (h : ∀ a, c.Good fun n => eval n a)
    (hf : Specified (Filter.map π u) eval f) : c.Good f := by
  induction hf with
  | gen => exact h _
  | zero => exact c.good_zero
  | shift _ _ ih => exact ih.shift _
  | dil _ _ ih => exact ih.dil _
  | sup _ _ i j => exact i.sup j
  | congr _ he ih => exact ih.congr (Filter.eventually_map.mp he)

omit c in
private lemma cut_trunc {x y : F X} (hy : 0 ≤ y) (a : ℝ) {t : ℝ} (h : t ≤ a) :
    cut (cadd x y) t ≤ cut (cadd (x ⊓ anchor a) y) t := by
  apply le_cut_of_forall_lt
  intro s hs
  refine (cut_cadd_le _ _ hs).trans (iSup_le fun u => ?_)
  rcases le_or_gt u a with hu|hu
  · have e := inf_le_cut_cadd (x ⊓ anchor a) y u (s-u)
    rwa [cut_inf, cut_anchor, ite_eq_left hu, inf_top_eq, add_sub_cancel] at e
  · have hx : x ⊓ anchor a ≤ cadd (x ⊓ anchor a) y := by
      simpa only [cadd_zero] using cadd_mono (le_refl (x ⊓ anchor a)) hy
    refine inf_le_left.trans (le_trans ?_ (le_iff_cut.mp hx s))
    rw [cut_inf, cut_anchor, ite_eq_left (hs.le.trans h), inf_top_eq]
    exact antitone_cut _ ((hs.le.trans h).trans hu.le)

omit c in
lemma call_super {x y : F X} (hx : 0 ≤ x) (hy : 0 ≤ y) {a : ℝ} (ha : 0 ≤ a) :
    gap x (anchor a) + gap y (anchor a) ≤ gap (cadd x y) (anchor a) := by
  rw [gap_eq, gap_eq, gap_eq, sub_add_sub_comm, len_cadd, ← len_cadd (x ⊓ _)]
  apply sub_le_sub le_rfl
  apply len_mono
  apply le_iff_cut.mpr
  intro t
  rw [cut_inf, cut_anchor]
  split
  · rename_i h
    refine inf_le_left.trans ((cut_trunc hy a h).trans ?_)
    rw [cadd_comm, cadd_comm _ (y ⊓ _)]
    exact cut_trunc (le_inf hx (by rw [← anchor_zero]; exact anchor_mono ha)) a h
  · rw [inf_bot_eq]
    exact bot_le

lemma S_call_super {a : ℝ} (ha : 0 ≤ a)
    (hf : IsTest u π f) (hg : IsTest u π g) (fn : 0 ≤ S f) (gn : 0 ≤ S g)
    {k} (he : ∀ᶠ i in u, k (π i) = cadd (f (π i)) (g (π i))) :
    gap (S f) (anchor a) + gap (S g) (anchor a) ≤ gap (S k) (anchor a) := by
  refine (call_super fn gn ha).trans (gap_mono_left ((c.super hf hg).trans ?_) _)
  exact (c.S_congr (hf.cadd hg) (he.mono fun _ e => e.symm)).le

lemma good_iff (hf : IsTest u π f) :
    c.Good f ↔
      (∀ t : ℝ, len (S f ⊓ anchor t) = len (T f ⊓ anchor t)) ∧
      ∀ g, IsTest u π g → (∀ᶠ i in u, f (π i) ≤ g (π i)) → S f ≤ S g := by
  constructor
  · intro h
    refine ⟨fun t => ?_, fun _ => h.lower⟩
    have e := h.law t
    rw [gap_eq, gap_eq, h.len_eq] at e
    exact sub_right_inj.mp e
  · rintro ⟨law, order⟩
    refine ⟨hf, fun t => ?_, fun {g} => order g⟩
    obtain ⟨a, b, h⟩ := hf
    have e := law b
    rw [inf_eq_left.mpr (c.S_cap h).2, inf_eq_left.mpr (c.T_cap h).2] at e
    rw [gap_eq, gap_eq, law t, e]

lemma full_law
    (hf : ∀ᶠ i in u, InCap 0 1 (f (π i)))
    (h : ∀ a ∈ Set.Icc (0:ℝ) 1, gap (S f) (anchor a) = gap (T f) (anchor a))
    (a : ℝ) : gap (S f) (anchor a) = gap (T f) (anchor a) := by
  have s := c.S_cap hf
  have t := c.T_cap hf
  rcases le_total a 0 with ha|ha
  · have e := h 0 ⟨le_rfl, zero_le_one⟩
    rw [gap_of_ge s.1, gap_of_ge t.1, anchor_zero, anchor_zero,
      len_zero, len_zero, sub_zero, sub_zero] at e
    rw [gap_of_ge ((anchor_mono ha).trans s.1), gap_of_ge ((anchor_mono ha).trans t.1),
      len_anchor, len_anchor, c.rate_eq, e]
  rcases le_total 1 a with ha'|ha'
  · rw [gap_of_le (s.2.trans (anchor_mono ha')), gap_of_le (t.2.trans (anchor_mono ha'))]
  exact h a ⟨ha, ha'⟩

end ComparableTests

end OAI.NumberTheory.BSD.C04.G
