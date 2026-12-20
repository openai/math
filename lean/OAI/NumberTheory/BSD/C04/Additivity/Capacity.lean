module

public import OAI.NumberTheory.BSD.C04.Down.Core
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
open MeasureTheory Set

namespace OAI.NumberTheory.BSD.C04.Additivity.Capacity

private def tail (T : ℝ) (u : ℝ → ℝ) (s : ℝ) :=
  ((volume : Measure ℝ).restrict (Ioc 0 T)).real {x | s ≤ u x}

private theorem anti_tail (T : ℝ) (u : ℝ → ℝ) : Antitone (tail T u) :=
  fun _ _ h => measureReal_mono fun _ q => h.trans q

private theorem tail_nonneg (T : ℝ) (u : ℝ → ℝ) (s : ℝ) : 0 ≤ tail T u s :=
  measureReal_nonneg

private theorem tail_lt_mem {T x s : ℝ} {u : ℝ → ℝ}
    (hu : Antitone u) (hx : x ≤ T) (h : tail T u s < x) : u x < s := by
  by_contra! hn
  have : x ≤ tail T u s := by
    have xpos : 0 ≤ x := (tail_nonneg T u s).trans h.le
    have hr : ((volume : Measure ℝ).restrict (Ioc 0 T)).real (Ioc 0 x) = x := by
      rw [measureReal_restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hx), Real.volume_real_Ioc_of_le xpos]
      simp
    exact hr.ge.trans (measureReal_mono fun _ ht => hn.trans (hu ht.2))
  exact h.not_ge this

private theorem tail_add_le {T ε : ℝ} {u v w : ℝ → ℝ}
    (hu : Antitone u) (hv : Antitone v) (hw : Antitone w) (hε : 0 ≤ ε)
    (h : ∀ a b x, a+b+ε < x → w x ≤ max (u a) (v b)) (s : ℝ) :
    tail T w s ≤ tail T u s + tail T v s + ε := by
  set A := tail T u s
  set B := tail T v s
  have hA : 0 ≤ A := tail_nonneg ..
  have hB : 0 ≤ B := tail_nonneg ..
  have hc : 0 ≤ A+B+ε := by positivity
  have hm : MeasurableSet {x | s ≤ w x} := measurableSet_le measurable_const hw.measurable
  rw [tail, measureReal_restrict_apply hm]
  have e : A+B+ε = volume.real (Ioc 0 (A+B+ε)) := by
    rw [Real.volume_real_Ioc_of_le hc, sub_zero]
  refine le_trans ?_ e.ge
  refine measureReal_mono ?_ measure_Ioc_lt_top.ne
  rintro x ⟨hs, hx0, hxT⟩
  change s ≤ w x at hs
  refine ⟨hx0, ?_⟩
  by_contra! hgt
  let d := (x-(A+B+ε))/3
  have ha : u (A+d) < s := tail_lt_mem hu (by unfold d; linarith)
    (show A < A+d by unfold d; linarith)
  have hb : v (B+d) < s := tail_lt_mem hv (by unfold d; linarith)
    (show B < B+d by unfold d; linarith)
  exact ((h (A+d) (B+d) x (by unfold d; linarith)).trans_lt (max_lt ha hb)).not_ge hs

private theorem integrate_add_le {T ε M : ℝ} {u v w : ℝ → ℝ}
    (hu : Antitone u) (hv : Antitone v) (hw : Antitone w) (hε : 0 ≤ ε)
    (ub : ∀ t, u t ∈ Icc 0 M) (vb : ∀ t, v t ∈ Icc 0 M) (wb : ∀ t, w t ∈ Icc 0 M)
    (h : ∀ a b x, a+b+ε < x → w x ≤ max (u a) (v b)) :
    ∫ t in Ioc 0 T, w t ≤
      (∫ t in Ioc 0 T, u t) + (∫ t in Ioc 0 T, v t) + M * ε := by
  have tail_eq {f : ℝ → ℝ} (hf : Antitone f) (hb : ∀ t, f t ∈ Icc 0 M) :
      ∫ t in Ioc 0 T, f t = ∫ s in Ioc 0 M, tail T f s :=
    Integrable.integral_eq_integral_Ioc_meas_le hf.intervalIntegrable.1
      (.of_forall fun t => (hb t).1) (.of_forall fun t => (hb t).2)
  have hM := le_trans (ub 0).1 (ub 0).2
  have e : M * ε = ∫ _s in Ioc 0 M, ε := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hM, sub_zero, smul_eq_mul]
  have i (f) : IntegrableOn (tail T f) (Ioc 0 M) := (anti_tail ..).intervalIntegrable.1
  rw [tail_eq hw wb, tail_eq hu ub, tail_eq hv vb, e, ← integral_add' (i u) (i v),
    ← integral_add ((i u).add (i v)) (integrable_const ε)]
  exact integral_mono (i w) (((i u).add (i v)).add (integrable_const ε))
    (tail_add_le hu hv hw hε h)

section Lattice

variable {L : Type*} [DistribLattice L]

@[expose] public def defect (d : L → ℝ) (p x : L) :=
  d (p ⊔ x) + d (p ⊓ x) - d p - d x

variable {d : L → ℝ} {a b : L}

private theorem defect_clip (hd : ∀ p x, 0 ≤ defect d p x)
    {x : L} (hax : a ≤ x) (hxb : x ≤ b) (p : L) :
    defect d (a ⊔ (b ⊓ p)) x ≤ defect d p x := by
  have inf_rule : defect d (b ⊓ p) x ≤ defect d p x := by
    let q := b ⊓ p
    have hqp : q ≤ p := inf_le_right
    have hxp : p ⊓ x ≤ q := le_inf (inf_le_right.trans hxb) inf_le_left
    have eq : q ⊓ x = p ⊓ x := (inf_le_inf_right x hqp).antisymm (le_inf hxp inf_le_right)
    have H := hd p (q ⊔ x)
    unfold defect at *
    rw [← sup_assoc, sup_eq_left.mpr hqp, inf_sup_left, inf_eq_right.mpr hqp,
      sup_eq_left.mpr hxp] at H
    rw [show b ⊓ p = q from rfl, eq]
    linarith only [H]
  refine le_trans ?_ inf_rule
  generalize b ⊓ p = q
  let r := a ⊔ q
  have hqr : q ≤ r := le_sup_right
  have hxq : r ≤ q ⊔ x := sup_le (hax.trans le_sup_right) le_sup_left
  have eq : r ⊔ x = q ⊔ x := (sup_le hxq le_sup_right).antisymm (sup_le_sup_right hqr x)
  have H := hd q (r ⊓ x)
  unfold defect at *
  rw [← inf_assoc, inf_eq_left.mpr hqr, sup_inf_left, sup_eq_right.mpr hqr,
    inf_eq_left.mpr hxq] at H
  rw [show a ⊔ q = r from rfl, eq]
  linarith only [H]

private def part (d : L → ℝ) (a b x : L) := d (a ⊔ b ⊓ x) - d a

private theorem split (hab : a ≤ b) (hd : ∀ p x, 0 ≤ defect d p x)
    {e : ℝ} {p : L} (hp : ∀ x, defect d p x ≤ e) (x : L) :
    let c := a ⊔ b ⊓ p
    part d a c x + part d c b x - part d a b x ∈ Icc 0 e := by
  intro c
  let t := a ⊔ b ⊓ x
  have hac : a ≤ c := le_sup_left
  have hcb : c ≤ b := sup_le hab inf_le_left
  have hat : a ≤ t := le_sup_left
  have htb : t ≤ b := sup_le hab inf_le_left
  have plus : c ⊔ t = c ⊔ b ⊓ x := by
    rw [show t = _ from rfl, ← sup_assoc, sup_eq_left.mpr hac]
  have minus : c ⊓ t = a ⊔ c ⊓ x := by
    rw [show t = _ from rfl, inf_sup_left, inf_eq_right.mpr hac, ← inf_assoc, inf_eq_left.mpr hcb]
  have eq : part d a c x + part d c b x - part d a b x = defect d c t := by
    rw [defect, plus, minus]; unfold part t; ring
  rw [eq]
  exact ⟨hd c t, (defect_clip hd hat htb p).trans (hp t)⟩

end Lattice

open Age

variable {ι : Type} {S : Set (Age ι)} {d : LowerSet (Age ι) → ℝ}
variable {a b p : LowerSet (Age ι)} {f g : Age ι → ℝ}

-- Local notation on clipped intervals.
private abbrev value (d : LowerSet (Age ι) → ℝ) (a b : LowerSet (Age ι))
    (f : Age ι → ℝ) (t : ℝ) := part d a b (above f t)

private def area (d : LowerSet (Age ι) → ℝ) (a b : LowerSet (Age ι))
    (f : Age ι → ℝ) (T : ℝ) := ∫ t in Ioc 0 T, value d a b f t

-- Monotonicity, with invariance under changes off S.
@[expose] public def Supported (d : LowerSet (Age ι) → ℝ) (S : Set (Age ι)) :=
  ∀ x y : LowerSet (Age ι), (∀ z ∈ S, z ∈ x → z ∈ y) → d x ≤ d y

private theorem Supported.mono (hd : Supported d S) : Monotone d :=
  fun x y h => hd x y fun _ _ => @h _

private def region (S : Set (Age ι)) (a b : LowerSet (Age ι)) :=
  {z | z ∈ S ∧ z ∈ b ∧ z ∉ a}

private theorem value_le (hd : Supported d S) (hf : Antitone f) (hg : Antitone g) {s t : ℝ}
    (h : ∀ z ∈ region S a b, s < f z → t < g z) :
    value d a b f s ≤ value d a b g t := by
  unfold value part
  gcongr
  refine hd _ _ ?_
  intro z hz m
  by_cases m' : z ∈ a
  · exact Or.inl m'
  · rcases m with m|⟨b', m⟩
    · exact Or.inl m
    · exact Or.inr ⟨b', (mem_above hg).2 (h z ⟨hz, b', m'⟩ ((mem_above hf).1 m))⟩

private theorem anti_value (hd : Supported d S) (hf : Antitone f) :
    Antitone (value d a b f) :=
  fun _ _ h => value_le hd hf hf fun _ _ => lt_of_le_of_lt h

private theorem value_mem (hd : Supported d S) (hab : a ≤ b) (t : ℝ) :
    value d a b f t ∈ Icc 0 (d b - d a) :=
  ⟨sub_nonneg.mpr (hd.mono le_sup_left), sub_le_sub (hd.mono (sup_le hab inf_le_left)) le_rfl⟩

variable {ε e T : ℝ}

private theorem split_area (hab : a ≤ b) (hd : Supported d S)
    (hs : ∀ p x, 0 ≤ defect d p x) (hp : ∀ x, defect d p x ≤ e)
    (hf : Antitone f) (hT : 0 ≤ T) :
    let c := a ⊔ b ⊓ p
    area d a c f T + area d c b f T - area d a b f T ∈ Icc 0 (T*e) := by
  intro c
  have i (x y) : IntegrableOn (value d x y f) (Ioc 0 T) :=
    (anti_value hd hf).intervalIntegrable.1
  have bnd (t : ℝ) :
      value d a c f t + value d c b f t - value d a b f t ∈ Icc 0 e :=
    split hab hs hp _
  unfold area
  rw [← integral_add' (i a c) (i c b), ← integral_sub ((i a c).add (i c b)) (i a b)]
  refine ⟨integral_nonneg fun t => (bnd t).1, ?_⟩
  refine (integral_mono (((i a c).add (i c b)).sub (i a b))
    (integrable_const e) fun t => (bnd t).2).trans ?_
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, sub_zero, smul_eq_mul]

private theorem leaf (hab : a ≤ b) (hd : Supported d S)
    (hf : Antitone f) (hg : Antitone g) (hε : 0 ≤ ε)
    (h : ∀ x ∈ region S a b, ∀ y ∈ region S a b,
      f x + ε < f y → g y + ε < g x → False) :
    area d a b (f+g) T ≤ area d a b f T + area d a b g T + (d b - d a)*ε := by
  have hs : Antitone (f+g) := hf.add hg
  apply integrate_add_le (anti_value hd hf) (anti_value hd hg) (anti_value hd hs) hε
    (value_mem hd hab) (value_mem hd hab) (value_mem hd hab)
  intro s t u hst
  by_cases hf' : ∀ x ∈ region S a b, u < (f+g) x → s < f x
  · exact le_max_of_le_left (value_le hd hs hf hf')
  · push Not at hf'
    obtain ⟨x, hx, hx₁, hx₂⟩ := hf'
    refine le_max_of_le_right (value_le hd hs hg ?_)
    intro y hy hy₁
    by_contra! hy₂
    rw [Pi.add_apply] at hx₁ hy₁
    exact h x hx y hy (by linarith) (by linarith)

private def fee (T : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 2*T + 2*fee T n

private theorem fee_nonneg (hT : 0 ≤ T) (n : ℕ) : 0 ≤ fee T n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [fee]; positivity

private theorem nodes (hd : Supported d S)
    (hs : ∀ p x, 0 ≤ defect d p x)
    (hf : Antitone f) (hg : Antitone g) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (ps : List (LowerSet (Age ι))) (hp : ∀ p ∈ ps, ∀ x, defect d p x ≤ e)
    (hab : a ≤ b)
    (h : ∀ x ∈ region S a b, ∀ y ∈ region S a b, (∀ p ∈ ps, x ∈ p ↔ y ∈ p) →
      f x + ε < f y → g y + ε < g x → False) :
    area d a b (f+g) T ≤ area d a b f T + area d a b g T +
      (d b - d a)*ε + fee T ps.length * e := by
  induction ps generalizing a b with
  | nil =>
    rw [List.length_nil, fee, zero_mul, add_zero]
    exact leaf hab hd hf hg hε fun x hx y hy => h x hx y hy (by simp)
  | cons p ps ih =>
    let c := a ⊔ b ⊓ p
    have hac : a ≤ c := le_sup_left
    have hcb : c ≤ b := sup_le hab inf_le_left
    have hp₀ : ∀ p ∈ ps, ∀ x, defect d p x ≤ e := fun p m => hp p (List.mem_cons_of_mem _ m)
    have m {x} (hx : x ∈ region S a c) : x ∈ p := by
      rcases hx with ⟨_, ha|⟨_, hp'⟩, hna⟩
      · exact (hna ha).elim
      · exact hp'
    have nm {x} (hx : x ∈ region S c b) : x ∉ p :=
      fun hp' => hx.2.2 (.inr ⟨hx.2.1, hp'⟩)
    have l := ih hp₀ hac (fun x hx y hy hp' =>
      h x ⟨hx.1, hcb hx.2.1, hx.2.2⟩ y ⟨hy.1, hcb hy.2.1, hy.2.2⟩
        (List.forall_mem_cons.mpr ⟨iff_of_true (m hx) (m hy), hp'⟩))
    have r := ih hp₀ hcb (fun x hx y hy hp' =>
      h x ⟨hx.1, hx.2.1, fun ha => hx.2.2 (hac ha)⟩ y ⟨hy.1, hy.2.1, fun ha => hy.2.2 (hac ha)⟩
        (List.forall_mem_cons.mpr ⟨iff_of_false (nm hx) (nm hy), hp'⟩))
    have step (i : Age ι → ℝ) (hi : Antitone i) :
        area d a c i T + area d c b i T - area d a b i T ∈ Icc 0 (T*e) :=
      split_area hab hd hs (hp p (List.mem_cons_self ..)) hi hT
    rw [List.length_cons, fee]
    linarith only [l, r, (step f hf).2, (step g hg).2, (step (f+g) (hf.add hg)).1]

public abbrev Probe (ι : Type) := ι × {q : ℚ // (q:ℝ) ∈ Ioo 0 1}

@[expose] public def splitSet (w : ι → ℝ) (p : Probe ι) :=
  yPrefix p.1 ((p.2.val:ℝ) * w p.1)

variable {h : ℝ} {w : ι → ℝ}

private theorem probes (hf : Antitone f) (hg : Antitone g)
    (cf : Continuous f) (cg : Continuous g) (hw : ∀ i, 0 < w i) (hε : 0 < ε) :
    ∃ ps : List (Probe ι), ∀ x ∈ ageBox h w, ∀ y ∈ ageBox h w,
      (∀ p ∈ ps, x ∈ splitSet w p ↔ y ∈ splitSet w p) →
      f x + ε < f y → g y + ε < g x → False := by
  let D := Icc 0 ((h, w) : Age ι)
  let K := (D ×ˢ D) ∩ ({z | f z.1 + ε ≤ f z.2} ∩ {z | g z.2 + ε ≤ g z.1})
  have inc : ageBox h w ⊆ D := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_ageBox.mp hx
    exact ⟨⟨hx₁.1.le, fun i => (hx₂ i).1.le⟩, ⟨hx₁.2.le, fun i => (hx₂ i).2.le⟩⟩
  have cp : IsCompact D := isCompact_Icc
  have ck : IsCompact K := by
    refine (cp.prod cp).inter_right ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)) <;> fun_prop
  let mid (p : Probe ι) := (p.2.val:ℝ) * w p.1
  let U (p : Probe ι) : Set (Age ι × Age ι) :=
    ({z | z.1.2 p.1 < mid p} ∩ {z | mid p < z.2.2 p.1}) ∪
    ({z | z.2.2 p.1 < mid p} ∩ {z | mid p < z.1.2 p.1})
  have op p : IsOpen (U p) := by
    apply IsOpen.union <;> apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  have cover : K ⊆ ⋃ p, U p := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hf', hg'⟩
    change f x + ε ≤ f y at hf'
    change g y + ε ≤ g x at hg'
    have hn : x.2 ≠ y.2 := by
      intro hh
      rcases le_total x.1 y.1 with e|e
      · linarith only [hf (show x ≤ y from ⟨e, hh.le⟩), hf', hε]
      · linarith only [hg (show y ≤ x from ⟨e, hh.ge⟩), hg', hε]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    have strict : min (x.2 i) (y.2 i) < max (x.2 i) (y.2 i) := by
      rcases lt_or_gt_of_ne hi with h|h <;> simp [h.le, h]
    obtain ⟨q, l, r⟩ := exists_rat_btwn (div_lt_div_of_pos_right strict (hw i))
    have l0 : 0 < (q:ℝ) :=
      lt_of_le_of_lt (div_nonneg (le_min (hx.1.2 i) (hy.1.2 i)) (hw i).le) l
    have r1 : (q:ℝ) < 1 :=
      r.trans_le ((div_le_one (hw i)).mpr (max_le (hx.2.2 i) (hy.2.2 i)))
    apply mem_iUnion.mpr
    refine ⟨⟨i, q, l0, r1⟩, ?_⟩
    rcases min_lt_iff.mp ((div_lt_iff₀ (hw i)).mp l) with l|l <;>
      rcases lt_max_iff.mp ((lt_div_iff₀ (hw i)).mp r) with r|r
    · exact (l.asymm r).elim
    · exact Or.inl ⟨l, r⟩
    · exact Or.inr ⟨l, r⟩
    · exact (l.asymm r).elim
  obtain ⟨ps, sub⟩ := ck.elim_finite_subcover U op cover
  refine ⟨ps.toList, fun x hx y hy hp hf' hg' => ?_⟩
  obtain ⟨p, m, c⟩ := mem_iUnion₂.mp (sub (show (x, y) ∈ K from
    ⟨⟨inc hx, inc hy⟩, hf'.le, hg'.le⟩))
  specialize hp p (Finset.mem_toList.mpr m)
  change x.2 p.1 < mid p ↔ y.2 p.1 < mid p at hp
  rcases c with ⟨l, r⟩|⟨l, r⟩
  · exact lt_asymm r (hp.mp l)
  · exact lt_asymm r (hp.mpr l)

@[expose] public def integrated (d : LowerSet (Age ι) → ℝ) (f : Age ι → ℝ) :=
  ∫ t in Ioi 0, d (above f t)

private theorem integrated_eq (hd : Supported d (ageBox h w)) (hb : d ⊥ = 0)
    (hf : Antitone f) (ht : f 0 ≤ T) :
    integrated d f = area d ⊥ ⊤ f T := by
  simp only [integrated, area, value, part, top_inf_eq, bot_sup_eq, hb, sub_zero]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  rintro t ⟨ht0, hnt⟩
  have gt : T < t := lt_of_not_ge fun le => hnt ⟨ht0, le⟩
  refine Eq.trans (le_antisymm (hd _ ⊥ ?_) (hd.mono bot_le)) hb
  intro x hx hm
  obtain ⟨hx₁, hx₂⟩ := mem_ageBox.mp hx
  have lo : 0 ≤ x := ⟨hx₁.1.le, fun i => (hx₂ i).1.le⟩
  exact ((mem_above hf |>.mp hm).not_ge ((hf lo).trans (ht.trans gt.le))).elim

/-- Finite-prefix criterion, homogeneous in capacity. -/
public theorem finite_test
    (hf : Antitone f) (hg : Antitone g)
    (cf : Continuous f) (cg : Continuous g) (hw : ∀ i, 0 < w i) (hε : 0 < ε) :
    ∃ (ps : List (Probe ι)) (C : ℝ), 0 ≤ C ∧
      ∀ d, Supported d (ageBox h w) → d ⊥ = 0 →
        (∀ p x, 0 ≤ defect d p x) →
        ∀ e : ℝ, (∀ p ∈ ps, ∀ x, defect d (splitSet w p) x ≤ e) →
          integrated d (f+g) ≤ integrated d f + integrated d g + d ⊤ * ε + C * e := by
  let T := |f 0| + |g 0|
  have hT : 0 ≤ T := by unfold T; positivity
  have Tf : f 0 ≤ T := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have Tg : g 0 ≤ T := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have Tsum : (f+g) 0 ≤ T := add_le_add (le_abs_self _) (le_abs_self _)
  obtain ⟨ps, cross⟩ := probes (h := h) hf hg cf cg hw hε
  refine ⟨ps, fee T ps.length, fee_nonneg hT _, fun d hd hb hs e hp => ?_⟩
  rw [integrated_eq hd hb hf Tf, integrated_eq hd hb hg Tg,
    integrated_eq hd hb (show Antitone (f+g) from hf.add hg) Tsum]
  rw [← sub_zero (d ⊤), ← hb, ← List.length_map (f := splitSet w)]
  apply nodes hd hs hf hg hε.le hT (ps.map (splitSet w)) _ bot_le
  · exact fun x hx y hy hxy => cross x hx.1 y hy.1 fun p mp =>
      hxy _ (List.mem_map_of_mem mp)
  · simpa only [List.forall_mem_map] using hp

end OAI.NumberTheory.BSD.C04.Additivity.Capacity
