module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveTap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Algebra of gear
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false

public section
noncomputable section

open scoped FastAdditive

variable {F G : Type} [Gear F] [Gear G]

section prod

variable {k : ℕ} {s r : ℝ} {f : F} {g : G} {u : F × G}
  {n : ℕ∞}

lemma Has.fst (h : Has k s u) : Has k s u.1 := h.1
lemma Has.snd (h : Has k s u) : Has k s u.2 := h.2
lemma Has.prod (h : Has k s f) (l : Has k s g) : Has k s (f, g) := ⟨h, l⟩

lemma Ub.fst (h : Ub s u r) : Ub s u.1 r := h.1
lemma Ub.snd (h : Ub s u r) : Ub s u.2 r := h.2
lemma Ub.prod (h : Ub s f r) (l : Ub s g r) : Ub s (f, g) r := ⟨h, l⟩

lemma Rep.fst (h : Rep u) : Rep u.1 := h.1
lemma Rep.snd (h : Rep u) : Rep u.2 := h.2
lemma Rep.prod (h : Rep f) (l : Rep g) : Rep (f, g) := ⟨h, l⟩

lemma C.fst (h : C n u) : C n u.1 := h.1
lemma C.snd (h : C n u) : C n u.2 := h.2
lemma C.prod (h : C n f) (l : C n g) : C n (f, g) := ⟨h, l⟩

lemma Periodic.fst (h : Periodic k u) : Periodic k u.1 :=
  congrArg Prod.fst h
lemma Periodic.snd (h : Periodic k u) : Periodic k u.2 :=
  congrArg Prod.snd h
lemma Periodic.prod (h : Periodic k f) (l : Periodic k g) : Periodic k (f, g) :=
  Prod.ext h l

lemma CSS.fst (h : CSS u) : CSS u.1 :=
  fun t ht => congrArg Prod.fst (h t ht)
lemma CSS.snd (h : CSS u) : CSS u.2 :=
  fun t ht => congrArg Prod.snd (h t ht)
lemma CSS.prod (h : CSS f) (l : CSS g) : CSS (f, g) :=
  fun t ht => Prod.ext (h t ht) (l t ht)

theorem norm_prod (k : ℕ) (s : ℝ) (u : F × G) :
    norm k s u = max (norm k s u.1) (norm k s u.2) := rfl

lemma Bd.fst (h : Bd k s u r) : Bd k s u.1 r :=
  ⟨h.1.fst, (max_le_iff.mp h.2).1⟩
lemma Bd.snd (h : Bd k s u r) : Bd k s u.2 r :=
  ⟨h.1.snd, (max_le_iff.mp h.2).2⟩
lemma Bd.prod (h : Bd k s f r) (l : Bd k s g r) : Bd k s (f, g) r :=
  ⟨h.1.prod l.1, max_le h.2 l.2⟩

variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  {v : F × G} {ω : ℝ} {f' : F} {g' : G}

lemma Mode.fst (h : Mode ω u v) : Mode ω u.1 v.1 :=
  fun t ht => ⟨congrArg Prod.fst (h t ht).1, congrArg Prod.fst (h t ht).2⟩
lemma Mode.snd (h : Mode ω u v) : Mode ω u.2 v.2 :=
  fun t ht => ⟨congrArg Prod.snd (h t ht).1, congrArg Prod.snd (h t ht).2⟩
lemma Mode.prod (h : Mode ω f f') (l : Mode ω g g') : Mode ω (f, g) (f', g') :=
  fun t ht => ⟨Prod.ext (h t ht).1 (l t ht).1, Prod.ext (h t ht).2 (l t ht).2⟩

end prod

/-! ## Total and uniformly local bounds -/

variable {k : ℕ} {s t r q : ℝ} {f g : F} {ι : Type*} {S : Finset ι} {u : ι → F}

lemma Bd.has (h : Bd k s f r) : Has k s f := h.1
lemma Bd.le (h : Bd k s f r) : norm k s f ≤ r := h.2
lemma Has.bd (h : Has k s f) : Bd k s f (norm k s f) := ⟨h, le_rfl⟩
lemma Bd.mono (h : Bd k s f r) (l : r ≤ q) : Bd k s f q := ⟨h.has, h.le.trans l⟩

variable [AddCommGroup F] [Module ℝ F] [Lawful F]

lemma rep_sum (h : ∀ j ∈ S, Rep (u j)) : Rep (∑ j ∈ S, u j) :=
  Finset.sum_induction u Rep (fun _ _ => Rep.add) rep_zero h

lemma Bd.rep (h : Bd k s f r) : Rep f := (bd_iff.mp h).1
lemma Bd.tap (h : Bd k s f r) (i : Tap F) : DSS.Bd k s (tap i f) r := (bd_iff.mp h).2 i

lemma Bd.nonneg (h : Bd k s f r) : 0 ≤ r :=
  (h.tap (Classical.ofNonempty : Tap F)).nonneg

lemma bd_zero : Bd k s (0 : F) 0 :=
  bd_iff.mpr ⟨rep_zero, fun i => by rw [map_zero]; exact DSS.bd_zero k _⟩

lemma Bd.lower (h : Bd k s f r) (l : t ≤ s) : Bd k t f r :=
  bd_iff.mpr ⟨h.rep, fun i => (h.tap i).lower l⟩

lemma Bd.add (h : Bd k s f r) (l : Bd k s g q) : Bd k s (f + g) (r + q) :=
  bd_iff.mpr ⟨h.rep.add l.rep, fun i => by rw [map_add]; exact (h.tap i).add (l.tap i)⟩

lemma Bd.sub (h : Bd k s f r) (l : Bd k s g q) : Bd k s (f - g) (r + q) :=
  bd_iff.mpr ⟨h.rep.sub l.rep, fun i => by rw [map_sub]; exact (h.tap i).sub (l.tap i)⟩

lemma Bd.neg (h : Bd k s f r) : Bd k s (-f) r :=
  bd_iff.mpr ⟨h.rep.neg, fun i => by rw [map_neg]; exact (h.tap i).neg⟩

lemma Bd.smul (h : Bd k s f r) (a : ℝ) : Bd k s (a • f) (|a| * r) :=
  bd_iff.mpr ⟨h.rep.smul a, fun i => by rw [map_smul]; exact (h.tap i).smul a⟩

lemma bd_sum {b : ι → ℝ} (h : ∀ j ∈ S, Bd k s (u j) (b j)) :
    Bd k s (∑ j ∈ S, u j) (∑ j ∈ S, b j) := by
  refine bd_iff.mpr ⟨rep_sum (fun j hj => (h j hj).rep), fun i => ?_⟩
  rw [map_sum]
  exact DSS.bd_sum fun j hj => (h j hj).tap i

lemma Bd.patch (h : Bd k s f r) (i : ℤ) : Bd k s (scale (2 ^ i) f) r := by
  have hp : (0 : ℝ) < 2 ^ i := zpow_pos (by norm_num) _
  refine bd_iff.mpr ⟨h.rep.scale hp, fun j => ?_⟩
  rw [scale_ch j hp]
  exact (h.tap j).patch i

lemma Ub.rep (h : Ub s f r) : Rep f := (ub_iff.mp h).1
lemma Ub.tap (h : Ub s f r) (i : Tap F) : DSS.Ub s (tap i f) r := (ub_iff.mp h).2 i

lemma Ub.nonneg (h : Ub s f r) : 0 ≤ r :=
  (h.tap (Classical.ofNonempty : Tap F)).nonneg

lemma ub_zero : Ub s (0 : F) 0 :=
  ub_iff.mpr ⟨rep_zero, fun i => by rw [map_zero]; exact DSS.ub_zero _⟩

lemma Ub.lower (h : Ub s f r) (l : t ≤ s) : Ub t f r :=
  ub_iff.mpr ⟨h.rep, fun i => (h.tap i).lower l⟩

lemma Ub.add (h : Ub s f r) (l : Ub s g q) : Ub s (f + g) (r + q) :=
  ub_iff.mpr ⟨h.rep.add l.rep, fun i => by rw [map_add]; exact (h.tap i).add (l.tap i)⟩

lemma Ub.sub (h : Ub s f r) (l : Ub s g q) : Ub s (f - g) (r + q) :=
  ub_iff.mpr ⟨h.rep.sub l.rep, fun i => by rw [map_sub]; exact (h.tap i).sub (l.tap i)⟩

lemma Ub.neg (h : Ub s f r) : Ub s (-f) r :=
  ub_iff.mpr ⟨h.rep.neg, fun i => by rw [map_neg]; exact (h.tap i).neg⟩

lemma Ub.smul (h : Ub s f r) (a : ℝ) : Ub s (a • f) (|a| * r) :=
  ub_iff.mpr ⟨h.rep.smul a, fun i => by rw [map_smul]; exact (h.tap i).smul a⟩

lemma ub_sum {b : ι → ℝ} (h : ∀ j ∈ S, Ub s (u j) (b j)) :
    Ub s (∑ j ∈ S, u j) (∑ j ∈ S, b j) := by
  refine ub_iff.mpr ⟨rep_sum (fun j hj => (h j hj).rep), fun i => ?_⟩
  rw [map_sum]
  exact DSS.ub_sum fun j hj => (h j hj).tap i

lemma Ub.patch (h : Ub s f r) (i : ℤ) : Ub s (scale (2 ^ i) f) r := by
  have hp : (0 : ℝ) < 2 ^ i := zpow_pos (by norm_num) _
  refine ub_iff.mpr ⟨h.rep.scale hp, fun j => ?_⟩
  rw [scale_ch j hp]
  exact (h.tap j).patch i

lemma Ub.mono (h : Ub s f r) (l : r ≤ q) : Ub s f q :=
  ub_iff.mpr ⟨h.rep, fun i => (h.tap i).mono l⟩

lemma Bd.ub (h : Bd k s f r) (hk : 0 < k) : Ub s f r :=
  ub_iff.mpr ⟨h.rep, fun i => (h.tap i).ub hk⟩

lemma Ub.bd (h : Ub s f r) (p : Periodic k f) : Bd k s f (√k * r) :=
  bd_iff.mpr ⟨h.rep, fun i => (h.tap i).bd ((periodic_iff h.rep).mp p i)⟩

lemma Ub.has (h : Ub s f r) (p : Periodic k f) : Has k s f := (h.bd p).has

lemma Ub.strip_le (h : Ub s f r) (i : ℤ) : strip i s f ≤ r :=
  Gear.strip_le.mpr fun j => (h.tap j i).2

lemma Bd.strip_le (h : Bd k s f r) (hk : 0 < k) (i : ℤ) : strip i s f ≤ r :=
  (h.ub hk).strip_le i

/-! ## Membership -/

lemma has_zero : Has k s (0 : F) := bd_zero.has

lemma Has.lower (h : Has k s f) (l : t ≤ s) : Has k t f := (h.bd.lower l).has
lemma Has.add (h : Has k s f) (l : Has k s g) : Has k s (f + g) := (h.bd.add l.bd).has
lemma Has.sub (h : Has k s f) (l : Has k s g) : Has k s (f - g) := (h.bd.sub l.bd).has
lemma Has.neg (h : Has k s f) : Has k s (-f) := h.bd.neg.has
lemma Has.smul (h : Has k s f) (a : ℝ) : Has k s (a • f) := (h.bd.smul a).has

lemma has_sum (h : ∀ j ∈ S, Has k s (u j)) : Has k s (∑ j ∈ S, u j) :=
  Finset.sum_induction u _ (fun _ _ => Has.add) has_zero h

lemma Has.patch (h : Has k s f) (i : ℤ) : Has k s (scale (2 ^ i) f) := (h.bd.patch i).has

lemma Has.period (h : Has k s f) {k' : ℕ} (p : Periodic k' f) : Has k' s f :=
  has_iff.mpr ⟨h.rep, fun i => ⟨(periodic_iff h.rep).mp p i, (h.tap i).cont, (h.tap i).has⟩⟩

lemma periodic_zero_length (f : F) : Periodic 0 f := by
  rw [Periodic, pow_zero, scale_one]

lemma Has.punc (h : Has k s f) : Has 0 s f := h.period (periodic_zero_length _)

/-! ## Total and local norms -/

lemma norm_nonneg (k : ℕ) (s : ℝ) (f : F) : 0 ≤ norm k s f :=
  (DSS.hnorm_nonneg ..).trans (norm_tap (Classical.ofNonempty : Tap F))

@[simp] lemma norm_zero (k : ℕ) (s : ℝ) : norm k s (0 : F) = 0 :=
  le_antisymm bd_zero.le (norm_nonneg ..)

lemma Has.norm_lower (h : Has k s f) (l : t ≤ s) : norm k t f ≤ norm k s f :=
  (h.bd.lower l).le

lemma Has.norm_add (h : Has k s f) (l : Has k s g) :
    norm k s (f + g) ≤ norm k s f + norm k s g := (h.bd.add l.bd).le

lemma Has.norm_sub (h : Has k s f) (l : Has k s g) :
    norm k s (f - g) ≤ norm k s f + norm k s g := (h.bd.sub l.bd).le

lemma Has.norm_neg (h : Has k s f) : norm k s (-f) = norm k s f := by
  refine le_antisymm h.bd.neg.le ?_
  simpa only [neg_neg] using h.neg.bd.neg.le

lemma Has.norm_sub_rev (h : Has k s f) (l : Has k s g) :
    norm k s (f - g) = norm k s (g - f) := by
  rw [← (h.sub l).norm_neg, neg_sub]

lemma exists_size (q : Check ℝ) (f : F) : ∃ i, size q f = q (tap i f) := by
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => q (tap j f))
  exact ⟨i, le_antisymm ((size_le ..).mpr hi) ((size_le ..).mp le_rfl i)⟩

lemma exists_norm (k : ℕ) (s : ℝ) (f : F) :
    ∃ i, norm k s f = DSS.hnorm k s (tap i f) := exists_size _ _

lemma Has.norm_smul (h : Has k s f) (a : ℝ) : norm k s (a • f) = |a| * norm k s f := by
  refine le_antisymm (h.bd.smul a).le ?_
  obtain ⟨i, e⟩ := exists_norm k s f
  rw [e, ← Real.norm_eq_abs, ← (h.tap i).hnorm_smul, ← map_smul]
  exact norm_tap i

lemma exists_strip (i : ℤ) (s : ℝ) (f : F) :
    ∃ j, strip i s f = Torus.hnorm s (DSS.loc DSS.χ i (tap j f)) := exists_size _ _

lemma strip_tap (i : ℤ) (s : ℝ) (f : F) (j : Tap F) :
    Torus.hnorm s (DSS.loc DSS.χ i (tap j f)) ≤ strip i s f :=
  strip_le.mp le_rfl j

lemma strip_nonneg (i : ℤ) (s : ℝ) (f : F) : 0 ≤ strip i s f :=
  (Torus.hnorm_nonneg ..).trans (strip_tap i s f Classical.ofNonempty)

@[simp] lemma strip_zero (i : ℤ) (s : ℝ) : strip i s (0 : F) = 0 :=
  le_antisymm (ub_zero.strip_le i) (strip_nonneg ..)

lemma Has.tap_strip (h : Has k s f) (j : Tap F) (i : ℤ) :
    Torus.Bd s (DSS.loc DSS.χ i (Gear.tap j f)) (strip i s f) :=
  ⟨(h.tap j).has i, strip_tap ..⟩

lemma Has.strip_lower (h : Has k s f) (l : t ≤ s) (i : ℤ) :
    strip i t f ≤ strip i s f :=
  strip_le.mpr fun j => ((h.tap_strip j i).lower l).le

variable {m : ℕ}

lemma Has.strip_add (h : Has k s f) (l : Has m s g) (i : ℤ) :
    strip i s (f + g) ≤ strip i s f + strip i s g := by
  refine strip_le.mpr fun j => ?_
  rw [map_add, DSS.window_χ.loc_add]
  exact ((h.tap_strip j i).add (l.tap_strip j i)).le

lemma Has.strip_sub (h : Has k s f) (l : Has m s g) (i : ℤ) :
    strip i s (f - g) ≤ strip i s f + strip i s g := by
  refine strip_le.mpr fun j => ?_
  rw [map_sub, DSS.window_χ.loc_sub]
  exact ((h.tap_strip j i).sub (l.tap_strip j i)).le

lemma Has.strip_smul (h : Has k s f) (a : ℝ) (i : ℤ) :
    strip i s (a • f) ≤ |a| * strip i s f := by
  refine strip_le.mpr fun j => ?_
  rw [map_smul, DSS.window_χ.loc_smul]
  exact ((h.tap_strip j i).smul a).le

lemma strip_patch (f : F) (i j : ℤ) (s : ℝ) :
    strip i s (scale (2 ^ j) f) = strip (i + j) s f := by
  refine eq_of_forall_ge_iff fun b => ?_
  rw [strip_le, strip_le]
  refine forall_congr' fun a => ?_
  rw [scale_ch a (zpow_pos (by norm_num) _), ← DSS.loc_patch]
  rfl

lemma norm_one (s : ℝ) (f : F) : norm 1 s f = strip 0 s f := by
  refine eq_of_forall_ge_iff fun b => ?_
  rw [norm_le, strip_le]
  refine forall_congr' fun a => ?_
  rw [DSS.hnorm, DSS.periodNorm, Finset.sum_range_one, Nat.cast_zero,
    Real.sqrt_sq (Torus.hnorm_nonneg ..)]

/-! ## Symmetries -/

lemma css_zero : CSS (0 : F) := fun t _ => scale_zero t

omit [AddCommGroup F] [Module ℝ F] [Lawful F] in
lemma CSS.periodic (h : CSS f) : Periodic k f := h _ (pow_pos (by norm_num) _)

lemma CSS.add (h : CSS f) (l : CSS g) : CSS (f + g) :=
  fun t ht => by rw [scale_add, h t ht, l t ht]

lemma CSS.sub (h : CSS f) (l : CSS g) : CSS (f - g) :=
  fun t ht => by rw [scale_sub, h t ht, l t ht]

lemma CSS.neg (h : CSS f) : CSS (-f) :=
  fun t ht => by rw [scale_neg, h t ht]

lemma CSS.smul (h : CSS f) (a : ℝ) : CSS (a • f) :=
  fun t ht => by rw [scale_smul, h t ht]

lemma css_sum (h : ∀ j ∈ S, CSS (u j)) : CSS (∑ j ∈ S, u j) :=
  Finset.sum_induction u _ (fun _ _ => CSS.add) css_zero h

lemma periodic_zero : Periodic k (0 : F) := css_zero.periodic

lemma Periodic.add (h : Periodic k f) (l : Periodic k g) : Periodic k (f + g) := by
  rw [Periodic, scale_add, h, l]

lemma Periodic.sub (h : Periodic k f) (l : Periodic k g) : Periodic k (f - g) := by
  rw [Periodic, scale_sub, h, l]

lemma Periodic.neg (h : Periodic k f) : Periodic k (-f) := by
  rw [Periodic, scale_neg, h]

lemma Periodic.smul (h : Periodic k f) (a : ℝ) : Periodic k (a • f) := by
  rw [Periodic, scale_smul, h]

lemma Periodic.scale (h : Periodic k f) (t : ℝ) : Periodic k (scale t f) := by
  rw [Periodic, scale_scale, mul_comm, ← scale_scale, h]

lemma periodic_sum (h : ∀ j ∈ S, Periodic k (u j)) : Periodic k (∑ j ∈ S, u j) :=
  Finset.sum_induction u _ (fun _ _ => Periodic.add) periodic_zero h

/-! ## Classical regularity -/

variable {n : ℕ∞}

lemma C.rep (h : C n f) : Rep f := (c_iff.mp h).1
lemma C.tap (h : C n f) (j : Tap F) : COn n (tap j f) ({0}ᶜ) := (c_iff.mp h).2 j

lemma C.lower (h : C n f) {p : ℕ∞} (l : p ≤ n) : C p f :=
  c_iff.mpr ⟨h.rep, fun j x hx => (h.tap j x hx).of_le (WithTop.coe_le_coe.mpr l)⟩

lemma c_zero : C n (0 : F) :=
  c_iff.mpr ⟨rep_zero, fun j => by rw [map_zero]; exact fun _ _ => contDiffAt_const⟩

lemma C.add (h : C n f) (l : C n g) : C n (f + g) := by
  refine c_iff.mpr ⟨h.rep.add l.rep, fun j => ?_⟩
  rw [map_add]
  exact fun x hx => (h.tap j x hx).add (l.tap j x hx)

lemma C.smul (h : C n f) (a : ℝ) : C n (a • f) := by
  refine c_iff.mpr ⟨h.rep.smul a, fun j => ?_⟩
  rw [map_smul]
  exact fun x hx => (h.tap j x hx).const_smul a

lemma C.neg (h : C n f) : C n (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma C.sub (h : C n f) (l : C n g) : C n (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add l.neg

lemma c_sum (h : ∀ j ∈ S, C n (u j)) : C n (∑ j ∈ S, u j) :=
  Finset.sum_induction u _ (fun _ _ => C.add) c_zero h

lemma C.scale (h : C n f) (l : 0 < t) : C n (scale t f) := by
  refine c_iff.mpr ⟨h.rep.scale l, fun j => ?_⟩
  rw [scale_ch j l]
  intro x hx
  have ha := h.tap j (t • x) (smul_ne_zero l.ne' hx)
  exact ha.comp (f := fun y => t • y) x (contDiffAt_id.const_smul t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear
