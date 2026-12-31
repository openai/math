module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Easel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# The face/record criterion

We need equivalence for whole rays; no copy loss is incurred by recoding.
We also prepare short-copy and hush arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Glass

open Zoom Film DigitRing
open scoped RealInnerProductSpace ENNReal

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {w : Window p N}
  {s : w.State L}

section Held
variable {X Y : Type} {v : Book N} {x : L → X}

lemma decode {y : L → Y} (hx : w.Held s v x) (h : ∀ i j, x i = x j → y i = y j) :
    w.Held s v y := by
  intro u
  convert hx (x '' (y ⁻¹' u)) using 1
  ext j
  exact ⟨fun hj => ⟨j,hj,rfl⟩, fun ⟨i,hi,he⟩ => show y j ∈ u from h i j he ▸ hi⟩

lemma pair {y : L → Y} (hx : w.Held s v x) (hy : w.Held s v y) :
    w.Held s v (fun l => (x l,y l)) := by
  have fx : w.Held s v (Set.rangeFactorization x) :=
    decode hx fun _ _ h => Subtype.ext h
  have fy : w.Held s v (Set.rangeFactorization y) :=
    decode hy fun _ _ h => Subtype.ext h
  exact (Window.held_prod.mpr ⟨fx,fy⟩).comp (fun z => (z.1.val,z.2.val))

lemma recover {ι : Type} [Nonempty ι] {Y : ι → Type} {y : ∀ i, L → Y i}
    (hy : ∀ i, w.Held s v (y i)) (h : ∀ a b, (∀ i, y i a = y i b) → x a = x b) :
    w.Held s v x := by
  classical
  have aux (u : Finset (L × L)) :
      ∃ (Z : Type) (z : L → Z), w.Held s v z ∧
        ∀ a b, (a,b) ∈ u → z a = z b → x a = x b := by
    induction u using Finset.induction_on with
    | empty => exact ⟨_,_,hy (Classical.arbitrary _),by simp⟩
    | @insert ab u _ ih =>
      obtain ⟨Z,z,hz,sep⟩ := ih
      obtain ⟨a,b⟩ := ab
      obtain ⟨i,hi⟩ : ∃ i, y i a = y i b → x a = x b :=
        Classical.byContradiction fun hh => by
          push Not at hh
          exact (hh (Classical.arbitrary _)).2 (h _ _ fun i => (hh i).1)
      refine ⟨_,_,pair hz (hy i),fun c d hcd e => ?_⟩
      rcases Finset.mem_insert.mp hcd with hcd | old
      · cases hcd
        exact hi (congrArg Prod.snd e)
      · exact sep _ _ old (congrArg Prod.fst e)
  let := Fintype.ofFinite L
  obtain ⟨Z,z,hz,sep⟩ := aux Finset.univ
  exact decode hz fun a b => sep a b (Finset.mem_univ _)
end Held

variable [Nonempty L] [Nontrivial N] [VerticalSystem] [SaveAPI]
  {X : Type} [Finite X] {x : L → X} {t : ℝ} {a : Apt N}

local notation "S" => w.spectrum s

lemma record_depth {Y : Type} (hx : w.Held s (0,t) x)
    {y : X → Y} {v} (hy : w.Held s (a.atTime t v) (y ∘ x))
    (f : Y → AinfC p) (k : ℕ) (q) :
    ENNReal.ofReal ⟪v,q⟫ ≤ (S).profile a t x (Reading.digit k (fun j => f (y j))) q := by
  let z := Set.rangeFactorization y
  have hz : w.Held s (a.atTime t v) (z ∘ x) := decode hy fun _ _ h => Subtype.ext h
  have hr := Reading.valid_digit k (fun j : Set.range y => f j)
  have h := (S).profile_site (hx.comp z) hz hr q
  rw [(S).profile_comp hx _ _ hr,Reading.pull_digit] at h
  exact h

omit [VerticalSystem] [SaveAPI] in
private lemma separate {p : ℕ} [Fact p.Prime] (a b : ℤ)
    (h : ∀ k : ℕ, (a : ZMod (p^k)) = b) : a = b := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (b-a).natAbs (Fact.out : p.Prime).one_lt
  by_contra ne
  have le := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (h k))
    (sub_ne_zero.mpr (Ne.symm ne))
  rw [Int.natAbs_natCast] at le
  exact hk.not_ge le

variable [DigitLaws] {O : Type} [CommRing O]

lemma face (hx : w.Held s (0,t) x) (b : Frame O) (v) (y : X → O) :
    Margin (cuts (S) t a b) v 0 (paint (S) t x y) ↔
    ∀ r : ℝ, 0 ≤ r → w.Held s (a.atTime t (r • v)) (y ∘ x) := by
  rw [paint_margin]
  constructor
  · intro h r hr
    have pieces (j : b.Index × ℕ) :
        w.Held s (a.atTime t (r • v))
          (fun l => (b.coord (y (x l)) j.1 : ZMod (p^j.2))) := by
      apply w.copy_mod hx (one_ne_zero) (zero_lt_one' ℝ)
        (y := fun n => b.coord (y n) j.1)
      refine .of_forall fun q _ => ?_
      by_cases hp : 0 < ⟪v,q⟫
      · rw [h q hp]; exact le_top
      rw [real_inner_smul_left, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr
        (not_lt.mp hp))]
      exact bot_le

    refine recover pieces fun l m he => b.coord.injective (funext fun i => ?_)
    exact separate (p := p) _ _ fun k => he (i,k)
  · intro h q hq i k
    refine ENNReal.eq_top_of_forall_nnreal_le fun d => ?_
    have t' := record_depth hx (h ((d : ℝ)/⟪v,q⟫) (by positivity))
      (fun z => (b.coord z i : AinfC p)) k q
    rw [real_inner_smul_left,div_mul_cancel₀ _ hq.ne',ENNReal.ofReal_coe_nnreal] at t'
    exact t'

section hush
variable {e : ℕ} {u : O} (h : Ram p e u)
  (hx : w.Held s (0,t) x) (b : Frame O) {v : Plane} {y : X → O}
include h hx

local notation "D" => Spectrum.cutData (S) t a

lemma hushed {r : ℝ} (hr : 0 < r) (hy : w.Held s (a.atTime t (r • v)) (y ∘ x))
    (l g : Bar) (hl : 0 < (l : ℝ)) (n) :
    (cuts (S) t a b).proj (band v l g) (paint (S) t x y) ∈ level u n := by
  apply level.mono (Nat.le_mul_of_pos_left _ h.pos)
  rw [level.critical h b]
  intro i
  rw [cuts_part,paint_part]
  refine (ENNReal.ofReal_pos.mpr (mul_pos hr hl)).trans_le
    ((D).le_depth_proj_of_forall (fun q hq => ?_))
  have H := record_depth hx hy (fun k => (b.coord k i : AinfC p)) n q
  rw [real_inner_smul_left,(S).profile_digit] at H
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mem_band.mp hq).1.le hr.le)).trans H

lemma short (hv : v ≠ 0) (n)
    (low : ∀ l g : Bar, 0 < (l : ℝ) → (l : ℝ) < g →
      (cuts (S) t a b).proj (band v l g) (paint (S) t x y) ∈ level u (e*n))
    (width : ∀ j k i, (b.coord (y j) i - b.coord (y k) i).natAbs < p^n) :
    ∃ r : ℝ, 0 < r ∧ w.Held s (a.atTime t (r • v)) (y ∘ x) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let c := band v ⟨1,one_ne_zero⟩ ⟨p,(zero_lt_one.trans hp).ne'⟩
  let f i := depth n ((D).digitCuts.proj c
    (Cup.part b i (paint (S) t x y)))
  obtain ⟨i,_,mi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have pos : 0 < f i := by
    unfold f
    rw [← cuts_part]
    exact (level.critical h b _ n).mp (low _ _ zero_lt_one hp) i
  obtain ⟨d,_,hd,hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
  have pp := zero_lt_one.trans hp
  have hr : 0 < d/p := div_pos (ENNReal.ofReal_pos.mp hd) pp
  refine ⟨_,hr, ?_⟩
  have pieces j :
      w.Held s (a.atTime t ((d/p) • v)) (fun l => (b.coord (y (x l)) j : ZMod (p^n))) := by
    apply w.copy_mod hx hv (zero_lt_one' ℝ) (y := fun k => b.coord (y k) j)
    refine .of_forall fun q hq => ?_
    rw [real_inner_smul_left,(S).profile_digit]
    rcases le_total ⟪v,q⟫ 0 with neg | pos
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le neg)]
      exact bot_le
    have hc : q ∈ c := by
      simp only [slab, Set.mem_ofPred_eq, abs_of_nonneg pos,mul_one] at hq
      exact mem_band.mpr hq
    have le : d/p * ⟪v,q⟫ ≤ d := (mul_le_mul_of_nonneg_left (show ⟪v,q⟫ ≤ p from
      (mem_band.mp hc).2.le) hr.le).trans_eq (div_mul_cancel₀ _ pp.ne')
    refine (ENNReal.ofReal_le_ofReal le).trans (hi.le.trans
      ((mi j (Finset.mem_univ _)).trans ?_))
    unfold f; rw [paint_part]
    exact (D).depth_le_digitProfile _ _ hc
  refine recover pieces fun l m he => b.coord.injective (funext fun j => ?_)
  by_contra ne
  have le := Int.natAbs_le_of_dvd_ne_zero
    ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (he j)) (sub_ne_zero.mpr (Ne.symm ne))
  rw [Int.natAbs_natCast] at le
  exact (width ..).not_ge le

omit h hx [DigitLaws] [VerticalSystem] [SaveAPI] in
lemma finite_width (y : X → O) (p : ℕ) [Fact p.Prime] :
    ∃ n : ℕ, ∀ j k i, (b.coord (y j) i - b.coord (y k) i).natAbs < p^n := by
  let := Fintype.ofFinite X
  let f (z : X × X × b.Index) :=
    (b.coord (y z.1) z.2.2 - b.coord (y z.2.1) z.2.2).natAbs
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Finset.univ.sup f) (Fact.out : p.Prime).one_lt
  exact ⟨n, fun j k i => lt_of_le_of_lt (Finset.le_sup (f := f)
    (Finset.mem_univ (j,k,i))) hn⟩
end hush

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
