module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Chip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Wedge

/-!
# Lens pigment on a ray
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ED.Code
variable {d : Type} [Fintype d] [Division] [TorsionData] [Phases]

variable {S : Type} {C : Ac} [Abel C] {w : S → Width d} {X : S → C} {a : Ray w X}

namespace Ray

omit [Phases] in
lemma Radiant.there (ha : a.Radiant) (s : S) (l : Lens (Vect d)) :
    ∃ t, w t - w s = band l := by
  obtain ⟨v,e⟩ := band_sq l
  rw [e]; exact ha.step ..

def Radiant.next (ha : a.Radiant) (s : S) (l : Lens (Vect d)) :=
  (ha.there s l).choose

omit [Phases] in
lemma Radiant.next_width (ha : a.Radiant) (s : S) (l : Lens (Vect d)) :
    w (ha.next s l) - w s = band l := (ha.there s l).choose_spec

def Radiant.color (ha : a.Radiant) (s : S) (c : Vect d) (l : Lens (Vect d)) :
    Sb (copies l.Index (X s)) :=
  wedge (a.tube s (ha.next s l) (chip l c))

def Radiant.col (ha : a.Radiant) (s : S) (c : Vect d) (l : Lens (Vect d))
    (x : l.Index → El (X s)) : Prop :=
  bipro.tuple x ∈ ha.color s c l

end Ray

namespace Ray.Radiant

variable [TorsionLaws] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

variable (ha : a.Radiant) {l : Lens (Vect d)} {s t r : S} {c : Vect d}

lemma sees (hl : l.Valid) {x} (hx : ha.col s c l x)
    (hz : ∀ i, x (.inl i) = 0) : x = 0 := by
  rw [col, color, tuple_mem_wedge] at hx
  funext i
  apply ((core_pillar hl c).detect ha ha.zero (ha.next_width s l)).eq
  intro b
  change a.tube s _ (chip l c) (.inl b) (x i) = _
  rw [hx (.inl b) i, hz]
  simp

include ha in
lemma monic (hl : l.Valid) (c) (ht : w t - w s = band l) :
    (bipro.lift (a.tube s t (chip l c))).Monic :=
  ((chip_pillar hl c).coupled ha ht (ha.next_width _ _)).monic

variable {A : ∀ s, Sb (X s)}

lemma line (hl : l.Valid) (c) (ht : w t - w s = band l) (hA : a.Filtering A) :
    ha.color t c l ⊓ rep l.Index (A t) =
      (bipro.lift (a.tube s t (chip l c))).push (A s) := by
  have hp := chip_pillar hl c
  exact (hp.coupled ha ht (ha.next_width _ _)).inf (hp.detect ha hA ht)
    (fun i => hA.send s t _ (by rw [ht]; exact hp.mem i))

section
variable [Measured C]

lemma rank (hl : l.Valid) (c) (ht : w t - w s = band l) (hA : a.Filtering A) :
    rk (ha.color t c l ⊓ rep l.Index (A t)) = rk (A s) := by
  rw [ha.line hl c ht hA]
  exact (len C).sb_push_monic (ha.monic hl c ht) _

lemma shadow (hl : l.Valid) (c) (ht : w t - w s = band l)
    (hr : w r - w t = band l) (hA : a.Filtering A)
    (he : 2 * rk (A t) = rk (A s) + rk (A r)) :
    trace₂ (fun b => bipro.proj _ (.inl b)) (ha.color r c l ⊓ rep l.Index (A r)) = A r := by
  have hp := core_pillar hl c
  rw [ha.line hl c hr hA, trace₂, ← Mor.seq_push, ← Mor.seq_push,
    bipro.lift_proj, bipro.lift_proj]
  exact ((hp.coupled ha ht hr).detect_iff
    (fun i => hA.send s t _ (by rw [ht]; exact hp.mem i))
    (fun i => hA.send t r _ (by rw [hr]; exact hp.mem i))
    he).mp (hp.detect ha hA ht)

end

open Lens Function
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ls : ι → Lens (Vect d)}

private lemma vanish_aux (hv : ∀ i, (ls i).Valid) (J : Finset ι)
    (u : Entries ls → El (X s)) (hu : ∀ i ∈ J, ∀ e,
      ha.col s c (ls i) (fun j => u (update e i j)))
    (he : ∀ e e', (∀ i ∈ J, e i = e' i) → u e = u e')
    (g : Entries ls → Fun d) (hg : ∀ e, g e ∈ gamma (w t - w s))
    (hz : ∑ e, g e * (∏ i ∈ J, chip (ls i) c (e i)) = 0) :
    ∑ e, a.go s t (g e) (u e) = 0 := by
  induction J using Finset.induction_on generalizing t g u with
  | empty =>
    let e₀ : Entries ls := fun _ => .inl false
    rw [show u = fun _ => u e₀ from funext (fun e => he e e₀ (by simp))]
    simp at hz
    rw [← Mor.sum_apply, ← map_sum, hz, map_zero, Mor.zero_apply]
  | @insert i J hi ih =>
    let r := ha.next t (ls i)
    have hr : w r - w t = band (ls i) := ha.next_width t (ls i)
    have hp := chip_pillar (hv i) c
    apply (hp.detect ha ha.zero hr).eq
    intro j
    rw [tube, Mor.map_zero, Mor.map_sum]
    let q := ha.next s (ls i)
    have hq : w q - w s = band (ls i) := ha.next_width s (ls i)
    have rq : w r - w q = w t - w s :=
      sub_eq_sub_iff_sub_eq_sub.mpr (hr.trans hq.symm)
    have hm (k) : chip (ls i) c k ∈ gamma (w q - w s) := by rw [hq]; exact hp.mem k
    trans ∑ e, a.go s r (g e * chip (ls i) c (e i)) (u (update e i j))
    · refine Finset.sum_congr rfl (fun e _ => ?_)
      have h := hu i (Finset.mem_insert_self ..) e
      rw [col, color, tuple_mem_wedge] at h
      specialize h j (e i)
      dsimp only [tube] at h
      rw [update_eq_self] at h
      rw [a.comm_apply rq (hg e) (hm j), h, ← Mor.seq_apply, a.seq (hm (e i)), mul_comm]
      rw [rq]; exact hg e
    apply ih
    · intro k hk e
      have ne : k ≠ i := by rintro rfl; contradiction
      simp_rw [update_comm ne]
      exact hu k (Finset.mem_insert_of_mem hk) _
    · intro e e' he'
      apply he
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp
      · have ne : k ≠ i := by rintro rfl; contradiction
        rw [update_of_ne ne, update_of_ne ne, he' k hk]
    · intro e
      rw [← sub_add_sub_cancel (w r) (w t) (w s), add_comm, hr]
      exact gamma_mul (hg e) (hp.mem _)
    · simpa only [Finset.prod_insert hi, ← mul_assoc] using hz

def point (z : Vect d) : Vect d →ₗ[P] P where
  toFun v := v ⬝ᵥ z
  map_add' _ _ := add_dotProduct ..
  map_smul' _ _ := smul_dotProduct ..

omit [TorsionLaws] [PhaseLaws] [UnaryLaws] [InfiniteLaws] in
lemma chip_value (c : Vect d) (i) (z) :
    chip l c i z = l.column (point (z+c)) i / hol (band l) c z := rfl

lemma kill (hv : ∀ i, (ls i).Valid)
    {u : Entries ls → El (X s)} (hu : ColumnSlices (ha.col s c) ls u)
    (g : Entries ls → Fun d) (hg : ∀ e, g e ∈ gamma (w t - w s))
    (hz : ∀ z, ∑ e, g e z * tensorColumn ls (point (z+c)) e = 0) :
    ∑ e, a.go s t (g e) (u e) = 0 := by
  refine vanish_aux ha hv Finset.univ u (fun i _ => hu i)
    (fun _ _ h => congrArg u (funext (fun i => h i (Finset.mem_univ _)))) g hg ?_
  funext z
  simp_rw [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, chip_value, Finset.prod_div_distrib,
    ← mul_div_assoc, div_eq_mul_inv, ← Finset.sum_mul]
  unfold tensorColumn at hz
  rw [hz, zero_mul, Pi.zero_apply]

variable [SMul K0 (El (X s))]
variable (hc : ∀ (b : K0) x, a.go s s (b • 1) x = b • x)
include hc

lemma vanish (c : Vect d) (hv : ∀ i, (ls i).Valid) :
    VanishLaw (ha.col s c) ls := by
  intro b hb u hu
  simp_rw [← hc]
  apply kill ha hv hu
  · intro e
    rw [sub_self]
    exact Submodule.smul_mem _ _ gamma_one
  · intro z
    simpa using hb (point (z+c))

lemma hit (c : Vect d) (hv : ∀ i, (ls i).Valid) (hl : l.Valid) :
    HitLaw (ha.col s c) ls l := by
  intro b hb u hu
  rw [col, color, tuple_mem_wedge]
  let t := ha.next s l
  have hd (i) (x : K0) : x • chip l c i ∈ gamma (w t - w s) := by
    rw [ha.next_width]
    exact Submodule.smul_mem _ _ (chip_mem hl _ _)
  have h (i) (x : K0) (y : El (X s)) :
      a.go s t (chip l c i) (x • y) = a.go s t (x • chip l c i) y := by
    rw [← hc, ← Mor.seq_apply, a.seq, smul_mul_assoc, one_mul]
    · rw [sub_self]
      exact Submodule.smul_mem _ _ gamma_one
    · rw [ha.next_width]
      exact chip_mem hl _ _
  intro i j
  unfold t at h
  simp_rw [tube, Mor.map_sum, h]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← Mor.sub_apply, ← map_sub]
  apply kill ha hv hu
  · exact fun _ => sub_mem (hd ..) (hd ..)
  · intro z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    simp_rw [mul_right_comm _ (chip l c _ z), ← Finset.sum_mul, chip_value, ← mul_div_assoc]
    rw [hb (point (z+c)) j i, sub_self]

end Ray.Radiant

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
