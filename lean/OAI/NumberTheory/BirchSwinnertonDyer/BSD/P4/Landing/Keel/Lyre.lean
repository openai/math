module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Bed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cantabile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Costs of slot readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C] [HasColimitsOfShape ℕ C]
variable {D : Type*} [Category* D] [Preadditive D] {p : Nat.Primes}
variable (K : Keel C D p)

open Adic

namespace Keel

variable {H H' : ℤ → C} {A : ∀ i, Slot p (H i)} {A' : ∀ i, Slot p (H' i)}
  {R R' : ℤ → D}

abbrev Tune (A : ∀ i, Slot p (H i)) (R : ℤ → D) :=
  ∀ i, Ripple (A i) (K.rev.obj (R i))

/-- Estimates required in the local landing:
pointwise continuity; and, given the growth hypotheses `fill`,
polynomial-cost estimates with decay on powers. -/
structure Melodic (m dly : ℕ) (fill : Prop) (x : K.Tune A R) : Prop where
  wash (i : ℤ) : (x i).Wash (K.wt (R i))
  range (s : ℝ) : ∃ L : K.Floor R, Lighter p bill L (fun i => K.wt (R i)) ∧
    ∀ i (n : ℕ), fill → (x i).surf s (gate p m dly n) ≤ scale p n (L i)

namespace Melodic

open Ripple

variable {K} {m dly : ℕ} {fill : Prop} {x y : K.Tune A R}

lemma zero : K.Melodic m dly fill (0 : K.Tune A R) := by
  refine ⟨fun _ => Wash.zero, fun s => ⟨_, Lighter.refl _ _ _, fun i n _ => ?_⟩⟩
  simp [surf]

lemma add (h : K.Melodic m dly fill x) (k : K.Melodic m dly fill y) :
    K.Melodic m dly fill (fun i => x i + y i) := by
  refine ⟨fun i => (h.wash i).add (k.wash i), fun s => ?_⟩
  obtain ⟨L,l,q⟩ := h.range s
  obtain ⟨N,r,v⟩ := k.range s
  refine ⟨_, l.of_join r, fun i n e => ?_⟩
  exact (surf_add_le ..).trans (sup_le
    ((q i n e).trans (scale_mono _ _ le_sup_left))
    ((v i n e).trans (scale_mono _ _ le_sup_right)))

lemma sum {ι : Type*} {I : Finset ι} {x : ι → K.Tune A R}
    (h : ∀ j, K.Melodic m dly fill (x j)) :
    K.Melodic m dly fill (fun i => ∑ j ∈ I, x j i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using! (zero : K.Melodic m dly fill (0 : K.Tune A R))
  | insert j I hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j).add ih

lemma reindex (h : K.Melodic m dly fill x) (e : ℤ → ℤ)
    (he : Bound.Poly bill (fun i => bill (e i))) :
    K.Melodic m dly fill (R := fun i => R (e i)) (fun i => x (e i)) := by
  refine ⟨fun i => h.wash _, fun s => ?_⟩
  obtain ⟨L,l,q⟩ := h.range s
  exact ⟨_, l.reindex e he, fun i => q (e i)⟩

lemma wash_post {f : ∀ i, R i ⟶ R' i} (h : K.Safe bill f) (i : ℤ)
    (w : (x i).Wash (K.wt (R i))) :
    ((x i).post (K.rev.map (f i))).Wash (K.wt (R' i)) := by
  obtain ⟨k,_,g⟩ := h.bounded.big.choose_poly
  exact w.post (k i) (g i)

lemma post {f : ∀ i, R i ⟶ R' i} (h : K.Melodic m dly fill x) (g : K.Safe bill f) :
    K.Melodic m dly fill (R := R') (fun i => (x i).post (K.rev.map (f i))) := by
  refine ⟨fun i => wash_post g i (h.wash i), fun s => ?_⟩
  obtain ⟨L,l,q⟩ := h.range s
  refine ⟨_,(l.push (fun i => K.rev.map (f i))).trans g.bounded.lighter,
    fun i n e => ?_⟩
  rw [surf_post,scale_nat_push]
  exact push_mono _ (q i n e)

lemma pre_fst (h : K.Melodic m dly fill x) (A' : ∀ i, Slot p (H' i))
    (b : ∀ i, BinSum (H i) (H' i)) :
    K.Melodic m dly fill (fun i => (x i).pre (fst_path (A i) (A' i) (b i))) := by
  refine ⟨fun i => (h.wash i).pre fun s => ⟨_, fst_flows ..⟩, fun s => ?_⟩
  obtain ⟨L,l,q⟩ := h.range s
  exact ⟨L,l,fun i n e =>
    (surf_pre_comm _ _ (fst_flows _ _ _ s).base (fst_x _ _ _) _).trans (q i n e)⟩

lemma combine (b : ∀ i, BinSum (H i) (H' i)) {y : K.Tune A' R}
    (h : K.Melodic m dly fill x) (k : K.Melodic m dly fill y) :
    K.Melodic m dly fill (fun i => combine (b i) (x i) (y i)) := by
  refine (h.pre_fst A' b).add ?_
  refine ⟨fun i => (k.wash i).pre fun s => ⟨_, snd_flows ..⟩, fun s => ?_⟩
  obtain ⟨L,l,q⟩ := k.range s
  exact ⟨L,l,fun i n e =>
    (surf_pre_comm _ _ (snd_flows _ _ _ s).base (snd_x _ _ _) _).trans (q i n e)⟩

lemma merge (b : ∀ i, BinSum (H i) (H' i)) (s : ∀ i, BinSum (R i) (R' i)) {y : K.Tune A' R'}
    (h : K.Melodic m dly fill x) (k : K.Melodic m dly fill y)
    (w : ∀ i, K.Sober (s i).fixed) :
    K.Melodic m dly fill (R := fun i => (s i).pt)
      (fun i => merge (b i) ((s i).image K.rev) (x i) (y i)) :=
  combine b
    (h.post (f := fun i => (s i).inl) (Safe.of_int fun i => (w i).inl))
    (k.post (f := fun i => (s i).inr) (Safe.of_int fun i => (w i).inr))

lemma pre_depth {f : ∀ i, H' i ⟶ H i}
    (h : K.Melodic m dly fill x)
    {g : ∀ i, Paths (A' i) (A i) (f i)}
    (step : ∀ s, ∃ t, ∀ i, Flows (A' i) (A i) (f i) s t ∧
      (fill → ∀ d : ℝ, 0 ≤ d → MapsTo (f i) ((A' i).U s d) ((A i).U t d))) :
    K.Melodic (m+1) dly fill (fun i => (x i).pre (g i)) := by
  constructor
  · intro i
    refine (h.wash i).pre (fun s => ?_)
    obtain ⟨t,k⟩ := step s
    exact ⟨_, (k i).1⟩
  intro s
  obtain ⟨t,k⟩ := step s
  obtain ⟨L,l,q⟩ := h.range t
  refine ⟨L,l,fun i r e => le_trans ?_ (q i r e)⟩
  exact surf_pre_depth _ _ ((k i).2 e) (gate_succ ..)

lemma cheap (h : K.Melodic m dly fill x) (e : fill) (s : ℝ) :
    Lighter p bill (fun i => imageSubobject ((x i).app s))
      (fun i => K.wt (R i)) := by
  obtain ⟨_,l,q⟩ := h.range s
  exact l.mono_left fun i => by simpa using q i 0 e

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma decay (h : K.Melodic m dly fill x) (e : fill) (s : ℝ) :
    Big bill fun i k => ∀ j : ℕ,
      (x i).surf s j ≤ scale p ((j / p.val^m : ℕ) - (k : ℤ)) (K.wt (R i)) := by
  obtain ⟨L,l,q⟩ := h.range s
  let d := spanDeg p m * dly
  have bd : Big bill fun _ k => d ≤ k := Big.of_poly (a:=fun _ => d) (.const ..) fun _ _ => id
  refine l.big.join_add bd fun i k b lk b0 j => ?_
  let r := p.val^m
  let n := j / r - d
  have rp : 1 ≤ r := Nat.one_le_pow _ _ p.prop.one_lt.le
  have gate_bd : gate p m dly n ≤ j := by
    unfold gate
    split
    · exact Nat.zero_le _
    · refine le_trans (b:=r*(d+n)) ?_ ?_
      · rw [Nat.mul_add]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ rp) _
      · rw [show d+n = j/r by omega, Nat.mul_comm]
        exact Nat.div_mul_le_self _ _
  refine ((x i).surf_anti s gate_bd).trans ((q i n e).trans ?_)
  refine (scale_mono _ _ ((scale_nat_gc ..).mp lk)).trans ((scale_nat_scale_le ..).trans ?_)
  apply scale_anti
  change (j / r : ℕ) - ((k+b : ℕ) : ℤ) ≤ (n:ℤ) + (-k)
  omega

end Melodic
section Patch

open Ripple

variable {K} {x : K.Tune A R} {a t : ℝ} {fill : Prop} {b dly : ℕ}

lemma melodic_patch {G : ℤ → C} {g : ∀ i, G i ⟶ H i}
    (P : ∀ i, Patch (A i) (g i))
    {X : ℝ → ℤ → D} (f : ∀ s i, X s i ⟶ R i)
    {j : ∀ s i, (P i).X s ⟶ K.rev.obj (X s i)}
    (hj : ∀ s i, K.Tie (j s i)) (safe : fill → ∀ s, K.Safe bill (f s))
    (r : ∀ s i, (P i).loc s ≫ (x i).app s = j s i ≫ K.rev.map (f s i))
    (w : ∀ i, (x i).Wash (K.wt (R i)))
    (z : ∀ i, (x i).app 0 = 0) (k : fill → ∀ i, (x i).Kills b dly) :
    K.Melodic b dly fill x := by
  refine ⟨w, fun s => ?_⟩
  by_cases e : fill
  · have l : Lighter p bill (fun i => imageSubobject ((x i).app s))
        (fun i => K.wt (R i)) := by
      refine ((safe e s).from_tie (hj s)).mono_left fun i => ?_
      have d : (x i).Dies := by
        filter_upwards [Filter.eventually_le_atBot 0] with t ht
        rw [← (x i).natural ht,z,comp_zero]
      rw [← d.range (P i), ← push_top, r, push_top]
    exact ⟨_,l,fun i n _ => (k e i s).at_gate n⟩
  · exact ⟨_,Lighter.refl _ _ _,fun _ _ g => (e g).elim⟩

end Patch
end Keel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
