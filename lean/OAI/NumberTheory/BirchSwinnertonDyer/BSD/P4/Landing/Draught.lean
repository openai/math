module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Deckhouse

/-!
# Clearance for full residue lattices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Landing

open Local Rec

variable {C : Type*} [Category C] [Abelian C]
  [HasLimitsOfShape ℕᵒᵖ C] [HasColimitsOfShape ℝ C]
  [HasExactColimitsOfShape ℝ C] [SubobjectComplete C]
  {p : Nat.Primes} [HasColimitsOfShape ℕ C]

  {D : Type*} [Category D] [Preadditive D]
  {K : Keel C D p} {R : Stack D}

variable {H : CochainComplex C ℤ} {U : ∀ i, Slot p (H.X i)}
  {r : Reactor R} {a l s t : ℝ}

open Adic

structure Caution (w : Wharf H U (r.image K.rev) a l) : Prop where
  weighs : K.Weighs r
  close {s : ℝ} (h : a ≤ s) :
    Close p bill (w.ref s) (fun i => K.wt ((R.slot s).lane i))
  cost {s : ℝ} (h : a ≤ s) :
    Lighter p bill (fun i => imageSubobject (w.read s s i)) (K.bunk R s)

variable {w : Wharf H U (r.image K.rev) a l}
namespace Caution
variable (f : Caution w)
include f

lemma close_plate (h : a ≤ s) :
    Close p bill (plate w.ref s) (fun i => K.wt ((R.slot s).term i)) := by
  let X := (R.image K.rev).slot s
  have c := f.close h
  refine (((c.reindex _ (bill_sub 1)).push (fun i => (X.sum i).inl)).sup
    (c.push (fun i => (X.sum i).inr))).trans (.of_eq fun i => ?_)
  exact (f.weighs.sober s i).wt_bin.symm

lemma close_slipper (h : a ≤ s) : Close p bill (slipper w.ref s) (K.bunk R s) := by
  have c := f.close_plate h
  constructor
  · refine c.1.big.mono fun i n e => ?_
    unfold slipper Keel.bunk Keel.wtVec
    by_cases k : i=0
    · subst i; simp [scale_nat]
    · rwa [Function.update_of_ne k, Function.update_of_ne k]
  · refine c.2.big.mono fun i n e => ?_
    unfold slipper Keel.bunk Keel.wtVec
    by_cases k : i=0
    · subst i; simp [scale_nat]
    · rwa [Function.update_of_ne k, Function.update_of_ne k]

end Caution

omit [HasLimitsOfShape ℕᵒᵖ C] [HasColimitsOfShape ℕ C] [HasColimitsOfShape ℝ C]
    [HasExactColimitsOfShape ℝ C] [SubobjectComplete C] in
lemma shoal_push {A B : CochainComplex C ℤ} (u : ∀ i, Subobject (A.X i)) (k : A ⟶ B) (i) :
    push (k.f i) (shoal A u i) = shoal B (fun j => push (k.f j) (u j)) i := by
  unfold shoal
  rw [push_sup, ← push_comp, ← k.comm, push_comp]

namespace Caution
variable (f : Caution w)
include f

set_option maxHeartbeats 30000
lemma upper (ls : l ≤ s) : Lighter p bill (w.lat s) (K.bunk R s) := by
  have b := (f.weighs.slide_bound a s).mono (f.close_slipper le_rfl).1 (.refl ..)

  let g := balcony (r.image K.rev) s
  have z : Lighter p bill (fun i => push (g.f i) (w.seed i)) (K.bunk R s) := by
    refine b.lighter.mono_left fun i => ?_
    change push ((R.image K.rev).survey s i) _ ≤ _
    rw [Wharf.seed, ← push_comp, Stack.enter_survey]
  have c := Keel.shoal_lighter (f.weighs.d_bound s) z
  refine (c.of_join (f.cost (w.al.trans ls))).mono_left fun i => ?_
  rw [w.lat_eq ls, ← shoal_push]
  exact le_rfl

lemma lower (ls : l ≤ s) : Lighter p bill (K.bunk R s) (w.lat s) := by
  have h := w.al.trans ls
  let V := slipper w.ref s
  let X := R.image K.rev
  let B := X.slide a s
  let P := X.slide s a
  let D := fun i => V i ⊔ w.lat s i
  let J := fun i => pull (B i) (D i)
  have d : Lighter p bill D (K.bunk R s) :=
    (f.close_slipper h).1.of_join (f.upper ls)
  have j : Lighter p bill J (slipper w.ref a) := by
    refine ((f.weighs.slide_bound s a).mono d (f.close_slipper le_rfl).2).lighter.mono_left
      fun i => ?_
    have e : push (B i) (J i) ≤ D i := push_pull_le ..
    have m := push_mono (P i) e
    rwa [← push_comp, show B i ≫ P i = 𝟙 _ from X.slide_ret h i, push_id] at m
  have jl : Lighter p bill (fun i => push (B i) (J i)) (w.lat s) := by
    refine (j.push B).mono_right fun i => ?_
    rw [Wharf.lat, ← push_le_iff_le_pull, ← push_comp]
    rw [show B i ≫ X.enter s i = X.enter a i from X.slide_enter i h]
    exact le_trans (le_shoal _ w.seed i) le_sup_left
  refine (f.close_slipper h).2.trans ((jl.of_join (Lighter.refl ..)).mono_left fun i => ?_)
  change V i ≤ push (B i) (pull _ (D i)) ⊔ w.lat s i
  rw [push_pull, inf_comm, inf_sup_assoc_of_le _ (show w.lat s i ≤ D i from le_sup_right)]
  refine le_inf le_sup_left ?_

  have v : V i ≤ plate w.ref s i := by
    by_cases e : i=0
    · subst i; simp [V, slipper]
    · exact le_of_eq (Function.update_of_ne e ..)
  apply v.trans
  rw [w.lat_eq ls]
  exact le_trans le_sup_right ((w.high le_rfl h i).le.trans (sup_le_sup_left le_sup_right _))

lemma bed (ls : l ≤ s) : K.Bed (R.slot s).term (w.lat s) :=
  Keel.bed_of_close ⟨f.upper ls, f.lower ls⟩

lemma blank : w.store 0 = ⊥ := by
  rw [w.store_union, iSup_eq_bot]
  intro s
  have h := w.lat_pull (le_max_left s l) 0
  have b := (f.bed (le_max_right s l)).blank
  rw [h, b]
  have : Mono ((R.image K.rev).slide s (max s l) 0) :=
    mono_of_mono_fac ((R.image K.rev).slide_ret (le_max_left s l) 0)
  rw [pull_bot, kernel_eq_bot_iff.mpr this, push_bot]

open Frac
lemma span (i : ℤ) (hi : i ≠ 0) : Spans (some p.val) (w.store i) := by
  let X := R.image K.rev
  let q := some p.val
  let Q := functor (C := C) q
  have b : IsLocal q (X.hall i) :=
    (isLocal_some_iff ..).mpr (X.hall_iso _ fun _ => K.invert _)
  have := b.isIso_ι
  refine ⟨fun g h e => (cancel_epi (Frac.ι q (X.hall i))).mp (X.enter_ext fun t => ?_)⟩
  suffices hh : ∀ s, l ≤ s → Q.map (X.enter s i) ≫ g = Q.map (X.enter s i) ≫ h by
    rw [← X.slide_enter i (le_max_left t l), assoc, assoc, ← ι_map_assoc]
    rw [hh _ (le_max_right ..), ι_map_assoc]
  intro s ls
  have := ((f.bed ls).spans hi).epi
  rw [← cancel_epi (Q.map (w.lat s i).arrow)]
  simp only [← Functor.map_comp_assoc]
  rw [← w.inlet_arrow, Functor.map_comp, assoc, assoc, e]

end Caution

structure Afloat (w : Wharf H U (r.image K.rev) a l) (c t : ℝ) (q : ℕ) : Prop
    extends Caution w, w.Draft c t where
  decay (s : ℝ) : Bound.Big bill fun (i : ℤ) (k : ℕ) => ∀ j,
    imageSubobject (((U i).maps_x j s 0).restrict ≫ w.read s c i)
      ≤ scale p ((j / p.val^q : ℕ) - (k : ℤ)) (K.bunk R c i)

namespace Afloat
variable {c : ℝ} {q : ℕ} (h : Afloat w c t q)

abbrev mooring := w.pledge h.toDraft

lemma secure [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C] :
    h.mooring.Secure q where
  complete := (h.bed h.lc).complete
  bounded := (h.weighs.d_bound c).mono (h.upper h.lc)
    ((h.lower h.lc).reindex _ (bill_add 1))
  decay s := (h.decay s).join_add (h.lower h.lc).big fun i m n hm hn j => by
    have b : K.bunk R c i ≤ scale p (-n) (w.lat c i) := (scale_nat_gc _ _ _ _).mp hn
    rw [mooring, w.boundary]
    rw [Nat.cast_add, ← sub_sub, sub_eq_add_neg _ (n : ℤ)]
    exact (hm j).trans ((scale_mono _ _ b).trans (scale_scale_neg_le ..))

end Afloat
end BSD.P4.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
