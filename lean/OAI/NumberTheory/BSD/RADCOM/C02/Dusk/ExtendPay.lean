module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Extend
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay

/-! # Row-list payment -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk


open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

open Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Scene} {p : Nat.Primes} {α : Type}

open Witt

namespace ExtendPay

variable {D : Type} [AddCommGroup D]

abbrev Plans (p : Nat.Primes) (D : Type) [AddCommGroup D]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  List (Row p D × List (Block E))

def simpleList (l : Plans p D E) : Folio p D E :=
  l.map fun r => (r.1, profile r.2)


@[simp] lemma simpleList_nil :
    simpleList ([] : Plans p D E) = [] := rfl

@[simp] lemma simpleList_cons (l : Plans p D E) (r) :
    simpleList (r :: l) = (r.1,profile r.2) :: simpleList l := rfl

@[simp] lemma simpleList_append (l m : Plans p D E) :
    simpleList (l ++ m) = simpleList l ++ simpleList m := List.map_append


lemma eval_const (l : Plans p D E) {V} (h : Homogeneous (l.flatMap Prod.snd) V)
    {q r} (hq : q ∈ V) (hr : r ∈ V) :
    (simpleList l).eval q = (simpleList l).eval r := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨a,c⟩ := (homogeneous_append ..).mp h
    simp only [simpleList_cons,Folio.eval_cons, a.profile_eq hq hr, ih c]


lemma len_zero [RowAPI] (l : Plans p D E) :
    ((simpleList l).eval 0).len = 0 := by
  apply Rows.len_of_nonpos
  simp only [Folio.eval,simpleList,List.map_map,List.forall_mem_map,Function.comp_apply,profile_zero]
  exact fun _ _ => le_rfl


lemma ok [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (l : Plans p D E) : (simpleList l).OK :=
  List.forall_mem_map.mpr (fun _ _ => profile_licit _)


section
variable (F : Frame S) (x : F.M) (f : α → D)

def partList : Plans p D F.M → Set F.M → Ledger S p α
  | [], _ => stamp S p (F.site x) f
  | r :: l, V => part F x (r.1.val ∘ f) r.1.k r.2 V + partList l V

variable [Finite α] [Nonempty α] [CellAPI]
variable (l : Plans p D F.M)

lemma partList_univ :
    partList F x f l Set.univ = ask F x f (simpleList l) := by
  induction l with
  | nil => simp [partList]
  | cons r l ih => simp [partList,ih,digit_profile]


lemma split : Splittable (partList F x f l) := by
  intro V u b h
  induction l with
  | nil => simp [partList,token_sq]
  | cons r l ih =>
    rw [partList,partList,partList,part_cut _ _ _ _ _ h, ih, add_add_add_comm]



omit [CellAPI] in
lemma stamp_pair (r : Row p D) :
    stamp S p (F.site x) (r.val ∘ f) + stamp S p (F.site x) f =
      stamp S p (F.site x) f := by
  rw [add_comm]
  exact (free_iff.mpr (stamp_le _ _ _ (fun _ _ => congrArg r.val))).eq


lemma partList_empty : partList F x f l ∅ = stamp S p (F.site x) f := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [partList, part_empty, ih, stamp_pair]


variable {V : Set F.M}

lemma partList_center (h : Homogeneous (l.flatMap Prod.snd) V) (h0 : 0 ∈ V) :
    partList F x f l V = stamp S p (F.site x) f := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨a,b⟩ := (homogeneous_append ..).mp h
    rw [partList,part_center _ _ _ _ _ a h0, ih b,stamp_pair]


lemma partList_const (h : Homogeneous (l.flatMap Prod.snd) V)
    (v : Away V) {q} (hq : q ∈ V) :
    partList F x f l V = cellRows F x f V ((simpleList l).eval q) := by
  induction l with
  | nil => simp [partList]
  | cons r l ih =>
    obtain ⟨a,b⟩ := (homogeneous_append ..).mp h
    rw [partList, part_homogeneous _ _ _ _ _ a v hq, ih b,
      simpleList_cons,Folio.eval_cons,cellRows_cons]



lemma simple_pay [RowAPI] (k : Plans p D F.M) :
    ask F x f (simpleList (l ++ k)) ≤ ask F x f (simpleList l) +
      cash (∫ q, ((simpleList (l ++ k)).eval q).len - ((simpleList l).eval q).len ∂Λ _) := by
  rw [← partList_univ, ← partList_univ]
  have left (V) (h : Homogeneous ((l ++ k).flatMap Prod.snd) V) :
      Homogeneous (l.flatMap Prod.snd) V := by
    rw [List.flatMap_append, homogeneous_append] at h
    exact h.1
  refine pay_parts ((l ++ k).flatMap Prod.snd) (split _ _ _ _) (split _ _ _ _)
    ((ok (l ++ k)).len_integrable.sub (ok l).len_integrable)
    (by simp only [len_zero,sub_self]) ?_ (by rw [partList_empty,partList_empty]) ?_ ?_
  · intro V _ h q hq r hr
    simp only [ eval_const _ h hq hr,eval_const _ (left _ h) hq hr]
  · intro V _ h h0
    rw [partList_center _ _ _ _ h h0, partList_center _ _ _ _ (left _ h) h0]
  · intro V v h q hq
    simp only [partList_const _ _ _ _ h v hq,partList_const _ _ _ _ (left _ h) v hq,
      simpleList_append,Folio.eval_append,cellRows_append]
    exact v.laws.rows ..

end



variable [FiniteDimensional ℝ E] [MeasurableSpace E]


inductive Approximates : (ℕ → Plans p D E) → Folio p D E → Prop
  | nil : Approximates (fun _ => []) []
  | cons (r : Row p D) {m h} (fit : ProfileFits m h) {l k} (app : Approximates l k) :
      Approximates (fun n => (r,m n) :: l n) ((r,h) :: k)


lemma Approximates.append {l m : ℕ → Plans p D E} {k s}
    (a : Approximates l k) (b : Approximates m s) :
    Approximates (fun n => l n ++ m n) (k ++ s) := by
  induction a with
  | nil => exact b
  | cons r fit _ ih => exact .cons r fit ih


lemma approx [BorelSpace E] {k : Folio p D E} (i : k.OK) :
    ∃ l, Approximates l k := by
  induction k with
  | nil => exact ⟨_,.nil⟩
  | cons r k ih =>
    obtain ⟨u,v⟩ := (Folio.OK_cons ..).mp i
    obtain ⟨m,fit⟩ := u.fits
    obtain ⟨l,a⟩ := ih v
    exact ⟨_,.cons r.1 fit a⟩


lemma Approximates.ask_lim [CellAPI] [Finite α] [Nonempty α]
    (F : Frame S) (x : F.M) (f : α → D)
    {l : ℕ → Plans p D F.M} {k} (a : Approximates l k) (i : k.OK) :
    Tendsto (fun n => ask F x f (simpleList (l n))) atTop (𝓝 (ask F x f k)) := by
  induction a with
  | nil => exact tendsto_const_nhds
  | cons r fit _ ih =>
    obtain ⟨u,v⟩ := (Folio.OK_cons ..).mp i
    simp only [simpleList_cons, ask_cons,digit_profile]
    exact (fit.lim_digit _ _ _ _ u).add (ih v)


def charge (k : Folio p D E) := ∫ q, (k.eval q).len ∂Λ _

lemma charge_switch (r : Row p D) (h : E → ℝ) (k s : Folio p D E) :
    charge (((r,h) :: k) ++ s) = charge (k ++ (r,h) :: s) := by
  simp only [charge,Folio.eval_append,Folio.eval_cons,List.cons_append,len_switch]


variable [RowAPI]


lemma charge_dist (r : Row p D) {h g : E → ℝ} {l : Folio p D E}
    (i : Licit h) (j : Licit g) (k : l.OK) :
    dist (charge ((r,h) :: l)) (charge ((r,g) :: l)) ≤ r.k * error h g := by
  have u := ((Folio.OK_cons (l:=l) (r:=(r,h))).mpr ⟨i,k⟩).len_integrable
  have v := ((Folio.OK_cons (l:=l) (r:=(r,g))).mpr ⟨j,k⟩).len_integrable
  rw [charge,charge,error,← integral_const_mul,Real.dist_eq,← integral_sub u v]
  refine (abs_integral_le_integral_abs ..).trans
    (integral_mono (u.sub v).abs ((i.err_int j).const_mul _) (fun q => ?_))
  simpa only [len_pos,Pi.sub_apply,Folio.eval_cons] using
    RowAPI.len_cons (l.eval q) r (h q)⁺ (g q)⁺


lemma Approximates.charge_lim [BorelSpace E]
    {l : ℕ → Plans p D E} {k} (a : Approximates l k) (i : k.OK) :
    Tendsto (fun n => charge (simpleList (l n))) atTop (𝓝 (charge k)) := by
  suffices ∀ s : Folio p D E, s.OK →
      Tendsto (fun n => charge (simpleList (l n) ++ s)) atTop (𝓝 (charge (k ++ s))) by
    simpa using this [] (by simp)
  induction a with
  | nil => intro s _; exact tendsto_const_nhds
  | @cons r m h fit l k _ ih =>
    obtain ⟨u,v⟩ := (Folio.OK_cons ..).mp i
    intro s hs
    have w := ih v ((r,h) :: s) ((Folio.OK_cons ..).mpr ⟨u,hs⟩)
    simp only [← charge_switch] at w
    refine w.congr_dist ?_
    unfold ProfileFits at fit
    have b := fit.const_mul (r.k:ℝ)
    rw [mul_zero] at b
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => charge_dist r u (profile_licit _) ((Folio.OK_append ..).mpr ⟨ok (l n),hs⟩))
      b

end ExtendPay


open ExtendPay


theorem pay_api [CellAPI] [RowAPI] : PayAPI where
  pay F _ _ _ _ _ _ x f l k hl hk := by
    obtain ⟨m,a⟩ := approx hl
    obtain ⟨s,b⟩ := approx hk
    have c := a.append b
    have h := (Folio.OK_append ..).mpr ⟨hl,hk⟩
    simp only [← Folio.eval_append]
    rw [← ask_append, integral_sub h.len_integrable hl.len_integrable]
    refine le_of_tendsto_of_tendsto' (c.ask_lim F x f h)
      ((a.ask_lim F x f hl).add
        ((continuous_cash.tendsto _).comp ((c.charge_lim h).sub (a.charge_lim hl)))) ?_
    intro n
    have le := ExtendPay.simple_pay F x f (m n) (s n)
    rw [integral_sub (ok _).len_integrable (ok _).len_integrable] at le
    exact le
