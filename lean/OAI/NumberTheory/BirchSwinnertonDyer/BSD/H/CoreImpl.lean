module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Quotes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Promotion

/-!
# Core height inequalities

By maximality, raising the discount of a stock by any positive amount
violates some recipe budget. We convert it to a normalized extractor;
in particular, all copies of that stock are synchronized (delay theorem).

Thus the discount of any stock dominates every quoted discount for its
production. Combining with potential charges gives height inequalities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Set PState
namespace HeightGame.Inputs
variable {J : Type} (u : Inputs F Λ I) (e : J ≃ I)

/-! ## Reindex a batch -/

def reindex : Inputs F Λ J where
  box j := u.box (e j)
  lab j := u.lab (e j)
  bij := (Equiv.piCongrLeft' (fun i => (u.stock i).Label) e.symm).bijective.comp u.bij

lemma Valid.reindex {u : Inputs F Λ I} {k d R b}
    (h : u.Valid k d R b) (e : J ≃ I) :
    (u.reindex e).Valid (k ∘ e) (d ∘ e) R b :=
  valid (fun _ => h.ends _) (fun _ => h.shift _)
    (h.later.mono le_rfl (fun _ _ g =>
      funext (e.surjective.forall.mpr fun j => congrFun g j)))

lemma batch_reindex [Fintype I] [Fintype J] (k d R) :
    (u.reindex e).batch (k ∘ e) (d ∘ e) R = u.batch k d R := by
  unfold batch
  rw [← Equiv.sum_comp e (fun i => (((u.box i).X.state.delay (k i)).shift (d i)).pull (u.lab i))]
  rfl

end HeightGame.Inputs

namespace HeightGame
variable {J : Type}
/-! ## A batch on copies and auxiliaries -/

namespace Extraction

variable (I) (Y : Stock F A) (x : J → Box F)

/-- Copy slots + auxiliary slots. -/
@[instance_reducible]
def slots : I ⊕ J → Box F
  | .inl _ => Y.box
  | .inr j => x j

@[instance_reducible]
def times (J : Type) (m : ℕ) : I ⊕ J → ℕ
  | .inl _ => m
  | .inr _ => 0

/-- Group auxiliary inputs. -/
@[instance_reducible]
def auxInputs : Inputs F (∀ j, (x j).X.Label) J where
  box := x
  lab j l := l j
  bij := Function.bijective_id

variable (p : ∀ k, Λ → (slots I Y x k).X.Label)
    (bij : Function.Bijective (fun l k => p k l))

@[instance_reducible]
def inputs : Inputs F Λ (I ⊕ J) := ⟨_,p,bij⟩

include bij in
@[instance_reducible]
def rack : Rack Λ (Sockets (I := I) (∀ j, (x j).X.Label) Y.Label) where
  p
    | none => fun l j => p (.inr j) l
    | some i => p (.inl i)
  bij := by
    constructor
    · intro _ _ h
      refine bij.1 (funext ?_)
      rintro (i|j)
      · exact congrFun h (some i)
      · exact congrFun (congrFun h none) j
    · intro f
      obtain ⟨l,e⟩ := bij.2 (fun
        | .inl i => f (some i)
        | .inr j => f none j)

      refine ⟨l, funext ?_⟩
      rintro (_|i)
      · exact funext fun j => congrFun e (.inr j)
      · exact congrFun e (.inl i)

lemma reads :
    Reads ((rack I Y x p bij).vec (Sockets.funcs (auxInputs x).tuple (fun _ => Y.sym)))
      (inputs I Y x p bij).tuple := by
  intro _ _ h
  funext k
  rcases k with i|j
  · exact congrFun h (some i)
  · exact congrFun (congrFun h none) j

variable [Finite Λ] [Nonempty Λ] [Fintype I] [Nonempty I] [Fintype J]

/-- Extractor in the right form. -/
lemma make {m : ℕ} {d : I ⊕ J → Coeff Base} {R : PState F Λ} {ε : ℝ}
    (h : (inputs I Y x p bij).Valid (times I J m) d R (m+Y.bound))
    (e : ∀ j, (x j).X.bound ≤ m)
    (budget : ((inputs I Y x p bij).batch (times I J m) d R).potential <
      (∑ j, discount (x j)) + Fintype.card I * (Y.rebate + ε)) :
    ∃ t : Extractor Y, t.Extracts ε := by
  let u := auxInputs x
  let v : J → Coeff Base := fun j => d (.inr j)
  let a : Sidecar F := {
    D := ∀ j, (x j).X.Label
    S := u.deck 0 v
    A := _
    f := u.tuple
    discount := ∑ j, discount (x j)
  }

  have valid c (hc : c ≤ Y.bound) : u.Valid 0 v 0 (m+c) :=
    Inputs.valid
      (fun j => (Nat.zero_add _).trans_le ((e j).trans (Nat.le_add_right ..)))
      (fun j => (h.shift (.inr j)).mono (Ici_subset_Ici.mpr (Nat.add_le_add_left hc _)))
      (.zero ..)
  let t : Extractor Y := {
    I := I
    aux := a
    m := m
    cut_aux := (valid _ le_rfl).cut
    quote_aux := fun c hc =>
      ⟨J,inferInstance,u,0,v,0,valid c hc,
        ((u.batch_eq ..).trans (add_zero _)).symm, Reads.self _, rfl⟩
    d := fun i => d (.inl i)
    shift := fun i => h.shift _
    Λ := Λ
    rack := rack I Y x p bij
    extra := R
    late := h.later.mono le_rfl (reads I Y x p bij)
  }
  have eq : t.load t.start = (inputs I Y x p bij).batch (times I J m) d R := by
    rw [Extractor.load,Extractor.heap,Sockets.pile]
    change (u.deck 0 v).pull _ + (∑ i : I, _) + R = _
    rw [Inputs.deck,Rack.pile,pull_sum]
    simp only [pull_pull]
    rw [Inputs.batch,Fintype.sum_sum_type,add_comm (∑ _ : J, _)]
    rfl
  exact ⟨t, by rw [Extractor.Extracts,eq]; exact budget⟩

lemma normalize (u : Inputs F Λ (I ⊕ J)) (slotsEq : u.box = slots I Y x)
    {b k d R} (h : u.Valid k d R b) {ε : ℝ}
    (budget : (u.batch k d R).potential <
      (∑ j, discount (x j)) + Fintype.card I * (Y.rebate + ε)) :
    ∃ t : Extractor Y, t.Extracts ε := by
  obtain ⟨boxes,p,bij⟩ := u
  change boxes = _ at slotsEq
  subst boxes
  let u := inputs I Y x p bij
  have e (j : J) : (x j).X.bound ≤ b :=
    (Nat.le_add_left ..).trans (h.ends (.inr j))
  -- Make room, then synchronize.
  have del := h.delay Y.bound
  rw [Nat.add_comm Y.bound b] at del
  have ret := del.retime (k' := times I J b) (by
    rintro (i|j)
    · exact le_rfl
    · exact (Nat.zero_add _).trans_le ((e j).trans (Nat.le_add_right ..)))
  refine make I Y x p bij ret e ?_
  change (u.batch (times I J b) (fun z => (d z).delay Y.bound) (R.delay Y.bound)).potential < _
  exact lt_of_eq_of_lt ((ret.potential_eq del).trans (by
    rw [← Inputs.batch_delay, potential_delay])) budget

end Extraction
open Extraction

lemma extractor (Y : Stock F A) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Extractor Y, t.Extracts ε := by
  classical
  by_contra bad
  let f (x : Box F) := discount x + if x = Y.box then ε else 0
  have le : discount ≤ f := fun x => le_add_of_nonneg_right (by split; exact hε.le; exact le_rfl)
  have not : ¬ f ≤ discount := by
    intro g
    simpa [f, not_le_of_gt hε] using g Y.box
  refine not (discount_maximal.2 ⟨feasible.nonneg.trans le, ?_⟩ le)
  intro Λ K _ _ _ u k d R b h
  by_cases hits : ∃ i, u.box i = Y.box
  swap
  · push Not at hits
    simpa [f,hits] using feasible.bound u h
  let I := {i // u.box i = Y.box}
  let J := {i // ¬ u.box i = Y.box}
  have : Nonempty I := by obtain ⟨i,hi⟩ := hits; exact ⟨⟨i,hi⟩⟩
  let e : I ⊕ J ≃ K := Equiv.sumCompl _
  let x (j : J) := u.box j.1
  have eq : (u.reindex e).box = slots I Y x := by
    funext i
    rcases i with i|j
    · exact i.property
    · rfl
  have sum : ∑ i, f (u.box i) =
      (∑ j, discount (x j)) + Fintype.card I * (Y.rebate + ε) := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, add_comm]

    congr 1
    · exact Finset.sum_congr rfl fun j _ => show f (u.box j.1) = _ from by simp [f,j.property,x]
    · have : ∀ i : I, f (u.box (e (.inl i))) = Y.rebate + ε :=
        fun i => by rw [show u.box (e (.inl i)) = _ from i.property]; simp [f,Stock.rebate]
      simp [this,mul_add]
  by_contra! budget
  exact bad (normalize I Y x _ eq (h.reindex e) (by rwa [Inputs.batch_reindex,← sum]))

end HeightGame

namespace Stock
open HeightGame

/-- Any quote up to the output bound is bounded by the stock discount. -/
lemma rebate_bound (Y : Stock F A) {c : ℕ} (hc : c ≤ Y.bound) {d : ℝ}
    (h : Y.state.Quote c Y.sym d) : d ≤ Y.rebate :=
  le_of_forall_pos_le_add fun _ hε => by
    obtain ⟨t,e⟩ := extractor Y hε
    exact (t.discount_bound e hc h).le

namespace CoreImpl
variable (X : Stock F A)

lemma height_map (f : A → B) : (X.map f).height ≤ X.height :=
  sub_le_sub le_rfl ((X.map f).rebate_bound le_rfl
    ((Quote.of_stock X le_rfl).read (Reads.of X.sym f)))

lemma height_prod (Y : Stock F B) : (X.prod Y).height ≤ X.height + Y.height := by
  have h : X.rebate + Y.rebate ≤ (X.prod Y).rebate := by
    apply rebate_bound _ le_rfl
    have q := Sockets.quote (Sockets.pair _ _)
      (Quote.of_stock X (le_max_left X.bound Y.bound))
      (fun _ => Quote.of_stock Y (le_max_right ..))
    rw [Sockets.pile_pair,Fintype.sum_unique] at q
    exact q.read fun _ _ e => Prod.ext (congrFun e none) (congrFun e (some ()))
  rw [height_def,height_def,height_def,sub_add_sub_comm]
  exact sub_le_sub (potential_pair X.state Y.state).le h

lemma height_pi [Fintype I] {D : I → Type} (Y : (i : I) → Stock F (D i)) :
    (pi Y).height ≤ ∑ i, (Y i).height := by
  simp only [height_def,Finset.sum_sub_distrib]
  let g := Rack.pi (fun i => (Y i).Label)
  refine sub_le_sub (g.potential_pile (fun i => (Y i).state)).le ?_
  apply rebate_bound _ le_rfl
  exact g.pile_quote fun i => Quote.of_stock (Y i)
    (Finset.le_sup (f := fun i => (Y i).bound) (Finset.mem_univ i))

lemma height_full [Finite A] [Nonempty A] : (full F A).height = 0 :=
  (height_nonneg _).antisymm' (sub_nonpos.mpr
    ((free_record (F := F) 0 (id : A → A)).potential.le.trans (rebate_nonneg (full F A))))

lemma height_bill (W : Config F A) (s : Finset (FPlace F)) :
    (X.adjoin W).height ≤ X.height + X.bill W -
      ∑ v ∈ s, wf v * ((X.adjoin W).state.gap (.full v) - X.state.gap (.full v)) := by
  rw [height_def,height_def,sub_add_eq_add_sub,sub_right_comm _ X.rebate]
  exact sub_le_sub (X.potential_adjoin W s)
    ((X.adjoin W).rebate_bound (Nat.le_succ X.bound)
      ((Quote.of_stock X le_rfl).add (X.plant_later W)))

lemma height_promote (e : Axis) : (X.promote e).height ≤ X.height := by
  let v : Coeff Base := -(Finsupp.single X.bound e.val)
  have g : v.Supp (Ici X.bound) := (Coeff.supp_single le_rfl _).neg
  let R : PState F X.Label := {DynObs.record 0 X.sym}
  have r : R.Later X.bound X.sym := .record (Coeff.supp_zero _) (Reads.self _)
  rw [height_def,height_def]
  apply sub_le_sub
  · have face : (X.state.shift v).face X.bound = X.state := by
      rw [face_shift,X.supp.face,g.face_eq_zero,shift_zero]
    have cut : (X.state.shift v).Cut X.bound X.sym :=
      ⟨by simp [X.supp.front], by rw [face]; exact X.holds⟩
    simpa only [face] using! cut.le r (free_record _ _)
  · exact (X.promote e).rebate_bound (Nat.le_succ X.bound)
      (((Quote.of_stock X le_rfl).shift g).add r)

end CoreImpl
end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
