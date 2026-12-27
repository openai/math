module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Trial.Draw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Lex
import Mathlib.Order.Extension.Well

/-!
# Requests and ballots
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

variable {P : Setup} {X Y : P.R}

open scoped NNReal

mutual

  /-- A request for a variable cut. Carries the expression and
  objective, specified by references to other (earlier) variables.
  Primary score is the tilted degree minus price `s` times size;
  tie breaker is size itself. -/
  inductive Req (P : Setup) : P.R → Type u
    | mk {X : P.R} (mark : P.Mark X) (s : ℝ) (n : ℕ)
        (ref : Fin n → Aim P X) (weight : Fin n → ℝ≥0) : Req P X

  /-- A tilt target. All old cuts are allowed as references
  (but see later: we need recover only rational cuts in the retained
  closure). Earlier variables also give references by one operation. -/
  inductive Aim (P : Setup) : P.R → Type u
    | old {X : P.R} (a : P.Cut X) : Aim P X
    | direct {X : P.R} (i : Req P X) : Aim P X
    | left {X : P.R} (Y : P.R) (i : Req P X) : Aim P (X ⊗ Y)
    | pull {X Y : P.R} (f : X ⟶ Y) (i : Req P Y) : Aim P X

end

namespace Req

def mark : Req P X → P.Mark X
  | .mk x _ _ _ _ => x

def price : Req P X → ℝ
  | .mk _ s _ _ _ => s

def refs : Req P X → Tilt (Aim P X)
  | .mk _ _ _ ref weight => List.ofFn fun k ↦ (ref k, weight k)

def form (x : P.Mark X) (q : Tilt (Aim P X)) (s : ℝ) : Req P X :=
  .mk x s q.length (fun k ↦ (q.get k).1) (fun k ↦ (q.get k).2)

@[simp] theorem form_mark (x : P.Mark X) (q) (s) : (form x q s).mark = x := rfl
@[simp] theorem form_price (x : P.Mark X) (q) (s) : (form x q s).price = s := rfl
@[simp] theorem form_refs (x : P.Mark X) (q) (s) : (form x q s).refs = q := List.ofFn_get q

end Req

/-- Indexing type we well-order. -/
structure Key (P : Setup) where
  X : P.R
  req : Req P X

def Req.key (i : Req P X) : Key P := ⟨_,i⟩

/-- Dependence of a reference on an earlier request. -/
def Aim.Uses : {X : P.R} → Aim P X → Key P → Prop
  | _, .old _ => fun _ ↦ False
  | _, .direct i => fun k ↦ k = i.key
  | _, .left _ i => fun k ↦ k = i.key
  | _, .pull _ i => fun k ↦ k = i.key

namespace Key

def dep (j i : Key P) : Prop := ∃ a ∈ i.req.refs, a.1.Uses j

private theorem acc (i : Req P X) : Acc dep i.key := by
  refine Req.rec
    (motive_1 := fun _ r ↦ Acc dep r.key)
    (motive_2 := fun _ a ↦ ∀ j, a.Uses j → Acc dep j)
    ?_ ?_ ?_ ?_ ?_ i
  · intro X x s n f g ih
    constructor
    rintro j ⟨a,ha,h⟩
    change a ∈ List.ofFn (fun k ↦ (f k, g k)) at ha
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
    exact ih k j h
  · intro X a j h; exact False.elim h
  · intro X i ih j h; exact (show j = i.key from h).symm ▸ ih
  · intro X Y i ih j h; exact (show j = i.key from h).symm ▸ ih
  · intro X Y f i ih j h; exact (show j = i.key from h).symm ▸ ih

private theorem wf (P : Setup) : WellFounded (α := Key P) dep :=
  ⟨fun i ↦ acc i.req⟩

theorem exists_order (P : Setup) :
    ∃ _ : LinearOrder (Key P), WellFoundedLT (Key P) ∧ ∀ j i : Key P, dep j i → j < i := by
  have := wf P
  obtain ⟨s,hs,hw⟩ := WellFounded.exists_well_order_ge (α := Key P) dep
  exact ⟨IsWellOrder.linearOrder s, show WellFounded s from inferInstance, hs⟩

instance : LinearOrder (Key P) := (exists_order P).choose
instance : WellFoundedLT (Key P) := (exists_order P).choose_spec.1

theorem lt {j i : Key P} (h : dep j i) : j < i :=
  (exists_order P).choose_spec.2 j i h

end Key

theorem Req.earlier (i : Req P X) {a} (ha : a ∈ i.refs) {j} (h : a.1.Uses j) :
    j < i.key :=
  Key.lt ⟨a,ha,h⟩

/-- Ballot = trial plus assignment. -/
structure Ballot (P : Setup) where
  t : Trial P
  sub (k : Key P) : t.Cut k.X

namespace Ballot

variable (v : Ballot P)

abbrev get (i : Req P X) : v.t.Cut X := v.sub i.key

def eval : {X : P.R} → Aim P X → v.t.Cut X
  | _, .old a => v.t.old a
  | _, .direct i => v.get i
  | _, .left Y i => v.t.c.left Y (v.get i)
  | _, .pull f i => (v.get i).pull (v.t.M.map f)

def q (i : Req P X) : Tilt (v.t.Cut X) := i.refs.via v.eval

def primary (i : Req P X) := v.t.pay i.mark (v.q i) i.price (v.get i)

def secondary (i : Req P X) := v.t.Q (v.get i)

end Ballot

abbrev Index (P : Setup) := Key P ×ₗ Bool

def first (k : Key P) : Index P := toLex (k,false)
def second (k : Key P) : Index P := toLex (k,true)

theorem lt_first {l : Index P} {k : Key P} : l < first k ↔ (ofLex l).1 < k := by
  rw [Prod.Lex.lt_iff]
  simp [first]

theorem lt_second {l : Index P} {k : Key P} :
    l < second k ↔ l < first k ∨ l = first k := by
  rw [lt_first, Prod.Lex.lt_iff]
  obtain ⟨⟨i,b⟩,rfl⟩ := toLex.surjective l
  cases b <;> simp [first,second]

def Ballot.pts (v : Ballot P) (l : Index P) : ℝ :=
  if (ofLex l).2 then v.secondary (ofLex l).1.req else v.primary (ofLex l).1.req

def contest (P : Setup) : Contest (Index P) (Ballot P) where
  pts l v := v.pts l
  bounds l := by
    let k := (ofLex l).1
    unfold Ballot.pts
    by_cases h : (ofLex l).2 = true
    · refine ⟨0,P.m k.X,fun v ↦ ?_⟩
      rw [_root_.ite_eq_left h]
      exact ⟨v.t.Q_nn _,v.t.Q_le _⟩
    · obtain ⟨K,hK⟩ := Trial.call_bound k.req.mark k.req.refs.weight k.req.price
      refine ⟨-1,K,fun v ↦ ?_⟩
      rw [_root_.ite_eq_right h]
      exact ⟨v.t.pay_ge .., (v.t.pay_le ..).trans (hK _ _ (Tilt.weight_via ..))⟩
  err v := v.t.err
  pos v := v.t.err_pos
  seed η h := by
    obtain ⟨t,ht⟩ := Trial.exists_trial P (lt_min h one_pos) (min_le_right ..)
    exact ⟨⟨t,fun _ ↦ ⊥⟩, ht.le.trans (min_le_left ..)⟩

theorem pts_first (i : Req P X) :
    (contest P).pts (first i.key) = fun v ↦ v.primary i := rfl

theorem pts_second (i : Req P X) :
    (contest P).pts (second i.key) = fun v ↦ v.secondary i := rfl

def result (P : Setup) : (contest P).Result :=
  (contest P).exists_result.some

/-- The chosen sequence of trials. -/
def Setup.u (P : Setup) : Ultrafilter (Ballot P) := (result P).u

def Req.ξ (i : Req P X) := (result P).ξ (first i.key)
def Req.ρ (i : Req P X) := (result P).ξ (second i.key)

theorem Setup.error (P : Setup) :
    Tendsto (fun v : Ballot P ↦ v.t.err) P.u (𝓝 0) :=
  (result P).small

theorem Req.tendsto_primary (i : Req P X) :
    Tendsto (fun v : Ballot P ↦ v.primary i) P.u (𝓝 i.ξ) :=
  (result P).tendsto (first i.key)

theorem Req.tendsto_secondary (i : Req P X) :
    Tendsto (fun v : Ballot P ↦ v.secondary i) P.u (𝓝 i.ρ) :=
  (result P).tendsto (second i.key)

namespace Ballot

variable (v : Ballot P) (i : Req P X)

/-! ## Single replacement -/

abbrev change (a : v.t.Cut X) : Ballot P where
  t := v.t
  sub := Function.update v.sub i.key a

theorem change_self (a) : (v.change i a).get i = a := Function.update_self ..

theorem change_get (a) (j : Req P Y) (h : j.key < i.key) :
    (v.change i a).get j = v.get j := Function.update_of_ne h.ne ..

theorem change_eval (a) (c : Aim P Y) (h : ∀ k, c.Uses k → k < i.key) :
    (v.change i a).eval c = v.eval c := by
  cases c with
  | old => rfl
  | direct j => exact change_get v i a j (h _ rfl)
  | left _ j => rw [eval, eval, change_get v i a j (h _ rfl)]
  | pull _ j => rw [eval, eval, change_get v i a j (h _ rfl)]

theorem change_q (a) (j : Req P Y) (h : j.key ≤ i.key) :
    (v.change i a).q j = v.q j := by
  unfold q Tilt.via
  apply List.map_congr_left
  intro c hc
  rw [change_eval v i a c.1 (fun _ h' ↦ (j.earlier hc h').trans_le h)]

theorem change_primary (a) :
    (v.change i a).primary i = v.t.pay i.mark (v.q i) i.price a := by
  rw [primary, change_q v i a i le_rfl, change_self]

theorem change_secondary (a) :
    (v.change i a).secondary i = v.t.Q a := by
  rw [secondary, change_self]

theorem change_old (a) {l} (h : l < first i.key) :
    (contest P).pts l (v.change i a) = (contest P).pts l v := by
  rw [lt_first] at h
  change (v.change i a).pts l = v.pts l
  unfold pts
  split
  · rw [secondary, secondary, change_get v i a _ h]
  · rw [primary, primary, change_get v i a _ h, change_q v i a _ h.le]

def call := v.t.call i.mark (v.q i) i.price

def best : Ballot P := v.change i (((v.t.d i.mark).tilt (v.q i)).level i.price)

theorem primary_best : (v.best i).primary i = v.call i := by
  rw [best, change_primary, Trial.best, call]

end Ballot

namespace Req

variable (i : Req P X)

theorem le_ξ {f : Ballot P → ℝ} {r : ℝ} (hf : Tendsto f P.u (𝓝 r))
    (h : ∀ᶠ v in P.u, f v ≤ v.call i) : r ≤ i.ξ := by
  refine (result P).le (first i.key) (fun v ↦ v.best i) P.error ?_ hf ?_
  · intro l hl
    exact ((result P).tendsto l).congr
      (fun v ↦ (v.change_old i _ hl).symm)
  · filter_upwards [h] with v hv
    exact hv.trans (v.primary_best i).ge

theorem nn : 0 ≤ i.ξ :=
  i.le_ξ tendsto_const_nhds (Eventually.of_forall fun v ↦ v.t.call_nn ..)

theorem active : ∀ᶠ v : Ballot P in P.u, -1 < v.primary i :=
  i.tendsto_primary.eventually (lt_mem_nhds (by linarith only [i.nn]))

theorem le_ρ (a : ∀ v : Ballot P, v.t.Cut X)
    (ha : ∀ᶠ v : Ballot P in P.u, (v.t.d i.mark).Rat (a v))
    (h : Tendsto (fun v : Ballot P ↦ v.t.score i.mark (v.q i) i.price (a v)) P.u (𝓝 i.ξ))
    {r} (hr : Tendsto (fun v : Ballot P ↦ v.t.Q (a v)) P.u (𝓝 r)) : r ≤ i.ρ := by
  refine (result P).le (second i.key) (fun v ↦ v.change i (a v)) P.error ?_ hr
    (by
      rw [pts_second]
      exact Eventually.of_forall fun v ↦ (v.change_secondary i (a v)).ge)
  intro l hl
  rcases lt_second.mp hl with ho|rfl
  · exact ((result P).tendsto l).congr (fun v ↦ (v.change_old i _ ho).symm)
  · rw [pts_first]
    change Tendsto (fun v : Ballot P ↦ (v.change i (a v)).primary i) P.u (𝓝 i.ξ)
    refine h.congr' ?_
    have hn := h.eventually (le_mem_nhds (show -1 < i.ξ by linarith only [i.nn]))
    filter_upwards [ha,hn] with v hv hs
    rw [Ballot.change_primary, Trial.pay, _root_.ite_eq_left hv, max_eq_left hs]

end Req

namespace Ballot

variable (v : Ballot P) {B : P.R} {b : P.Mark B}
  {p : Tilt (v.t.Cut B)} (k : v.t.Step b p)

/-- Ballot after conditioning: all cuts replaced by dots. -/
abbrev after : Ballot P where
  t := k.new
  sub j := k.dot (v.sub j)

theorem eval_le (c : Aim P X) :
    k.dot (v.eval c) ≤ (v.after k).eval c := by
  cases c with
  | old a => exact (k.dot_old a).le
  | direct i => exact le_rfl
  | left Y i => exact (k.dot_left Y (v.get i)).le
  | pull f i => exact k.dot_pull f (v.get i)

private theorem score_le (q : Tilt (Aim P X)) (a : k.new.Cut X) :
    ((q.via v.eval).via k.dot).score a ≤ (q.via (v.after k).eval).score a := by
  induction q with
  | nil => exact le_rfl
  | cons c q ih =>
    rw [Tilt.via_cons, Tilt.via_cons, Tilt.via_cons, Tilt.score_cons, Tilt.score_cons]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2.coe_nonneg) ih
    exact size_mono (inf_le_inf le_rfl (v.eval_le k c.1))

theorem pay_le (i : Req P X) :
    k.new.pay i.mark ((v.q i).via k.dot) i.price (k.dot (v.get i)) ≤
      (v.after k).primary i := by
  let a := k.dot (v.get i)
  change k.new.pay _ _ _ a ≤ k.new.pay i.mark ((v.after k).q i) i.price a
  rw [Trial.pay, Trial.pay]
  split
  · rename_i h
    rw [Trial.score, Trial.score, Degree.tilt_val _ _ h, Degree.tilt_val _ _ h]
    exact max_le_max (mul_le_mul_of_nonneg_left
      (sub_le_sub (add_le_add le_rfl (v.score_le k i.refs a)) le_rfl) k.new.wnn) le_rfl
  · exact le_rfl

theorem primary_bound (i : Req P X) (h : -1 < v.primary i) (d : v.t.Draw b p) :
    P.m B * v.primary i + v.t.bias p (v.get i) - (d.hi - d.lo) * d.peak (v.get i) ≤
      ∑ j, d.μ j * (v.after (d.step j)).primary i :=
  (d.mean_pay i.mark (v.q i) i.price h).trans (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (v.pay_le (d.step j) i) (d.nneg j))

theorem secondary_eq (i : Req P X) (d : v.t.Draw b p) :
    (∑ j, d.μ j * (v.after (d.step j)).secondary i) = P.m B * v.secondary i :=
  d.meanQ (v.get i)

end Ballot

namespace Mixture

variable {I : Type*} {u : Filter I} {J : I → Type*} [∀ i, Fintype (J i)]
    (p : Mixture u J) (v : ∀ i, J i → Ballot P)

structure Concentrated (k : Key P) : Prop where
  pri : p.Hits (fun i j ↦ (v i j).primary k.req) k.req.ξ
  sec : p.Hits (fun i j ↦ (v i j).secondary k.req) k.req.ρ

variable (err : p.Small (fun i j ↦ (v i j).t.err))
    (q : Req P X)
    (early : ∀ k < q.key, p.Concentrated v k)

include early

theorem hit {l} (h : l < first q.key) :
    p.Hits (fun i j ↦ (contest P).pts l (v i j)) ((result P).ξ l) := by
  obtain ⟨⟨k,b⟩,rfl⟩ := toLex.surjective l
  have hc := early k (lt_first.mp h)
  cases b
  · exact hc.pri
  · exact hc.sec

include err

theorem overshoot_primary :
    p.Small (fun i j ↦ max ((v i j).primary q - q.ξ) 0) := by
  have h := p.overshoot (result P) (first q.key) v err
    (fun _ ↦ p.hit v q early)
  rw [pts_first] at h
  exact h

theorem overshoot_secondary
    (h : p.Hits (fun i j ↦ (v i j).primary q) q.ξ) :
    p.Small (fun i j ↦ max ((v i j).secondary q - q.ρ) 0) := by
  have earlier (l) (hl : l < second q.key) :
      p.Hits (fun i j ↦ (contest P).pts l (v i j)) ((result P).ξ l) := by
    rcases lt_second.mp hl with ho|rfl
    · exact p.hit v q early ho
    · rw [pts_first]
      exact h
  have k := p.overshoot (result P) (second q.key) v err earlier
  rw [pts_second] at k
  exact k

/-- Even after reoptimization, positive excess tends to zero in mean. -/
theorem overshoot_call :
    p.Small (fun i j ↦ max ((v i j).call q - q.ξ) 0) := by
  have e (l) (hl : l < first q.key) :
      p.Hits (fun i j ↦ (contest P).pts l ((v i j).best q)) ((result P).ξ l) := by
    simp only [Ballot.best, Ballot.change_old _ _ _ hl]
    exact p.hit v q early hl
  have h := p.overshoot (result P) (first q.key) (fun i j ↦ (v i j).best q) err e
  simp only [pts_first, Ballot.primary_best] at h
  exact h

end Mixture

end Election
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
