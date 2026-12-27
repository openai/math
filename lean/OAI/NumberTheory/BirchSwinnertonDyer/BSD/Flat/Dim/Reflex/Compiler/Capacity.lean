module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler.Compiler

/-!
Capacity verification.

Round robin by profiles approximately balances each of these weights:
* task score (reserve + payload pages);
* low score (reserve + payload pages on low references only);
* demand per rail endpoint.

The first pays even after slot rounding; the second pays for marks in
slot pages, so (including spools) the relay lightness condition holds;
and the slack in external rail count allows relocating active pins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler

open Function Fintype Plate
open scoped Classical
set_option synthInstance.maxSize 8192

variable {p : Params}

/-- Score bit true: all; false: only low. -/
def includePort (b : Bool) (k : Kind p) := b || decide (k = some none)

def score (b : Bool) (f : Profile p) :=
  reserve p + ∑ i, if includePort b (f.2 i) then f.1.space i else 0

lemma score_true (f : Profile p) : score true f = reserve p + data f.1 := by
  simp [score,includePort,data]

lemma score_le (b) (f : Profile p) : score b f ≤ score true f := by
  rw [score_true]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ by split <;> omega) _

def demand (e : p.EndPt) (f : Profile p) := load f.2 (some (some e))

variable (p)

def taskLimit := (p.T * p.P) / (p.q * hpow p.n (15/100))
def trafficLimit := (p.T * p.P / 2^(p.s+5)) / p.q
def spools := card (Spool p) * p.w


def pinLimit (b : Bool) := if b then card p.StaticQ * p.w else p.T * spools p

/-- Round-robin error allowance. -/
def imbalance := p.T * (card (Profile p) * p.h^2)

/-- T times per-worker score allowance. -/
def total (b : Bool) :=
  taskLimit p * (reserve p + p.portCount) + pinLimit p b + imbalance p + trafficLimit p

structure Room : Prop extends Fields p where
  tiny : p.portCount ≤ p.h^2
  task : reserve p + p.portCount*p.wordMax ≤ p.h^2
  metadata : p.portCount*p.sbits ≤ reserve p
  parks : 2 * total p true ≤ p.T * allowance p
  rails : p.extCount + imbalance p ≤ p.T * card (RailLocal p)
  light : 4 * (p.T * spools p + total p false) ≤ p.T * (p.T * card (Panel p))
  gap : 4 * card (Option (Relay.Pair p)) ≤ card (Panel p)

variable {p}

lemma scope (d : Desc p) (h : data d ≤ p.h^2) :
    Scope d (select d) := by
  unfold select
  split
  next e => exact e.choose_spec
  next e =>
    apply False.elim ∘ e
    by_cases z : data d = 0
    · refine ⟨⟨0,by omega⟩,by rw [z]; omega,?_⟩
      simpa [capacity,z] using (show 1 ≤ reserve p from Nat.pow_pos (by decide))

    · have n : Nat.clog 2 (data d) ≤ 2*p.n := by
        rw [Nat.clog_le_iff_le_pow (by decide),mul_comm, pow_mul]; exact h
      refine ⟨⟨_,Nat.lt_succ_of_le n⟩,
        le_trans ((Nat.clog_le_iff_le_pow (by decide)).mp le_rfl) (le_max_right ..),
        max_le (by omega) ?_⟩
      apply le_trans _ (Nat.le_add_left ..)
      change 2^Nat.clog 2 (data d) ≤ _
      cases t : Nat.clog 2 (data d) with
      | zero => simp; omega
      | succ n =>
        have : 2^n < data d := by
          by_contra! g
          have := (Nat.clog_le_iff_le_pow (by decide)).mpr g
          omega
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ this.le

def charge (b : Bool) (j : p.StaticQ) : ℕ := if b ∨ rail j = none then p.w else 0

lemma charge_all (p : Params) (b) : (∑ j : p.StaticQ, charge b j) = pinLimit p b := by
  cases b
  case true => simp [pinLimit,charge]
  rw [← (jackEqv p).sum_comp,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type (α₁ := p.EndPt × RailLocal p)]
  have r (u : p.Worker) (j) : rail (jackPin u (.inl j)) = some j.1 := rfl
  have s (u : p.Worker) (j : Spool p) : rail (jackPin u (.inr j)) = none := by cases j <;> rfl
  simp [charge,jackEqv,s,r,pinLimit,spools]

variable {A V : Type} [Fintype A] {m : BoardPlate p A V}

lemma tasks_le (ok : m.Valid) : card A ≤ taskLimit p := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (q_pos p) (Nat.pow_pos (by decide)))).mpr
  rw [← mul_assoc]
  exact ok.tasks

lemma traffic_le (ok : m.Valid) : (∑ a, ∑ i, m.traffic a i / p.q) ≤ trafficLimit p := by
  rw [trafficLimit,Nat.le_div_iff_mul_le (q_pos p),
    Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),mul_comm]
  apply le_trans _ ok.traffic
  apply Nat.mul_le_mul_left
  simp_rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Nat.div_mul_le_self ..

variable (R : Room p) (ok : m.Valid) (y : p.Assign)
include R ok

lemma small_score (b a) : score b (profile m y a) ≤ p.h^2 := by
  apply (score_le b (profile m y a)).trans
  rw [score_true]
  apply le_trans _ R.task
  apply Nat.add_le_add_left
  have sp (i) : (desc m a).space i ≤ p.wordMax := by
    rw [Desc.space,R.width_eq ok,pages,ceilDiv_le_iff_le_mul (q_pos p)]
    exact R.wide ok _
  change (∑ i, (desc m a).space i) ≤ _
  simpa [Params.Port] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ sp i)

lemma port_bound (b a i) :
    (if includePort b (kind y (m.ref a i)) then (desc m a).space i else 0) ≤
      1 + m.traffic a i / p.q + (pin (m.ref a i)).elim 0 (charge b) := by
  split
  next h =>

    rw [Desc.space,R.width_eq ok]
    unfold Plate.traffic
    rcases e : m.ref a i with _ | (v|j)
    · simp [width,pages_zero]
    · simp only [width,pin,Option.elim_none,add_zero]
      rw [pages,ceilDiv_le_iff_le_mul (q_pos p),mul_comm,add_mul,one_mul,add_comm]
      exact (Nat.lt_div_mul_add (q_pos p)).le
    · have bill : b = true ∨ rail j = none := by
        rw [e] at h
        cases k : label y j none <;> simp [includePort,kind,live,k,high] at h
        · exact .inl h
        · exact h
      simp [width,pages_Q,pin,charge,bill]
  · exact Nat.zero_le _

/-- Localized weight. -/
def here (m : BoardPlate p A V) (y : p.Assign) (w : Profile p → ℕ)
    (u : p.Worker) (a : A) : ℕ :=
  if home m y a = u then w (profile m y a) else 0

omit R ok in
lemma balance (w : Profile p → ℕ) (b : ∀ a, w (profile m y a) ≤ p.h^2) (u) :
    p.T * (∑ a, here m y w u a) ≤ (∑ a, w (profile m y a)) + imbalance p := by
  let z f := min (w f) (p.h^2)
  have bound : (∑ f, z f) ≤ card (Profile p) * p.h^2 := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      fun f _ ↦ show z f ≤ p.h^2 from min_le_right ..)
  have hz (a) : z (profile m y a) = w (profile m y a) := min_eq_left (b a)
  have := rota_bound (Relay.tpos p) (profile m y) z u
  simp_rw [hz] at this
  exact this.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)

lemma score_bound (b u) :
    p.T * (∑ a, here m y (score b) u a) ≤ total p b := by
  apply (balance y _ (small_score R ok y b) u).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ port_bound R ok y b a i
  simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,
    Params.Port,card_fin,smul_eq_mul,mul_one] at hs
  have pn := (sum_pin_le ok (charge b)).trans_eq (charge_all p b)

  have a := Nat.mul_le_mul_right p.portCount (tasks_le ok)
  have t := Nat.mul_le_mul_right (reserve p) (tasks_le ok)
  have q := traffic_le ok
  simp only [score,profile, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [total,mul_add]
  exact (Nat.add_le_add_right (Nat.add_le_add t (hs.trans
    (Nat.add_le_add (Nat.add_le_add a q) pn))) (imbalance p)).trans_eq (by ac_rfl)

lemma bound_scope (a : A) : Scope (desc m a) (select (desc m a)) :=
  scope _ (by
    have := small_score R ok (fun _ ↦ false) true a
    rw [score_true] at this
    exact le_trans (Nat.le_add_left ..) this)

lemma park : Alloc.Fits (desire m y) region := by
  rintro ⟨u,l⟩
  let n := allowance p / capacity p l
  have space : n ≤ load region (u,l) := by
    rw [load_card]
    let e : Fin n → {s // region s = (u,l)} := fun i ↦ ⟨(u,⟨l,i⟩),rfl⟩
    have inj : Injective e := fun i j h ↦
      Fin.ext (congrArg (fun x ↦ x.1.2.2.val) h)
    simpa using card_le_of_injective _ inj
  have pos : 0 < capacity p l :=
    lt_of_lt_of_le (Nat.pow_pos (by decide)) (le_max_right ..)
  apply le_trans _ space
  apply (Nat.le_div_iff_mul_le pos).mpr
  have each (a : A) :
      (if desire m y a = some (u,l) then 1 else 0) * capacity p l ≤
        2 * here m y (score true) u a := by
    split
    next h =>
      simp only [desire, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      rw [one_mul,here,_root_.ite_eq_left rfl,score_true]
      apply (bound_scope R ok a).2.trans
      change _ ≤ 2 * (reserve p + data (desc m a))
      omega
    · simp
  calc
    _ ≤ 2 * (∑ a, here m y (score true) u a) := by
      rw [load_sum,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ ↦ each _

    _ ≤ _ := by
      apply Nat.le_of_mul_le_mul_left _ (Relay.tpos p)
      rw [mul_left_comm]
      exact (Nat.mul_le_mul_left _ (score_bound R ok y true u)).trans R.parks

lemma feasible : Feasible (layout m y) := by
  rintro ⟨u,l,i⟩
  rw [layout]
  cases e : install m y (u,⟨l,i⟩) with
  | none => exact Desc.idle_valid _
  | some a =>
    have h := installed e
    simp only [region, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact (bound_scope R ok a).1

omit R in
lemma demand_total (e) :
    (∑ a, demand e (profile m y a)) ≤ p.extCount := by
  apply le_trans _ ((sum_pin_le ok (active y e)).trans (sum_active y e))
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [demand,profile,load_sum]
  apply Finset.sum_le_sum
  intro i _
  change (if kind y (m.ref a i) = some (some e) then _ else _) ≤ _
  rcases m.ref a i with _|(_|j)
  · simp [kind,live]
  · simp [kind,live,high]
  · cases f : label y j none <;> simp [kind,live,high,f,pin,active]

lemma send : Alloc.Fits (request m y) group := by
  rintro ⟨e,u⟩
  have room : card (RailLocal p) ≤ load group (e,u) := by
    rw [load_card]
    exact card_le_of_injective (fun j ↦ ⟨(e,u,j),rfl⟩)
      (fun _ _ h ↦ congrArg (fun x ↦ x.1.2.2) h)
  have ht (f : Profile p) : demand e f ≤ p.h^2 :=
    (load_le ..).trans (by simpa [Params.Port] using R.tiny)
  have count : (∑ a, here m y (demand e) u a) = load (request m y) (some (e,u)) := by
    rw [load_sum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [here,demand,load_sum,Finset.ite_sum_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [request]
    change (if home m y a = u then (if kind y (m.ref a i) = some (some e) then (1 : ℕ) else 0) else 0) =
      (if (kind y (m.ref a i)).join.map (fun d ↦ (d,home m y a)) = some (e,u) then 1 else 0)
    rcases kind y (m.ref a i) with _|(_|f)
    · simp
    · simp
    · by_cases h : home m y a = u <;> simp [h]
  apply le_trans _ room
  rw [← count]
  apply Nat.le_of_mul_le_mul_left _ (Relay.tpos p)
  exact (balance y _ (fun _ ↦ ht _) _).trans
    ((Nat.add_le_add_right (demand_total ok y e) _).trans R.rails)


omit R ok in
lemma located {I} [Fintype I] [LinearOrder I] (f : I → ℕ) (b : I → Bool) (n : ℕ) :
    (∑ j : Fin n, ((locate f j).any b).toNat) ≤ ∑ i, if b i then f i else 0 := by
  let α := Σ i, Fin (f i)
  let x (j : Fin n) : Option α := (locate f j).bind fun i ↦
    if l : j.val - start f i < f i then some ⟨i,⟨_,l⟩⟩ else none
  have back (j) (k : α) (e : x j = some k) :
      start f k.1 + k.2 = j.val := by
    obtain ⟨i,t,g⟩ := Option.bind_eq_some_iff.mp e
    have h := (locate_some ..).mp t
    split at g
    · cases g; dsimp; omega
    · cases g
  have e := sum_le_partial x
    (fun h h' ↦ Fin.ext ((back _ _ h).symm.trans (back _ _ h'))) (fun k ↦ (b k.1).toNat)
  calc
    _ ≤ ∑ k : α, (b k.1).toNat := by
      apply le_trans _ e
      refine Finset.sum_le_sum fun j _ ↦ ?_
      unfold x
      cases t : locate f j
      · exact le_rfl
      · rename_i i
        have h := (locate_some ..).mp t
        rw [Option.bind_some,_root_.dite_eq_left (by omega)]
        exact le_rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ by cases h : b i <;> simp [h]


omit ok in
lemma slot_marks (m : BoardPlate p A V) (y : p.Assign) (u : p.Worker) (s : Slot p) :
    (∑ j : Page p (cap p s), (key m y (u,.inr ⟨s,j⟩)).isSome.toNat) ≤
    (install m y (u,s)).elim 0 (here m y (score false) u) := by
  cases e : install m y (u,s) with
  | none =>
    have z j : key m y (u,.inr ⟨s,j⟩) = none := by
      rw [key,name]
      cases entry (layout m y (u,s)) j <;> simp [mark,refAt,e,live]
    simp [z]
  | some a =>
    have h : home m y a = u := congrArg Prod.fst (installed e)
    rw [Option.elim_some,here,_root_.ite_eq_left h,score,Fintype.sum_sum_type]
    apply Nat.add_le_add
    · apply le_trans _ R.metadata
      calc
        _ ≤ ∑ _ : p.Port × MetaBit p, (1:ℕ) := Finset.sum_le_sum fun _ _ ↦ Bool.toNat_le _
        _ = _ := by simp [Params.Port,MetaBit]
    · apply le_trans _ (located _ _ (cap p s))
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change _ ≤ ((locate (desc m a).space j).any
        (fun i ↦ includePort false (kind y (m.ref a i)))).toNat
      rw [key,name,entry,entryData,layout,e,Option.elim_some]
      cases locate (desc m a).space j with
      | none => exact Nat.zero_le _
      | some i =>
        simp only [Option.map_some,Option.bind_some,Option.any_some,refAt,e,kind]
        cases live y (m.ref a i) with
        | none => exact Nat.zero_le _
        | some t =>
          cases f : high t <;> simp [mark,f,includePort]

omit ok in
lemma marks (m : BoardPlate p A V) (y : p.Assign) (u : p.Worker) :
    Relay.amount (key m y) u ≤ spools p + ∑ a, here m y (score false) u a := by
  rw [Relay.amount,Fintype.sum_sum_type]
  apply Nat.add_le_add
  · rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
    have z j w : key m y (u,.inl (.inl j,w)) = none := by
      rcases j with ⟨e,s⟩
      rw [key,name,source]
      cases h : feeder m y (e,u,s) with
      | none => rfl
      | some k => simp [mark, high, (feeder_spec h).1]
    simp only [z,Option.isSome_none,Bool.toNat_false,Finset.sum_const_zero,zero_add]
    calc
      _ ≤ ∑ _ : Spool p, ∑ _ : WordPage p, (1:ℕ) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Bool.toNat_le _
      _ = _ := by simp [spools,WordPage]
  · rw [Fintype.sum_sigma]
    exact (Finset.sum_le_sum fun s _ ↦ slot_marks R m y u s).trans
      (sum_le_partial _ (fun a b ↦ congrArg Prod.snd (Alloc.get_unique _ _ a b)) _)

lemma sound : Sound m y := by
  refine ⟨park R ok y, send R ok y, feasible R ok y, ⟨fun u ↦ ?_, R.gap⟩⟩
  apply (Nat.mul_le_mul_left 4 (marks R m y u)).trans
  apply Nat.le_of_mul_le_mul_left _ (Relay.tpos p)
  rw [mul_left_comm,mul_add]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left (score_bound R ok y false u) _)).trans R.light

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler
