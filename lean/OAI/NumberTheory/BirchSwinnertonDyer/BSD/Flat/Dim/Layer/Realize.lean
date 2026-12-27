module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Ask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Algebra

/-!
## Realizing hardware from oracle programs

Sign and report arithmetic. Tape data types.
Criterion that reduces short tape device hardware
to an oracle program; see `Kit.realize`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
namespace BSD.Flat.Dim.Layer
noncomputable section

abbrev SignalSign := Bool × Bool

def signBits (x : ℚ) : SignalSign := (decide (x ≠ 0), decide (x < 0))

def signalValue (s : SignalSign) : ℚ := if s.1 then if s.2 then -1 else 1 else 0

theorem signalValue_dig (s : SignalSign) : Dig (signalValue s) := by
  unfold signalValue; split_ifs <;> simp

theorem signalValue_bits {x : ℚ} (h : Dig x) : signalValue (signBits x) = x := by
  rcases h with rfl|rfl|rfl <;> decide

private theorem signBits_mul (x y : ℚ) :
    signBits (x*y) =
      let a := signBits x
      let b := signBits y
      let nz := a.1 && b.1
      (nz, nz && (a.2 ^^ b.2)) := by
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr
  · simp [signBits]
  · simp [signBits,mul_neg_iff]
    grind

theorem thin_sign : Thin 2 SignalSign := Thin.bool.prod Thin.bool

variable {Ω I : Type} {Γ : Info Ω} {c d : ℕ}

namespace Pay

theorem mulSign {x y : Ω → ℚ}
    (hx : Pay Γ c (fun ω ↦ signBits (x ω)))
    (hy : Pay Γ d (fun ω ↦ signBits (y ω))) :
    Pay Γ (c+d+3) (fun ω ↦ signBits (x ω * y ω)) := by
  apply start
  buy h := hx
  buy k := hy
  buy nz := h.fst.and k.fst
  refine .finish ((nz.pair (nz.and (h.snd.binary k.snd xor))).congr ?_) ?_
  · intro ω; rw [signBits_mul]
  · omega

theorem prodSign [Fintype I] {x : Ω → I → ℚ}
    (h : Pay Γ c (fun ω i ↦ signBits (x ω i))) :
    Pay Γ (c+3*Fintype.card I) (fun ω ↦ signBits (∏ i, x ω i)) := by
  classical
  apply start
  buy k := h
  have go (s : Finset I) : Pay Γ (3*s.card) (fun ω ↦ signBits (∏ i ∈ s, x ω i)) := by
    induction s using Finset.induction with
    | empty => simpa using (const (Γ := Γ) (signBits 1))
    | @insert i s hi ih =>
      simpa [hi,mul_add] using (k.app i).mulSign ih
  exact .finish (go Finset.univ) (by simp)

end Pay

variable {C : Type} {n : ℕ}

theorem fits_stamp [Fintype C] {x : Ω → Stamp C}
    (w : ∀ ω i, x ω i < 2^n) : Fits ((Fintype.card C+2)*n) x :=
  (fitsArr _ (fun i ↦ Fits.nat (fun ω ↦ w ω i))).mono (by simp)

namespace Pay

/-- Parallel sums across report coordinates. -/
theorem sumStamp [Fintype I] [Fintype C] {x : Ω → I → Stamp C}
    (h : Pay Γ c x) (b : ℕ) (w : ∀ ω j, ∑ i, x ω i j < 2^b) :
    Pay Γ (c + (Fintype.card C+2)*(64*(b+1)*Fintype.card I))
      (fun ω ↦ ∑ i, x ω i) := by
  apply start
  buy k := h
  refine .finish ((pi fun j ↦
    (.all (fun i ↦ (k.app i).app j) : Pay ..).sum b (fun ω ↦ w ω j)).congr ?_) ?_
  · intro ω; funext j; rw [Finset.sum_apply]
  · simp

theorem zip {x y : Ω → Stamp C} (hx : Pay Γ c x) (hy : Pay Γ d y)
    (b : ℕ) (wx : ∀ ω i, x ω i < 2^b) (wy : ∀ ω i, y ω i < 2^b) :
    Pay Γ (c+d+2*(64*(b+1))) (fun ω ↦ Stamp.zip (x ω) (y ω)) := by
  apply start
  buy h := hx
  buy k := hy
  buy sums := pi fun i : Bool ↦
    (h.app (.inr i)).add (k.app (.inr i)) b (fun _ ↦ wx ..) (fun _ ↦ wy ..)
  refine .finish (.all ?_) ?_
  · rintro (⟨_|_,i⟩|i)
    · exact h.app (.inl i)
    · exact k.app (.inl i)
    · exact sums.app i
  · simp [add_assoc]

end Pay

variable {limit : ℕ}

namespace Report

theorem enabled_le (r : Report limit) : r.enabled ≤ limit := Nat.le_of_lt_succ r.1.isLt

theorem wired_enabled : Wired (enabled (limit := limit)) :=
  (Wired.comap Fin.val Fin.val_injective).comp Wired.id.fst

theorem wired_stamp : Wired (stamp (limit := limit)) := by
  apply Wired.pi
  have w : Wired (Fin.val (n := limit+1)) := Wired.comap _ Fin.val_injective
  rintro (i|(_|_))
  · exact w.comp (Wired.id.snd.snd.snd.app i)
  · exact w.comp Wired.id.snd.fst
  · exact w.comp Wired.id.snd.snd.fst

abbrev Tail (limit : ℕ) :=
  Fin (limit+1) × Fin (limit+1) × (Four → Fin (limit+1))

theorem tail_full (h : limit+1 = 2^n) : Full (Tail limit) := by
  unfold Tail; rw [h]
  exact (Full.fin n).prod ((Full.fin n).prod (Full.fin n).arr)

theorem tail_thin (h : limit+1 ≤ 2^n) : Thin (6*n) (Tail limit) := by
  have w := Thin.fin h
  refine (w.prod (w.prod (thinArr Four w))).mono ?_
  simp [Four]; omega

theorem thin (h : limit+1 ≤ 2^n) : Thin (7*n) (Report limit) :=
  ((Thin.fin h).prod (tail_thin h)).mono (by omega)

end Report

namespace Pay

theorem ofStamp {x : Ω → Report limit}
    (h : Pay Γ c (fun ω ↦ (x ω).stamp)) :
    Pay Γ c (fun ω ↦ (x ω).2) := by
  apply start
  buy k := h
  refine .finish (.both ?_ (.both ?_ (.all ?_))) (by simp)
  · exact fin.mpr (k.app (.inr false))
  · exact fin.mpr (k.app (.inr true))
  · exact fun i ↦ fin.mpr (k.app (.inl i))

/-- Aggregate reports by adding coordinatewise.
For easy hardware at the whole-box scale. -/
theorem aggregate [Fintype I] {m : ℕ} {v : Ω → I → Report limit}
    (h : Pay Γ c v) (bound : Fintype.card I * limit ≤ m) (b : ℕ) (w : m < 2^b) :
    Pay Γ (c + 7*(64*(b+1)*Fintype.card I))
      (fun ω ↦ Report.aggregate bound (v ω)) := by
  apply start
  buy k := h
  let r ω := Report.aggregate bound (v ω)
  buy e := (all fun i ↦ (k.app i).map Report.wired_enabled).sum b
    (fun ω ↦ (r ω).enabled_le.trans_lt w)
  have ks := (all fun i ↦ (k.app i).map Report.wired_stamp).sumStamp b (fun ω j ↦ by
    rw [← Finset.sum_apply, ← Report.aggregate_stamp bound]
    exact ((r ω).stamp_le j).trans_lt w)
  buy stamp := (ks.congr fun ω ↦ (Report.aggregate_stamp bound (v ω)).symm).ofStamp
  refine .finish (.both (fin.mpr e) stamp) ?_
  simp [Four]
  omega

end Pay

/-! Tape widths etc. -/

variable (g v k : ℕ)

theorem thin_tag : Thin ((g+v+v)*2^g) (TagTape g v) := by
  have t := thinArr (Fin (2^g)) (Thin.bitVec v)
  have w : Thin g (Fin (2^g)) := Thin.fin le_rfl
  refine ((thinArr (Fin (2^g)) w).prod (t.prod t)).mono ?_
  simp [mul_add, mul_comm _ (2^g), add_assoc]

theorem thin_flag : Thin (1+(g+v+v)*2^g) (FlagTape g v) :=
  Thin.bool.prod (thin_tag g v)

theorem full_tag : Full (TagTape g v) :=
  (Full.fin g).arr.prod ((Full.bitVec v).arr.prod (Full.bitVec v).arr)

theorem full_flag : Full (FlagTape g v) :=
  Full.bool.prod (full_tag g v)

theorem thin_rail (Cat : Type) [Fintype Cat] : Thin (2*k*Fintype.card Cat) (Rail k Cat) := by
  refine (thinArr (Fin k) (thinArr Bool (thinBits Cat))).mono ?_
  simp only [Fintype.card_fin, Fintype.card_bool, mul_comm 2 k, mul_assoc]
  exact le_rfl

theorem full_rail (Cat : Type) : Full (Rail k Cat) :=
  Full.bool.arr.arr.arr

variable {g v}

theorem enabled_le [Fintype I] (t : I → FlagTape g v) :
    FlagTape.enabled t ≤ Fintype.card I := by
  unfold FlagTape.enabled
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    show (t i).1.toNat ≤ 1 from by cases (t i).1 <;> decide)

theorem Pay.enabled [Fintype I] {t : Ω → I → FlagTape g v} (h : Pay Γ c t)
    (b : ℕ) (w : Fintype.card I < 2^b) :
    Pay Γ (c+64*(b+1)*Fintype.card I) (fun ω ↦ FlagTape.enabled (t ω)) :=
  (h.map (u := fun x i ↦ (x i).1.toNat) (.pi fun i ↦ wiredToNat.comp (Wired.id.app i).fst)).sum b
    (fun ω ↦ (enabled_le (t ω)).trans_lt w)

theorem tape_wt [Fintype I] (t : I → FlagTape g v) :
    ∏ i, (t i).wt = if ∀ i, (t i).Valid then 1 else 0 := by
  simp [FlagTape.wt, Finset.prod_ite_zero]

end
end BSD.Flat.Dim.Layer

end

namespace BSD.Flat.Dim.Layer
open Fintype (card)
noncomputable section

/-!
### Verified hardware
-/

variable {Ω I : Type}

/-- Completion on the open keys: genuine keys pass,
and passing keys which have genuine inputs and valid tapes
are genuine. -/
private theorem complete
    {X Y : Type} [Fintype X] [View X] [Fintype Y] [View Y]
    [Fintype I] [DecidableEq I] {g v c d : ℕ}
    (x : Ω → X) (y : Ω → Y) (t : I → Ω → FlagTape g v)
    (full : Full X) (out : Full Y)
    (h : Pay ((Info.at x).tag t) c (fun ω ↦ (y ω, fun i ↦ t i ω)))
    (bound : card (X × Y × (I → FlagTape g v)) ≤ 2^d) :
    ∃ ok : (X × Y × (I → FlagTape g v)) → Bool,
      Easy (max c d) (fun k ↦ if ok k then 1 else 0) ∧
      (∀ ω, ok (x ω, y ω, fun i ↦ t i ω)) ∧
      ∀ k ω, ok k → (∀ i, (k.2.2 i).Valid) → k.1 = x ω →
        k = (x ω, y ω, fun i ↦ t i ω) := by
  let key ω := (x ω, y ω, fun i ↦ t i ω)
  -- Agreement on key implies agreement in context.
  have ext (f g : Fake Ω) (r : f.Same g key) :
      ((Info.at x).tag t).agr f g :=
    ⟨r.map Wired.id.fst, fun i ↦ .inl ((r.map Wired.id.snd.snd).app i)⟩
  have w : Checks c
      (fun f g ↦ ((Info.at x).tag t).agr f g → f.Same g key)
      (fun f g ↦ f.Same g key) :=
    h.checks.weaken fun f g k ↦
      ⟨fun a ↦ (f.same_prod ..).mpr ⟨a.1,k a⟩, ext f g⟩
  obtain ⟨ok,rep,easy,actual,sees,_,p⟩ := w.complete
    (fun f _ ↦ (full.prod (out.prod (full_flag g v).arr)).sees f key) bound
  refine ⟨ok,easy,actual,fun k ω hk valid root ↦ ?_⟩
  let l := (⟨k,hk⟩ : {k // ok k})
  apply (sees l).unique
  apply p l ω
  constructor
  · change (rep l).Sees x (x ω)
    rw [← root]
    exact (sees l).map Wired.id.fst
  · exact fun i ↦ .inr ⟨_,ω,((sees l).map Wired.id.snd.snd).app i,valid i,rfl⟩

variable {s : Kit} {Cat : Type}
variable [Fintype Ω] [Fintype Cat] [DecidableEq Cat]

set_option synthInstance.maxSize 4096

/-- Given a completed key set, expose pins and hide internal signals. -/
private theorem project
    (cats : card Cat = s.cats)
    (rootPins : Ω → s.Pins Cat) (report : Ω → Report s.limit) (val : Ω → ℚ)
    (closed : Report s.limit → s.Pins Cat → ℚ)
    (closed_sum : ∀ r p, closed r p =
      ∑ ω, if report ω = r ∧ rootPins ω = p then val ω else 0)
    (cheap : ∀ r, Cheap (s.fmt Cat) (s.price r) (closed r))
    (accurate : Accurate s.D s.A s.V (s.B^1001)
      s.toBase.target (fun p ↦ Report.poly (fun r ↦ closed r p)))
    {K : Type} [View K] [Fintype K] [Fintype I] [DecidableEq I]
    (key : Ω → K) (ok : K → Bool) (sgn : K → SignalSign)
    (out : K → s.Pins Cat × Report s.limit × (I → s.Child))
    (physical : card I ≤ s.B^80)
    (small : card K ≤ 2^(s.B^80*s.R))
    {c d : ℕ} (cost : c+1+d ≤ s.n^800*s.R)
    (easy : Easy c (fun k ↦ if ok k then 1 else 0))
    (SG : Wired sgn)
    (runs : Runs d out)
    (enabled : ∀ k, FlagTape.enabled (out k).2.2 = (out k).2.1.enabled)
    (inj : Function.Injective key)
    (actual : ∀ ω, ok (key ω) ∧ signalValue (sgn (key ω)) = val ω ∧
      (out (key ω)).1 = rootPins ω ∧ (out (key ω)).2.1 = report ω ∧
      ∀ i, ((out (key ω)).2.2 i).Valid)
    (sound : ∀ k, ok k → (∀ i, ((out k).2.2 i).Valid) → k ∈ Set.range key) :
    Nonempty (Short s.toBase) := by
  let w (k : K) := if ok k then signalValue (sgn k) else 0
  let core (x) := ∑ k, if out k = x then w k else 0
  refine ⟨{
    limit := s.limit
    limit_le := s.limit_le
    Cat := Cat
    cat_card := cats
    Slot := I
    physical := physical
    core := core
    closed := closed
    easy := ?_
    mag := ?_
    enabled := ?_
    closed_eq := ?_
    cheap := cheap
    accurate := accurate }⟩
  · have ew : Easy (c+1) w := by
      convert (easy.filter_eq SG.fst (.const true)).mulSign SG.snd using 1
      funext k
      unfold w signalValue
      split_ifs <;> simp
    exact (ew.map_runs runs).mono cost
  · intro x
    have b (k) : Dig (if out k = x then w k else 0) := by
      unfold w
      split_ifs <;> simp [signalValue_dig]
    simpa only [zero_add] using PowBd.sum small (fun k ↦ (b k).powBd)
  · intro p r y h
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases e : out k = (p,r,y)
    · simpa [e] using enabled k
    · simp [e] at hk
  · intro r p
    rw [closed_sum]
    simp only [core, tape_wt, Finset.sum_mul]
    rw [Finset.sum_comm]
    have collapse (k) (z) :
        (∑ y, (if out k = (p,r,y) then z else 0) *
          if ∀ i, (y i).Valid then 1 else (0 : ℚ)) =
        if (out k).2.1 = r ∧ (out k).1 = p ∧ (∀ i, ((out k).2.2 i).Valid) then z else 0 := by
      rcases out k with ⟨p',r',y⟩
      rw [Fintype.sum_eq_single y (by intro z hz; simp [Ne.symm hz])]
      by_cases hp : p'=p <;> by_cases hr : r'=r <;> simp [hp,hr]
    simp_rw [collapse]
    refine Fintype.sum_of_injective key inj _ _ ?_ ?_
    · intro k nk
      unfold w
      split_ifs with h e
      · exact (nk (sound k e h.2.2)).elim
      · rfl
      · rfl
    · intro ω
      obtain ⟨o,x,p',r',v⟩ := actual ω
      simp [w,p',r',o,x,v]

/-- Criterion for short hardware.

The root consists of pins and additional free data; actual plays
correspond exactly to roots with bijective address.
We use one extra (anchor) tape, ensuring that even on passing keys of
the completed program, validity implies bijective address, hence the key
must be actual.
-/
public theorem Kit.realize
    (cats : card Cat = s.cats)
    {X : Type} [View X] [Fintype X]
    (full : Full X) (small : Thin (s.B^50*s.R) X)
    (root : Ω → s.Pins Cat × X)
    (inj : Function.Injective root)
    (image : ∀ x, x ∈ Set.range root ↔ Function.Bijective x.1.1.addr)
    (report : Ω → Report s.limit) (val : Ω → ℚ) (digit : ∀ ω, Dig (val ω))
    (closed : Report s.limit → s.Pins Cat → ℚ)
    (closed_sum : ∀ r p, closed r p =
      ∑ ω, if report ω = r ∧ (root ω).1 = p then val ω else 0)
    (cheap : ∀ r, Cheap (s.fmt Cat) (s.price r) (closed r))
    (accurate : Accurate s.D s.A s.V (s.B^1001)
      s.toBase.target (fun p ↦ Report.poly (fun r ↦ closed r p)))
    (bill : Ω → ℕ) (billed : ∀ ω, (report ω).enabled = bill ω + 1)
    (program : Ask s.g s.v (.at root) (s.n^700*s.R) (s.B^40) bill
      (fun ω ↦ (signBits (val ω), (report ω).2))) :
    Nonempty (Short s.toBase) := by
  obtain ⟨J,fj,t,physical,valid,count,pay⟩ := program.cert
  let : DecidableEq J := Classical.typeDecidableEq J
  let K := (s.Pins Cat × X) × (SignalSign × Report.Tail s.limit) × (J → s.Child)
  let y ω := (signBits (val ω), (report ω).2)
  let key (ω) : K := (root ω, y ω, fun i ↦ t i ω)
  have cap : card K ≤ 2^(s.B^80*s.R) := by
    apply card_thin
    have yp := thin_sign.prod (Report.tail_thin s.limit_add_one.le)
    exact ((((thin_tag _ _).prod (thin_rail _ _)).prod small).prod
      (yp.prod (thinArr J (thin_flag _ _)))).mono (by kit_bounds s [cats,physical,s.q_le])
  obtain ⟨ok,easy,accept,sound⟩ := complete root y t
    (((full_tag _ _).prod (full_rail _ _)).prod full)
    ((Full.bool.prod Full.bool).prod (Report.tail_full s.limit_add_one))
    pay cap
  -- Expose pins and tag tapes, including the anchor.
  -- Compute the reported enabled count from exposed tape flags.
  have slots : card (Option J) ≤ s.B^80 := by
    rw [Fintype.card_option]; kit_bounds s [physical]
  have low : card (Option J) < s.limit+1 :=
    Nat.lt_succ_of_le (by kit_bounds s [slots,s.limit_ge])
  let tags (k : K) : Option J → s.Child
    | none => (true, k.1.1.1.addr, fun _ ↦ 0, fun _ ↦ 0)
    | some j => k.2.2 j
  let count' (k) : Fin (s.limit+1) :=
    ⟨FlagTape.enabled (tags k), (enabled_le _).trans_lt low⟩
  let out (k : K) : s.Pins Cat × Report s.limit × (Option J → s.Child) :=
    (k.1.1,(count' k, k.2.1.2),tags k)
  have runs : Runs (s.n^2*s.R) out := by
    have i := Pay.input (id : K → K)
    have tags_pay : Pay (.at id) 0 tags := by
      refine .all ?_
      rintro (_|j)
      · exact .both (.const _) (.both i.fst.fst.fst.fst (.const _))
      · exact i.snd.snd.app j
    apply Stable.reads
    apply Pay.stable
    apply Pay.start
    buy cnt := tags_pay.enabled s.q (by rw [← s.limit_add_one]; exact low)
    refine .finish (.both i.fst.fst (.both (.both (Pay.fin.mpr cnt) i.snd.fst.snd) tags_pay)) ?_
    kit_bounds s [slots,s.q_le]
  refine project cats _ report val closed closed_sum cheap accurate
    key ok (fun k ↦ k.2.1.1) out slots cap ?_ easy Wired.id.snd.fst.fst runs
    (fun _ ↦ rfl) (fun _ _ h ↦ inj (congrArg Prod.fst h)) ?_ ?_
  · kit_bounds s
  · intro ω
    refine ⟨accept ω,signalValue_bits (digit _),rfl,Prod.ext (Fin.ext ?_) rfl,?_⟩
    · change FlagTape.enabled (tags (key ω)) = (report ω).enabled
      rw [billed,FlagTape.enabled,Fintype.sum_option,add_comm,← count]
      rfl
    · rintro (_|i)
      · exact fun _ ↦ ⟨(image _).mp ⟨ω,rfl⟩,fun _ ↦ rfl⟩
      · exact valid i ω
  · intro k a h
    obtain ⟨ω,e⟩ := (image k.1).mpr (h none rfl).1
    exact ⟨ω,(sound k ω a (fun i ↦ h (some i)) e.symm).symm⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
