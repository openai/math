module
public import OAI.NumberTheory.BSD.C02.Contact.Mix
public import OAI.NumberTheory.BSD.C02.Contact.Spec
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Framed comparison tensors and the gate tests

A frame in a comparison tensor singles out the product of two bare
wires as a subsection at score zero. The row chart indexes this product;
columns outside this subsection get the slope 1 for the lowering path,
those in the subsection slope 0.

With suitable row indexing we can swap a size D part of one wire with
the other wire. Thus we can use the crossed-wire lower bound.

We also set up the tests themselves: start from a bare wire plus padding
and use a switch to include the gate-transformed copy. The lowering
path admits a decaying exponential upper bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism BSD.Sep Real
open scoped Classical

variable {A B D : Slot} {R : Room}

lemma bit_equiv (e : A ≃ B) (i j : A) :
    bit B (e i) (e j) = bit A i j := by simp [bit]

structure Comb (A D : Slot) where
  k : Slot
  e : k × D ≃ A

namespace Comb

def std (k D : Slot) : Comb (k*D) D := ⟨k, .refl _⟩

def bare (u : Comb A D) : Card A D where
  C := u.k
  coef := Matrix.of fun i j => bit A i.1 (u.e (j,i.2))
  score _ := 0

lemma regular (u : Comb A D) : Regular u.bare := by
  unfold Regular
  have h := (stock_strand A 0).spans
  refine top_unique (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨(i : A), rfl⟩
  obtain ⟨j,rfl⟩ := u.e.surjective i
  exact ⟨j,rfl⟩

def ticket (R : Room) (u : Comb A D) : Ticket R A :=
  issue R u.bare u.regular

lemma parts (R : Room) (u : Comb A D) :
    (u.ticket R).reix u.e.symm =
      (Ticket.wire u.k R.center).tensor (Ticket.wire D R.edge) := by
  apply Ticket.ext
  rw [ticket, issue, Ticket.reix_of, Ticket.wire, Ticket.wire, Ticket.tensor_of,
    Ticket.of_tone, Ticket.of_tone]
  exact Bell.eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl)
    (fun _ => (zero_add 0).symm)
    (fun i => funext fun j => (bit_equiv (A := u.k * D) u.e j i).trans (bit_prod ..))

lemma std_ticket (R : Room) (k D : Slot) :
    (std k D).ticket R = (Ticket.wire k R.center).tensor (Ticket.wire D R.edge) := by
  rw [← Ticket.reix_refl ((std k D).ticket R)]
  exact parts R (std k D)

lemma ticket_zero (R : Room) (u : Comb A D) : (u.ticket R).vol = 0 := by
  have h := Ticket.vol_reix (B := u.k * D) (u.ticket R) u.e.symm
  rw [parts, Ticket.vol_tensor, Ticket.vol_wire, Ticket.vol_wire, add_zero] at h
  exact h.symm

lemma free (R : Room) (u : Comb A D) : vol R u.bare = 0 := by
  rw [← issue_vol R u.regular]
  exact u.ticket_zero R

def sum (u : Comb A D) (v : Comb B D) : Comb (A+B) D where
  k := u.k + v.k
  e := (Equiv.sumProdDistrib ..).trans (Equiv.sumCongr u.e v.e)

def reps (u : Comb A D) (B : Slot) : Comb (B*A) D where
  k := B * u.k
  e := (Equiv.prodAssoc ..).trans (Equiv.prodCongr (.refl B) u.e)

/-- Index first wire also ending with D, and flip these two Ds. -/
def Flip (u : Comb A D) (S : A ≃ A) : Prop :=
  ∃ (v : Slot) (r : v × D ≃ u.k),
    ∀ i j k, S (u.e (r (i,j),k)) = u.e (r (i,k),j)

lemma flip_std (D : Slot) : (std D D).Flip (Equiv.prodComm D D) :=
  ⟨1, Equiv.punitProd D, fun _ _ _ => rfl⟩

lemma flip_exists (u : Comb A D) (v : Slot) (r : v × D ≃ u.k) :
    ∃ S, u.Flip S := by
  let f := (Equiv.prodAssoc v D D).symm.trans
    ((Equiv.prodCongr r (.refl D)).trans u.e)
  refine ⟨f.symm.trans ((Equiv.prodCongr (.refl v) (Equiv.prodComm D D)).trans f),
    v,r, fun i j k => ?_⟩
  rw [Equiv.trans_apply, ← show f (i,j,k) = u.e (r (i,j),k) by rfl, Equiv.symm_apply_apply]
  rfl

lemma flip_repeat (u : Comb A D) : ∃ S, (u.reps D).Flip S :=
  flip_exists _ u.k (Equiv.prodComm ..)

variable {u : Comb A D} {v : Comb B D} {S : A ≃ A} {T : B ≃ B}

lemma Flip.involutive (h : u.Flip S) : Function.Involutive S := by
  obtain ⟨w,r,h⟩ := h
  intro a
  obtain ⟨⟨i,k⟩,rfl⟩ := u.e.surjective a
  obtain ⟨⟨i,j⟩,rfl⟩ := r.surjective i
  rw [h,h]

lemma Flip.sum (h : u.Flip S) (k : v.Flip T) :
    (u.sum v).Flip (Equiv.sumCongr S T) := by
  obtain ⟨w,r,h⟩ := h
  obtain ⟨z,p,k⟩ := k
  refine ⟨w+z, (Equiv.sumProdDistrib ..).trans (Equiv.sumCongr r p), ?_⟩
  rintro (i|i) j l
  · exact congrArg Sum.inl (h i j l)
  · exact congrArg Sum.inr (k i j l)

lemma Flip.reps (h : u.Flip S) (B : Slot) :
    (u.reps B).Flip (Equiv.prodCongr (.refl _) S) := by
  obtain ⟨w,r,h⟩ := h
  exact ⟨B*w, (Equiv.prodAssoc ..).trans (Equiv.prodCongr (.refl B) r),
    fun i j k => congrArg (Prod.mk i.1) (h i.2 j k)⟩

private lemma wire_assoc (R : Room) (w D : Slot) :
    ((Ticket.wire (w*D) R.center).tensor (Ticket.wire D R.edge)).reix
      (Equiv.prodAssoc w D D) = (Ticket.wire w R.center).tensor (Ticket.cross R D) := by
  rw [← Ticket.tensor_wire]
  apply Ticket.ext
  simp only [Ticket.cross, Ticket.wire, Ticket.tensor_of, Ticket.reix_of, Ticket.of_tone]
  exact Bell.eq_congr _ (Equiv.prodAssoc w D D).surjective (fun _ _ _ => and_assoc)
    (fun _ => add_assoc ..) (fun _ => funext fun _ => mul_assoc ..)

lemma Flip.turn (h : u.Flip S) (R : Room) (n : ℕ) :
    (u.ticket R).turn S n = (Ticket.cross R D).turn (Equiv.prodComm D D) n := by
  obtain ⟨w,r,h⟩ := h
  let f := u.e.symm.trans ((Equiv.prodCongr r.symm (.refl D)).trans (Equiv.prodAssoc w D D))
  let swap := Equiv.prodCongr (.refl w) (Equiv.prodComm D D)
  have hsq : f.trans swap = S.trans f := by
    refine Equiv.ext fun a => ?_
    obtain ⟨⟨i,j,k⟩,rfl⟩ := f.symm.surjective a
    rw [Equiv.trans_apply, Equiv.trans_apply S, Equiv.apply_symm_apply]
    have e : S (f.symm (i,j,k)) = f.symm (i,k,j) := h i j k
    rw [e, Equiv.apply_symm_apply]
    rfl
  have t : (u.ticket R).reix f = (Ticket.wire w R.center).tensor (Ticket.cross R D) := by
    rw [← wire_assoc, ← Ticket.reix_wire (B := w * D) r.symm,
      ← Ticket.reix_refl (Ticket.wire D R.edge), ← Ticket.reix_tensor, ← u.parts]
    rw [Ticket.reix_reix, Ticket.reix_reix]
  rw [Ticket.turn_congr _ _ _ _ (B := w * (D * D)) hsq, t]
  exact Ticket.turn_tensor ..

end Comb

def Window (x : CT A D) (c : ℝ) : Prop :=
  ∀ i, x.score i ∈ Set.Icc (-c) 0

variable {x : CT A D} {y : CT B D} {c : ℝ}

lemma Window.nn (h : Window x c) : 0 ≤ c :=
  let a := h Classical.ofNonempty
  neg_nonpos.mp (a.1.trans a.2)

lemma Window.sum (h : Window x c) (k : Window y c) : Window (x.sum y) c := by
  rintro (i|j)
  · exact h i
  · exact k j

lemma Window.reps (h : Window x c) (B : Slot) : Window (x.reps B) c :=
  fun i => h i.2

structure Frame (x : CT A D) where
  u : Comb A D
  pick : u.k → x.C
  v : x.C → ℝ
  coef (i j) : x.coef i (pick j) = bit A i.1 (u.e (j,i.2))
  score (j) : x.score (pick j) = 0
  level (j) : v (pick j) = 0
  cover (i) : v i = 1 ∨ i ∈ Set.range pick

namespace Frame

def reps (f : Frame x) (B : Slot) : Frame (x.reps B) where
  u := f.u.reps B
  pick j := (j.1, f.pick j.2)
  v i := f.v i.2
  coef i j := (congrArg (bit B i.1.1 j.1 * ·) (f.coef (i.1.2,i.2) j.2)).trans
    (bit_prod B A i.1 (j.1,f.u.e (j.2,i.2))).symm
  score _ := f.score _
  level _ := f.level _
  cover := by
    rintro ⟨i,j⟩
    rcases f.cover j with h|⟨l,rfl⟩
    · exact .inl h
    · exact .inr ⟨(i,l),rfl⟩

lemma bit_left (B : Slot) (i j : A) :
    bit A i j = bit (A+B) (Sum.inl i) (Sum.inl j) := by
  unfold bit
  exact if_congr ((Sum.inl.injEq ..).to_iff.symm) rfl rfl

lemma bit_right (A : Slot) (i j : B) :
    bit B i j = bit (A+B) (Sum.inr i) (Sum.inr j) := by
  unfold bit
  exact if_congr ((Sum.inr.injEq ..).to_iff.symm) rfl rfl

def sum (f : Frame x) (g : Frame y) : Frame (x.sum y) where
  u := f.u.sum g.u
  pick := Sum.map f.pick g.pick
  v := Sum.elim f.v g.v
  coef := by
    rintro ⟨i|i,d⟩ (j|j)
    · exact (f.coef (i,d) j).trans (bit_left B ..)
    · exact (bit_ne (by intro h; cases h)).symm
    · exact (bit_ne (by intro h; cases h)).symm
    · exact (g.coef (i,d) j).trans (bit_right A ..)
  score := by rintro (j|j); exact f.score j; exact g.score j
  level := by rintro (j|j); exact f.level j; exact g.level j
  cover := by
    rintro (i|i)
    · rcases f.cover i with h|⟨j,rfl⟩
      · exact .inl h
      · exact .inr ⟨Sum.inl j,rfl⟩
    · rcases g.cover i with h|⟨j,rfl⟩
      · exact .inl h
      · exact .inr ⟨Sum.inr j,rfl⟩

variable (f : Frame x)

def bar : Bar A D := ⟨x,f.v⟩

def slide (q : ℝ) := f.bar.lower q

lemma slide_zero : f.slide 0 = x := f.bar.lower_zero

lemma slide_sum (g : Frame y) (q : ℝ) :
    (f.sum g).slide q = (f.slide q).sum (g.slide q) :=
  CT.ext (Card.ext_mk rfl (funext (by rintro (i|i) <;> rfl)))

lemma slide_reps (B : Slot) (q : ℝ) :
    (f.reps B).slide q = (f.slide q).reps B := rfl

lemma speed (i : x.C) : f.v i ∈ Set.Icc (0:ℝ) 1 := by
  rcases f.cover i with h|⟨j,rfl⟩
  · simp [h]
  · simp [f.level]

lemma sliding (q : ℝ) (i : x.C) : (f.slide q).score i = x.score i - q * f.v i := rfl

lemma stays (q : ℝ) (i : f.u.k) : (f.slide q).score (f.pick i) = 0 := by
  rw [sliding, f.score, f.level, mul_zero, sub_zero]

lemma bare_le (q : ℝ) : f.u.bare ≤ (f.slide q).toCard :=
  Card.le_of_match f.pick f.coef (fun j => (f.stays q j).ge)

include f in
lemma price_nonneg (R : Room) : 0 ≤ price R x := by
  rw [← f.slide_zero]
  exact (f.u.free R).symm.trans_le (vol_mono R f.u.regular (f.bare_le 0))

set_option backward.isDefEq.respectTransparency false in
lemma slide_tail (pos : 0 < R.h) (h : Window x c) (q : ℝ) :
    price R (f.slide q) ≤ padCost R.h q D := by
  rw [← zero_add (padCost ..), ← f.u.free R]
  refine vol_le_pad pos (.of_full (f.slide q).full) f.u.regular (fun _ => le_rfl)
    le_rfl q ?_
  intro i hi
  rcases f.cover i with e|⟨j,rfl⟩
  · rw [sliding, e] at hi
    exfalso
    linarith only [hi, (h i).2]
  · exact ⟨j, fun k => (f.coef k j).symm, (f.stays q j).le⟩

set_option backward.isDefEq.respectTransparency false in
lemma slide_le (R : Room) (h : Window x c) {q : ℝ} (hq : -1 ≤ q) :
    price R (f.slide q) ≤ 1 + 2 * R.h * log (size D) := by
  have reg : Regular (f.u.bare.shift 1) := f.u.regular
  have low := issue_low R (.of_full (f.slide q).full) reg (by
    intro i j
    rw [sliding]
    change _ ≤ 0 + 1
    cash only [hq, (f.speed i).1, (f.speed i).2, (h i).2])
  have le := Ticket.vol_mono low
  rw [Ticket.vol_shift, issue_shift R f.u.regular, Ticket.vol_shift, issue_vol R f.u.regular,
    f.u.free, zero_add] at le
  rw [← pass_price]
  exact le

end Frame

def margin : ℝ := min (spark / 300) 1

lemma margin_pos : 0 < margin := lt_min (div_pos spark_pos (by norm_num)) one_pos

lemma Frame.force (f : Frame x) {S : A ≃ A} (flip : f.u.Flip S)
    {M : Model D} (contact : ContactAt M R.p R.t x)
    (scale : R.h * √(log (size D)) = 1) (small : R.h ≤ margin)
    (decay : ∀ q : ℝ, -1 ≤ q → price R (f.slide q) ≤ margin^2 / (q+2)^4) :
    spark / 2 ≤ M.d x (x.reix S (.refl D)) := by
  apply contact.cube_lb S flip.involutive
  have pos : 0 < log (size D) := by cash only [scale]
  filter_upwards [spark_le R D pos scale] with n hn
  have t := f.bar.transfer f.speed margin_pos (min_le_right ..) small decay
    (f.u.ticket_zero R) (fun q => issue_mono R (f.bare_le q)) S n
  rw [flip.turn] at t
  refine le_trans ?_ t
  have h : margin ≤ spark / 300 := min_le_left ..
  cash only [hn,h,spark_pos]

/-!
## Tests

`base` is the single-wire comparison tensor with padding. On a test, which is
`probe` of that base, use the frame of its untransformed bare branch.
Here `m` denotes the depth of padding, not a power.
-/

def solo (D : Slot) : Comb D D := ⟨1, Equiv.punitProd D⟩

def base (D : Slot) (m : ℝ) : CT D D :=
  ⟨_, ((Card.full_origin D D).shift (-m)).switch (solo D).bare⟩

lemma base_price (R : Room) (D : Slot) (m : ℝ) : 0 ≤ price R (base D m) :=
  ((solo D).free R).symm.trans_le
    (vol_mono R (solo D).regular (Card.le_switch_right ..))

def test (m : ℝ) (g : Gate D) (s : ℝ) : CT (g.k * D) D :=
  probe (base D m) g s

lemma window_test (g : Gate D) {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (le : m+s ≤ c) :
    Window (test m g s) c := by
  have h : Window (base D m) m := by
    rintro (i|i)
    · change 0 + -m ∈ Set.Icc (-m) 0
      simpa using hm
    · exact ⟨neg_nonpos.mpr hm, le_rfl⟩
  rintro (i|i)
  · change (base D m).score i.2 ∈ _
    constructor <;> cash only [le,hs,(h i.2).1,(h i.2).2]
  · change (base D m).score i.2 + -s ∈ _
    constructor <;> cash only [le,hs,(h i.2).1,(h i.2).2]

lemma test_mono (m : ℝ) (g : Gate D) : Antitone (test m g) :=
  fun _ _ h => CT.switch_mono le_rfl (CT.shift_mono le_rfl (neg_le_neg h))

lemma mark (D A : Slot) (m : ℝ) (i : (A × D) × D) (j : A) :
    ((base D m).reps A).coef i (j,Sum.inr ()) = bit (A*D) i.1 (j,i.2) :=
  (bit_prod A D i.1 (j,i.2)).symm

def testFrame (m : ℝ) (g : Gate D) (s : ℝ) : Frame (test m g s) where
  u := Comb.std g.k D
  pick i := Sum.inl (i, Sum.inr ())
  v := Sum.elim (fun i => Sum.elim (fun _ => 1) (fun _ => 0) i.2) (fun _ => 1)
  coef := mark D g.k m
  score _ := rfl
  level _ := rfl
  cover := by
    rintro (⟨j,i|i⟩|i)
    · exact .inl rfl
    · exact .inr ⟨j,rfl⟩
    · exact .inl rfl

def naked (g : Gate D) (a : ℝ) : Card (g.k * D) D :=
  let w := (Comb.std g.k D).bare
  w.switch ((w.act g.mat).shift (-a))

lemma test_padded (pos : 0 < R.h) (m : ℝ) (g : Gate D) {s : ℝ} (hs : 0 ≤ s) (q : ℝ) :
    price R ((testFrame m g s).slide q) ≤ vol R (naked g (s+q)) + padCost R.h (m+q) D := by
  refine vol_le_pad pos (.of_full ((testFrame m g s).slide q).full) (Comb.std g.k D).regular
    (fun _ => le_rfl) (Card.le_switch_left ..) _ ?_
  rintro (⟨j,i|i⟩|⟨j,i|i⟩) hi
  · change -(m+q) < (0 + -m) - q * 1 at hi
    exfalso; linarith only [hi]
  · exact ⟨Sum.inl j, fun _ => (mark ..).symm,
      show 0 - q * 0 ≤ 0 by simp⟩
  · change -(m+q) < (0 + -m) + -s - q * 1 at hi
    exfalso; linarith only [hi,hs]
  · refine ⟨Sum.inr j, fun k => ?_, show (0 + -s) - q * 1 ≤ 0 + -(s+q) by cash only []⟩
    change ((Comb.std g.k D).bare.act g.mat).coef k j =
      (((base D m).reps g.k).toCard.act g.mat).coef k (j, Sum.inr ())
    unfold Card.act
    simp only
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (mark ..).symm

def envelope (J a : ℝ) : ℝ := 72 * J * exp (-a / (24 * J))

lemma switch_act_le (R : Room) {x : Card A D} (h : Regular x) (m : Matrix A A ℚ)
    (hm : Function.Surjective m.mulVec) (s : ℝ) :
    vol R (x.switch ((x.act m).shift s)) ≤
      (issue R x h).blend (((issue R x h).left m hm).shift s) := by
  rw [← issue_act R h hm, ← issue_shift]
  exact (switch_book R _ _).1

lemma naked_le (pos : 0 < R.h) (g : Gate D) (a : ℝ)
    {J : ℝ} (hj : R.h ≤ J) (hd : R.h ^ 2 * log (size g.k) ≤ J ^ 2) :
    vol R (naked g a) ≤ envelope J a := by
  apply (switch_act_le R (Comb.std g.k D).regular g.mat g.bij.2 (-a)).trans
  have parts := Comb.std_ticket R g.k D
  rw [Comb.ticket] at parts
  rw [parts]
  exact Ticket.blend_bare (R := R) g.k D g.mat g.bij.2 (pos.trans_le hj) hj hd a

lemma slide_test_le (pos : 0 < R.h) (m : ℝ) (g : Gate D) {s : ℝ} (hs : 0 ≤ s) (q : ℝ)
    {J : ℝ} (hj : R.h ≤ J) (hd : R.h ^ 2 * log (size g.k) ≤ J ^ 2) :
    price R ((testFrame m g s).slide q) ≤ envelope J (s+q) + padCost R.h (m+q) D :=
  (test_padded pos m g hs q).trans (add_le_add (naked_le pos g _ hj hd) le_rfl)

lemma test_le (pos : 0 < R.h) (m : ℝ) (g : Gate D) {s : ℝ} (hs : 0 ≤ s)
    {J : ℝ} (hj : R.h ≤ J) (hd : R.h ^ 2 * log (size g.k) ≤ J ^ 2) :
    price R (test m g s) ≤ envelope J s + padCost R.h m D := by
  simpa only [Frame.slide_zero, add_zero] using slide_test_le pos m g hs 0 hj hd

end OAI.NumberTheory.BSD.C02.Contact
