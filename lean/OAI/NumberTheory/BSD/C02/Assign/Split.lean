module

public import OAI.NumberTheory.BSD.C02.Assign.Read

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Assign
open HeckeWeil G

variable {Site : Type} {C : Catalog Site} {L : C.kind → Slot}
  {I : Type} [Nonempty I] {ρ : Roster I}
  {A B : palette C ρ}

local notation "F" => palette C ρ

open Stamp Profile RowWeb

/-- Split off an outer row. -/
structure Split (s : Stamp L A) where
  D : Row I
  allow : ρ.allows D
  K : Slot
  iso : Row.Iso (D*K.row) s.bill

namespace Split

variable {s : Stamp L A} (q : Split s)

abbrev tail : Slot := q.K * s.n.slot

def seat : Row.Iso ((q.D*q.K.row)*s.n.slot.row) s.row :=
  (q.iso.prod (.refl _)).trans s.pack

def fit : Row.Iso (q.D*q.tail.row) s.row :=
  (Row.prodAssoc _ _ _).symm.trans q.seat

variable {W : RowWeb I C}

section
omit [Nonempty I]
variable {R S : Rack C} {U V Z Z' : Row I}

private theorem re_re (b : V.Iso Z) (a : U.Iso V) (x : W R U) :
    W.reindex b (W.reindex a x) = W.reindex (a.trans b) x :=
  W.move_move ..

private theorem pad_re (R : Rack C) (a : U.Iso V) (x : W 1 U) :
    W.pad R (W.reindex a x) = W.reindex a (W.pad R x) :=
  (W.move_pad (.refl _) a _).symm

private theorem ltensor_re (x : W 1 U) (a : V.Iso Z) (y : W R V) :
    W.ltensor x (W.reindex a y) = W.reindex (.prod (.refl _) a) (W.ltensor x y) := by
  unfold reindex
  rw [W.move_ltensor]
  exact congrArg₂ W.ltensor (W.move_refl _).symm rfl

private theorem ten_re (a : U.Iso Z) (b : V.Iso Z') (x : W R U) (y : W S V) :
    W.ten (W.reindex a x) (W.reindex b y) =
      W.reindex (a.prod b) (W.ten x y) := by
  unfold reindex
  rw [← W.move_prod]
  rw [show (Rack.Iso.refl R).prod (.refl S) = .refl _ from
    Rack.Iso.ext (by rintro (_|_) <;> rfl)]

private theorem move_re_pad (e : R.Iso S) (a : U.Iso V) (x : W 1 U) :
    W.move e (.refl _) (W.reindex a (W.pad R x)) = W.reindex a (W.pad S x) := by
  rw [← pad_re]
  rw [W.move_pad]
  unfold reindex
  rw [W.move_refl]
  exact pad_re ..

variable [W.TrayData] [W.Trays]

private theorem pad_place (R : Rack C) (K : Slot) (a : Row.Iso (K.row*U) V) (x : K → W 1 U) :
    W.pad R (W.place K a x) = W.place K a (fun i => W.pad R (x i)) := by
  unfold place
  rw [pad_re, pad_stack]

private theorem place_re (K : Slot) (b : Row.Iso (K.row*V) Z) (a : U.Iso V) (x : K → W R U) :
    W.place K b (fun i => W.reindex a (x i)) =
      W.place K ((Row.Iso.prod (.refl _) a).trans b) x := by
  unfold place reindex
  rw [← move_stack_prod, move_move]; rfl
end

/-- Priced part `x` times a tail `k`, padded and reindexed. -/
def body (x : W 1 q.D) (k : W 1 q.tail.row) : s.Raw W :=
  W.reindex q.fit (W.pad s.n.rack (W.ltensor x k))

theorem body_eq (x : W 1 q.D) (k : W 1 q.tail.row) :
    q.body x k = W.reindex q.fit (W.ltensor x (W.pad s.n.rack k)) := by
  unfold body; rw [pad_ltensor]

theorem body_source (x : W 1 q.D) (k : W 1 q.tail.row) :
    q.body x k = W.reindex q.seat (source W s.n.rack x k) := by
  unfold source; rw [pad_re, re_re]; rfl

theorem form_seat (P : Profile L W) (x : W 1 s.bill) :
    s.form P x = W.reindex q.seat (W.ltensor (W.reindex q.iso.symm x) (P.y s.n)) := by
  unfold form seat
  rw [← re_re]
  unfold reindex
  rw [move_ltensor, move_refl]
  have h : W.reindex q.iso (W.reindex q.iso.symm x) = x :=
    W.move_move_symm (.refl _) _ _
  exact congrArg _ (congrArg₂ W.ltensor h.symm rfl)

/-- The origin on the tail factor. -/
def root (P : Profile L W) : W s.n.rack q.tail.row :=
  W.ltensor (W.o 1 q.K.row) (P.y s.n)

theorem form_root (P : Profile L W) :
    s.form P 0 = W.reindex q.fit (W.ltensor (W.o 1 q.D) (q.root P)) := by
  rw [q.form_seat]
  unfold root fit o
  rw [← W.ltensor_assoc, ltensor_zero, ← re_re]
  have h : W.reindex q.iso.symm 0 = W.o 1 _ := W.move_zero (.refl _) _
  rw [h]
  exact congrArg _ (W.move_symm_move (.refl _) (Row.prodAssoc _ _ _) _).symm

@[implicit_reducible] def whole (s : Stamp L A) : Split s where
  D := s.bill
  allow := s.allow
  K := 1
  iso := Row.prodUnit _

private theorem body_whole (x : W 1 s.bill) :
    (whole s).body x 0 = W.reindex s.pack (W.ltensor x (W.o s.n.rack s.n.slot.row)) := by
  rw [body_eq, pad_zero]
  conv_rhs =>
    rw [show W.o s.n.rack s.n.slot.row = W.reindex (Row.unitProd _) 0 from
      (W.move_zero ..).symm, ltensor_re, re_re]
  rfl

theorem dist_whole (P : Profile L W) (x : W 1 s.bill) :
    dist (s.form P x) ((whole s).body x 0) = dist (P.y s.n) 0 := by
  rw [body_whole]
  unfold form reindex
  rw [dist_move, dist_ltensor_l]

@[implicit_reducible] def solo (ρ : Roster I) (L : C.kind → Slot) (k : C.kind) (K : Slot) :
    Split ((leaf ρ L k).array K) where
  D := 1
  allow := ρ.slot 1
  K := K
  iso := Row.prodComm _ _

set_option backward.isDefEq.respectTransparency false in
theorem body_solo (ρ : Roster I) (k : C.kind) (K : Slot) (y : W 1 (K.row * (L k).row)) :
    (solo ρ L k K).body 0 y = W.pad (.single k) y := by
  rw [body_eq]
  exact W.unit_ltensor (W.pad (.single k) y)

/-! ## Splitting under products -/

section
variable {t : Stamp L B} (r : Split t)

@[implicit_reducible] def prod : Split (s.prod t) where
  D := q.D*r.D
  allow := ρ.mul q.allow r.allow
  K := q.K*r.K
  iso := (cross _ _ _ _).trans (q.iso.prod r.iso)

def prodTail : (q.tail × r.tail) ≃ (q.prod r).tail :=
  Equiv.prodProdProdComm _ _ _ _

theorem body_prod (x : W 1 q.D) (y : W 1 r.D) (k : W 1 q.tail.row) (l : W 1 r.tail.row) :
    (q.prod r).body (W.ltensor x y) (W.reindex (fun _ => q.prodTail r) (W.ltensor k l)) =
      W.ten (q.body x k) (r.body y l) := by
  rw [body_eq, body_eq, body_eq]
  rw [ten_re, ten_ltensor_pair, ten_pad_pad, pad_re, ltensor_re, re_re, re_re]
  rfl

end

/-! ## Splitting under expansion -/

variable {t : Stamp L A} (p : s.Plan t)

@[implicit_reducible] def push : Split t where
  D := q.D
  allow := q.allow
  K := p.K * q.K
  iso := (Row.prodExch _ _ _).trans ((Row.Iso.prod (.refl _) q.iso).trans p.out)

def pushTail : (p.K × q.tail) ≃ (q.push p).tail where
  toFun x := ((x.1, x.2.1), (p.e x.1).perm x.2.2)
  invFun y := (y.1.1, y.1.2, (p.e y.1.1).perm.symm y.2)
  left_inv _ := Prod.ext rfl (Prod.ext rfl (Equiv.symm_apply_apply _ _))
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply _ _)

private theorem push_fit :
    ((Row.prodExch p.K.row q.D q.tail.row).trans
      (.prod (.refl _) (fun _ => q.pushTail p))).trans (q.push p).fit =
    (Row.Iso.prod (.refl _) q.fit).trans p.iso := by
  funext i
  apply Equiv.ext
  rintro ⟨j,d,k,y⟩
  exact (p.pack i j (q.iso i (d,k)) y).symm

theorem body_push [W.TrayData] [W.Trays] (x : W 1 q.D) (k : W 1 q.tail.row) :
    (q.push p).body x (W.place p.K (fun _ => q.pushTail p) (fun _ => k)) =
      p.expand (q.body x k) := by
  unfold body Plan.expand
  rw [ltensor_place, pad_place, reindex_place]
  refine (congrArg (fun e => W.place p.K e (fun _ => W.pad t.n.rack (W.ltensor x k)))
    (q.push_fit p)).trans ?_
  simp only [move_re_pad]
  exact (place_re p.K p.iso q.fit (fun _ => W.pad t.n.rack (W.ltensor x k))).symm

end Split

/-! ## Systems of raw webs and profiles -/

open AR
universe u

structure System {Ω : Type u} (W : Ω → RowWeb I C) [∀ ω, (W ω).TrayData]
    [∀ ω, (W ω).Trays] (ρ : Roster I) (L : C.kind → Slot) where
  common : CommonPred W
  test : TestPred W
  vow : VowPred W
  P : ∀ ω, Profile L (W ω)
  hc : CommonLaws W common
  ht : TestLaws W ρ test
  hv : VowLaws W ρ test vow
  common_y (N : Names L) : common (fun ω => (P ω).y N)

namespace System

variable {Ω : Type u} {W : Ω → RowWeb I C} [∀ ω, (W ω).TrayData] [∀ ω, (W ω).Trays]
    (S : System W ρ L)

abbrev U (ω : Ω) := (S.P ω).web ρ

abbrev Family (A : F) := ∀ ω, (S.U ω).sky A

abbrev ray (m : Sync.Test A) : S.Family A :=
  fun ω => m.eval (S.U ω).sky

/-- Test whose points are common at each time. -/
structure Dull (K : Slot) (k : Paths W K.row) : Prop where
  test : S.test k
  common (r : ℝ) : S.common (K := K) (fun ω => k ω r)

section
omit [Nonempty I]

theorem common_ltensor {K J : Slot} {R : Rack C}
    {x : ∀ ω, W ω 1 K.row} {y : ∀ ω, W ω R J.row}
    (h : S.common (K := K) x) (j : S.common (K := J) y) :
    S.common (K := K*J) (fun ω => (W ω).ltensor (x ω) (y ω)) :=
  S.hc.move (.leftUnit R) (K*J) (K*J) (.refl _) (S.hc.ten h j)

theorem common_pad {K : Slot} {x : ∀ ω, W ω 1 K.row}
    (h : S.common (K := K) x) (R : Rack C) :
    S.common (K := K) (fun ω => (W ω).pad R (x ω)) :=
  S.hc.move (.leftUnit R) (K*1) K (Equiv.prodPUnit _) (S.hc.ten h (S.hc.zero R 1))

theorem dull_zero (K : Slot) : S.Dull K (fun _ _ => 0) :=
  ⟨by simpa only [zero_mul, shift_zero] using S.ht.scalar (ρ.slot K) 0,
    fun _ => S.hc.zero 1 K⟩

variable {S} {K J : Slot} {k : Paths W K.row}

theorem Dull.tensor {l : Paths W J.row} (h : S.Dull K k) (j : S.Dull J l) :
    S.Dull (K*J) (fun ω r => (W ω).ltensor (k ω r) (l ω r)) :=
  ⟨S.ht.tensor (ρ.slot K) (ρ.slot J) h.test j.test,
    fun r => S.common_ltensor (h.common r) (j.common r)⟩

theorem Dull.reindex (h : S.Dull K k) (J : Slot) (p : K ≃ J) :
    S.Dull J (fun ω r => (W ω).reindex (fun _ => p) (k ω r)) :=
  ⟨S.ht.reindex (ρ.slot K) (ρ.slot J) (fun _ => p) h.test,
    fun r => S.hc.move (.refl _) K J p (h.common r)⟩

theorem Dull.diag (h : S.Dull K k) (J : Slot) :
    S.Dull (J*K) (fun ω r => (W ω).stack J (fun _ => k ω r)) :=
  ⟨S.ht.stack J (ρ.slot K) (fun _ => k) (fun _ => h.test),
    fun r => S.hc.stack J (fun _ ω => k ω r) (fun _ => h.common r)⟩

theorem Dull.dilation (h : S.Dull K k) {z} (hz : 0 < z) :
    S.Dull K (fun ω r => k ω (z*r)) :=
  ⟨S.ht.dil (ρ.slot K) hz h.test, fun _ => h.common _⟩

end

/-! ## Quotes and their algebra -/

/-- Certificate for the given price: a factorization asymptotically,
with a common test tail. All choices are uniform; the error bound need
not be uniform. -/
structure Voucher (X : S.Family A) (c : ℝ) where
  q : Split (front L A)
  x : Paths W q.D
  k : Paths W q.tail.row
  vow : S.vow x c
  dull : S.Dull q.tail k
  near (ω : Ω) : ∃ b, ∀ r : ℝ, 0 ≤ r →
    dist (val (X ω r)) (q.body (x ω r) (k ω r)) ≤ b

def Quote (X : S.Family A) (c : ℝ) : Prop := Nonempty (S.Voucher X c)

variable {S} {X : S.Family A} {c : ℝ} {s : Stamp L A}

/-- Any stamp works as well as the front stamp. -/
private theorem quote_of_rep (q : Split s)
    {x : Paths W q.D} {k : Paths W q.tail.row}
    (hx : S.vow x c) (hk : S.Dull q.tail k)
    (h : ∀ ω, ∃ b, ∀ r : ℝ, 0 ≤ r →
      ∃ z, Rep s z (X ω r) ∧ dist z (q.body (x ω r) (k ω r)) ≤ b) :
    S.Quote X c := by
  let p := s.total
  refine ⟨q.push p, x, fun ω r => (W ω).place p.K (fun _ => q.pushTail p) (fun _ => k ω r),
    hx, (hk.diag p.K).reindex _ (q.pushTail p), fun ω => ?_⟩
  obtain ⟨b,hb⟩ := h ω
  refine ⟨b, fun r hr => ?_⟩
  obtain ⟨z,hz,le⟩ := hb r hr
  rw [← hz.eq, q.body_push, Plan.dist_expand]
  exact le

theorem Quote.nonneg (h : S.Quote X c) : 0 ≤ c := by
  obtain ⟨v⟩ := h
  exact S.hv.nonneg v.q.allow v.vow

theorem Quote.dilation (h : S.Quote X c) {z : ℝ} (hz : 0 < z) :
    S.Quote (fun ω => dil z (X ω)) (z*c) := by
  obtain ⟨v⟩ := h
  refine ⟨v.q, _, _, S.hv.dil v.q.allow hz v.vow, v.dull.dilation hz, fun ω => ?_⟩
  obtain ⟨b,hb⟩ := v.near ω
  refine ⟨b, fun r hr => ?_⟩
  rw [Sky.dil_apply hz.le]
  exact hb (z*r) (mul_nonneg hz.le hr)

theorem Quote.tensor (h : S.Quote X c) {Y : S.Family B} {d} (j : S.Quote Y d) :
    S.Quote (fun ω => X ω ⊗ᵍ Y ω) (c+d) := by
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := j
  refine quote_of_rep (a.q.prod b.q)
    (S.hv.tensor a.q.allow b.q.allow a.vow b.vow)
    ((a.dull.tensor b.dull).reindex _ (a.q.prodTail b.q)) ?_
  intro ω
  obtain ⟨m,hm⟩ := a.near ω
  obtain ⟨n,hn⟩ := b.near ω
  refine ⟨m+n, fun r hr => ⟨_, (val_rep (X ω r)).ten (val_rep (Y ω r)), ?_⟩⟩
  rw [a.q.body_prod]
  refine (dist_triangle _ ((W ω).ten (a.q.body (a.x ω r) (a.k ω r)) (val (Y ω r))) _).trans
    (add_le_add ((dist_ten_r ..).trans_le (hm r hr)) ((dist_ten_l ..).trans_le (hn r hr)))

theorem quote_form {x : Paths W s.bill} (hx : S.vow x c)
    (he : ∀ ω r, Rep s (s.form (S.P ω) (x ω r)) (X ω r)) :
    S.Quote X c :=
  quote_of_rep (.whole s) hx (S.dull_zero _)
    (fun ω => ⟨_, fun r _ => ⟨_, he ω r, (Split.dist_whole (s := s) _ _).le⟩⟩)

theorem quote_plain (h : Plain A)
    (hv : S.vow (fun ω r => (S.P ω).plainIso h (X ω r)) c) :
    S.Quote X c := by
  refine quote_form (s := bare L h) hv (fun ω r => ?_)
  unfold bare
  rw [form_plain]
  exact plain_rep ..

theorem quote_solo (j : C.kind) (K : Slot) (Z : S.Family (arrayReg K (twig ρ j)))
    {k : Paths W (K.row * (L j).row)} (hk : S.Dull (K * L j) k)
    (h : ∀ ω, ∃ b, ∀ r : ℝ, 0 ≤ r →
      dist ((S.P ω).soloIso ρ j K (Z ω r)) ((W ω).pad (.single j) (k ω r)) ≤ b) :
    S.Quote Z 0 := by
  refine quote_of_rep (.solo ρ L j K)
    (S.hv.of_test (ρ.slot 1) (S.dull_zero 1).test) hk ?_
  intro ω
  obtain ⟨b,hb⟩ := h ω
  refine ⟨b, fun r hr => ⟨_, (S.P ω).solo_rep j K (Z ω r), ?_⟩⟩
  rw [Split.body_solo]
  exact hb r hr

/-! ## Form of enlarged tests -/

def Tested (s : Stamp L A) (X : S.Family A) : Prop :=
  ∃ x : Paths W s.bill, S.test x ∧ ∀ ω r, Rep s (s.form (S.P ω) (x ω r)) (X ω r)

namespace Tested

theorem push (h : Tested s X) {t : Stamp L A} (p : s.Plan t) :
    Tested t X := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨fun ω r => (W ω).place p.K p.out (fun _ => x ω r), ?_, ?_⟩
  · exact S.ht.reindex (ρ.mul (ρ.slot _) s.allow) t.allow p.out
      (S.ht.stack p.K s.allow (fun _ => x) (fun _ => hx))
  · intro ω r
    rw [← p.expand_form]
    exact (he ω r).push p

theorem at_full (h : Tested s X) {t : Stamp L A} (ht : t.Full) :
    Tested t X :=
  h.push (Classical.choice (Plan.exists_full s ht))

private theorem anchor (s : Stamp L A) (z : ℝ) :
    Tested (S := S) s (fun _ => anchor z) := by
  refine ⟨_, S.ht.scalar s.allow z, fun ω r => ?_⟩
  rw [form_shift, mul_comm z]
  exact (Rep.origin (S.P ω) s).shift _

private theorem gate (h : Tested s X) (g : A ⟶ᵍ B) :
    Tested (s.gate g) (fun ω => g ▷ᵍ X ω) :=
  let ⟨x,hx,he⟩ := h
  ⟨x,hx, fun ω r => (he ω r).act g⟩

private theorem ten (h : Tested s X)
    {t : Stamp L B} {Y : S.Family B} (j : Tested t Y) :
    Tested (s.prod t) (fun ω => X ω ⊗ᵍ Y ω) := by
  obtain ⟨x,hx,xe⟩ := h
  obtain ⟨y,hy,ye⟩ := j
  refine ⟨_, S.ht.tensor s.allow t.allow hx hy, fun ω r => ?_⟩
  rw [form_prod]
  exact (xe ω r).ten (ye ω r)

private theorem stacking (K : Slot) {Y : K → S.Family A}
    (h : ∀ i, Tested s (Y i)) :
    Tested (s.array K) (fun ω => G.stack K.slots (fun i => Y i ω)) := by
  unfold Tested at h
  choose y hy ye using h
  refine ⟨_, S.ht.stack K s.allow y hy, fun ω r => ?_⟩
  rw [form_stack]
  exact Rep.stack K (fun i => ye i ω r)

private theorem mixing (K : Slot) (g : K.GLQ)
    {Y : S.Family (arrayReg K A)} (h : Tested (s.array K) Y) :
    Tested (s.array K) (fun ω => G.mix K.slots g (Y ω)) := by
  obtain ⟨y,hy,ye⟩ := h
  refine ⟨_, S.ht.mix K s.allow g hy, fun ω r => ?_⟩
  rw [form_mix]
  exact (ye ω r).mix K g

end Tested

variable (S)

theorem tested_ray (m : Sync.Test A) :
    Tested (front L A) (S.ray m) := by
  unfold ray
  induction m with
  | anchor A z =>
    simp only [Sync.Test.eval]
    exact Tested.anchor (front L A) z
  | act g _ h =>
    simp only [Sync.Test.eval]
    exact (h.gate g).at_full (full_front L _)
  | ten _ _ h j =>
    simp only [Sync.Test.eval]
    exact (h.ten j).at_full (full_front L _)
  | stack K _ h =>
    simp only [Sync.Test.eval]
    exact (Tested.stacking (.ofSlots K) h).at_full (full_front L _)
  | @mix A K g _ h =>
    simp only [Sync.Test.eval]
    have j := h.at_full ((full_front L A).array (.ofSlots K))
    exact (Tested.mixing (.ofSlots K) g j).at_full (full_front L _)

theorem quote_ray (m : Sync.Test A) : S.Quote (S.ray m) 0 :=
  let ⟨_,hx,xe⟩ := S.tested_ray m
  quote_form (S.hv.of_test (front L A).allow hx) xe

end System
end OAI.NumberTheory.BSD.C02.Assign
