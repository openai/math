module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob

/-!
# Costed paths

Elementary bookkeeping for programs acting between cohomology slots.
Types track source and target persistence modules; paths carry an explicit twist fee.
We'll compose words left-to-right and rewrite up to order: `p ≤ q` means
p is at least as cheap as q and agrees with it. This lets us drop explicit
mention of the twists at intermediate points, at the modest cost of
arranging rewrites to go in the same direction with respect to fees.

This file concerns only compositional reasoning—no exactness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

structure Node (R D : Type) [Ring R] [PartialOrder D] where
  obj : D → Ob R
  up {a b : D} (le : a ≤ b) : obj a →ₗ[R] obj b
  refl (a : D) : up (le_refl a) = .id
  trans {a b c : D} (h : a ≤ b) (k : b ≤ c) : (up k).comp (up h) = up (h.trans k)

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {a b c d e : D}

structure Path (X Y : Node R D) where
  fee : D
  map {a b : D} (le : a+fee ≤ b) : X.obj a →ₗ[R] Y.obj b
  pre {a b c : D} (h : a ≤ b) (k : b+fee ≤ c) :
    (map k).comp (X.up h) = map ((add_le_add_left h fee).trans k)
  post {a b c : D} (h : a+fee ≤ b) (k : b ≤ c) :
    (Y.up k).comp (map h) = map (h.trans k)

namespace Path

variable {X Y Z W : Node R D}

theorem pre_apply (p : Path X Y) (h : a ≤ b) (k : b+p.fee ≤ c) (x) :
    p.map k (X.up h x) = p.map ((add_le_add_left h _).trans k) x :=
  LinearMap.congr_fun (p.pre h k) x

theorem post_apply (p : Path X Y) (h : a+p.fee ≤ b) (k : b ≤ c) (x) :
    Y.up k (p.map h x) = p.map (h.trans k) x :=
  LinearMap.congr_fun (p.post h k) x

theorem ext {p q : Path X Y} (h : p.fee = q.fee)
    (k : ∀ a b (hp : a+p.fee ≤ b) hq, p.map hp = q.map hq) : p = q := by
  cases p; cases q
  cases h
  congr
  exact funext₃ fun a b l => k a b l l

structure Cheaper (p q : Path X Y) : Prop where
  cost : p.fee ≤ q.fee
  eqn {a b : D} (hp : a+p.fee ≤ b) (hq : a+q.fee ≤ b) : p.map hp = q.map hq

instance : PartialOrder (Path X Y) where
  le := Cheaper
  le_refl p := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans p q r h k := ⟨h.cost.trans k.cost, fun hp hr =>
    (h.eqn hp ((add_le_add_right k.cost _).trans hr)).trans (k.eqn _ hr)⟩
  le_antisymm _ _ h k := ext (le_antisymm h.cost k.cost) fun _ _ => h.eqn

theorem fee_le {p q : Path X Y} (h : p ≤ q) : p.fee ≤ q.fee := h.cost

theorem eq_of_le {p q : Path X Y} (h : p ≤ q) (hq : a+q.fee ≤ b) :
    p.map ((add_le_add_right (fee_le h) _).trans hq) = q.map hq :=
  h.eqn _ hq

theorem eq_of_same_fee {p q : Path X Y} (h : p ≤ q) (fee : p.fee = q.fee) : p = q :=
  ext fee fun _ _ => h.eqn

def unit (X : Node R D) : Path X X where
  fee := 0
  map h := X.up ((add_zero _).symm.le.trans h)
  pre _ _ := X.trans ..
  post _ _ := X.trans ..

@[simp] theorem unit_fee : (unit X).fee = 0 := rfl

@[simp] theorem unit_map (h : a+0 ≤ b) : (unit X).map h = X.up ((add_zero _).symm.le.trans h) :=
  rfl

def seq (p : Path X Y) (q : Path Y Z) : Path X Z where
  fee := p.fee + q.fee
  map h := (q.map ((add_assoc ..).le.trans h)).comp (p.map le_rfl)
  pre h k := by
    rw [LinearMap.comp_assoc, p.pre, ← p.post le_rfl (add_le_add_left h _),
      ← LinearMap.comp_assoc, q.pre]
  post h k := by rw [← LinearMap.comp_assoc, q.post]

scoped infixr:70 " ≫ₛ " => Path.seq

@[simp] theorem seq_fee (p : Path X Y) (q : Path Y Z) :
    (p ≫ₛ q).fee = p.fee + q.fee := rfl

theorem seq_map (p : Path X Y) (q : Path Y Z) (h : a + (p ≫ₛ q).fee ≤ b) :
    (p ≫ₛ q).map h =
    (q.map ((add_assoc a p.fee q.fee).le.trans h)).comp (p.map le_rfl) := rfl

theorem map_comp (p : Path X Y) (q : Path Y Z) (h : a+p.fee ≤ b) (k : b+q.fee ≤ c) :
    (q.map k).comp (p.map h) =
    (p ≫ₛ q).map ((add_assoc ..).symm.le.trans ((add_le_add_left h _).trans k)) := by
  rw [← p.post le_rfl h, ← LinearMap.comp_assoc, q.pre]
  rfl

theorem map_map (p : Path X Y) (q : Path Y Z) (h : a+p.fee ≤ b) (k : b+q.fee ≤ c) (x) :
    q.map k (p.map h x) =
    (p ≫ₛ q).map ((add_assoc ..).symm.le.trans ((add_le_add_left h _).trans k)) x :=
  LinearMap.congr_fun (map_comp p q h k) x

@[simp] theorem seq_assoc (p : Path X Y) (q : Path Y Z) (r : Path Z W) :
    ((p ≫ₛ q) ≫ₛ r) = (p ≫ₛ q ≫ₛ r) := by
  apply ext (add_assoc ..)
  intro a b h k
  have e := (add_assoc a p.fee (q.fee+r.fee)).le.trans k
  have f := (add_assoc ..).le.trans e
  erw [← map_comp (p ≫ₛ q) r (add_assoc ..).symm.le f, ← map_comp p q le_rfl le_rfl,
    ← LinearMap.comp_assoc, map_comp q r, map_comp p]

@[simp] theorem unit_seq (p : Path X Y) : unit X ≫ₛ p = p := by
  apply ext (zero_add _)
  intros
  erw [seq_map, unit_map, pre]

@[simp] theorem seq_unit (p : Path X Y) : p ≫ₛ unit Y = p := by
  apply ext (add_zero _)
  intros
  erw [seq_map, unit_map, post]

theorem seq_le {p p' : Path X Y} {q q' : Path Y Z} (h : p ≤ p') (k : q ≤ q') :
    p ≫ₛ q ≤ p' ≫ₛ q' where
  cost := add_le_add h.cost k.cost
  eqn {a b} _ hp := by
    have e := (add_assoc a p'.fee q'.fee).le.trans hp
    rw [seq_map p' q', ← eq_of_le k e, ← eq_of_le h, map_comp]

theorem preSeq (p : Path X Y) {q q' : Path Y Z} (h : q ≤ q') :
    p ≫ₛ q ≤ p ≫ₛ q' := seq_le le_rfl h

theorem postSeq (q : Path Y Z) {p p' : Path X Y} (h : p ≤ p') :
    p ≫ₛ q ≤ p' ≫ₛ q := seq_le h le_rfl

/-- Use a two-step rewrite inside a longer right-associated word. -/
theorem postSeq₂ (r : Path Z W) {Y' : Node R D} {p : Path X Y} {p' : Path X Y'}
    {q : Path Y Z} {q' : Path Y' Z} (h : p ≫ₛ q ≤ p' ≫ₛ q') :
    p ≫ₛ q ≫ₛ r ≤ p' ≫ₛ q' ≫ₛ r := by simpa using postSeq r h

theorem postSeq₂_eq (r : Path Z W) {Y' : Node R D} {p : Path X Y} {p' : Path X Y'}
    {q : Path Y Z} {q' : Path Y' Z} (h : p ≫ₛ q = p' ≫ₛ q') :
    p ≫ₛ q ≫ₛ r = p' ≫ₛ q' ≫ₛ r := by rw [← seq_assoc, h, seq_assoc]

instance : Neg (Path X Y) :=
  ⟨fun p => {
    fee := p.fee
    map h := -p.map h
    pre h k := by rw [LinearMap.neg_comp, pre]
    post h k := by rw [LinearMap.comp_neg, post]
  }⟩

@[simp] theorem neg_fee (p : Path X Y) : (-p).fee = p.fee := rfl

@[simp] theorem neg_map (p : Path X Y) (h : a+(-p).fee ≤ b) :
    (-p).map h = -(p.map h) := rfl

instance : InvolutiveNeg (Path X Y) where
  neg_neg p := by
    refine ext rfl ?_
    intros
    rw [neg_map, neg_map, neg_neg]

@[simp] theorem neg_seq (p : Path X Y) (q : Path Y Z) : (-p) ≫ₛ q = -(p ≫ₛ q) := by
  refine ext rfl ?_
  intros
  rw [seq_map, neg_map, neg_map, seq_map, LinearMap.comp_neg]

@[simp] theorem seq_neg (p : Path X Y) (q : Path Y Z) : p ≫ₛ (-q) = -(p ≫ₛ q) := by
  rfl

theorem neg_mono {p q : Path X Y} (h : p ≤ q) : -p ≤ -q :=
  ⟨h.cost, fun hp hq => by rw [neg_map, neg_map, h.eqn hp hq]⟩

def pay (p : Path X Y) (h : p.fee ≤ c) : Path X Y where
  fee := c
  map k := p.map ((add_le_add_right h _).trans k)
  pre _ _ := p.pre ..
  post _ _ := p.post ..

@[simp] theorem pay_fee (p : Path X Y) (h : p.fee ≤ c) : (p.pay h).fee = c := rfl

@[simp] theorem pay_map (p : Path X Y) (h : p.fee ≤ c) (k : a+c ≤ b) :
    (p.pay h).map k = p.map ((add_le_add_right h _).trans k) := rfl

theorem le_pay (p : Path X Y) (h : p.fee ≤ c) : p ≤ p.pay h :=
  ⟨h, fun _ _ => rfl⟩

theorem pay_le {p q : Path X Y} (h : p.fee ≤ c) (k : c ≤ q.fee) (le : p ≤ q) :
    p.pay h ≤ q :=
  ⟨k, fun hp hq => le.eqn ((add_le_add_right h _).trans hp) hq⟩

theorem pay_eq_of_le {p q : Path X Y} (le : p ≤ q) (h : p.fee ≤ q.fee) :
    p.pay h = q :=
  eq_of_same_fee (pay_le h le_rfl le) rfl

end Path

namespace Node

/-- Coefficient tuples. -/
abbrev pow (X : Node R D) (ι : Type) : Node R D where
  obj a := Ob.pi fun _ : ι => X.obj a
  up h := LinearMap.pi fun i => (X.up h).comp (LinearMap.proj i)
  refl a := LinearMap.ext fun v => funext fun i => LinearMap.congr_fun (X.refl a) (v i)
  trans h k := LinearMap.ext fun v => funext fun i => LinearMap.congr_fun (X.trans h k) (v i)

end Node

namespace Path
variable {X Y Z : Node R D} {ι κ : Type}

/-- Apply a path coefficientwise. -/
def pow (p : Path X Y) (ι : Type) : Path (X.pow ι) (Y.pow ι) where
  fee := p.fee
  map h := LinearMap.pi fun i => (p.map h).comp (LinearMap.proj i)
  pre h k := LinearMap.ext fun v => funext fun i => p.pre_apply h k (v i)
  post h k := LinearMap.ext fun v => funext fun i => p.post_apply h k (v i)

@[simp] theorem pow_fee (p : Path X Y) : (p.pow ι).fee = p.fee := rfl

@[simp] theorem pow_map (p : Path X Y) (h : a+p.fee ≤ b) (v) (i : ι) :
    (p.pow ι).map h v i = p.map h (v i) := rfl

@[simp] theorem unit_pow : (unit X).pow ι = unit _ := rfl

@[simp] theorem seq_pow (p : Path X Y) (q : Path Y Z) :
    (p ≫ₛ q).pow ι = p.pow ι ≫ₛ q.pow ι := rfl

@[simp] theorem neg_pow (p : Path X Y) : (-p).pow ι = -(p.pow ι) := rfl

theorem pow_le {p q : Path X Y} (h : p ≤ q) : p.pow ι ≤ q.pow ι := by
  refine ⟨h.cost, fun hp hq => LinearMap.ext fun v => funext fun i => ?_⟩
  exact LinearMap.congr_fun (h.eqn hp hq) (v i)

end Path

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
