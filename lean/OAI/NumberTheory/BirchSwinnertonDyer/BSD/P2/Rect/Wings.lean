module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Passive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local

/-!
# Fork-shaped windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

open Stage
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J U : Type} [Finite I] [Finite J] [Finite U]
variable {s t z : Set A} {q : Forked s t z} {d : Stage}

omit [Finite I] in
theorem Stage.Ok.add [Finite I] {d : Stage}
    {a b : SeamTuple I Seam} (h : d.Ok a) (g : d.Ok b) : d.Ok (a+b) := by
  cases d
  · exact (congrArg₂ (· + ·) h g).trans (zero_add _)
  · exact ⟨h.1.add g.1,add_nonpos h.2 g.2⟩
  · exact ⟨h.1.add g.1,add_nonneg h.2 g.2⟩
  · exact h.null.add g.null

/-- Window shape with axes partitioned. -/
structure Yoke (I J U : Type) where
  i : I ↪ U
  j : J ↪ U
  disj : Disjoint (Set.range i) (Set.range j)
  covers (u : U) : u ∈ Set.range i ∪ Set.range j

namespace Yoke

def sum (I J) : Yoke I J (I ⊕ J) where
  i := .inl
  j := .inr
  disj := Set.disjoint_left.mpr (by rintro _ ⟨a,rfl⟩ ⟨b,h⟩; cases h)
  covers := by rintro (a|b); exact .inl ⟨a,rfl⟩; exact .inr ⟨b,rfl⟩

variable (y : Yoke I J U)

def swap : Yoke J I U :=
  ⟨y.j,y.i,y.disj.symm,fun u => Or.symm (y.covers u)⟩

omit [Finite I] [Finite J] [Finite U] in
@[simp] theorem i_not [Finite I] [Finite J] [Finite U] (y : Yoke I J U)
    (a) : y.i a ∉ Set.range y.j :=
  Set.disjoint_left.mp y.disj (Set.mem_range_self a)
@[simp] theorem j_not (b) : y.j b ∉ Set.range y.i := y.swap.i_not b

variable {X : Type*}

omit [Finite I] [Finite J] [Finite U] in
theorem ext [Finite I] [Finite J] [Finite U] (y : Yoke I J U) {X : Type*}
    {f g : U → X} (l : ∀ a, f (y.i a) = g (y.i a)) (r : ∀ b, f (y.j b) = g (y.j b)) :
    f = g := by
  funext u
  rcases y.covers u with (⟨a,rfl⟩|⟨b,rfl⟩)
  · exact l _
  · exact r _

def pads (v : J → Pole) : U → Pole := puts y.j 0 v
def pack (x : I → Pole) (v : J → Pole) := puts y.i (y.pads v) x

omit [Finite I] [Finite J] [Finite U] in
@[simp] theorem pads_j [Finite I] [Finite J] [Finite U] (y : Yoke I J U)
    (v b) : y.pads v (y.j b) = v b := puts_apply ..
omit [Finite I] [Finite J] [Finite U] in
@[simp] theorem pack_i [Finite I] [Finite J] [Finite U] (y : Yoke I J U)
    (x v a) : y.pack x v (y.i a) = x a := puts_apply ..
@[simp] theorem pack_j (x v b) : y.pack x v (y.j b) = v b := by rw [pack, puts_out _ _ _ (y.j_not b), pads_j]
omit [Finite I] [Finite J] [Finite U] in
theorem pack_le [Finite I] [Finite J] [Finite U] (y : Yoke I J U)
    {x x' v v'} (h : x ≤ x') (g : v ≤ v') : y.pack x v ≤ y.pack x' v' :=
  puts_le _ (puts_mono _ _ g) h

theorem swap_pack (x v) : y.swap.pack v x = y.pack x v :=
  y.ext (fun _ => (y.swap.pack_j ..).trans (y.pack_i ..).symm)
    (fun _ => (y.swap.pack_i ..).trans (y.pack_j ..).symm)

def comb (a : SeamTuple I Seam) (b : SeamTuple J Seam) :=
  a.extend y.i + b.extend y.j

omit [Finite I] [Finite J] [Finite U] in
theorem comb_le [Finite I] [Finite J] [Finite U] (y : Yoke I J U)
    {a a' b b'} (h : a ≤ a') (g : b ≤ b') : y.comb a b ≤ y.comb a' b' :=
  add_le_add (SeamTuple.extend_mono _ h) (SeamTuple.extend_mono _ g)

omit [Finite I] [Finite J] [Finite U] in
theorem comb_ok [Finite I] [Finite J] [Finite U] {d : Stage} (y : Yoke I J U)
    {a b} (h : d.Ok a) (g : d.Ok b) : d.Ok (y.comb a b) :=
  (h.extend _).add (g.extend _)

omit [Finite I] [Finite J] [Finite U] in
theorem comb_neg [Finite I] [Finite J] [Finite U] (y : Yoke I J U)
    (a b) : y.comb (-a) (-b) = -y.comb a b := by simp [comb,add_comm]

omit [Finite I] [Finite J] [Finite U] in
theorem swap_comb [Finite I] [Finite J] [Finite U] (y : Yoke I J U)
    (a b) : y.swap.comb b a = y.comb a b := add_comm ..

def row (a : d.Row I) (b : d.Row J) : d.Row U := ⟨_,y.comb_ok a.property b.property⟩

theorem row_le {a a' : d.Row I} {b b'} (h : a ≤ a') (g : b ≤ b') : y.row a b ≤ y.row a' b' :=
  y.comb_le h g

@[simp] theorem off_i (a b c) : (y.comb a b).offset (y.i c) = a.offset c := by
  rw [comb, SeamTuple.offset_add, Pi.add_apply, SeamTuple.offset_extend,
    SeamTuple.offset_extend_outside _ _ (y.i_not c), add_zero]

@[simp] theorem off_j (a b c) : (y.comb a b).offset (y.j c) = b.offset c := by
  rw [← swap_comb]
  exact y.swap.off_i ..

theorem twist (r : Pole) (a b x v) :
    (winKey r y.i a x).boxplus r (winKey r y.j b v) =
      (⟨y.pack x v, y.comb a b⟩ : Twist U Pole Seam) := by
  apply Twist.ext
  · apply y.ext
    · intro c; simp [winKey, Twist.boxplus, y.i_not c]
    · intro c; simp [winKey, Twist.boxplus, y.j_not c]
  · simp [winKey,comb]

end Yoke

/-- A fork with suitable windows. -/
structure Wings (q : Forked s t z) (I J U : Type) extends Yoke I J U where
  k : U ↪ A
  lb : Set.range (i.trans k) ⊆ s
  rb : Set.range (j.trans k) ⊆ t

namespace Wings

def make (q : Forked s t z) (k : I ↪ A) (l : J ↪ A)
    (f : Set.range k ⊆ s) (g : Set.range l ⊆ t) : Wings q I J (I ⊕ J) where
  toYoke := Yoke.sum ..
  k := ⟨Sum.elim k l,by
    have h (i j) : k i ≠ l j := fun e => Set.disjoint_left.mp q.disjoint
      (f ⟨i,rfl⟩) (g ⟨j,e.symm⟩)
    rintro (a|b) (c|d) e
    · exact congrArg _ (k.injective e)
    · exact False.elim (h a d e)
    · exact False.elim (h c b e.symm)
    · exact congrArg _ (l.injective e)⟩
  lb := f
  rb := g

variable (w : Wings q I J U)

abbrev lk := w.i.trans w.k
abbrev rk := w.j.trans w.k

def op : Wings q.symm J I U := ⟨w.swap,w.k,w.rb,w.lb⟩

omit [Finite I] [Finite J] [Finite U] in
theorem bound [Finite I] [Finite J] [Finite U]
    {s t z : Set A} {q : Forked s t z} (w : Wings q I J U) : Set.range w.k ⊆ z := by
  rintro _ ⟨u,rfl⟩
  rcases w.covers u with (⟨a,rfl⟩|⟨b,rfl⟩)
  · exact q.left (w.lb ⟨a,rfl⟩)
  · exact q.right (w.rb ⟨b,rfl⟩)

theorem key (r : Pole) (a b x v) :
    (winKey r w.lk a x).boxplus r (winKey r w.rk b v) =
      winKey r w.k (w.comb a b) (w.pack x v) := by
  rw [winKey,winKey,winKey,← w.twist, Twist.inflate_boxplus]
  rw [winKey,winKey,Twist.inflate_inflate,Twist.inflate_inflate]

abbrev lon (r : Pole) (a : d.Row I) (x) := (d.keyOn r w.lk a x).enlarge w.lb
abbrev ron (r : Pole) (b : d.Row J) (v) := (d.keyOn r w.rk b v).enlarge w.rb
abbrev both (r : Pole) (a : d.Row I) (b : d.Row J) (x v) :=
  (d.keyOn r w.k (w.row a b) (w.pack x v)).enlarge w.bound

end Wings

variable {k : I ↪ A} (W : ScalarCore (d.page A r) L M)

/-- Supported window, with larger support. -/
@[instance_reducible]
def onWin (h : Set.range k ⊆ s) :
    d.Row I ⥤ Net (I → Pole) (RawOver (M s)) :=
  hereWin d W k ⋙ (Functor.whiskeringRight _ _ _).obj (RawOver.enlarge (M.mono h))

theorem step_onWin (f : Set.range k ⊆ s) {a b : d.Row I} (h : a ≤ b) {x y} (u : x ≤ y) :
    step ((onWin W f).go h) u =
      W.hereMap ((d.keyOn r k a x).enlarge f) ((d.keyOn r k b y).enlarge f) (winKey_mono k h u) :=
  W.hereMap_comp _ ((d.keyOn r k a y).enlarge f) _ _ _

namespace Wings
variable (w : Wings q I J U)
variable (V : Scalar (d.page A r) L M)

@[instance_reducible]
def tens (b : d.Row J) (v : J → Pole) : RawOver (M s) ⥤ RawOver (M z) :=
  (M.kron q).functor.flip.obj (V.here (w.ron r b v))

instance (b : d.Row J) (v) : (w.tens V b v).Additive := by unfold tens; infer_instance

def mul (a : d.Row I) (b : d.Row J) (x v) :=
  V.hereMul q (w.lon r a x) (w.ron r b v) (w.both r a b x v) (w.key ..).le

theorem mul_nat {a a' : d.Row I} (h : a ≤ a') (b : d.Row J)
    {x x'} (u : x ≤ x') (v) :
    (w.tens V b v).map (V.hereMap (w.lon r a x) (w.lon r a' x') (winKey_mono _ h u)) ≫ w.mul V a' b x' v =
      w.mul V a b x v ≫ V.hereMap (w.both r a b x v) (w.both r a' b x' v)
        (winKey_mono w.k (w.row_le h le_rfl) (w.pack_le u le_rfl)) := by
  have t := V.laws.mul_nat q (w.lon r a x) (w.ron r b v) (w.both r a b x v)
    (w.lon r a' x') (w.ron r b v) (w.both r a' b x' v) (w.key ..).le (w.key ..).le (winKey_mono _ h u)
    le_rfl (winKey_mono _ (w.row_le h le_rfl) (w.pack_le u le_rfl))
  rw [ScalarCore.hereMap_id] at t
  exact t

instance (a : d.Row I) (b : d.Row J) (x v) : IsIso (w.mul V a b x v) := by
  have g {D E F} (i : (d.page A r).On s D) (j : (d.page A r).On t E) (k : (d.page A r).On z F)
      (e : D.boxplus r E = F) : IsIso (V.hereMul q i j k e.le) := by subst F; infer_instance
  exact g _ _ _ (w.key ..)

def mulNat (a : d.Row I) (b : d.Row J) (v) :
    (onWin V.toScalarCore w.lb).obj a ⋙ w.tens V b v ⟶
    slice ((onWin V.toScalarCore w.bound).obj (w.row a b)) w.i (w.pads v) where
  app x := w.mul V a b x v
  naturality _ _ f := w.mul_nat V (le_refl a) b f.le v

theorem mulNat_natural {a a' : d.Row I} (h : a ≤ a') (b : d.Row J) (v) :
    Functor.whiskerRight ((onWin V.toScalarCore w.lb).go h) (w.tens V b v) ≫ w.mulNat V a' b v =
    w.mulNat V a b v ≫ sliceNat ((onWin V.toScalarCore w.bound).go (w.row_le h le_rfl)) w.i (w.pads v) :=
  NatTrans.ext (funext fun x => w.mul_nat V h b (le_refl x) v)

end Wings
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
