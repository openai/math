module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.API
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import OAI.NumberTheory.Langlands.Active.ActiveMore
public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild

/-!
# The active category of the battery argument

Given a family of commuting arrow pairs with spectators (batteries), indexed by `ι`,
build a symmetric monoidal extension on the original objects, whose arrows are families
of arrows with spectator. See SP §5.10.3.3. We allow all families in the pointwise
bicommutant of the given pairs (rather than just generated families).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X Y Z : C} {ι : Type}

structure Data (ι : Type) (X Y Z : C) where
  B : ι → C
  f (i : ι) : H (B i) X Y
  g (i : ι) : H (B i) Y Z
  ff (i) : Comm (f i) (f i)
  fg (i) : Comm (f i) (g i)
  gg (i) : Comm (g i) (g i)

namespace Data

open CategoryTheory.Langlands

variable (d : Data ι X Y Z) {U V W : C}

@[instance_reducible] def act (i : ι) : Active (tLeft (d.B i)) :=
  Active.spectate _

def Good (i : ι) (h : H (d.B i) U V) : Prop :=
  ∀ {M N} (k : H (d.B i) M N),
    Comm k (d.f i) → Comm k (d.g i) → Comm h k

theorem good_passive (i) (a : Mor U V) : d.Good i (d.B i ◁ₐ a) :=
  fun k _ _ => .passive_left (d.act i) a k

theorem good_f (i) : d.Good i (d.f i) := fun _ hf _ => hf.symm
theorem good_g (i) : d.Good i (d.g i) := fun _ _ hg => hg.symm

theorem good_comm {W' : C} {i} {a : H (d.B i) U V} {b : H (d.B i) W W'}
    (ha : d.Good i a) (hb : d.Good i b) : Comm a b :=
  ha b (hb _ (d.ff _) (d.fg _)) (hb _ (d.fg _).symm (d.gg _))

theorem good_aid (i U) : d.Good i (aid (d.B i ⊗ₒ U)) :=
  fun k _ _ => .aid_left (d.act i) U k

theorem good_zero (i U V) : d.Good i (0 : H (d.B i) U V) := by
  have h : d.Good i ((tLeft (d.B i)).map (0 : Mor U V)) := d.good_passive i 0
  rwa [AF.map_zero] at h

theorem good_seq {i} {a : H (d.B i) U V} {b : H (d.B i) V W}
    (ha : d.Good i a) (hb : d.Good i b) : d.Good i (a ≫ₐ b) :=
  fun k hf hg => (ha k hf hg).seq_left (hb k hf hg)

theorem good_add {i} {a b : H (d.B i) U V}
    (ha : d.Good i a) (hb : d.Good i b) : d.Good i (a + b) :=
  fun k hf hg => (ha k hf hg).add_left (hb k hf hg)

theorem good_neg {i} {a : H (d.B i) U V} (ha : d.Good i a) : d.Good i (-a) :=
  fun k hf hg => (ha k hf hg).neg_left

def hom (U V : C) : AddSubgroup (∀ i, H (d.B i) U V) where
  carrier := {a | ∀ i, d.Good i (a i)}
  zero_mem' := fun i => d.good_zero i U V
  add_mem' ha hb i := d.good_add (ha i) (hb i)
  neg_mem' ha i := d.good_neg (ha i)

def old (a : Mor U V) : d.hom U V :=
  ⟨_, fun i => d.good_passive i a⟩

def seq (a : d.hom U V) (b : d.hom V W) : d.hom U W :=
  ⟨fun i => a.val i ≫ₐ b.val i, fun i => d.good_seq (a.property i) (b.property i)⟩

theorem seq_old (a : Mor U V) (b : Mor V W) :
    d.seq (d.old a) (d.old b) = d.old (a ≫ₐ b) :=
  Subtype.ext (funext fun i => (wl_seq (d.B i) a b).symm)

theorem old_add (a b : Mor U V) : d.old (a + b) = d.old a + d.old b :=
  Subtype.ext (funext fun i => tMap_add (aid (d.B i)) a b)

theorem old_zero (U V) : d.old (0 : Mor U V) = 0 :=
  Subtype.ext (funext fun i => (tLeft (d.B i)).map_zero U V)

/-- Active category from a family of batteries. -/
def D : Ac.{0} where
  Carrier := C
  Hom U V := d.hom U V
  id U := d.old (aid U)
  seq a b := d.seq a b
  id_seq a := by
    refine Subtype.ext (funext fun i => ?_)
    change _ ◁ₐ aid _ ≫ₐ a.val i = _
    rw [tMap_aid, Mor.aid_seq]
  seq_id a := by
    refine Subtype.ext (funext fun i => ?_)
    change a.val i ≫ₐ _ ◁ₐ aid _ = _
    rw [tMap_aid, Mor.seq_aid]
  seq_assoc a b c := Subtype.ext (funext fun i => Mor.seq_assoc (a.val i) (b.val i) (c.val i))
  add_seq a b c := Subtype.ext (funext fun i => Mor.add_seq (a.val i) (b.val i) (c.val i))
  seq_add a b c := Subtype.ext (funext fun i => Mor.seq_add (a.val i) (b.val i) (c.val i))
  zero := 0
  id_zero := by rw [Mor.aid_zero, old_zero]
  plus := bip
  fst := d.old bip.fst
  snd := d.old bip.snd
  inl := d.old bip.inl
  inr := d.old bip.inr
  inl_fst U V := by rw [seq_old, bip.inl_fst]
  inl_snd U V := by rw [seq_old, bip.inl_snd, old_zero]
  inr_fst U V := by rw [seq_old, bip.inr_fst, old_zero]
  inr_snd U V := by rw [seq_old, bip.inr_snd]
  total U V := by rw [seq_old, seq_old, ← old_add, bip.total]

def incl : AF C d.D where
  obj U := U
  map a := d.old a
  map_aid _ := rfl
  map_seq a b := (d.seq_old a b).symm
  map_add a b := d.old_add a b

def base (U : d.D) : C := U

variable {L M N : d.D}

def asHom (a : Mor L M) : d.hom (d.base L) (d.base M) := a

def eval (i : ι) : AF d.D C where
  obj L := d.B i ⊗ₒ d.base L
  map a := (d.asHom a).val i
  map_aid _ := tMap_aid _ _
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem ext {a b : Mor L M} (h : ∀ i, (d.eval i).map a = (d.eval i).map b) :
    a = b :=
  show d.asHom a = d.asHom b from Subtype.ext (funext h)

def F : Mor (d.incl X) (d.incl Y) :=
  show d.hom X Y from ⟨d.f, d.good_f⟩

def G : Mor (d.incl Y) (d.incl Z) :=
  show d.hom Y Z from ⟨d.g, d.good_g⟩

theorem good_map {W' : C} {i} {a : H (d.B i) U V} {b : H (d.B i) W W'}
    (ha : d.Good i a) (hb : d.Good i b) : d.Good i ((d.act i).map a b) :=
  fun k hf hg => (ha k hf hg).map_left (hb k hf hg)

def mul (L M : d.D) : d.D :=
  d.incl (d.base L ⊗ₒ d.base M)

def tmul {L' M' : d.D} (a : Mor L L') (b : Mor M M') :
    Mor (d.mul L M) (d.mul L' M') := by
  let s := d.asHom a
  let t := d.asHom b
  change d.hom (d.base L ⊗ₒ d.base M) (d.base L' ⊗ₒ d.base M')
  exact ⟨fun i => (d.act i).map (s.val i) (t.val i), fun i =>
    d.good_map (s.property i) (t.property i)⟩

theorem tmul_old {W' : C} (a : Mor U V) (b : Mor W W') :
    d.tmul (d.incl.map a) (d.incl.map b) = d.incl.map (a ⊗ₐ b) :=
  d.ext fun i => (d.act i).map_passive a b

/-- `ev` with passive object notation for applying Active lemmas. -/
def ev (i : ι) (a : Mor L M) : H (d.B i) (d.base L) (d.base M) :=
  (d.eval i).map a

theorem ev_comm {N' : d.D} (i) (a : Mor L M) (b : Mor N N') :
    (d.act i).Commute (d.ev i a) (d.ev i b) :=
  d.good_comm ((d.asHom a).property i) ((d.asHom b).property i)

theorem ev_wr (i) (a : Mor L M) (N : d.D) :
    d.ev i (d.tmul a (aid N)) = (d.act i).wr (d.ev i a) (d.base N) := by
  change (d.act i).map (d.ev i a) ((tLeft _).map (aid _)) = _
  rw [AF.map_aid, Active.map_aid]

theorem ev_wl (i) (L : d.D) (a : Mor M N) :
    d.ev i (d.tmul (aid L) a) = (d.act i).wl (d.base L) (d.ev i a) := by
  change (d.act i).map ((tLeft _).map (aid _)) (d.ev i a) = _
  rw [AF.map_aid, Active.aid_map]

theorem add_tmul {M' : d.D} (a a' : Mor L M) (b : Mor N M') :
    d.tmul (a + a') b = d.tmul a b + d.tmul a' b := by
  apply d.ext; intro i
  change (d.act i).map (d.ev i a + d.ev i a') (d.ev i b) = _
  rw [Active.map, Active.wr_add, Mor.add_seq]
  rfl

theorem tmul_add {M' : d.D} (a : Mor L M) (b b' : Mor N M') :
    d.tmul a (b + b') = d.tmul a b + d.tmul a b' := by
  apply d.ext; intro i
  change (d.act i).map (d.ev i a) (d.ev i b + d.ev i b') = _
  rw [Active.map, Active.wl_add, Mor.seq_add]
  rfl

def assoc (L M N : d.D) : IsoA (d.mul (d.mul L M) N) (d.mul L (d.mul M N)) :=
  d.incl.iso (tAssoc (d.base L) (d.base M) (d.base N))

def braid (L M : d.D) : IsoA (d.mul L M) (d.mul M L) :=
  d.incl.iso (tBraid (d.base L) (d.base M))

theorem assoc_nat {L' M' N' : d.D} (a : Mor L L') (b : Mor M M') (c : Mor N N') :
    d.tmul (d.tmul a b) c ≫ₐ (d.assoc L' M' N').hom =
      (d.assoc L M N).hom ≫ₐ d.tmul a (d.tmul b c) := by
  apply d.ext; intro i
  exact (d.act i).map_assoc (d.ev i a) (d.ev i b) (d.ev i c)

/-- Bring a pentagon from C. -/
theorem pentagon (L M N O : d.D) :
    d.tmul (d.assoc L M N).hom (aid O) ≫ₐ (d.assoc L _ O).hom ≫ₐ
      d.tmul (aid L) (d.assoc M N O).hom =
    (d.assoc (d.mul L M) N O).hom ≫ₐ (d.assoc L M (d.mul N O)).hom := by
  have h := congrArg d.incl.map (tPentagon (d.base L) (d.base M) (d.base N) (d.base O))
  simp only [AF.map_seq, ← tmul_old, AF.map_aid] at h
  exact h

def one : d.D := d.incl (tUnit C)

def lunit (L : d.D) : IsoA (d.mul d.one L) L :=
  d.incl.iso (tLUnit (d.base L))

def runit (L : d.D) : IsoA (d.mul L d.one) L :=
  d.incl.iso (tRUnit (d.base L))

theorem lunit_nat (a : Mor L M) :
    d.tmul (aid d.one) a ≫ₐ (d.lunit M).hom = (d.lunit L).hom ≫ₐ a := by
  apply d.ext; intro i
  change d.ev i (d.tmul (aid d.one) a) ≫ₐ d.ev i (d.lunit M).hom = _
  rw [d.ev_wl]
  exact (d.act i).wl_unit (d.ev i a)

theorem runit_nat (a : Mor L M) :
    d.tmul a (aid d.one) ≫ₐ (d.runit M).hom = (d.runit L).hom ≫ₐ a := by
  apply d.ext; intro i
  change d.ev i (d.tmul a (aid d.one)) ≫ₐ d.ev i (d.runit M).hom = _
  rw [d.ev_wr]
  exact (d.act i).wr_unit (d.ev i a)

instance : Tensor d.D where
  tUnit := d.one
  tObj := d.mul
  tMap := d.tmul
  tMap_aid L M := by
    have h := congrArg d.incl.map (tMap_aid (d.base L) (d.base M))
    simp only [← tmul_old, AF.map_aid] at h
    exact h
  tMap_seq a a' b b' := d.ext fun i =>
    (d.act i).map_seq (d.ev i a) (d.ev i a') (d.ev i b) (d.ev i b') (d.ev_comm i a' b)
  add_tMap := d.add_tmul
  tMap_add := d.tmul_add
  tAssoc := d.assoc
  tAssoc_nat := d.assoc_nat
  tPentagon := d.pentagon
  tBraid := d.braid
  tBraid_nat a b := d.ext fun i => (d.ev_comm i a b).braid
  tSymmetry L M := by
    have h := congrArg d.incl.map (tSymmetry (d.base L) (d.base M))
    simp only [AF.map_seq, AF.map_aid] at h
    exact h
  tHexagon L M N := by
    have h := congrArg d.incl.map (tHexagon (d.base L) (d.base M) (d.base N))
    simp only [AF.map_seq, ← tmul_old, AF.map_aid] at h
    exact h
  tLUnit := d.lunit
  tRUnit := d.runit
  tLUnit_nat := d.lunit_nat
  tRUnit_nat := d.runit_nat
  tTriangle L M := by
    have h := congrArg d.incl.map (tTriangle (d.base L) (d.base M))
    simp only [AF.map_seq, ← tmul_old, AF.map_aid] at h
    exact h

def inclT : TFun C d.D where
  toAF := d.incl
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat a b := StrictTFun.mul_nat (d.tmul_old a b).symm
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

end Data
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery
