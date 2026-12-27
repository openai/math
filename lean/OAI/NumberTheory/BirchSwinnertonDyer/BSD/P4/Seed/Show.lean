module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Cylinder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Chord

/-!
# Booking the wire

Fee, window lengths, and helpers on pane reading for the local
interpolation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3 P3.Odd SharedCat Log BSD.Bound _root_.CategoryTheory CategoryTheory Category

structure Show (R : Realization) (p : Nat.Primes) (β B : ℝ) where
  P : Primary
  short : P.Low
  high : Sense.effectCost p ≤ β

structure Take (R : Realization) (p : Nat.Primes) (β B : ℝ) extends Show R p β B where
  u : Request β B
  n : ℕ
  level : 1 ≤ n

variable {R : Realization} {p : Nat.Primes} {β B : ℝ}

lemma Show.pos (S : Show R p β B) : 0 ≤ β :=
  (Sense.effectCost_nonneg p).trans S.high

abbrev Show.take (S : Show R p β B) (i : Batch β B) : Take R p β B :=
  ⟨S, i.1, Batch.level i, le_max_right ..⟩

namespace Take

variable (k : Take R p β B)

abbrev c := Real.log k.u.a
abbrev v : Voice := ⟨k.P,k.c⟩

abbrev L := β * k.u.a
abbrev len := (k.n : ℝ) * k.L

lemma cash : 0 ≤ k.L := mul_nonneg k.pos k.u.pos.le
lemma tall : k.L ≤ k.len :=
  le_mul_of_one_le_left k.cash (by exact_mod_cast k.level)
lemma len_nonneg : 0 ≤ k.len := k.cash.trans k.tall

abbrev w : Loom R p := ⟨k.u.x, k.len, k.len_nonneg⟩

lemma exp : Real.exp k.c = k.u.a := Real.exp_log k.u.pos
lemma budget : Sense.effectCost p * Real.exp k.c ≤ k.L := by
  rw [exp]
  exact mul_le_mul_of_nonneg_right k.high k.u.pos.le

abbrev D := k.u.bg.atDepth k.u.lo
abbrev E (d : ℝ) := k.D + pRise p d
abbrev pole := k.E k.len

lemma width (d) : (k.E d).width = k.u.mass - k.u.lo + d := by
  simp [E,D,pRise,Request.mass]

lemma mono {d e} (le : d ≤ e) : k.E d ≤ k.E e := by
  intro x
  simp only [E,pRise,Pole.add_apply,Pole.smul_apply,Pole.atBase_apply,
    add_le_add_iff_left]
  split_ifs <;> simp [le]

lemma short_le : k.E k.L ≤ k.pole := k.mono k.tall

lemma fee : k.D + k.v.fee (k.w.table k.n) ≤ k.pole := by
  refine k.mono (d := k.n * Sense.effectCost p * Real.exp k.c) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left k.budget (Nat.cast_nonneg _)


abbrev support := R.palette.atSet {k.w.dir}
abbrev amp := RawOver.forget k.support ⋙ Raw.copies k.v.m

variable [R.World] {a : Place ℚ} {F G : Pole} {A : Pane a}

abbrev root := R.sWire k.w.dir
lemma binary : Rect.Binary 0 k.root := R.binary_sWire _

abbrev stack (F) := k.amp.obj (k.root.obj F)
abbrev W := k.stack k.pole
abbrev slot (A : Pane a) := k.amp.obj (A.obj k.root)
abbrev up (h : F ≤ G) : k.stack F ⟶ k.stack G := k.amp.map (k.root.go h)
abbrev note (A : Pane a) (F) : k.stack F ⟶ k.slot A := k.amp.map (A.read k.root F)
abbrev unwind (h : A.Matches F) (hw : F.width = A.depth.width) : k.slot A ⟶ k.stack F :=
  k.amp.map (Pane.readIso k.binary h hw).inv

@[reassoc] lemma up_note (le : F ≤ G) (h : A.Fits G) :
    k.up le ≫ k.note A G = k.note A F := by
  rw [up,note,← Functor.map_comp,Pane.go_read k.binary h]

@[reassoc] lemma note_unwind (h : A.Matches F) (hw : F.width = A.depth.width) :
    k.note A F ≫ k.unwind h hw = 𝟙 _ := by
  rw [note,unwind,← Functor.map_comp,← Pane.readIso_hom k.binary h hw,Iso.hom_inv_id,
    k.amp.map_id]

@[reassoc] lemma unwind_note (h : A.Matches F) (hw : F.width = A.depth.width) :
    k.unwind h hw ≫ k.note A F = 𝟙 _ := by
  rw [note,unwind,← Functor.map_comp,← Pane.readIso_hom k.binary h hw,Iso.inv_hom_id,
    k.amp.map_id]


abbrev crop (a) (b c d e : ℝ) : k.slot (Pane.band a b c) ⟶ k.slot (Pane.band a d e) :=
  k.amp.map (Pane.crop a k.root b c d e)

@[reassoc] lemma note_crop {b c d e} (l : d ≤ b) (r : e ≤ c)
    (h : (Pane.band a b c).Below F) :
    k.note (Pane.band a b c) F ≫ k.crop a b c d e = k.note (Pane.band a d e) F := by
  rw [note,crop,← Functor.map_comp,Pane.read_crop _ k.binary l r h]

abbrev pinch : (view (k.w.table k.n) k.D).obj ((k.w.table k.n).X k.v.w) ⟶
    (R.eye p k.n).obj k.W :=
  k.v.beta (k.w.table k.n) k.fee

end Take


namespace Batch

abbrev Low := Moderate (@size β B)

lemma small_of {f : Request β B → ℝ} (h : ExpLin Request.key f) :
    Low (fun i => f i.1) :=
  (h.moderate.comp Prod.fst).mono small

lemma small_a : Low (fun i : Batch β B => i.1.a) :=
  small_of Request.exp_a

lemma small_lo : Low (fun i : Batch β B => i.1.lo) :=
  small_of Request.exp_lo

lemma small_hi : Low (fun i : Batch β B => i.1.hi) :=
  small_of Request.exp_hi

lemma small_mass : Low (fun i : Batch β B => i.1.mass) :=
  small_of Request.exp_mass

lemma small_cut : Low (fun i : Batch β B => i.1.cut) :=
  small_of Request.exp_cut

lemma pool_x (i : Batch β B) : i.1.x ∈ pool i := Set.mem_insert ..

lemma span {s t : Batch β B → ℝ} (h : Low s) (k : Low t) :
    Low (fun i => (t i - s i)⁺) :=
  (k.sub h).max (.const ..)

lemma arch_width {s t : Batch β B → ℝ} (h : Low s) (k : Low t) :
    WidthOK bd (fun i => (AP (s i) (t i)).τ) :=
  WidthOK.band_iff.mpr ((span h k).scaled _)

lemma width_of {F : Batch β B → Pole} (h : Low (fun i => (F i).width)) :
    WidthOK bd F :=
  (h.max (.const ..)).scaled _

end Batch

namespace Show
open Batch

variable (S : Show R p β B)

lemma small_L : Low (fun i => (S.take i).L) :=
  (Moderate.const _ β).mul small_a

lemma small_len : Low (fun i => (S.take i).len) :=
  poly.moderate.mul S.small_L

lemma width {d : Batch β B → ℝ} (h : Low d) : WidthOK bd (fun i => (S.take i).E (d i)) :=
  width_of (((small_mass.sub small_lo).add h).congr (fun i => ((S.take i).width (d i)).symm))

lemma pole : WidthOK bd (fun i => (S.take i).pole) :=
  S.width S.small_len


lemma stage : Stage size Batch.pool (fun i => (S.take i).w) level :=
  ⟨⟨S.small_len.scaled _,pool_x⟩,
    fun i => ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),i.1.ne⟩,
    fun i => (S.take i).level,poly⟩

lemma amp {X Y : ∀ i, RawOver (S.take i).support}
    {f : ∀ i, X i ⟶ Y i} (h : R.plot.GoodOver bd f) :
    Safe (fun i => (S.take i).amp.map (f i)) :=
  (h.tidy.addCopy S.P.obj.ι).enlarge (fun i => R.live_of_mem (pool_x i))

variable [R.World] {F G : Batch β B → Pole} {a : Place ℚ} {A : Batch β B → Pane a}

lemma root : Tidy R.plot bd (fun i => (S.take i).root) :=
  R.tidy_sWire ..

lemma clean (h : WidthOK bd F) :
    Safe (fun i => 𝟙 ((S.take i).stack (F i))) :=
  S.amp (S.root.id h)

lemma clean_W : Safe (fun i => 𝟙 ((S.take i).W)) :=
  S.clean S.pole

lemma up (h : WidthOK bd G) (le : ∀ i, F i ≤ G i) :
    Safe (fun i => (S.take i).up (le i)) :=
  S.amp (S.root.go h le)


lemma note (h : WidthOK bd F) (hw : WidthOK bd (fun i => (A i).τ))
    (g : ∀ i, (A i).Fits (F i)) :
    Safe (fun i => (S.take i).note (A i) (F i)) :=
  S.amp (S.root.pane_read h hw g)

lemma unwind (h : WidthOK bd F) (g : ∀ i, (A i).Matches (F i))
    (w : ∀ i, (F i).width = (A i).depth.width) :
    Safe (fun i => (S.take i).unwind (g i) (w i)) :=
  S.amp (S.root.pane_readIso_inv h g w)

lemma crop {b c d e : Batch β B → ℝ}
    (h : WidthOK bd (fun i => (Pane.band a (b i) (c i)).τ))
    (g : WidthOK bd (fun i => (Pane.band a (d i) (e i)).τ)) :
    Safe (fun i => (S.take i).crop a (b i) (c i) (d i) (e i)) :=
  S.amp (S.root.crop h g)

end Show
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
