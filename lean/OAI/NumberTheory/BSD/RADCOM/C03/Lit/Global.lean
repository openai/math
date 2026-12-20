module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Domains
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.BudgetLocal

/-! # Primitive and global domains -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mold.Mat

open Filter Budget

variable {X Y Z T : Mold} {A A' : X.Mat Y} {g h : Ground}

/-- The global budget of a global matrix. -/
lemma Global.bounded (ha : A.Global g) : Paid (entries A) := ha.paid

lemma Good.global {d : Bill} (ha : A.Good g) (hp : Pays d (entries A)) :
    A.Global g :=
  ⟨ha,hp.paid⟩

lemma Global.congr (ha : A.Global g) (e : A ≈ₘ A') : A'.Global g :=
  ⟨ha.toGood.congr e, ent_same ha.bounded e⟩

lemma Global.mono (ha : A.Global g) (le : g ≤ h) : A.Global h :=
  ⟨ha.toGood.mono le, ha.paid⟩

lemma Global.eventually (ha : A.Global g) : ∀ᶠ (F : NF) in g.viaNF, A.Global F :=
  ha.toGood.eventually.mono fun _ h => ⟨h, ha.paid⟩

lemma global_zero (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade) :
    (0 : X.Mat Y).Global g :=
  ⟨good_zero hx hy hd, ent_zero (P := Paid)⟩

lemma global_id (hx : X.Good g) : X.id.Global g :=
  (good_id hx).global hx.pays

lemma global_move (m : Move X Y) (hx : X.Good g) (hy : Y.Good g) :
    m.mat.Global g :=
  (m.good hx hy).global (by rw [m.entries_mat]; exact hx.pays)

lemma Global.add (ha : A.Global g) (ha' : A'.Global g) :
    (A+A').Global g :=
  ⟨ha.toGood.add ha'.toGood, ent_add ha.bounded ha'.bounded⟩

lemma Global.neg (ha : A.Global g) : (-A).Global g :=
  ⟨ha.toGood.neg, ent_neg ha.bounded⟩

lemma Global.comp {B : Z.Mat X} (ha : A.Global g) (hb : B.Global g) :
    (A ⊚ₘ B).Global g :=
  ⟨ha.toGood.comp hb.toGood, ent_comp ha.bounded hb.bounded ha.src⟩

lemma Global.ten {B : Z.Mat T} (ha : A.Global g) (hb : B.Global g) :
    (A.ten B).Global g :=
  ⟨ha.toGood.ten hb.toGood, ent_ten ha.bounded hb.bounded⟩

lemma Global.pair {B : X.Mat Z} (ha : A.Global g) (hb : B.Global g) :
    (A.pair B).Global g :=
  ⟨ha.toGood.pair hb.toGood, ent_pair ha.bounded hb.bounded⟩

lemma Global.copair {B : Z.Mat Y} (ha : A.Global g) (hb : B.Global g) :
    (A.copair B).Global g :=
  ⟨ha.toGood.copair hb.toGood, ent_copair ha.bounded hb.bounded⟩

instance : Domains (Mold.Good g) (fun A => A.Global g) where
  src h := h.src
  tgt h := h.tgt
  good h := h.toGood.mono le_top
  congr := Global.congr
  id := global_id
  zero := global_zero
  add := Global.add
  neg := Global.neg
  comp := Global.comp
  ten := Global.ten
  pair := Global.pair
  copair := Global.copair
  move := global_move

lemma Global.sub (ha : A.Global g) (ha' : A'.Global g) :
    (A-A').Global g :=
  Domains.sub (adm := fun A => A.Global g) ha ha'

lemma Global.smul {x : ℕ → KB} (ha : A.Global g) (hx : (num x).Global g) :
    (x • A).Global g :=
  Domains.smul (adm := fun A => A.Global g) hx ha

lemma global_sum {ι : Type*} {s : Finset ι} {A : ι → X.Mat Y}
    (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade)
    (h : ∀ i ∈ s, (A i).Global g) :
    (∑ i ∈ s, A i).Global g :=
  Domains.sum (adm := fun A => A.Global g) hx hy hd h

lemma Global.both {B : Z.Mat T} (ha : A.Global g) (hb : B.Global g)
    (hd : X.grade = Z.grade) :
    (A.both B).Global g :=
  Domains.both (adm := fun A => A.Global g) ha hb hd

lemma global_fst (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade) :
    (fst X Y).Global g :=
  Domains.fst (adm := fun A => A.Global g) hx hy hd

lemma global_snd (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade) :
    (snd X Y).Global g :=
  Domains.snd (adm := fun A => A.Global g) hx hy hd

lemma global_inl (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade) :
    (inl X Y).Global g :=
  Domains.inl (adm := fun A => A.Global g) hx hy hd

lemma global_inr (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade) :
    (inr X Y).Global g :=
  Domains.inr (adm := fun A => A.Global g) hx hy hd

lemma global_swap (hx : X.Good g) (hy : Y.Good g) :
    (swap X Y).Global g :=
  Domains.swap (adm := fun A => A.Global g) hx hy

lemma global_assoc (hx : X.Good g) (hy : Y.Good g) (hz : Z.Good g) :
    (assoc X Y Z).Global g :=
  Domains.assoc (adm := fun A => A.Global g) hx hy hz

lemma global_lunit (hx : X.Good g) :
    (lunit X).Global g :=
  Domains.lunit (adm := fun A => A.Global g) hx

lemma global_runit (hx : X.Good g) :
    (runit X).Global g :=
  Domains.runit (adm := fun A => A.Global g) hx

lemma global_num {x : ℕ → KB} :
    (num x).Global g ↔ Based g (scalar x) ∧ Paid (scalar x) :=
  ⟨fun h => ⟨good_num.mp h.toGood, by simpa using h.bounded⟩,
    fun h => ⟨good_num.mpr h.1, by rw [entries_num]; exact h.2⟩⟩

lemma global_sandwich (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade)
    (h : Based g (entries A)) (hp : Paid (entries A)) : A.sandwich.Global g := by
  obtain ⟨_,hp⟩ := hp
  exact (good_sandwich hx hy hd h).global (pays_sandwich hx hy hp)

lemma Prim.good (ha : A.Prim g) : A.Good g :=
  good_basic ha.src ha.tgt ha.grade ha.based

lemma Prim.global (ha : A.Prim g) : A.Global g :=
  ha.good.global ha.paid.choose_spec

lemma Prim.whole (ha : A.Prim g) : Whole (entries A) :=
  whole_entries.mpr ha.integral

lemma Global.prim (ha : A.Global g) (hx : X.Basic) (hy : Y.Basic)
    (hw : Whole (entries A)) : A.Prim g :=
  ⟨hx,hy,ha.grade,ha.based,whole_entries.mp hw, hw.exists_pays_arch ha.based ha.bounded⟩

lemma Prim.congr (ha : A.Prim g) (e : A ≈ₘ A') : A'.Prim g :=
  (ha.global.congr e).prim ha.src ha.tgt (ent_same ha.whole e)

lemma Prim.mono (ha : A.Prim g) (le : g ≤ h) : A.Prim h :=
  (ha.global.mono le).prim ha.src ha.tgt ha.whole

lemma Prim.eventually (ha : A.Prim g) : ∀ᶠ (F : NF) in g.viaNF, A.Prim F :=
  ha.global.eventually.mono fun _ h => h.prim ha.src ha.tgt ha.whole

lemma prim_zero (hx : X.Basic) (hy : Y.Basic) (hd : X.grade = Y.grade) :
    (0 : X.Mat Y).Prim g :=
  (global_zero (hx.good g) (hy.good g) hd).prim hx hy ent_zero

lemma prim_id (hx : X.Basic) : X.id.Prim g :=
  (global_id (hx.good g)).prim hx hx hx.ent_id

lemma prim_move (m : Move X Y) (hx : X.Basic) (hy : Y.Basic) :
    m.mat.Prim g :=
  (global_move m (hx.good g) (hy.good g)).prim hx hy (by rw [m.entries_mat]; exact hx.ent_id)

lemma Prim.add (ha : A.Prim g) (ha' : A'.Prim g) :
    (A+A').Prim g :=
  (ha.global.add ha'.global).prim ha.src ha.tgt (ent_add ha.whole ha'.whole)

lemma Prim.neg (ha : A.Prim g) : (-A).Prim g :=
  ha.global.neg.prim ha.src ha.tgt (ent_neg ha.whole)

lemma Prim.comp {B : Z.Mat X} (ha : A.Prim g) (hb : B.Prim g) :
    (A ⊚ₘ B).Prim g :=
  (ha.global.comp hb.global).prim hb.src ha.tgt (ent_comp ha.whole hb.whole ha.good.src)

lemma Prim.ten {B : Z.Mat T} (ha : A.Prim g) (hb : B.Prim g) : (A.ten B).Prim g :=
  (ha.global.ten hb.global).prim (ha.src.mul hb.src) (ha.tgt.mul hb.tgt)
    (ent_ten ha.whole hb.whole)

lemma Prim.pair {B : X.Mat Z} (ha : A.Prim g) (hb : B.Prim g) :
    (A.pair B).Prim g :=
  (ha.global.pair hb.global).prim ha.src (ha.tgt.add hb.tgt (ha.grade.symm.trans hb.grade))
    (ent_pair ha.whole hb.whole)

lemma Prim.copair {B : Z.Mat Y} (ha : A.Prim g) (hb : B.Prim g) :
    (A.copair B).Prim g :=
  (ha.global.copair hb.global).prim (ha.src.add hb.src (ha.grade.trans hb.grade.symm)) ha.tgt
    (ent_copair ha.whole hb.whole)

instance : Domains (Mold.Basic) (fun A => A.Prim g) where
  src h := h.src
  tgt h := h.tgt
  good h := h.good.mono le_top
  congr := Prim.congr
  id := prim_id
  zero := prim_zero
  add := Prim.add
  neg := Prim.neg
  comp := Prim.comp
  ten := Prim.ten
  pair := Prim.pair
  copair := Prim.copair
  move := prim_move

lemma Prim.sub (ha : A.Prim g) (ha' : A'.Prim g) :
    (A-A').Prim g :=
  Domains.sub (adm := fun A => A.Prim g) ha ha'

lemma Prim.smul {x : ℕ → KB} (ha : A.Prim g) (hx : (num x).Prim g) :
    (x • A).Prim g :=
  Domains.smul (adm := fun A => A.Prim g) hx ha

lemma prim_sum {ι : Type*} {s : Finset ι} {A : ι → X.Mat Y}
    (hx : X.Basic) (hy : Y.Basic) (hd : X.grade = Y.grade)
    (h : ∀ i ∈ s, (A i).Prim g) :
    (∑ i ∈ s, A i).Prim g :=
  Domains.sum (adm := fun A => A.Prim g) hx hy hd h

lemma Prim.both {B : Z.Mat T} (ha : A.Prim g) (hb : B.Prim g)
    (hd : X.grade = Z.grade) :
    (A.both B).Prim g :=
  Domains.both (adm := fun A => A.Prim g) ha hb hd

lemma prim_fst (hx : X.Basic) (hy : Y.Basic) (hd : X.grade = Y.grade) :
    (fst X Y).Prim g :=
  Domains.fst (adm := fun A => A.Prim g) hx hy hd

lemma prim_snd (hx : X.Basic) (hy : Y.Basic) (hd : X.grade = Y.grade) :
    (snd X Y).Prim g :=
  Domains.snd (adm := fun A => A.Prim g) hx hy hd

lemma prim_inl (hx : X.Basic) (hy : Y.Basic) (hd : X.grade = Y.grade) :
    (inl X Y).Prim g :=
  Domains.inl (adm := fun A => A.Prim g) hx hy hd

lemma prim_inr (hx : X.Basic) (hy : Y.Basic) (hd : X.grade = Y.grade) :
    (inr X Y).Prim g :=
  Domains.inr (adm := fun A => A.Prim g) hx hy hd

lemma prim_swap (hx : X.Basic) (hy : Y.Basic) :
    (swap X Y).Prim g :=
  Domains.swap (adm := fun A => A.Prim g) hx hy

lemma prim_assoc (hx : X.Basic) (hy : Y.Basic) (hz : Z.Basic) :
    (assoc X Y Z).Prim g :=
  Domains.assoc (adm := fun A => A.Prim g) hx hy hz

lemma prim_lunit (hx : X.Basic) :
    (lunit X).Prim g :=
  Domains.lunit (adm := fun A => A.Prim g) hx

lemma prim_runit (hx : X.Basic) :
    (runit X).Prim g :=
  Domains.runit (adm := fun A => A.Prim g) hx

lemma prim_num {x : ℕ → KB} :
    (num x).Prim g ↔ Based g (scalar x) ∧ Paid (scalar x) ∧ Whole (scalar x) :=
  ⟨fun h => ⟨(global_num.mp h.global).1, (global_num.mp h.global).2, by simpa using h.whole⟩,
   fun h => (global_num.mpr ⟨h.1,h.2.1⟩).prim basic_one basic_one (by simpa using h.2.2)⟩

end OAI.NumberTheory.BSD.RADCOM.Mold.Mat
