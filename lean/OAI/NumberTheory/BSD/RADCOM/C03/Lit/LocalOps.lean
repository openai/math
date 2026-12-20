module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Local
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Global

/-! # Local matrices -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mold
open Filter Budget

variable {X Y Z T : Mold} {r : RP} {S R : Zone r} {g : Ground} {c d : ℝ}
variable {A A' : X.Mat Y}

lemma Good.low (hx : X.Good g) (v : Abs r) : Low v 0 (entries X.id) :=
  hx.pays.low hx.based v

namespace Mat

lemma Good.loc {a : Bill} (ha : A.Good g) (hp : Pays a (entries A))
    (le : ∀ v ∈ S, a v ≤ c) :
    A.Local S c :=
  ⟨ha.mono le_top, fun v hv => (hp.low ha.based v).mono (le v hv)⟩

lemma low_sandwich (hx : X.Good g) (hy : Y.Good g) {v : Abs r}
    (h : Low v c (entries A)) :
    Low v c (entries A.sandwich) := by
  simpa [sandwich] using ent_comp (hy.low v) (ent_comp h (hx.low v) hx) hy

lemma local_sandwich (hx : X.Good ⊤) (hy : Y.Good ⊤) (hd : X.grade = Y.grade)
    (h : Based ⊤ (entries A)) (l : ∀ v ∈ S, Low v c (entries A)) :
    A.sandwich.Local S c :=
  ⟨good_sandwich hx hy hd h, fun v hv => low_sandwich hx hy (l v hv)⟩

lemma local_zero (hx : X.Good ⊤) (hy : Y.Good ⊤) (hd : X.grade = Y.grade) :
    (0 : X.Mat Y).Local S c :=
  ⟨good_zero hx hy hd, fun _ _ => ent_zero⟩

lemma local_num {x : ℕ → KB} :
    (num x).Local S c ↔ Based ⊤ (scalar x) ∧ ∀ v ∈ S, Low v c (scalar x) :=
  ⟨fun h => ⟨good_num.mp h.toGood, by simpa using h.low⟩,
    fun h => ⟨good_num.mpr h.1, by simpa using h.2⟩⟩

lemma local_id (hx : X.Good ⊤) : X.id.Local S 0 :=
  ⟨good_id hx, fun v _ => hx.low v⟩

lemma local_move (m : Move X Y) (hx : X.Good ⊤) (hy : Y.Good ⊤) :
    m.mat.Local S 0 :=
  ⟨m.good hx hy, fun v _ => by rw [m.entries_mat]; exact hx.low v⟩

namespace Local

lemma shrink (ha : A.Local S c) (le : R ≤ S) : A.Local R c :=
  ⟨ha.toGood, fun v hv => ha.low v (le hv)⟩

lemma mono (ha : A.Local S c) (le : c ≤ d) : A.Local S d :=
  ⟨ha.toGood, fun v hv => (ha.low v hv).mono le⟩

lemma sup (ha : A.Local S c) (ha' : A.Local R c) : A.Local (S ⊔ R) c :=
  ⟨ha.toGood, fun v hv => hv.elim (ha.low v) (ha'.low v)⟩

lemma low_all (ha : A.Local (⊤ : Zone r) c) (v : Abs r) :
    Low v c (entries A) := ha.low v (by simp)

lemma congr (ha : A.Local S c) (e : A ≈ₘ A') : A'.Local S c :=
  ⟨ha.toGood.congr e, fun v hv => ent_same (ha.low v hv) e⟩

lemma add (ha : A.Local S c) (ha' : A'.Local S c) : (A+A').Local S c :=
  ⟨ha.toGood.add ha'.toGood, fun v hv => ent_add (ha.low v hv) (ha'.low v hv)⟩

lemma neg (ha : A.Local S c) : (-A).Local S c :=
  ⟨ha.toGood.neg, fun v hv => ent_neg (ha.low v hv)⟩

lemma sub (ha : A.Local S c) (ha' : A'.Local S c) : (A-A').Local S c := by
  rw [sub_eq_add_neg]
  exact ha.add ha'.neg

lemma pair {B : X.Mat Z} (ha : A.Local S c) (hb : B.Local S c) :
    (A.pair B).Local S c :=
  ⟨ha.toGood.pair hb.toGood, fun v hv => ent_pair (ha.low v hv) (hb.low v hv)⟩

lemma copair {B : Z.Mat Y} (ha : A.Local S c) (hb : B.Local S c) :
    (A.copair B).Local S c :=
  ⟨ha.toGood.copair hb.toGood, fun v hv => ent_copair (ha.low v hv) (hb.low v hv)⟩

lemma both {B : Z.Mat T} (ha : A.Local S c) (hb : B.Local S c)
    (hd : X.grade = Z.grade) :
    (A.both B).Local S c :=
  ⟨Domains.both (adm := fun C => C.Good ⊤) ha.toGood hb.toGood hd,
    fun v hv => ent_both (ha.low v hv) (hb.low v hv)⟩

lemma smul {x : ℕ → KB} (ha : A.Local S c) (hx : (num x).Local S d) :
    (x • A).Local S (d+c) :=
  let h := local_num.mp hx
  ⟨ha.toGood.smul h.1, fun v hv => ent_smul (h.2 v hv) (ha.low v hv)⟩

lemma comp {B : Z.Mat X} (ha : A.Local S c) (hb : B.Local S d) :
    (A ⊚ₘ B).Local S (c+d) :=
  ⟨ha.toGood.comp hb.toGood, fun v hv => ent_comp (ha.low v hv) (hb.low v hv) ha.src⟩

lemma ten {B : Z.Mat T} (ha : A.Local S c) (hb : B.Local S d) :
    (A.ten B).Local S (c+d) :=
  ⟨ha.toGood.ten hb.toGood, fun v hv => ent_ten (ha.low v hv) (hb.low v hv)⟩

lemma comp0 {B : Z.Mat X} (ha : A.Local S 0) (hb : B.Local S 0) :
    (A ⊚ₘ B).Local S 0 := by simpa using ha.comp hb

lemma ten0 {B : Z.Mat T} (ha : A.Local S 0) (hb : B.Local S 0) :
    (A.ten B).Local S 0 := by simpa using ha.ten hb

end Local

lemma local_sum {ι : Type*} {s : Finset ι} {A : ι → X.Mat Y}
    (hx : X.Good ⊤) (hy : Y.Good ⊤) (hd : X.grade = Y.grade)
    (h : ∀ i ∈ s, (A i).Local S c) :
    (∑ i ∈ s, A i).Local S c :=
  Finset.sum_induction _ _ (fun _ _ => Local.add) (local_zero hx hy hd) h

instance : Domains (Mold.Good ⊤) (fun A => A.Local S 0) where
  src h := h.src
  tgt h := h.tgt
  good := Local.toGood
  congr := Local.congr
  id := local_id
  zero := local_zero
  add := Local.add
  neg := Local.neg
  comp := Local.comp0
  ten := Local.ten0
  pair := Local.pair
  copair := Local.copair
  move := local_move

lemma local_fst (hx : X.Good ⊤) (hy : Y.Good ⊤) (hd : X.grade = Y.grade) :
    (fst X Y).Local S 0 :=
  Domains.fst (adm := fun A => A.Local S 0) hx hy hd

lemma local_snd (hx : X.Good ⊤) (hy : Y.Good ⊤) (hd : X.grade = Y.grade) :
    (snd X Y).Local S 0 :=
  Domains.snd (adm := fun A => A.Local S 0) hx hy hd

lemma local_inl (hx : X.Good ⊤) (hy : Y.Good ⊤) (hd : X.grade = Y.grade) :
    (inl X Y).Local S 0 :=
  Domains.inl (adm := fun A => A.Local S 0) hx hy hd

lemma local_inr (hx : X.Good ⊤) (hy : Y.Good ⊤) (hd : X.grade = Y.grade) :
    (inr X Y).Local S 0 :=
  Domains.inr (adm := fun A => A.Local S 0) hx hy hd

lemma local_swap (hx : X.Good ⊤) (hy : Y.Good ⊤) :
    (swap X Y).Local S 0 :=
  Domains.swap (adm := fun A => A.Local S 0) hx hy

lemma local_assoc (hx : X.Good ⊤) (hy : Y.Good ⊤) (hz : Z.Good ⊤) :
    (assoc X Y Z).Local S 0 :=
  Domains.assoc (adm := fun A => A.Local S 0) hx hy hz

lemma local_lunit (hx : X.Good ⊤) :
    (lunit X).Local S 0 :=
  Domains.lunit (adm := fun A => A.Local S 0) hx

lemma local_runit (hx : X.Good ⊤) :
    (runit X).Local S 0 :=
  Domains.runit (adm := fun A => A.Local S 0) hx

end Mat
end OAI.NumberTheory.BSD.RADCOM.Mold
