module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.MatOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.BudgetMatrix

/-! # Good molds and matrices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mold

open Filter Budget

variable {X Y Z T : Mold} {k : ℕ} {m n : ℕ → ℕ} {g h : Ground}

lemma Fits.subexp (hm : Fits k m) : Subexp m := by
  obtain ⟨C,h⟩ := hm
  exact ((subexp_const C).mul ((subexp_id.pow 2).pow k)).down h

lemma Fits.smaller (hn : Fits k n) (h : m ≤ᶠ[divFilter] n) : Fits k m := by
  obtain ⟨C,k⟩ := hn
  exact ⟨C,(h.and k).mono fun _ p => p.1.trans p.2⟩

lemma Fits.add (hm : Fits k m) (hn : Fits k n) : Fits k (fun D => m D + n D) := by
  obtain ⟨C,h⟩ := hm
  obtain ⟨C',h'⟩ := hn
  refine ⟨C+C',?_⟩
  filter_upwards [h,h'] with D h h'
  rw [add_mul]
  exact Nat.add_le_add h h'

lemma Fits.mul {l} (hm : Fits k m) (hn : Fits l n) :
    Fits (k+l) (fun D => m D * n D) := by
  obtain ⟨C,h⟩ := hm
  obtain ⟨C',h'⟩ := hn
  refine ⟨C*C',?_⟩
  filter_upwards [h,h'] with D h h'
  rw [pow_add,mul_mul_mul_comm C]
  exact Nat.mul_le_mul h h'

@[simp] lemma card_one (D : ℕ) : Fintype.card ((1 : Mold).ix D) = 1 := Fintype.card_unit

@[simp] lemma card_block (D : ℕ) : Fintype.card (block.ix D) = D^2 := Fintype.card_fin _

@[simp] lemma card_atom (k n e) (D : ℕ) : Fintype.card ((atom k n e).ix D) = n D :=
  Fintype.card_fin _

@[simp] lemma card_plain (k n) (D : ℕ) : Fintype.card ((plain k n).ix D) = n D :=
  Fintype.card_fin _

@[simp] lemma card_add (D : ℕ) :
    Fintype.card ((X+Y).ix D) = Fintype.card (X.ix D) + Fintype.card (Y.ix D) :=
  Fintype.card_sum (α := X.ix D) (β := Y.ix D)

@[simp] lemma card_mul (D : ℕ) :
    Fintype.card ((X*Y).ix D) = Fintype.card (X.ix D) * Fintype.card (Y.ix D) :=
  Fintype.card_prod (X.ix D) (Y.ix D)

lemma Basic.good (h : X.Basic) (g : Ground) : X.Good g := by
  induction X <;> simp_all

lemma Basic.id_eq_one (h : X.Basic) : X.id = 1 := by
  induction X <;> simp_all [id_add,id_mul,id_one,id_block]

lemma Good.fits (h : X.Good g) :
    Fits X.grade (fun D => Fintype.card (X.ix D)) := by
  induction X with
  | one => exact ⟨1,by simp⟩
  | block => exact ⟨1,by simp⟩
  | atom => simpa using h.1
  | add X Y hx hy => simpa using (hx h.1).add (h.2.2.symm ▸ hy h.2.1)
  | mul X Y hx hy => simpa using (hx h.1).mul (hy h.2)

lemma Good.subexp (h : X.Good g) :
    Subexp (fun D => Fintype.card (X.ix D)) := h.fits.subexp

@[simp] lemma good_plain : (plain k n).Good g ↔ Fits k n :=
  ⟨fun h => h.1, fun h => ⟨h, ent_one, ent_one, by simp⟩⟩

lemma Good.mono (hx : X.Good g) (le : g ≤ h) : X.Good h := by
  induction X with
  | atom => exact ⟨hx.1,hx.2.1.mono le,hx.2.2⟩
  | _ => simp_all

lemma Good.eventually (hx : X.Good g) : ∀ᶠ (F : NF) in g.viaNF, X.Good F := by
  induction X with
  | one | block => simp
  | atom => exact hx.2.1.eventually.mono fun _ h => ⟨hx.1,h,hx.2.2⟩
  | add _ _ l r =>
    exact ((l hx.1).and (r hx.2.1)).mono fun _ p => ⟨p.1,p.2,hx.2.2⟩
  | mul _ _ l r => exact (l hx.1).and (r hx.2)

variable {P Q R : Test} {A : X.Mat Y}

lemma ent_same [Stable P] {A' : X.Mat Y} (h : P (entries A)) (e : A ≈ₘ A') :
    P (entries A') :=
  ent_congr h e

lemma ent_comp [Times P Q R] [Stable R] {C : Z.Mat X}
    (ha : P (entries A)) (hc : Q (entries C)) (hx : X.Good g) :
    R (entries (A ⊚ₘ C)) :=
  ent_mul ha hc hx.subexp

lemma ent_ten [Times P Q R] [Stable R] {B : Z.Mat T}
    (ha : P (entries A)) (hb : Q (entries B)) :
    R (entries (A.ten B)) :=
  ent_kron ha hb

lemma ent_pair [Stable P] {B : X.Mat Z}
    (ha : P (entries A)) (hb : P (entries B)) :
    P (entries (A.pair B)) :=
  ent_rows ha hb

lemma ent_copair [Stable P] {B : Z.Mat Y}
    (ha : P (entries A)) (hb : P (entries B)) :
    P (entries (A.copair B)) :=
  ent_cols ha hb

lemma ent_both [Stable P] {B : Z.Mat T}
    (ha : P (entries A)) (hb : P (entries B)) :
    P (entries (A.both B)) := by
  rw [Mat.both_pair]
  exact ent_pair (ent_copair ha ent_zero) (ent_copair ent_zero hb)

lemma ent_perm [Stable P] (e : ∀ D, X.ix D ≃ Y.ix D)
    (h : P (entries X.id)) : P (entries (Mat.perm e)) :=
  ent_submatrix h (fun D => (e D).symm) (fun _ => _root_.id)

lemma Good.based (h : X.Good g) : Based g (entries X.id) := by
  induction X with
  | one | block => exact ent_one
  | atom => exact h.2.1
  | add _ _ hx hy => exact ent_both (hx h.1) (hy h.2.1)
  | mul _ _ hx hy => exact ent_ten (hx h.1) (hy h.2)

lemma Good.pays (h : X.Good g) : Pays 0 (entries X.id) := by
  induction X with
  | one | block => exact ent_one
  | atom => exact h.2.2.1
  | add _ _ hx hy => exact ent_both (hx h.1) (hy h.2.1)
  | mul _ _ hx hy => simpa [id_mul] using ent_ten (hx h.1) (hy h.2)

lemma Good.idem (h : X.Good g) : X.id ⊚ₘ X.id ≈ₘ X.id := by
  induction X with
  | one => rw [one_eq, id_one, Mat.one_comp]; exact .refl _
  | block => rw [id_block, Mat.one_comp]; exact .refl _
  | atom => exact h.2.2.2
  | add _ _ hx hy =>
    rw [add_eq, id_add, Mat.both_comp_both]
    exact (hx h.1).both (hy h.2.1)
  | mul _ _ hx hy =>
    rw [mul_eq, id_mul, Mat.ten_comp_ten]
    exact (hx h.1).ten (hy h.2)

lemma Basic.ent_id [Stable P] [HasOne P] (h : X.Basic) :
    P (entries X.id) := by
  rw [h.id_eq_one]
  exact ent_one

namespace Mat

variable {A' : X.Mat Y}

lemma Good.id_comp (h : A.Good g) : Y.id ⊚ₘ A ≈ₘ A := h.left
lemma Good.comp_id (h : A.Good g) : A ⊚ₘ X.id ≈ₘ A := h.right

lemma good_id (hx : X.Good g) : X.id.Good g :=
  ⟨hx, hx, rfl, hx.based, hx.idem, hx.idem⟩

/-- Constructor using eventual composition identities. -/
lemma good_mk (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade)
    (hb : Based g (entries A)) (hl : Y.id ⊚ₘ A ≈ₘ A) (hr : A ⊚ₘ X.id ≈ₘ A) :
    A.Good g :=
  ⟨hx,hy,hd,hb,hl,hr⟩

lemma Good.congr (h : A.Good g) (e : A ≈ₘ A') : A'.Good g :=
  good_mk h.src h.tgt h.grade (ent_same h.based e)
    ((e.symm.whiskerLeft _).trans (h.id_comp.trans e))
    ((e.symm.whiskerRight _).trans (h.comp_id.trans e))

lemma Good.mono (ha : A.Good g) (le : g ≤ h) : A.Good h :=
  ⟨ha.src.mono le, ha.tgt.mono le, ha.grade, ha.based.mono le, ha.left, ha.right⟩

lemma Good.eventually (h : A.Good g) : ∀ᶠ (F : NF) in g.viaNF, A.Good F := by
  filter_upwards [h.src.eventually, h.tgt.eventually, h.based.eventually] with F hx hy hb
  exact ⟨hx,hy,h.grade,hb,h.left,h.right⟩

lemma good_zero (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade) :
    (0 : X.Mat Y).Good g :=
  good_mk hx hy hd ent_zero (by rw [comp_zero]; exact .refl _) (by rw [zero_comp]; exact .refl _)

lemma Good.add (ha : A.Good g) (ha' : A'.Good g) : (A + A').Good g :=
  good_mk ha.src ha.tgt ha.grade (ent_add ha.based ha'.based)
    (by rw [comp_add]; exact ha.id_comp.add ha'.id_comp)
    (by rw [add_comp]; exact ha.comp_id.add ha'.comp_id)

lemma Good.neg (ha : A.Good g) : (-A).Good g :=
  good_mk ha.src ha.tgt ha.grade (ent_neg ha.based)
    (by rw [comp_neg]; exact ha.id_comp.neg)
    (by rw [neg_comp]; exact ha.comp_id.neg)

lemma Good.sub (ha : A.Good g) (ha' : A'.Good g) : (A - A').Good g := by
  rw [sub_eq_add_neg]
  exact ha.add ha'.neg

lemma Good.smul (ha : A.Good g) {x : ℕ → KB} (hx : Based g (scalar x)) :
    (x • A).Good g :=
  good_mk ha.src ha.tgt ha.grade (ent_smul hx ha.based)
    (by rw [comp_smul]; exact ha.id_comp.smul _)
    (by rw [smul_comp]; exact ha.comp_id.smul _)

lemma Good.comp {B : Z.Mat X} (ha : A.Good g) (hb : B.Good g) :
    (A ⊚ₘ B).Good g :=
  good_mk hb.src ha.tgt (hb.grade.trans ha.grade) (ent_comp ha.based hb.based ha.src)
    (by rw [← comp_assoc]; exact ha.id_comp.whiskerRight _)
    (by rw [comp_assoc]; exact hb.comp_id.whiskerLeft _)

lemma Good.ten {B : Z.Mat T} (ha : A.Good g) (hb : B.Good g) :
    (A.ten B).Good g :=
  good_mk (ha.src.mul hb.src) (ha.tgt.mul hb.tgt) (by simp [ha.grade, hb.grade])
    (ent_ten ha.based hb.based)
    (by rw [id_mul, ten_comp_ten]; exact ha.id_comp.ten hb.id_comp)
    (by rw [id_mul, ten_comp_ten]; exact ha.comp_id.ten hb.comp_id)

lemma Good.pair {B : X.Mat Z} (ha : A.Good g) (hb : B.Good g) :
    (A.pair B).Good g :=
  good_mk ha.src (ha.tgt.add hb.tgt (ha.grade.symm.trans hb.grade)) ha.grade
    (ent_pair ha.based hb.based)
    (by rw [id_add,both_comp_pair]; exact ha.id_comp.pair hb.id_comp)
    (by rw [pair_comp]; exact ha.comp_id.pair hb.comp_id)

lemma Good.copair {B : Z.Mat Y} (ha : A.Good g) (hb : B.Good g) :
    (A.copair B).Good g :=
  good_mk (ha.src.add hb.src (ha.grade.trans hb.grade.symm)) ha.tgt ha.grade
    (ent_copair ha.based hb.based)
    (by rw [comp_copair]; exact ha.id_comp.copair hb.id_comp)
    (by rw [id_add,copair_comp_both]; exact ha.comp_id.copair hb.comp_id)

/-- Constructor when identities are ones (e.g. primitive shapes). -/
lemma good_free (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade)
    (ex : X.id = 1) (ey : Y.id = 1) (h : Based g (entries A)) : A.Good g :=
  good_mk hx hy hd h
    (by rw [ey, one_comp]; exact .refl _)
    (by rw [ex, comp_one]; exact .refl _)

lemma good_basic (hx : X.Basic) (hy : Y.Basic) (hd : X.grade = Y.grade)
    (h : Based g (entries A)) : A.Good g :=
  good_free (hx.good g) (hy.good g) hd hx.id_eq_one hy.id_eq_one h

@[simp] lemma good_num {x : ℕ → KB} : (num x).Good g ↔ Based g (scalar x) :=
  ⟨fun h => by simpa using h.based, fun h => good_basic basic_one basic_one rfl (by simpa)⟩

def sandwich (A : X.Mat Y) : X.Mat Y := Y.id ⊚ₘ A ⊚ₘ X.id

lemma Good.sandwich (h : A.Good g) : A.sandwich ≈ₘ A :=
  (h.comp_id.whiskerLeft _).trans h.id_comp

lemma good_sandwich (hx : X.Good g) (hy : Y.Good g) (hd : X.grade = Y.grade)
    (h : Based g (entries A)) : A.sandwich.Good g := by
  unfold sandwich
  refine good_mk hx hy hd (ent_comp hy.based (ent_comp h hx.based hx) hy) ?_ ?_
  · rw [← comp_assoc]
    exact hy.idem.whiskerRight _
  · rw [comp_assoc, comp_assoc]
    exact (hx.idem.whiskerLeft _).whiskerLeft _

lemma pays_sandwich (hx : X.Good g) (hy : Y.Good g) {d : Bill}
    (h : Pays d (entries A)) : Pays d (entries A.sandwich) := by
  simpa [sandwich] using ent_comp hy.pays (ent_comp h hx.pays hx) hy

lemma sandwich_add (A A' : X.Mat Y) :
    (A + A').sandwich = A.sandwich + A'.sandwich := by
  simp [sandwich, add_comp, comp_add]

lemma sandwich_sub (A A' : X.Mat Y) :
    (A - A').sandwich = A.sandwich - A'.sandwich := by
  simp [sandwich, sub_comp, comp_sub]

lemma sandwich_smul (x : ℕ → KB) (A : X.Mat Y) :
    (x • A).sandwich = x • A.sandwich := by
  simp [sandwich, smul_comp, comp_smul]

end Mat
end OAI.NumberTheory.BSD.RADCOM.Mold
