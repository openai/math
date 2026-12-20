module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Spell

/-! # The dense PP spaces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Mat Layout

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

/-- Valid literal predicates built from generators. -/
structure Obj (E : Env X) (A : Rows ι) (L : Layout τ) where
  val : Form X A L
  valid : Valid E.topic val

namespace Obj

variable {E : Env X}

@[ext] lemma ext {P Q : Obj E A L} (h : P.val = Q.val) : P = Q := by
  cases P; cases Q
  cases h; rfl

variable [E.Laws]

instance : Lattice (Obj E A L) where
  le P Q := P.val ≤ Q.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := ext (le_antisymm h k)
  sup P Q := ⟨_, P.valid.sup Q.valid E.kit⟩
  inf P Q := ⟨_, P.valid.inf Q.valid E.kit⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

lemma le_val {P Q : Obj E A L} : P ≤ Q ↔ P.val ≤ Q.val := Iff.rfl

@[simp] lemma sup_val (P Q : Obj E A L) : (P ⊔ Q).val = P.val ⊔ Q.val := rfl
@[simp] lemma inf_val (P Q : Obj E A L) : (P ⊓ Q).val = P.val ⊓ Q.val := rfl

def atom {x : X A L} (hx : E.Gen x) : Obj E A L :=
  ⟨Form.atom x, .atom E.kit hx⟩

instance : Zero (Obj E A L) := ⟨atom (Env.Laws.gen_o ..)⟩

def lift (P : Obj E A L) (t : ℝ) : Obj E A L :=
  ⟨_, P.valid.lift E.kit t⟩

def iso (e : Iso A B) (P : Obj E A L) : Obj E B L :=
  ⟨_, P.valid.iso e⟩

def rel (r : L.Hom M) (P : Obj E A L) : Obj E A M :=
  ⟨_, P.valid.rel E.kit r⟩

def move (e : Iso A B) (r : L.Hom M) (P : Obj E A L) : Obj E B M :=
  rel r (iso e P)

def gate (g : A.Gate B) (r : L.Hom M) (P : Obj E A L) : Obj E B M :=
  move (.gate g) r P

def sum (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) : Obj E (A.sum B) L :=
  ⟨_, P.valid.sum Q.valid E.kit b⟩

def ten (P : Obj E A L) (Q : Obj E B M) : Obj E (A.prod B) (L ++ₗ M) :=
  ⟨_, P.valid.ten Q.valid⟩

def proj {p : Mat S A} (h : Proj p) (P : Obj E S L) : Obj E A L :=
  ⟨_, P.valid.project h⟩

def ker {p : Mat S A} {i : Mat B S} (h : Grade p i) (P : Obj E S L) : Obj E B L :=
  ⟨_, P.valid.kernel h⟩

variable {x : X A L} {p : Mat S A} {i : Mat B S}

@[simp] lemma atom_val (hx : E.Gen x) : (atom hx).val = Form.atom x := rfl
@[simp] lemma zero_val : (0 : Obj E A L).val = Form.atom (X A L).o := rfl

@[simp] lemma lift_val (P : Obj E A L) (t) : (lift P t).val = P.val.lift t := rfl

@[simp] lemma rel_val (r : L.Hom M) (P : Obj E A L) : (rel r P).val = P.val.rel r := rfl

omit [E.Laws] in
@[simp] lemma iso_val (e : Iso A B) (P : Obj E A L) :
    (iso e P).val = P.val.im e.hom := rfl

@[simp] lemma move_val (e : Iso A B) (r : L.Hom M) (P : Obj E A L) :
    (move e r P).val = (P.val.im e.hom).rel r := rfl

@[simp] lemma gate_val (g : A.Gate B) (r : L.Hom M) (P : Obj E A L) :
    (gate g r P).val = (P.val.im (.gate g)).rel r := rfl

@[simp] lemma sum_val (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) :
    (sum b P Q).val = P.val.sum Q.val := rfl

@[simp] lemma ten_val (P : Obj E A L) (Q : Obj E B M) :
    (ten P Q).val = P.val.ten Q.val := rfl

omit [E.Laws] in
@[simp] lemma proj_val (h : Proj p) (P : Obj E S L) : (proj h P).val = P.val.im p := rfl
omit [E.Laws] in
@[simp] lemma ker_val (h : Grade p i) (P : Obj E S L) : (ker h P).val = P.val.pre i := rfl

/-! ## Algebra -/

lemma lift_zero (P : Obj E A L) : lift P 0 = P := ext (Form.lift_zero _)
lemma lift_lift (P : Obj E A L) (s t) : lift (lift P s) t = lift P (s+t) :=
  ext (Form.lift_lift ..)

lemma lift_sup (P Q : Obj E A L) (t) : lift (P ⊔ Q) t = lift P t ⊔ lift Q t := rfl
lemma lift_inf (P Q : Obj E A L) (t) : lift (P ⊓ Q) t = lift P t ⊓ lift Q t := rfl

lemma mono_lift (t) {P Q : Obj E A L} (h : P ≤ Q) : lift P t ≤ lift Q t :=
  Form.mono_lift t h

lemma lift_mono (P : Obj E A L) : Monotone P.lift := P.val.lift_mono

lemma lift_atom (hx : E.Gen x) (t) : lift (atom hx) t = atom (hx.lift t) := rfl

lemma atom_mono (hx : E.Gen x) {y : X A L} (hy : E.Gen y) (h : x ≤ y) :
    atom hx ≤ atom hy := Form.atom_mono h

lemma origin : atom (Env.Laws.gen_o (E := E) A L) = 0 := rfl

lemma rel_atom (r : L.Hom M) (hx : E.Gen x) :
    rel r (atom hx) = atom (hx.rel r) := rfl

lemma iso_atom (e : Iso A B) (hx : E.Gen x) :
    iso e (atom hx) = atom (hx.iso e) := ext (Form.im_iso_atom e x)

lemma sum_atom (b : Bal A B) (hx : E.Gen x) {y : X B L} (hy : E.Gen y) :
    sum b (atom hx) (atom hy) = atom (hx.sum hy b) :=
  ext (Form.sum_atom ..)

lemma move_atom (e : Iso A B) (r : L.Hom M) (hx : E.Gen x) :
    move e r (atom hx) = atom ((hx.iso e).rel r) := by
  rw [move, iso_atom, rel_atom]

lemma move_lift (e : Iso A B) (r : L.Hom M) (P : Obj E A L) (t) :
    move e r (P.lift t) = (move e r P).lift t :=
  ext (Form.rel_lift r (P.val.im e.hom) t)

lemma move_sup (e : Iso A B) (r : L.Hom M) (P Q : Obj E A L) :
    move e r (P ⊔ Q) = move e r P ⊔ move e r Q :=
  ext (by simp [Form.im_sup, Form.rel_sup])

lemma move_inf (e : Iso A B) (r : L.Hom M) (P Q : Obj E A L) :
    move e r (P ⊓ Q) = move e r P ⊓ move e r Q :=
  ext (by simp [Form.im_iso_inf, Form.rel_inf])

lemma move_trans (e : Iso A B) (r : L.Hom M) (f : Iso B C) (s : M.Hom N) (P : Obj E A L) :
    move (e.trans f) (r.trans s) P = move f s (move e r P) :=
  ext (by simp [Form.im_comp, Form.rel_trans, Form.rel_im])

lemma move_refl_left (r : L.Hom M) (P : Obj E A L) :
    move (.refl A) r P = rel r P :=
  ext (by simp)

lemma move_refl_right (e : Iso A B) (P : Obj E A L) :
    move e (.refl L) P = iso e P :=
  ext (Form.rel_id _)

lemma move_id (P : Obj E A L) : move (.refl _) (.refl _) P = P :=
  ext (by simp [Form.rel_id])

lemma iso_zero (e : Iso A B) : iso e (0 : Obj E A L) = 0 :=
  ext (by simp [Form.im_iso_atom, X.push_o_eq _ _ e.hom_inv])

lemma rel_zero (r : L.Hom M) : rel r (0 : Obj E A L) = 0 :=
  ext (by simp [Form.rel_atom, X.rel_o])

lemma move_zero (e : Iso A B) (r : L.Hom M) : move e r (0 : Obj E A L) = 0 := by
  rw [move, iso_zero, rel_zero]

lemma sum_zero (b : Bal A B) : sum b (0 : Obj E A L) 0 = 0 :=
  ext (by simp [Form.sum_atom, X.sum_o])

section
variable (b : Bal A B) (P P' : Obj E A L) (Q Q' : Obj E B L)

lemma sum_sup :
    sum b (P ⊔ P') (Q ⊔ Q') = sum b P Q ⊔ sum b P' Q' := ext (Form.sum_sup ..)

lemma sum_inf :
    sum b (P ⊓ P') (Q ⊓ Q') = sum b P Q ⊓ sum b P' Q' := ext (Form.sum_inf ..)

lemma sum_lift (t) : sum b (P.lift t) (Q.lift t) = (sum b P Q).lift t := rfl

lemma proj_sum : proj (.std b) (sum b P Q) = P := ext (Form.im_fst_sum ..)
lemma ker_sum : ker (.std b) (sum b P Q) = Q := ext (Form.pre_inr_sum ..)

end

lemma proj_lift (h : Proj p) (P : Obj E S L) (t) :
    proj h (P.lift t) = (proj h P).lift t := rfl

lemma ker_lift (h : Grade p i) (P : Obj E S L) (t) :
    ker h (P.lift t) = (ker h P).lift t := rfl

lemma proj_mono (h : Proj p) : Monotone (proj (E := E) (L := L) h) :=
  fun _ _ => Form.im_mono p

lemma ker_mono (h : Grade p i) : Monotone (ker (E := E) (L := L) h) :=
  fun _ _ => Form.pre_mono i

lemma proj_zero (h : Proj p) : proj h (0 : Obj E S L) = 0 := by
  obtain ⟨C,b,e,rfl⟩ := h.chart
  have k : proj h (0 : Obj E S L) = proj (.std b) (iso e 0) := ext (Form.im_comp ..)
  rw [k, iso_zero, ← sum_zero b, proj_sum]

lemma ker_zero (h : Grade p i) : ker h (0 : Obj E S L) = 0 := by
  obtain ⟨e,_,rfl⟩ := h.chart
  have k : ker h (0 : Obj E S L) = ker (.std h.bal) (iso e 0) :=
    ext (by simp [Form.pre_comp, Form.im_iso_eq_pre])
  rw [k, iso_zero, ← sum_zero h.bal, ker_sum]

lemma sup_via_sum (P Q : Obj E A L) : proj (.add A) (sum .rfl P Q) = P ⊔ Q :=
  ext (Form.im_add ..)

lemma inf_via_sum (P Q : Obj E A L) : ker (.shear A) (sum .rfl P Q) = P ⊓ Q :=
  ext (Form.pre_diff ..)

/-! ## Products -/

lemma ten_atom (hx : E.Gen x) {y : X B M} (hy : E.Gen y) :
    ten (atom hx) (atom hy) = atom (hx.ten hy) := ext (Form.atom_ten_atom ..)

lemma ten_zero : ten (0 : Obj E A L) (0 : Obj E B M) = 0 :=
  ext (by simp [Form.atom_ten_atom, X.ten_o])

lemma ten_mono {P P' : Obj E A L} {Q Q' : Obj E B M} (h : P ≤ P') (k : Q ≤ Q') :
    ten P Q ≤ ten P' Q' := Form.ten_mono h k

section

variable (P P' : Obj E A L) (Q Q' : Obj E B M)

lemma ten_unit : gate (.runit _) (.right _) (ten P 0) = P := ext (Form.unit _)

lemma swap_atom {y : X B M} (hy : E.Gen y) :
    gate (.swap _ _) (.swap _ _) (ten P (atom hy)) = ten (atom hy) P :=
  ext (Form.swap_atom ..)

lemma ten_assoc (R : Obj E C N) :
    gate (.assoc _ _ _) (.assoc _ _ _) (ten (ten P Q) R) = ten P (ten Q R) :=
  ext (Form.ten_assoc ..)

lemma ten_move (e : Iso A C) (f : Iso B D) {L' M' : Layout τ} (r : L.Hom L') (s : M.Hom M') :
    ten (move e r P) (move f s Q) = move (e.prod f) (r.append s) (ten P Q) :=
  ext (by simp [← Form.rel_ten, Form.ten_im_iso, Iso.prod_hom])

lemma ten_move_right (f : Iso B D) (s : M.Hom N) :
    ten P (move f s Q) = move ((Iso.refl _).prod f) ((Hom.refl _).append s) (ten P Q) := by
  rw [← ten_move, move_id]

lemma ten_sup : ten P (Q ⊔ Q') = ten P Q ⊔ ten P Q' := ext (Form.ten_sup ..)
lemma ten_inf : ten P (Q ⊓ Q') = ten P Q ⊓ ten P Q' := ext (Form.ten_inf ..)

lemma sup_ten_atom {y : X B M} (hy : E.Gen y) :
    ten (P ⊔ P') (atom hy) = ten P (atom hy) ⊔ ten P' (atom hy) :=
  ext (Form.sup_ten_atom ..)

lemma ten_lift (t) : ten P (Q.lift t) = (ten P Q).lift t := ext (Form.ten_lift ..)
lemma lift_ten (t) : ten (P.lift t) Q = (ten P Q).lift t := ext (Form.lift_ten ..)

end

lemma ten_proj (P : Obj E C L) (h : Proj p) (Q : Obj E S M) :
    ten P (proj h Q) = proj (h.prod_left C) (ten P Q) := ext (Form.ten_im ..)

lemma ten_ker (P : Obj E C L) (h : Grade p i) (Q : Obj E S M) :
    ten P (ker h Q) = ker (h.prod_left C) (ten P Q) := ext (Form.ten_pre ..)

lemma proj_ten_atom (h : Proj p) (P : Obj E S L) {y : X B M} (hy : E.Gen y) :
    ten (proj h P) (atom hy) = proj (h.prod_right B) (ten P (atom hy)) :=
  ext (Form.im_ten_atom ..)

lemma ker_ten_atom (h : Grade p i) (P : Obj E S L) {y : X C M} (hy : E.Gen y) :
    ten (ker h P) (atom hy) = ker (h.prod_right C) (ten P (atom hy)) :=
  ext (Form.pre_ten_atom ..)

lemma ten_proj_atom (hp : Proj p) {q : Mat T B} (hq : Proj q)
    {x : X S L} (hx : E.Gen x) {y : X T M} (hy : E.Gen y) :
    ten (proj hp (atom hx)) (proj hq (atom hy)) =
      proj (hp.prod hq) (atom (hx.ten hy)) := by
  rw [ten_proj, proj_ten_atom, ten_atom]
  exact ext (by simp [← Form.im_comp])

/-! ## Projection generation -/

/-- A projected atom. -/
def Spot (P : Obj E A L) : Prop :=
  ∃ S, ∃ p : Mat S A, ∃ hp : Proj p, ∃ x : X S L, ∃ hx : E.Gen x, P = proj hp (atom hx)

lemma spot_proj (h : Proj p) {x : X S L} (hx : E.Gen x) : Spot (proj h (atom hx)) :=
  ⟨_, _, h, x, hx, rfl⟩

lemma spot_atom (hx : E.Gen x) : Spot (atom hx) := by
  rw [← proj_sum .rfl (atom hx) (atom hx), sum_atom]
  exact spot_proj ..

lemma spot_sup (hx : E.Gen x) {y : X A L} (hy : E.Gen y) :
    Spot (atom hx ⊔ atom hy) := by
  rw [← sup_via_sum, sum_atom]
  exact spot_proj ..

lemma Spot.project {P : Obj E S L} (s : Spot P) (h : Proj p) : Spot (proj h P) := by
  obtain ⟨_, _, g, x, hx, rfl⟩ := s
  exact ⟨_, _, h.comp g, x, hx, ext (Form.im_comp ..).symm⟩

lemma Spot.std {P : Obj E A L} (s : Spot P) :
    ∃ B, ∃ b : Bal A B, ∃ x : X (A.sum B) L, ∃ hx : E.Gen x, P = proj (.std b) (atom hx) := by
  obtain ⟨_, _, g, x, hx, rfl⟩ := s
  obtain ⟨_, b, e, rfl⟩ := g.chart
  refine ⟨_, b, _, hx.iso e, ?_⟩
  rw [← iso_atom e hx]
  exact ext (Form.im_comp ..)

lemma restrict (P : Obj E A L) :
    ∃ C, ∃ b : Bal C A, ∃ Y : Obj E (C.sum A) L, Spot Y ∧ P = ker (.std b) Y := by
  obtain ⟨s, h, k⟩ := P.valid
  exact ⟨_, s.bal, proj s.proj (atom h), spot_proj .., ext k.symm⟩

lemma generate (G : ∀ ⦃A⦄, Obj E A L → Prop)
    (base : ∀ {A} {x : X A L} (hx : E.Gen x), G (atom hx))
    (grade : ∀ {A B} (b : Bal A B) (P : Obj E (A.sum B) L), G P →
      G (proj (.std b) P) ∧ G (ker (.std b) P))
    (P : Obj E A L) : G P := by
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  apply (grade b Y _).2
  obtain ⟨_, c, x, hx, rfl⟩ := s.std
  exact (grade c _ (base hx)).1

/-! ### Grading against projected factors -/

lemma proj_ten_spot (h : Proj p) (P : Obj E S L) {Q : Obj E B M} (s : Spot Q) :
    ten (proj h P) Q = proj (h.prod_right B) (ten P Q) := by
  obtain ⟨_, _, g, x, hx, rfl⟩ := s
  rw [ten_proj, ten_proj, proj_ten_atom]
  exact ext (by simp [← Form.im_comp])

lemma ker_ten_le (h : Grade p i) (P : Obj E S L) (Q : Obj E C M) :
    ten (ker h P) Q ≤ ker (h.prod_right C) (ten P Q) := by
  rw [le_val, ten_val, ker_val, ker_val, ten_val]
  exact Form.ten_map i .id le_rfl (by rw [Form.pre_id])

end Obj
end OAI.NumberTheory.BSD.RADCOM.PP
