module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Exact
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Tensor

/-! # Balanced presentations and generators -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Form Mat Layout

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

/-- A balanced spell: first project a tile variable, then restrict. -/
structure Spell (X : Tile ι τ) (A : Rows ι) (L : Layout τ) where
  S : Rows ι
  C : Rows ι
  x : X S L
  q : Mat S (C.sum A)
  bal : Bal C A
  proj : Proj q

namespace Spell

/-- Literal denotation of a spell. -/
def den (s : Spell X A L) : Form X A L :=
  Form.pre inr (im s.q (atom s.x))

def check (s : Spell X A L) : Mat s.S s.C := fst ⋄ s.q
def out (s : Spell X A L) : Mat s.S A := snd ⋄ s.q

lemma check_proj (s : Spell X A L) : Proj s.check :=
  (Proj.std s.bal).comp s.proj

lemma out_proj (s : Spell X A L) : Proj s.out :=
  (Proj.std₂ s.bal).comp s.proj

lemma mem_den {s : Spell X A L} {m : Model X L Z} {a} :
    a ∈ s.den m ↔ ∃ b ∈ m s.x, s.check ⋄ b = 0 ∧ s.out ⋄ b = a := by
  rw [den, mem_pre, mem_im, atom_eval]
  refine exists_congr fun b => and_congr_right' ?_
  simp only [check, out, assoc]
  constructor
  · intro h; simp [h]
  · rintro ⟨h,k⟩
    exact ext_into (by simpa) (by simpa)

def lift (s : Spell X A L) (t : ℝ) : Spell X A L :=
  { s with x := X.lift s.x t }

def rel (s : Spell X A L) (r : L.Hom M) : Spell X A M :=
  { s with x := X.rel r s.x }

lemma lift_den (s : Spell X A L) (t) : (s.lift t).den = s.den.lift t := rfl

lemma rel_den (s : Spell X A L) (r : L.Hom M) : (s.rel r).den = s.den.rel r := rfl

/-! ### Projecting an atom -/

def pad {f : Mat S A} (h : Proj f) (x : X S L) : Spell X A L where
  S := S.sum S
  C := S
  x := X.sum x x
  q := Mat.id.diag f
  bal := h.bal
  proj := h.diag_right h.bal

lemma pad_den {f : Mat S A} (h : Proj f) (x : X S L) :
    (pad h x).den = im f (atom x) := by
  dsimp [pad, den]
  rw [← sum_atom, im_diag_sum, pre_inr_sum]

/-! ### Mapping the output -/

def post (s : Spell X A L) (f : Mat A B) (b : Bal A B)
    (h : Proj (Mat.id.diag f ⋄ s.q)) : Spell X B L :=
  ⟨s.S, s.C, s.x, Mat.id.diag f ⋄ s.q, s.bal.trans b, h⟩

def iso (s : Spell X A L) (e : Iso A B) : Spell X B L :=
  s.post e.hom e.bal (s.proj.post ((Iso.refl _).diag e))

def project (s : Spell X A L) {f : Mat A B} (h : Proj f) : Spell X B L :=
  s.post f h.bal ((h.diag_right (s.bal.trans h.bal)).comp s.proj)

lemma post_den (s : Spell X A L) (f : Mat A B) (b : Bal A B) (h) :
    (s.post f b h).den = im f s.den := by
  refine ext_mem fun m a => ?_
  simp only [mem_den, mem_im, post, check, out, assoc, fst_diag_assoc, snd_diag_assoc, id_comp]
  constructor
  · exact fun ⟨u, hu, e, k⟩ => ⟨_, ⟨u, hu, e, rfl⟩, k⟩
  · rintro ⟨_, ⟨u, hu, e, rfl⟩, k⟩
    exact ⟨u, hu, e, k⟩

lemma iso_den (s : Spell X A L) (e : Iso A B) :
    (s.iso e).den = im e.hom s.den :=
  post_den ..

lemma project_den (s : Spell X A L) {f : Mat A B} (h : Proj f) :
    (s.project h).den = im f s.den :=
  post_den ..

/-! ### Moving outputs to checks -/

def restrict (s : Spell X (A.sum B) L) (b : Bal A B) : Spell X B L where
  S := s.S
  C := s.C.sum A
  x := s.x
  q := (Iso.sumAssoc ..).inv ⋄ s.q
  bal := (s.bal.trans b.left).right.trans b
  proj := s.proj.post (Iso.sumAssoc ..).symm

lemma restrict_den (s : Spell X (A.sum B) L) (b : Bal A B) :
    (s.restrict b).den = Form.pre inr s.den := by
  dsimp [den, restrict]
  rw [im_comp, ← Iso.symm_hom, im_iso_eq_pre, Iso.symm_inv, ← pre_comp, ← pre_comp]
  congr 1
  repeat' apply ext_into
  all_goals simp [Iso.sumAssoc]

/-! ### Independent conjunction -/

def sum (s : Spell X A L) (t : Spell X B L) (b : Bal A B) :
    Spell X (A.sum B) L where
  S := s.S.sum t.S
  C := s.C.sum t.C
  x := X.sum s.x t.x
  q := (Iso.shuffle ..).hom ⋄ s.q.diag t.q
  bal := (((s.bal.trans b).trans t.bal.symm).left.trans s.bal).trans b.left.symm
  proj := (s.proj.diag t.proj (s.bal.right.trans (b.trans t.bal.right.symm))).post _

lemma sum_bal (s : Spell X A L) (t : Spell X B L) (b : Bal A B) : Bal s.S t.S :=
  (s.out_proj.bal.trans b).trans t.out_proj.bal.symm

lemma sum_den (s : Spell X A L) (t : Spell X B L) (b : Bal A B) :
    (s.sum t b).den = s.den.sum t.den := by
  dsimp [den, sum]
  rw [← sum_atom, im_comp, im_diag_sum, im_iso_eq_pre]
  refine ext_mem fun m a => ?_
  rw [mem_pre, mem_pre, mem_sum, mem_sum, mem_pre, mem_pre]
  have h : fst ⋄ (Iso.shuffle s.C A t.C B).inv ⋄ inr ⋄ a = inr ⋄ fst ⋄ a :=
    ext_into (by simp [Iso.shuffle]) (by simp [Iso.shuffle])
  have k : snd ⋄ (Iso.shuffle s.C A t.C B).inv ⋄ inr ⋄ a = inr ⋄ snd ⋄ a :=
    ext_into (by simp [Iso.shuffle]) (by simp [Iso.shuffle])
  rw [h, k]

/-! ### Appending a spectator -/

def tail (s : Spell X A L) (z : X Z M) : Spell X (A.prod Z) (L ++ₗ M) where
  S := s.S.prod Z
  C := s.C.prod Z
  x := X.ten s.x z
  q := (Iso.addProd ..).hom ⋄ s.q ⊡ .id
  bal := s.bal.prod .rfl
  proj := (s.proj.prod_right Z).post _

lemma tail_den (s : Spell X A L) (z : X Z M) :
    (s.tail z).den = s.den.ten (atom z) := by
  dsimp [den, tail]
  rw [im_comp, im_iso_eq_pre, ← pre_comp, pre_ten_atom, im_ten_atom, atom_ten_atom]
  simp [Iso.addProd]

end Spell

/-! ## Validity -/

abbrev Topic (X : Tile ι τ) := ∀ ⦃A L⦄, X A L → Prop

def Valid (G : Topic X) (P : Form X A L) : Prop :=
  ∃ s : Spell X A L, G s.x ∧ s.den = P

structure Kit (G : Topic X) : Prop where
  rel {A : Rows ι} {L M : Layout τ} {x : X A L} (hx : G x) (r : L.Hom M) : G (X.rel r x)
  lift {A : Rows ι} {L : Layout τ} {x : X A L} (hx : G x) (t) : G (X.lift x t)
  sum {A B : Rows ι} {L : Layout τ} {x : X A L} {y : X B L} (hx : G x) (hy : G y) (b : Bal A B) :
    G (X.sum x y)

namespace Valid

variable {G : Topic X} {P : Form X A L}

lemma mono {G' : Topic X} (hP : Valid G P)
    (h : ∀ ⦃A L⦄ ⦃x : X A L⦄, G x → G' x) :
    Valid G' P :=
  hP.imp fun _ => And.imp_left (fun hx => h hx)

lemma iso (hP : Valid G P) (e : Iso A B) : Valid G (im e.hom P) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.iso e, h, s.iso_den e⟩

lemma gate (hP : Valid G P) (g : A.Gate B) : Valid G (im (.gate g) P) :=
  hP.iso (.gate g)

lemma project (hP : Valid G P) {f : Mat A B} (p : Proj f) :
    Valid G (im f P) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.project p, h, s.project_den p⟩

lemma restrict {P : Form X (A.sum B) L} (hP : Valid G P) (b : Bal A B) :
    Valid G (Form.pre inr P : Form X B L) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.restrict b, h, s.restrict_den b⟩

lemma kernel (hP : Valid G P) {f : Mat A B} {i : Mat C A} (g : Grade f i) :
    Valid G (Form.pre i P) := by
  obtain ⟨e, -, rfl⟩ := g.chart
  rw [pre_comp, ← im_iso_eq_pre]
  exact (hP.iso e).restrict g.bal

lemma rel (hP : Valid G P) (k : Kit G) (r : L.Hom M) :
    Valid G (P.rel r) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.rel r, k.rel h r, rfl⟩

lemma lift (hP : Valid G P) (k : Kit G) (t) :
    Valid G (P.lift t) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.lift t, k.lift h t, rfl⟩

lemma sum (hP : Valid G P) {Q : Form X B L} (hQ : Valid G Q) (k : Kit G) (b : Bal A B) :
    Valid G (P.sum Q) := by
  obtain ⟨s, h, rfl⟩ := hP
  obtain ⟨t, g, rfl⟩ := hQ
  exact ⟨s.sum t b, k.sum h g (s.sum_bal t b), s.sum_den t b⟩

lemma sup (hP : Valid G P) {Q : Form X A L} (hQ : Valid G Q) (k : Kit G) :
    Valid G (P ⊔ Q) := by
  rw [← im_add]
  exact (hP.sum hQ k .rfl).project (.add _)

lemma inf (hP : Valid G P) {Q : Form X A L} (hQ : Valid G Q) (k : Kit G) :
    Valid G (P ⊓ Q) := by
  rw [← pre_diff]
  exact (hP.sum hQ k .rfl).kernel (.shear _)

lemma projected (k : Kit G) {x : X S L} (hx : G x) {f : Mat S A} (h : Proj f) :
    Valid G (im f (atom x)) :=
  ⟨Spell.pad h x, k.sum hx hx .rfl, Spell.pad_den h x⟩

lemma atom (k : Kit G) {x : X A L} (hx : G x) : Valid G (atom x) := by
  rw [← im_fst_sum (Form.atom x) (Form.atom x), sum_atom]
  exact projected k (k.sum hx hx .rfl) (.std .rfl)

end Valid

/-! ### Generators -/

abbrev Env.topic (E : Env X) : Topic X := @Env.Gen _ _ _ E

lemma Env.kit (E : Env X) [E.Laws] : Kit E.topic :=
  ⟨Env.Gen.rel, Env.Gen.lift, fun hx hy => Env.Gen.sum hx hy⟩

variable {E : Env X} [E.Laws]

lemma Valid.ten_atom {P : Form X A L} (hP : Valid E.topic P)
    {y : X B M} (hy : E.Gen y) :
    Valid E.topic (P.ten (Form.atom y)) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.tail y, Env.Gen.ten h hy, s.tail_den y⟩

lemma Valid.ten {P : Form X A L} {Q : Form X B M}
    (hP : Valid E.topic P) (hQ : Valid E.topic Q) :
    Valid E.topic (P.ten Q) := by
  obtain ⟨t, h, rfl⟩ := hQ
  rw [Spell.den, ten_pre, ten_im]
  exact ((hP.ten_atom h).project (t.proj.prod_left A)).kernel
    ((Grade.std t.bal).prod_left A)

end OAI.NumberTheory.BSD.RADCOM.PP
