module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Spell

/-! # Rank of spells -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Mat Form Layout
open scoped ENNReal

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

/-! ## Witness for inclusion -/

namespace Model

def hom (x : X A L) (y : X B L) : Submodule ℚ (Mat A B) where
  carrier := { f | X.push f x ≤ y }
  zero_mem' := X.push_zero ..
  add_mem' hf hg := (X.push_add ..).trans (sup_le hf hg)
  smul_mem' _ _ hf := (X.push_smul ..).trans hf

/-- Test model freely generated from a column tuple. -/
def free (x : X A L) (a : Mat Z A) : Model X L Z where
  eval y := (hom x y).map a.pre
  map := by
    rintro _ _ _ _ f h _ ⟨g, hg, rfl⟩
    exact ⟨f ⋄ g, (X.push_comp f g x).trans_le ((X.push_mono f hg).trans h), assoc ..⟩

lemma mem_free {x : X A L} {a : Mat Z A} {y : X B L} {b} :
    b ∈ free x a y ↔ ∃ f, X.push f x ≤ y ∧ f ⋄ a = b := Iff.rfl

lemma free_gen (x : X A L) (a : Mat Z A) : a ∈ free x a x :=
  mem_free.mpr ⟨Mat.id, (X.push_id x).le, id_comp a⟩

end Model

variable [Nonempty ι]

namespace Spell

variable {s t : Spell X A L}

lemma witness (h : s.den ≤ t.den) :
    ∃ (f : Mat s.S t.S) (u : Mat s.C (t.C.sum A)), X.push f s.x ≤ t.x ∧
      t.q ⋄ f = inr ⋄ s.out + u ⋄ s.check := by
  obtain ⟨g, hg⟩ := s.check_proj.split
  let a := Mat.id - g ⋄ s.check
  have ca : s.check ⋄ a = 0 := by
    dsimp [a]
    rw [comp_sub, comp_id, ← assoc, hg, id_comp, sub_self]
  have k : s.out ⋄ a ∈ s.den (Model.free s.x a) :=
    mem_den.mpr ⟨a, Model.free_gen .., ca, rfl⟩
  have l := h _ k
  rw [den, mem_pre, mem_im] at l
  obtain ⟨_, hb, e⟩ := l
  obtain ⟨f, hf, rfl⟩ := Model.mem_free.mp hb
  let d := t.q ⋄ f - inr ⋄ s.out
  have hd : d ⋄ a = 0 := by simpa [d] using sub_eq_zero.mpr e
  rw [show a = Mat.id - g ⋄ s.check from rfl, comp_sub, comp_id, sub_eq_zero, ← assoc] at hd
  exact ⟨f, d ⋄ g, hf, sub_eq_iff_eq_add'.mp hd⟩

/-! ## Weight monotonicity -/

variable {J : ℝ} {r : Rank X}

/-- Spell weight at a fixed scale. -/
def weight (r : Rank X) (s : Spell X A L) : ℝ :=
  (r (X.push s.q s.x)).toReal - (r (X.push s.check s.x)).toReal

lemma bound (hr : IsRank X J r) (h : s.den ≤ t.den) :
    r (X.push s.q s.x) + r (X.push t.check t.x) ≤
      r (X.push t.q t.x) + r (X.push s.check s.x) := by
  obtain ⟨f, u, hf, k⟩ := witness h
  let Y := X.push t.q t.x
  let F := X.sum Y (X.push s.check s.x)
  let v : Mat ((t.C.sum A).sum s.C) (t.C.sum A) := fst - u ⋄ snd
  let p := (snd.pair (snd ⋄ v)).pair (fst ⋄ v)
  let w := (t.q ⋄ f).pair s.check
  have vw : v ⋄ w = inr ⋄ s.out := by
    simp only [v, w, sub_comp, assoc, fst_pair, snd_pair, k, add_sub_cancel_right]
  have pw : p ⋄ w = inl ⋄ s.q := by
    apply ext_into
    · apply ext_into
      · simp [p, w, check]
      · simp [p, vw, out]
    · simp [p, vw]
  have hw : X.push w s.x ≤ F :=
    (X.push_pair_le ..).trans (X.sum_mono
      ((X.push_comp ..).trans_le (X.push_mono t.q hf)) le_rfl)
  have left : X.push inl (X.push s.q s.x) ≤ X.push p F := by
    rw [← X.push_comp, ← pw, X.push_comp]
    exact X.push_mono p hw
  have right : X.push t.check t.x ≤ X.push snd (X.push p F) := by
    apply le_trans _ (X.push_mono snd (X.push_mono p (X.inl_le ..)))
    rw [check, X.push_comp, ← X.push_comp p, ← X.push_comp snd]
    simp [p, v, Y]
  have bal := s.bal.right.trans t.bal.symm
  have tri := hr.triangular bal (X.push s.q s.x) (X.push p F)
  rw [sup_eq_right.mpr left] at tri
  have b := t.bal.right.trans s.bal.symm
  rw [← hr.sum b]
  exact (add_le_add le_rfl (hr.mono right)).trans
    (tri.trans (hr.push ((b.right.trans s.bal.left.symm).trans bal.left.symm) p F))

lemma weight_mono (hr : IsRank X J r) (hs : r s.x ≠ ⊤) (ht : r t.x ≠ ⊤)
    (h : s.den ≤ t.den) : s.weight r ≤ t.weight r := by
  have sq := hr.push_finite hs s.proj.bal s.q
  have tq := hr.push_finite ht t.proj.bal t.q
  have sc := hr.push_finite hs s.check_proj.bal s.check
  have tc := hr.push_finite ht t.check_proj.bal t.check
  rw [weight, weight, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add, ← ENNReal.toReal_add sq tc,
    ← ENNReal.toReal_add tq sc]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨tq, sc⟩) (bound hr h)

end Spell

/-! ## Well-defined weight on predicates -/

omit [Nonempty ι] in
abbrev FiniteTopic (r : Rank X) : Topic X := fun _ _ x => r x ≠ ⊤

open scoped Classical in
def w (r : Rank X) (P : Form X A L) : ℝ :=
  if h : Valid (FiniteTopic r) P then h.choose.weight r else 0

namespace IsRank

variable {J : ℝ} {r : Rank X} (hr : IsRank X J r)
variable {P P' : Form X A L}
include hr

lemma kit : Kit (FiniteTopic r) where
  sum hx hy := hr.sum_finite hx hy
  lift hx := hr.lift_finite hx
  rel {_ _ _ x} hx g := (hr.rel g x).trans_ne hx

lemma w_den (s : Spell X A L) (hs : r s.x ≠ ⊤) : w r s.den = s.weight r := by
  have h : Valid (FiniteTopic r) s.den := ⟨s,hs,rfl⟩
  rw [w, dite_eq_left h]
  obtain ⟨k, e⟩ := h.choose_spec
  exact le_antisymm (Spell.weight_mono hr k hs e.le) (Spell.weight_mono hr hs k e.ge)

lemma w_mono (hP : Valid (FiniteTopic r) P) (hP' : Valid (FiniteTopic r) P')
    (h : P ≤ P') : w r P ≤ w r P' := by
  obtain ⟨s,hs,rfl⟩ := hP
  obtain ⟨t,ht,rfl⟩ := hP'
  rw [hr.w_den s hs, hr.w_den t ht]
  exact Spell.weight_mono hr hs ht h

lemma w_proj {x : X S L} (hx : r x ≠ ⊤) {f : Mat S A} (h : Proj f) :
    w r (im f (atom x)) = (r (X.push f x)).toReal := by
  rw [← Spell.pad_den h, hr.w_den _ (hr.sum_finite hx hx .rfl)]
  simp only [Spell.weight, Spell.check, Spell.pad, fst_diag, id_comp]
  rw [X.fst_sum, X.diag_sum, X.push_id, hr.sum h.bal,
    ENNReal.toReal_add hx (hr.push_finite hx h.bal f)]
  exact add_sub_cancel_left ..

lemma w_atom {x : X A L} (hx : r x ≠ ⊤) :
    w r (atom x) = (r x).toReal := by
  rw [← im_fst_sum (atom x) (atom x), sum_atom,
    hr.w_proj (hr.sum_finite hx hx .rfl) (.std .rfl), X.fst_sum]

lemma w_iso (hP : Valid (FiniteTopic r) P) (e : Iso A B) :
    w r (im e.hom P) = w r P := by
  obtain ⟨s,hs,rfl⟩ := hP
  rw [← Spell.iso_den, hr.w_den (s.iso e) hs, hr.w_den _ hs]
  simp only [Spell.weight, Spell.check, Spell.iso, Spell.post, fst_diag_assoc, id_comp]
  rw [← Iso.refl_hom, ← Iso.diag_hom, hr.push_comp_iso]

lemma w_rel (hP : Valid (FiniteTopic r) P) (g : L.Hom M) :
    w r (P.rel g) = w r P := by
  obtain ⟨s,hs,rfl⟩ := hP
  rw [← Spell.rel_den, hr.w_den (s.rel g) (hr.kit.rel hs g), hr.w_den s hs]
  simp only [Spell.weight, Spell.check, Spell.rel, ← X.rel_push, hr.rel]

lemma w_lift (hP : Valid (FiniteTopic r) P) (t) :
    w r (P.lift t) = Real.exp (t / J) * w r P := by
  obtain ⟨s,hs,rfl⟩ := hP
  rw [← Spell.lift_den, hr.w_den (s.lift t) (hr.kit.lift hs t), hr.w_den s hs]
  dsimp [Spell.weight, Spell.check, Spell.lift]
  rw [X.push_lift, X.push_lift, hr.lift, hr.lift, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_sub]

lemma w_std {P : Form X (A.sum B) L} (hP : Valid (FiniteTopic r) P) (b : Bal A B) :
    w r P = w r (im fst P) + w r (Form.pre inr P) := by
  obtain ⟨s, hs, rfl⟩ := hP
  let p := Proj.std b
  rw [← Spell.project_den s p, ← Spell.restrict_den s b,
    hr.w_den s hs, hr.w_den (s.project p) hs, hr.w_den (s.restrict b) hs]
  simp only [Spell.weight, Spell.check, Spell.project, Spell.post, Spell.restrict,
    fst_diag_assoc, id_comp]
  have e : fst ⋄ (Iso.sumAssoc s.C A B).inv ⋄ s.q = Mat.id.diag fst ⋄ s.q :=
    ext_into (by simp [Iso.sumAssoc]) (by simp [Iso.sumAssoc])
  rw [e, ← Iso.symm_hom, hr.push_comp_iso]
  rw [add_comm, sub_add_sub_cancel]

lemma w_grade (hP : Valid (FiniteTopic r) P) {f : Mat A B} {i : Mat C A} (g : Grade f i) :
    w r P = w r (im f P) + w r (Form.pre i P) := by
  obtain ⟨e,rfl,rfl⟩ := g.chart
  rw [im_comp, pre_comp, ← im_iso_eq_pre, ← hr.w_std (hP.iso e) g.bal, hr.w_iso hP]

lemma w_sum (hP : Valid (FiniteTopic r) P) {Q : Form X B L}
    (hQ : Valid (FiniteTopic r) Q) (b : Bal A B) :
    w r (P.sum Q) = w r P + w r Q := by
  rw [hr.w_std (hP.sum hQ hr.kit b) b, im_fst_sum, pre_inr_sum]

lemma w_modular (hP : Valid (FiniteTopic r) P) (hP' : Valid (FiniteTopic r) P') :
    w r (P ⊔ P') + w r (P ⊓ P') = w r P + w r P' := by
  rw [← hr.w_sum hP hP' .rfl, hr.w_grade (hP.sum hP' hr.kit .rfl) (.shear A), im_add, pre_diff]

/-! ## Boosted weights -/

lemma boost (hP : Valid (FiniteTopic r) P) {r' : Rank X} (hr' : IsRank X J r') (z : X Z N)
    (hz : ∀ ⦃A L⦄ (x : X A L), r' (X.ten x z) = r x) :
    Valid (FiniteTopic r') (P.ten (atom z)) ∧ w r' (P.ten (atom z)) = w r P := by
  obtain ⟨s,hs,rfl⟩ := hP
  rw [← Spell.tail_den]
  have ht : r' (s.tail z).x ≠ ⊤ := (hz s.x).trans_ne hs
  refine ⟨⟨_, ht, rfl⟩, ?_⟩
  rw [hr'.w_den _ ht, hr.w_den s hs]
  dsimp [Spell.weight, Spell.check, Spell.tail]
  have e : fst ⋄ (Iso.addProd s.C A Z).hom ⋄ s.q ⊡ .id = (fst ⋄ s.q) ⊡ .id := by
    simp [Iso.addProd]
  rw [e, hr'.push_comp_iso, X.push_ten, X.push_ten, X.push_id, hz, hz]

end IsRank

/-! ## Application to environment -/

lemma Valid.finite {E : Env X} [E.Laws] {P : Form X A L} (hP : Valid E.topic P)
    {J} (hJ : 0 < J) :
    Valid (FiniteTopic (E.rank J)) P :=
  hP.mono (fun _ _ _ h => (Env.Gen.fair h).rank hJ)

end OAI.NumberTheory.BSD.RADCOM.PP
