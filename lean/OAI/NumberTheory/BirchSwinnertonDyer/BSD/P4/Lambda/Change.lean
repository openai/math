module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Frame.ValueAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.ExactPair

/-!
# Change of frame

To transport the frame key across a rational raw isomorphism it suffices
that its coordinates and inverse coordinates come from rational raw
morphisms; in this case the change of source in the local-path square is
(global) rational too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Lambda

open _root_.CategoryTheory CategoryTheory Graph Log P3.Vol

variable {R : P2.Realization} {X Y Z : Raw R.A}

def projectQ (a : X.rational ⟶ Y.rational) : (model X).toQ ⟶ (model Y).toQ :=
  (runQ a).toQ

lemma projectQ_id : projectQ (𝟙 X.rational) = 𝟙 _ := by
  rw [projectQ, runQ_id, Lat.id_toQ]

lemma projectQ_comp (a : X.rational ⟶ Y.rational) (b : Y.rational ⟶ Z.rational) :
    projectQ (a ≫ b) = projectQ a ≫ projectQ b := by
  unfold projectQ
  rw [runQ_comp, Lat.comp_toQ]

lemma projectQ_zero : projectQ (0 : X.rational ⟶ Y.rational) = 0 := by
  rw [projectQ, runQ_zero, Lat.zero_toQ]

lemma projectQ_add (a b : X.rational ⟶ Y.rational) :
    projectQ (a + b) = projectQ a + projectQ b := by
  unfold projectQ
  rw [runQ_add, Lat.add_toQ]

lemma projectQ_sum {α : Type*} (s : Finset α) (a : α → (X.rational ⟶ Y.rational)) :
    projectQ (∑ i ∈ s, a i) = ∑ i ∈ s, projectQ (a i) := by
  unfold projectQ
  rw [runQ_sum, Lat.sum_toQ]

lemma realizeMap_projectQ (v) (a : X.rational ⟶ Y.rational) :
    QForm.realizeMap v (projectQ a) = run v a.toReal a.toFinite :=
  (run_realize ..).symm

namespace Frame

variable {ι κ : Type} [Fintype ι] [Fintype κ] (f : Frame X ι) (g : Frame Y κ)

/-- Matrix entries come from one rational matrix at all places. -/
def Preimage (a : X.rational ⟶ Y.rational) : Prop :=
  ∀ i j, ∃ m : ((Raw.unit R.A).rational ⟶ (Raw.unit R.A).rational),
    f.arch.col i ≫ a.toReal ≫ g.arch.row j = m.toReal ∧
    ∀ p, (f.fin p).col i ≫ a.toFinite p ≫ (g.fin p).row j = m.toFinite p

lemma preimage_square (a : X.rational ⟶ Y.rational) (h : f.Preimage g a)
    {U V} (b : Fixture ι (tile R).toQ U) (c : Fixture κ (tile R).toQ V) :
    ∃ u : U ⟶ V, ∀ v, (f.via b v).hom ≫ QForm.realizeMap v (projectQ a) =
      QForm.realizeMap v u ≫ (g.via c v).hom := by
  choose m hm hm' using h
  refine ⟨b.desc (fun i => c.lift fun j => projectQ (m i j)), fun v => ?_⟩
  apply realize_col_ext b
  intro i
  apply (g.see v).row_ext
  intro j
  rw [via_col_assoc, Category.assoc, Category.assoc, Category.assoc, via_row,
    ← QForm.realizeMap_comp, ← QForm.realizeMap_comp, b.col_desc_assoc, c.lift_row,
    realizeMap_projectQ, realizeMap_projectQ]
  simp only [see, ← run_comp]
  exact run_congr v (hm ..) (hm' i j)

private lemma squareInv {P : Probe} [P.Saturated] {A B : Lat P} {C D : QForm P}
    (p : Path A.toQ C) (q : Path B.toQ D)
    (e : C ≅ D) (u : A.toQ ⟶ B.toQ) (u' : B.toQ ⟶ A.toQ)
    (h : ∀ v, (p v).hom ≫ QForm.realizeMap v e.hom = QForm.realizeMap v u ≫ (q v).hom)
    (h' : ∀ v, (q v).hom ≫ QForm.realizeMap v e.inv = QForm.realizeMap v u' ≫ (p v).hom) :
    u ≫ u' = 𝟙 _ := by
  let v : Place ℚ := .infinite default
  apply QForm.realizeMap_injective v
  rw [QForm.realizeMap_comp, QForm.realizeMap_id, ← cancel_mono (p v).hom, Category.assoc,
    ← h', ← Category.assoc, ← h, Category.assoc, ← QForm.realizeMap_comp, e.hom_inv_id,
    QForm.realizeMap_id, Category.comp_id, Category.id_comp]

theorem key_eq (e : X.rational ≅ Y.rational)
    (h : f.Preimage g e.hom) (h' : g.Preimage f e.inv) :
    f.key = g.key := by
  obtain ⟨u, hu⟩ := f.preimage_square g _ h (base ι R) (base κ R)
  obtain ⟨w, hw⟩ := g.preimage_square f _ h' (base κ R) (base ι R)
  let e' : (model X).toQ ≅ (model Y).toQ := {
    hom := projectQ e.hom
    inv := projectQ e.inv
    hom_inv_id := by rw [← projectQ_comp, e.hom_inv_id, projectQ_id]
    inv_hom_id := by rw [← projectQ_comp, e.inv_hom_id, projectQ_id] }
  let p := f.via (base ι R)
  let q := g.via (base κ R)
  exact p.key_eq q ⟨u, w, squareInv p q e' u w hu hw, squareInv q p e'.symm w u hw hu⟩ e' hu

open Proj.Hom

lemma preimage_col (a : X.rational ⟶ Y.rational) (r : ι → κ)
    (h : ∀ i, f.arch.col i ≫ a.toReal = g.arch.col (r i))
    (h' : ∀ p i, (f.fin p).col i ≫ a.toFinite p = (g.fin p).col (r i)) :
    f.Preimage g a := by
  intro i j
  by_cases e : r i = j
  · exact ⟨𝟙 _, by rw [← Category.assoc, h, e, Fixture.col_row_self, toReal_id],
      fun p => by rw [← Category.assoc, h', e, Fixture.col_row_self, toFinite_id]⟩
  exact ⟨0, by rw [← Category.assoc, h, Fixture.col_row_ne _ e, toReal_zero],
    fun p => by rw [← Category.assoc, h', Fixture.col_row_ne _ e, toFinite_zero]⟩

theorem key_col (e : X.rational ≅ Y.rational) (r : ι ≃ κ)
    (h : ∀ i, f.arch.col i ≫ e.hom.toReal = g.arch.col (r i))
    (h' : ∀ p i, (f.fin p).col i ≫ e.hom.toFinite p = (g.fin p).col (r i)) :
    f.key = g.key := by
  refine f.key_eq g e (f.preimage_col g _ r h h') (g.preimage_col f _ r.symm ?_ ?_)
  · intro j
    obtain ⟨i, rfl⟩ := r.surjective j
    rw [← h, Category.assoc, ← toReal_comp, e.hom_inv_id, toReal_id, Category.comp_id,
      Equiv.symm_apply_apply]
  · intro p j
    obtain ⟨i, rfl⟩ := r.surjective j
    rw [← h', Category.assoc, ← toFinite_comp, e.hom_inv_id, toFinite_id, Category.comp_id,
      Equiv.symm_apply_apply]

/-- No key if the frame already comes from rational raw coordinates. -/
theorem key_zero (u : Fixture ι (Raw.unit R.A).rational X.rational)
    (h : ∀ i, (u.col i).toReal = f.arch.col i)
    (h' : ∀ p i, (u.col i).toFinite p = (f.fin p).col i) :
    f.key = 0 := by
  let b : Fixture ι (tile R).toQ (model X).toQ := {
    col := fun i => projectQ (u.col i)
    row := fun i => projectQ (u.row i)
    col_row_self := fun _ => by rw [← projectQ_comp, u.col_row_self, projectQ_id]
    col_row_ne := fun hij => by rw [← projectQ_comp, u.col_row_ne hij, projectQ_zero]
    total := by simp only [← projectQ_comp, ← projectQ_sum, u.total, projectQ_id] }
  rw [← f.via_key b, f.via_eq b (.refl _), Path.key_refl]
  intro v i
  change QForm.realizeMap v (projectQ (u.col i)) ≫ 𝟙 _ = _
  rw [Category.comp_id, realizeMap_projectQ]
  exact run_congr v (h _) (fun _ => h' ..)

lemma path_val {U} (b : Fixture ι R.W.toQ U) : (f.path b).val = f.val := by
  rw [Path.val, path_key, val_eq_reduce]

lemma via_val {U} (b : Fixture ι (tile R).toQ U) : (f.via b).val = f.val := by
  rw [Path.val, via_key, val_eq_reduce]

lemma val_read {L U : Raw R.A} (e : L ≅ Raw.unit R.A) (b : Fixture ι L U)
    (p : Path (model U).toQ (model X).toQ)
    (h : ∀ i, (R.W.evalA.map (b.col i)).arch.hom ≫ (p (.infinite default)).hom =
      runR (e.hom.real ≫ f.arch.col i))
    (h' : ∀ q i, (R.W.evalA.map (b.col i)).adic q ≫ (p (.finite q)).hom =
      runF q (e.hom.finite q ≫ (f.fin q).col i)) :
    p.val = f.val := by
  rw [Path.val, key_read f e b p h h', val_eq_reduce]

end Frame
end BSD.P4.Lambda

/-!
## Additivity of frame keys
-/

namespace BSD.P4.Lambda

open _root_.CategoryTheory CategoryTheory Limits Graph Log P3.Vol

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]

/-- Split the middle source using its two blocks of basis elements. -/
private lemma connect {C : Type*} [Category* C] [Preadditive C] {W U V T : C}
    (b : Fixture ι W U) (c : Fixture κ W V) (d : Fixture α W T) (r : ι ⊕ α ≃ κ) :
    ∃ (i : U ⟶ V) (q : V ⟶ T), Wide.Splits i q ∧
      (∀ j, b.col j ≫ i = c.col (r (.inl j))) ∧
      (∀ j, c.col (r (.inr j)) ≫ q = d.col j) := by
  let i := b.desc (fun j => c.col (r (.inl j)))
  let q := c.desc (fun j => Sum.elim (fun _ => 0) d.col (r.symm j))
  refine ⟨i, q, ⟨{
    r := c.desc (fun j => Sum.elim b.col (fun _ => 0) (r.symm j))
    s := d.desc (fun j => c.col (r (.inr j)))
    zero := b.col_ext fun j => by simp [i, q]
    i_r := b.col_ext fun j => by simp [i]
    s_p := d.col_ext fun j => by simp [q]
    total := c.col_ext fun j => ?_ }⟩, fun _ => b.col_desc .., fun _ => by simp [q]⟩
  obtain ⟨k, rfl⟩ := r.surjective j
  cases k <;> simp [Preadditive.comp_add, i, q]

variable {R : P2.Realization} {X Y Z : Raw R.A}

lemma projectQ_splits {i : X.rational ⟶ Y.rational} {q : Y.rational ⟶ Z.rational}
    (h : Wide.Splits i q) : Wide.Splits (projectQ i) (projectQ q) := by
  obtain ⟨s⟩ := h
  exact ⟨{
    r := projectQ s.r
    s := projectQ s.s
    zero := by rw [← projectQ_comp, s.zero, projectQ_zero]
    i_r := by rw [← projectQ_comp, s.i_r, projectQ_id]
    s_p := by rw [← projectQ_comp, s.s_p, projectQ_id]
    total := by
      rw [← projectQ_comp, ← projectQ_comp, ← projectQ_add, s.total, projectQ_id] }⟩

namespace Frame

variable (f : Frame X ι) (g : Frame Y κ) (h : Frame Z α)

/-- If the middle frame concatenates columns from the left with columns
lifting those on the right, its key is the sum of the outer keys. -/
theorem key_exact
    (i : (model X).toQ ⟶ (model Y).toQ) (q : (model Y).toQ ⟶ (model Z).toQ)
    (s : IsSES i q) (r : ι ⊕ α ≃ κ)
    (h₁ : ∀ v j, (f.see v).col j ≫ QForm.realizeMap v i = (g.see v).col (r (.inl j)))
    (h₂ : ∀ v j, (g.see v).col (r (.inr j)) ≫ QForm.realizeMap v q = (h.see v).col j) :
    g.key = f.key + h.key := by
  obtain ⟨a, b, s₀, ha, hb⟩ := connect (base ι R) (base κ R) (base α R) r
  refine Path.key_ses (f.via _) (g.via _) (h.via _) s₀.ses.isSES s ?_ ?_
  · intro v
    apply realize_col_ext (base ι R)
    intro j
    rw [via_col_assoc, h₁, ← Category.assoc, ← QForm.realizeMap_comp, ha, via_col]
  intro v
  apply realize_col_ext (base κ R)
  intro j
  rw [via_col_assoc, ← Category.assoc (QForm.realizeMap v _),
    ← QForm.realizeMap_comp]
  obtain ⟨k, rfl⟩ := r.surjective j
  cases k with
  | inl k =>
    rw [← h₁, Category.assoc, ← QForm.realizeMap_comp, s.zero,
      ← ha, Category.assoc, s₀.ses.zero, comp_zero, QForm.realizeMap_zero,
      QForm.realizeMap_zero, comp_zero, zero_comp]
  | inr k => rw [h₂, hb, via_col]

theorem key_ses (i : X.rational ⟶ Y.rational) (q : Y.rational ⟶ Z.rational)
    (s : Wide.Splits i q) (r : ι ⊕ α ≃ κ)
    (h₁ : ∀ j, f.arch.col j ≫ i.toReal = g.arch.col (r (.inl j)))
    (h₂ : ∀ j, g.arch.col (r (.inr j)) ≫ q.toReal = h.arch.col j)
    (h₃ : ∀ p j, (f.fin p).col j ≫ i.toFinite p = (g.fin p).col (r (.inl j)))
    (h₄ : ∀ p j, (g.fin p).col (r (.inr j)) ≫ q.toFinite p = (h.fin p).col j) :
    g.key = f.key + h.key := by
  refine f.key_exact g h _ _ (projectQ_splits s).ses.isSES r (fun v j => ?_) (fun v j => ?_)
  · simp only [see, realizeMap_projectQ, ← run_comp, h₁, h₃]
  · simp only [see, realizeMap_projectQ, ← run_comp, h₂, h₄]

end Frame
end BSD.P4.Lambda

/-!
## Finite-tail positivity from integral rows
-/

namespace BSD.P4.Lambda

open _root_.CategoryTheory CategoryTheory Graph Log P3.Vol

open Filter Limits

section
variable {P : Probe}

def OnChart (p : Nat.Primes) (X Y : Lat P) (f : X.adic p ⟶ Y.adic p) : Prop :=
  ∃ a, X.unitι p ≫ f = a ≫ Y.unitι p

variable {p : Nat.Primes} {X Y Z : Lat P}

lemma OnChart.comp {f g} (hf : OnChart p X Y f) (hg : OnChart p Y Z g) :
    OnChart p X Z (f ≫ g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a ≫ b, by rw [← Category.assoc, ha, Category.assoc, hb, Category.assoc]⟩

lemma OnChart.sum {ι : Type*} [Fintype ι] {f : ι → (X.adic p ⟶ Y.adic p)}
    (hf : ∀ i : ι, OnChart p X Y (f i)) :
    OnChart p X Y (∑ i, f i) := by
  choose a ha using hf
  exact ⟨∑ i, a i, by simp only [Preadditive.comp_sum, ha, Preadditive.sum_comp]⟩

variable [P.Saturated]

lemma OnChart.adic (f : X ⟶ Y) (h : f.Integral) : OnChart p X Y (f.adic p) :=
  ⟨_, Lat.unitι_adic p f h⟩

lemma Path.shift_nonpos (q : Path X.toQ Y.toQ)
    (h : OnChart p X Y (q (.finite p)).hom) :
    q.shift (.finite p) ≤ 0 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨_, e⟩ := (X.chart p).logDet_map (Y.chart p) ha.symm
  rw [shift, Lat.origin_finite, Lat.origin_finite, e]
  linarith only [ENNReal.toReal_nonneg (a := (cokernel a).entropy)]

lemma Path.shift_nonneg (q : Path X.toQ Y.toQ)
    (h : OnChart p Y X (q (.finite p)).inv) :
    0 ≤ q.shift (.finite p) := by
  simpa only [Path.shift_symm, Pi.neg_apply, neg_nonpos] using q.symm.shift_nonpos h

end

variable {R : P2.Realization} {X Y : Raw R.A} {ι : Type} [Fintype ι]

lemma runF_onChart (p : Nat.Primes) (f : X.finite p ⟶ Y.finite p) (h : f.over (R.fi p)) :
    OnChart p (model X) (model Y) (runF p f) := by
  change OnChart _ _ _ (∑ i, (Lat.evalProj _ X i).adic p ≫
    (∑ j, (R.fc p (f.matrix j i)).coeHom ≫ (Lat.evalIncl _ Y j).adic p))
  refine OnChart.sum fun i => (OnChart.adic _ (Lat.integral_evalProj ..)).comp
    (OnChart.sum fun j => ?_)
  have e : OnChart p R.W R.W (R.fc p (f.matrix j i)).coeHom :=
    (R.fc_mem_iff_factors p _).mp (h ..)
  exact e.comp (OnChart.adic _
    ((Lat.integral_evalIncl ..).mpr fun _ => R.W.integral_actA _))

namespace Frame

variable (f : Frame X ι)

lemma via_base_inv (p : Nat.Primes) :
    (f.via (base ι R) (.finite p)).inv =
      ∑ i, runF p ((f.fin p).row i) ≫ (Lat.ι (fun _ : ι => tile R) i).adic p := by
  change (∑ i, runF p ((f.fin p).row i) ≫ 𝟙 _ ≫
    (Lat.ι (fun _ : ι => tile R) i).adic p) = _
  simp only [Category.id_comp]

lemma via_shift_nonneg (p : Nat.Primes)
    (h : ∀ i, ((f.fin p).row i).over (R.fi p)) :
    0 ≤ (f.via (base ι R)).shift (.finite p) := by
  apply Path.shift_nonneg
  rw [via_base_inv]
  exact OnChart.sum fun i =>
    (runF_onChart p _ (h i)).comp (OnChart.adic _ (Lat.integral_ι ..))

/-- If the finite rows are entrywise integral for almost all primes, the
class can be represented by shifts eventually nonnegative there. -/
theorem plus (h : ∀ᶠ p in cofinite, ∀ i, ((f.fin p).row i).over (R.fi p)) :
    Plus f.val := by
  rw [← f.via_val (base ι R), Path.val_eq]
  exact ⟨_, rfl, h.mono fun p => f.via_shift_nonneg p⟩

end Frame
end BSD.P4.Lambda

end OAI.NumberTheory.BirchSwinnertonDyer
