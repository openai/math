module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Regular

/-!
# Operations on propagation estimates

Soft properties of `DWt`: reindexing, case splitting, relaxing estimates,
zero, identity, addition and scalar multiplication, sums and series.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.Depth

universe w w' v u₀

section Glue

variable {I : Type*} {u : I → ℝ}

lemma poly_cases_of {f : I → ℝ} (p : I → Prop)
    (hp : Poly (fun i : Subtype p => u i) (fun i => f i))
    (hn : Poly (fun i : {i // ¬ p i} => u i) (fun i => f i)) : Poly u f := by
  obtain ⟨P,hp⟩ := hp
  obtain ⟨Q,hn⟩ := hn
  refine ⟨P + Q, fun i => ?_⟩
  rw [Growth.add_apply]
  by_cases hi : p i
  · exact (hp ⟨i,hi⟩).trans (le_add_of_nonneg_right (Q.nonneg _))
  · exact (hn ⟨i,hi⟩).trans (le_add_of_nonneg_left (P.nonneg _))

lemma format_cases_of {X : I → Shape} (p : I → Prop)
    (hp : Format (fun i : Subtype p => u i) (fun i => X i))
    (hn : Format (fun i : {i // ¬ p i} => u i) (fun i => X i)) : Format u X := by
  apply poly_cases_of (fun i => p i.1)
  · have h := Moderate.comp hp
      (fun i : {i : I × ℕ // p i.1} => (⟨i.val.1,i.property⟩, i.val.2))
    exact h
  · have h := Moderate.comp hn
      (fun i : {i : I × ℕ // ¬ p i.1} => (⟨i.val.1,i.property⟩, i.val.2))
    exact h

lemma Regular.glue {l : I → Label} (p : I → Prop)
    (hp : Regular (fun i : Subtype p => u i) (fun i => l i))
    (hn : Regular (fun i : {i // ¬ p i} => u i) (fun i => l i)) : Regular u l :=
  ⟨poly_cases_of p hp.a hn.a, poly_cases_of p hp.b hn.b, poly_cases_of p hp.logK hn.logK⟩

end Glue

variable {C : Type u₀} [Category.{v} C] {R : Type} {S : WSys.{w} C R} {I : Type w}
    {u v : I → ℝ} {l m : I → Label} {r r' : I → R} {w w' : I → ℝ}

lemma WSys.Good.congr {X Y : I → C} {F G : ∀ i, X i ⟶ Y i}
    (h : S.Good u r w F) (hfg : ∀ i, F i = G i) : S.Good u r w G :=
  funext hfg ▸ h

variable {X Y : I → DSeq C} {F G : ∀ i, Mat (X i) (Y i)}

lemma DWt.congr (h : DWt S u l r w F) (hfg : ∀ i, F i = G i) :
    DWt S u l r w G :=
  funext hfg ▸ h

lemma DWt.rebase (h : DWt S u l r w F) (T : WSys.{w'} C R) [S.Reindexes T]
    {J : Type w'} (e : J → I) :
    DWt T (fun j => u (e j)) (fun j => l (e j)) (fun j => r (e j))
      (fun j => w (e j)) (fun j => F (e j)) :=
  ⟨h.source.comp e, h.target.comp e, h.regular.reindex e,
    h.entries.rebase T (Entry.map e)⟩

variable [AddCommMonoid R] [SemilatticeSup R] [Preadditive C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [S.Law]

namespace DWt

/-! ## Structural rules -/

lemma reindex (h : DWt S u l r w F) {J : Type w} (e : J → I) :
    DWt S (fun j => u (e j)) (fun j => l (e j)) (fun j => r (e j))
      (fun j => w (e j)) (fun j => F (e j)) :=
  letI := WSys.Reindexes.refl S
  h.rebase S e

lemma mono (h : DWt S u l r w F) (hv : Poly v u) :
    DWt S v l r w F :=
  ⟨h.source.mono hv, h.target.mono hv, h.regular.mono hv, h.entries.mono (Entry.poly_param hv)⟩

lemma relax (h : DWt S u l r w F) (hr : ∀ i, r i ≤ r' i) :
    DWt S u l r' w F :=
  ⟨h.source, h.target, h.regular, h.entries.relax (fun _ => hr _)⟩

lemma of_le_add (h : DWt S u l r w F) {p} (hp : Poly u p) (hw : ∀ i, w i ≤ w' i + p i) :
    DWt S u l r w' F :=
  ⟨h.source, h.target, h.regular, h.entries.of_le_add ((hp.comp Entry.i).mono (Entry.poly u))
    (fun e => by rw [add_right_comm]; exact add_le_add (hw _) le_rfl)⟩

lemma of_le (h : DWt S u l r w F) (hw : ∀ i, w i ≤ w' i) :
    DWt S u l r w' F :=
  h.of_le_add (.const _ 0) (by simpa using hw)

lemma weaken (h : DWt S u l r w F) (hm : Regular u m) (hl : ∀ i, l i ≤ m i) :
    DWt S u m r w F :=
  ⟨h.source, h.target, hm, h.entries.of_le fun _ =>
    add_le_add le_rfl (Label.phi_mono (hl _) _ _)⟩

/-- At nonnegative output depths only the lower delay matters. -/
lemma weaken_nonneg (h : DWt S u l r w F) (hy : ∀ i, (Y i).toShape.Nonneg)
    (hm : Regular u m) (ha : ∀ i, (m i).a ≤ (l i).a) (hK : ∀ i, (l i).K ≤ (m i).K) :
    DWt S u m r w F := by
  refine ⟨h.source, h.target, hm, h.entries.of_le fun e =>
    add_le_add le_rfl (Label.phi_le_phi ?_ (hK _))⟩
  have hy' : 0 ≤ (e.dy:ℝ) := by exact_mod_cast hy _ _
  rw [Label.s_of_nonneg _ hy', Label.s_of_nonneg _ hy']
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (ha _))) hy'

lemma glue (p : I → Prop)
    (hp : DWt S (fun i : Subtype p => u i) (fun i => l i) (fun i => r i)
      (fun i => w i) (fun i => F i))
    (hn : DWt S (fun i : {i // ¬ p i} => u i) (fun i => l i) (fun i => r i)
      (fun i => w i) (fun i => F i)) :
    DWt S u l r w F := by
  refine ⟨format_cases_of p hp.source hn.source, format_cases_of p hp.target hn.target,
    Regular.glue p hp.regular hn.regular, ?_⟩
  apply WSys.Good.glue (fun e => p e.i)
  · exact hp.entries.reindex fun e : {e : MEntry X Y // p e.i} =>
      ⟨⟨e.val.i,e.property⟩, e.val.x, e.val.y⟩
  · exact hn.entries.reindex fun e : {e : MEntry X Y // ¬ p e.i} =>
      ⟨⟨e.val.i,e.property⟩, e.val.x, e.val.y⟩

/-- Sample one entry per matrix, at moderate depths. Output index first. -/
lemma entry (h : DWt S u l r w F)
    (y : ∀ i, (Y i).ι) (x : ∀ i, (X i).ι)
    (hy : Moderate u fun i => (Y i).d (y i)) (hx : Moderate u fun i => (X i).d (x i)) :
    S.Good u r (fun i => w i + (l i).phi ((X i).d (x i)) ((Y i).d (y i)))
      (fun i => F i (y i) (x i)) :=
  (h.entries.reindex (fun i => ⟨i, x i, y i⟩)).mono (((Poly.refl u).abs.add hx.ell).add hy.ell)

/-- Discard the gain from propagation. -/
lemma entries_weak (h : DWt S u l r w F) :
    S.Good (Entry.param u) (fun e : MEntry X Y => r e.i)
      (fun e => w e.i) (fun e => F e.i e.y e.x) :=
  h.entries.of_le fun _ => add_le_of_nonpos_right (Label.phi_nonpos ..)

/-! ## Additive rules -/

lemma zero (hX : Format u (fun i => (X i).toShape))
    (hY : Format u (fun i => (Y i).toShape)) (hl : Regular u l) :
    DWt S u l r w (fun i => (0 : Mat (X i) (Y i))) :=
  ⟨hX, hY, hl, WSys.Good.zero⟩

lemma add (h : DWt S u l r w F) (k : DWt S u l r w G) :
    DWt S u l r w (fun i => F i + G i) :=
  ⟨h.source, h.target, h.regular, h.entries.add k.entries⟩

lemma add_sup (h : DWt S u l r w F) (k : DWt S u m r' w G) :
    DWt S u (fun i => l i ⊔ m i) (fun i => r i ⊔ r' i) w (fun i => F i + G i) :=
  let reg := h.regular.sup k.regular
  ((h.weaken reg (fun _ => le_sup_left)).relax (fun _ => le_sup_left)).add
    ((k.weaken reg (fun _ => le_sup_right)).relax (fun _ => le_sup_right))

lemma neg (h : DWt S u l r w F) :
    DWt S u l r w (fun i => - F i) :=
  ⟨h.source, h.target, h.regular, h.entries.neg⟩

lemma sub (h : DWt S u l r w F) (k : DWt S u l r w G) :
    DWt S u l r w (fun i => F i - G i) :=
  ⟨h.source, h.target, h.regular, h.entries.sub k.entries⟩

/-- Entrywise restriction. -/
lemma mask (h : DWt S u l r w F) (hg : ∀ i y x, G i y x = F i y x ∨ G i y x = 0) :
    DWt S u l r w G := by
  refine ⟨h.source, h.target, h.regular, ?_⟩
  apply WSys.Good.glue (fun e => G e.i e.y e.x = F e.i e.y e.x)
  · exact (h.entries.reindex Subtype.val).congr (fun i => i.property.symm)
  · exact WSys.Good.zero.congr (fun i => ((hg ..).resolve_left i.property).symm)

lemma of_partial_id (hX : Format u (fun i => (X i).toShape))
    (hY : Format u (fun i => (Y i).toShape)) (hl : Regular u l)
    (h : ∀ i y x, F i y x = 0 ∨
      ((X i).d x : ℝ) ≤ (l i).s ((Y i).d y) ∧
      ∃ e : (X i).obj x = (Y i).obj y, F i y x = eqToHom e) :
    DWt S u l (fun _ => 0) (fun _ => 0) F :=
  ⟨hX, hY, hl, WSys.Good.of_partial_id (fun e => (h _ _ _).imp_right fun ⟨hd,he⟩ =>
    ⟨he, le_rfl, by rw [zero_add, Label.phi_eq_zero hd]⟩)⟩

lemma id' (hX : Format u (fun i => (X i).toShape)) (hl : Regular u l)
    (h : ∀ i x, ((X i).d x : ℝ) ≤ (l i).s ((X i).d x)) :
    DWt S u l (fun _ => 0) (fun _ => 0) (fun i => Mat.id (X i)) := by
  apply of_partial_id hX hX hl
  intro i y x
  by_cases e : y = x
  · subst y; exact Or.inr ⟨h i x, rfl, Mat.id_self x⟩
  · exact Or.inl (Mat.id_ne e)

lemma id (hX : Format u (fun i => (X i).toShape)) :
    DWt S u (fun _ => Label.basic) (fun _ => 0) (fun _ => 0) (fun i => Mat.id (X i)) :=
  id' hX (.const ..) (by simp)

end DWt

/-- Reduce to any test family including the support. -/
lemma WSys.Good.of_support {A B : I → C} {f : ∀ i, A i ⟶ B i}
    {J : Type w} (e : J → I) (he : ∀ i, f i ≠ 0 → ∃ j, e j = i)
    (h : S.Good (fun j => u (e j)) (fun j => r (e j)) (fun j => w (e j)) (fun j => f (e j))) :
    S.Good u r w f := by
  apply WSys.Good.glue (fun i => f i = 0)
  · exact WSys.Good.zero.congr fun i => i.property.symm
  · choose g hg using fun i : {i // ¬ f i = 0} => he i i.property
    rw [← funext hg]
    exact h.reindex g

namespace DWt

lemma diag {A : I → Shape} {x y : ∀ i, (A i).ι → C} {f : ∀ i j, x i j ⟶ y i j}
    (hA : Format u A) (hl : Regular u l)
    (hd : ∀ i j, ((A i).d j : ℝ) ≤ (l i).s ((A i).d j))
    (hf : S.Good (fun p : Σ i, (A i).ι => |u p.1| + ell ((A p.1).d p.2))
      (fun p => r p.1) (fun p => w p.1) (fun p => f p.1 p.2)) :
    DWt S u l r w (fun i => (Mat.diag (f i) : Mat ⟨A i,x i⟩ ⟨A i,y i⟩)) := by
  refine ⟨hA, hA, hl, ?_⟩
  apply WSys.Good.of_support (fun p : Σ i, (A i).ι => ⟨p.1,p.2,p.2⟩)
  · rintro ⟨i,j,k⟩ h
    have : k = j := by_contra fun hn => h (Mat.diag_ne _ hn)
    subst k
    exact ⟨⟨i,j⟩, rfl⟩
  · simp only [Mat.diag_self, Entry.dx, Entry.dy, Label.phi_eq_zero (hd _ _), add_zero]
    exact hf.mono ((Poly.refl _).of_le' fun _ => by
      rw [abs_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (ell_nonneg _))

section

variable {𝕜 : Type*} [NormedField 𝕜] [Linear 𝕜 C] [WSys.LawLinear 𝕜 S] {a : I → 𝕜}

lemma smul (h : DWt S u l r w F) {e : I → ℝ} (ha : ∀ i, ‖a i‖ ≤ Real.exp (e i)) :
    DWt S u l r (fun i => e i + w i) (fun i => a i • F i) :=
  ⟨h.source, h.target, h.regular,
    (h.entries.smul (fun x => a x.i) (fun x => ha x.i)).of_le fun _ => by
      rw [add_comm _ (e _), add_assoc]⟩

lemma smul_moderate (h : DWt S u l r w F) (ha : Moderate u fun i => ‖a i‖) :
    DWt S u l r w (fun i => a i • F i) := by
  refine (h.smul ?_).of_le_add ha.ell (fun _ => (add_comm ..).le)
  intro i
  rw [exp_ell, abs_norm]
  exact le_add_of_nonneg_left zero_le_one

lemma smul_const (h : DWt S u l r w F) (a : 𝕜) :
    DWt S u l r w (fun i => a • F i) :=
  h.smul_moderate (.const ..)

end

/-! ## Summation -/

lemma sum (hX : Format u (fun i => (X i).toShape))
    (hY : Format u (fun i => (Y i).toShape)) (hl : Regular u l)
    {J : I → Type} [∀ i, Fintype (J i)] {f : ∀ i, J i → Mat (X i) (Y i)}
    (hJ : Moderate u fun i => Nat.card (J i))
    (h : DWt S (fun p : Σ i, J i => u p.1) (fun p => l p.1) (fun p => r p.1)
      (fun p => w p.1) (fun p => f p.1 p.2)) :
    DWt S u l r w (fun i => ∑ j, f i j) := by
  refine ⟨hX, hY, hl, ?_⟩
  simp only [Mat.sum_apply]
  exact WSys.Good.sum ((hJ.comp Entry.i).mono (Entry.poly u))
    (h.entries.reindex fun p : Σ e : MEntry X Y, J e.i =>
      ⟨⟨p.1.i,p.2⟩, p.1.x, p.1.y⟩)

lemma finset_sum {J : Type*} {f : ∀ i, J → Mat (X i) (Y i)}
    (hX : Format u (fun i => (X i).toShape))
    (hY : Format u (fun i => (Y i).toShape)) (hl : Regular u l)
    (s : Finset J) (h : ∀ j ∈ s, DWt S u l r w (fun i => f i j)) :
    DWt S u l r w (fun i => ∑ j ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hX hY hl
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

lemma series [IsTopCat C]
    (hX : Format u (fun i => (X i).toShape))
    (hY : Format u (fun i => (Y i).toShape)) (hl : Regular u l)
    {J : I → Type} {f : ∀ i, J i → Mat (X i) (Y i)} (d : ∀ i, J i → ℕ)
    (fin : ∀ i n, Finite {j // d i j ≤ n})
    (card : Moderate (fun p : I × ℕ => |u p.1| + ell p.2)
      (fun p => Nat.card {j // d p.1 j ≤ p.2}))
    (h : DWt S (fun p : Σ i, J i => |u p.1| + ell (d p.1 p.2)) (fun p => l p.1)
      (fun p => r p.1) (fun p => w p.1 - d p.1 p.2) (fun p => f p.1 p.2)) :
    (∀ i, Summable (f i)) ∧ DWt S u l r w (fun i => ∑' j, f i j) := by
  refine And.elim (fun hs hg => ?_) (WSys.Good.series (S := S) (u := Entry.param u)
    (r := fun e : MEntry X Y => r e.i) (w := fun e => w e.i + (l e.i).phi e.dx e.dy)
    (F := fun e j => f e.i j e.y e.x)
    (fun e => d e.i) (fun _ => fin _) ?_ ?_)
  · have hs' i : Summable (f i) := Mat.summable_iff.mpr fun y x => hs ⟨i,x,y⟩
    exact ⟨hs', hX, hY, hl, hg.congr fun _ => (Mat.tsum_apply (hs' _) _ _).symm⟩
  · apply (card.comp (fun p : MEntry X Y × ℕ => (p.1.i,p.2))).mono
    apply (Poly.refl _).of_le'
    intro p
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (Entry.param_nonneg u p.1)]
    exact add_le_add ((le_add_of_nonneg_right (ell_nonneg _)).trans
      (le_add_of_nonneg_right (ell_nonneg _))) le_rfl
  · have h' := h.entries.reindex fun p : Σ e : MEntry X Y, J e.i =>
      ⟨⟨p.1.i,p.2⟩, p.1.x, p.1.y⟩
    refine (h'.mono ?_).of_le fun p => ?_
    · apply (Poly.refl _).congr
      intro p
      rw [abs_of_nonneg (Entry.param_nonneg ..)]
      simp only [Entry.param, Entry.dx, Entry.dy]
      rw [abs_of_nonneg (by positivity : 0 ≤ |u _| + ell _)]
      ring
    · simp only [Entry.dx, Entry.dy]; rw [sub_add_eq_add_sub]

end DWt

/-! ## Singletons -/

lemma DWt.toBound (h : DWt S u l r w F) (i : I) :
    DBound S (l i) (r i) (F i) :=
  ((h.reindex (fun _ : PUnit => i)).mono (.const _ (u i))).of_le_add
    (.const _ (w i)) (by simp)

namespace DBound

variable {A B : DSeq C} {k k' : Label} {p p' : R} {f g : Mat A B}

lemma const (h : DBound S k p f) (u : I → ℝ) :
    DWt S u (fun _ => k) (fun _ => p) (fun _ => 0) (fun _ => f) :=
  (h.reindex (fun _ : I => ⟨⟩)).mono (.const ..)

omit [AddCommMonoid R] [SemilatticeSup R] [Preadditive C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [S.Law] in
lemma transfer (h : DBound S k p f) (T : WSys.{w'} C R) [S.Reindexes T] :
    DBound T k p f :=
  h.rebase T (fun _ => ⟨⟩)

lemma weaken (h : DBound S k p f) (hk : k ≤ k') :
    DBound S k' p f :=
  DWt.weaken h (.const ..) fun _ => hk

lemma relax (h : DBound S k p f) (hp : p ≤ p') :
    DBound S k p' f :=
  DWt.relax h fun _ => hp

lemma zero : DBound S k p (0 : Mat A B) :=
  DWt.zero (.const ..) (.const ..) (.const ..)

lemma id : DBound S Label.basic 0 (Mat.id A) :=
  DWt.id (.const ..)

lemma add (h : DBound S k p f) (hg : DBound S k p g) :
    DBound S k p (f + g) :=
  DWt.add h hg

lemma add_sup (h : DBound S k p f) (hg : DBound S k' p' g) :
    DBound S (k ⊔ k') (p ⊔ p') (f + g) :=
  DWt.add_sup h hg

lemma neg (h : DBound S k p f) :
    DBound S k p (-f) :=
  DWt.neg h

lemma sub (h : DBound S k p f) (hg : DBound S k p g) :
    DBound S k p (f - g) :=
  DWt.sub h hg

lemma smul {𝕜 : Type*} [NormedField 𝕜] [Linear 𝕜 C] [WSys.LawLinear 𝕜 S]
    (h : DBound S k p f) (a : 𝕜) :
    DBound S k p (a • f) :=
  h.smul_const a

omit [AddCommMonoid R] [SemilatticeSup R] [Preadditive C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [S.Law] in
lemma isPropagator (h : DBound S k p f) : IsPropagator S f :=
  ⟨_, _, h⟩

end DBound

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
