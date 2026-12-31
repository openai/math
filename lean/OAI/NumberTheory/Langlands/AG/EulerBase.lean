module

public import OAI.NumberTheory.Langlands.AG.ChowEuler

/-!
# Zero Euler class in cartesian squares

Several identities for handling the operational Euler class, especially:
post and cut when the map to the total bundle is smooth, even if that
smoothness emerges only after taking an auxiliary space of frames.

For a proper morphism `f:Y→X`, we use the notation `α.overall` for the
post in `A X` of an operation `α` over `f`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Op

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
  {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y}

/-- Underlying (unsupported) operation. -/
abbrev overall (α : Op f) : A X := α.post f (Category.comp_id _)

lemma pull_overall (α : Op f) (hf : BProper f) {T : C}
    {a : T ⟶ Y} {b : T ⟶ Z} {h : Z ⟶ X} (s : IsPullback a b f h) :
    A.pull h α.overall = (α.base s).overall :=
  post_base _ hf (.id _) (.id_vert h) s (Category.comp_id _) s

lemma overall_thenAs (α : Op f) (β : Op g) {γ : A X}
    (hf : BProper f) (hg : BProper g)
    (h : β.overall = A.pull f γ)
    {k : Z ⟶ X} (e : g ≫ f = k) :
    (α.thenAs β e).overall = α.overall * γ := by
  subst k
  calc
    _ = (α.thenAs β.overall (Category.id_comp _)).overall := by
      unfold overall
      rw [thenAs_post _ _ hf.rep hg (.id _) _ _ rfl rfl]
      exact (post_post _ hg hf (.id _) _ _ _).symm
    _ = α.overall * γ := by
      rw [h, mul_comm, A.mul_def]
      exact (post_thenAs _ _ hf (.id _) (.id _) (.id_vert f) _ _ _ _).symm

/-- Right cancellation for a strong orientation that admits a section. -/
lemma Strong.right_inj_section {α : Op f} {d : ℤ} (h : α.Strong d)
    {i : X ⟶ Y} (hi : i ≫ f = 𝟙 X)
    {q : X ⟶ Z} (hq : BRep q)
    {k : Y ⟶ Z} (e : f ≫ q = k) :
    Function.Injective (fun β : Op q => β.thenAs α e) := by
  obtain ⟨δ, -, he⟩ := h.section_split (.id_horiz f) hi
  rw [base_id] at he
  have ei : i ≫ k = q := by rw [← e, ← Category.assoc, hi, Category.id_comp]
  have inv (β : Op q) : (β.thenAs α e).thenAs δ ei = β := by
    rw [assoc _ _ _ hq h.rep (h.rep.of_section hi) _ _ hi (Category.id_comp _), he,
      thenAs_unit β hq]
  exact Function.LeftInverse.injective (g := fun (β : Op k) => β.thenAs δ ei) inv

end Op

open Space QC.Sec Op

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatAPI k] [TotalChowAPI k]
variable {X Y Z T : Space k} {E : QC X} {n : ℕ}

namespace ZeroEuler

/-- Zero section. -/
abbrev z (E : QC X) := toTotal (0 : E.Sec)

lemma rep (he : E.HasRank n) : BRep (z E) :=
  he.bsmooth.rep.of_section (toTotal_proj 0)

/-- Cartesian compatibility, including when the total bundles are
identified by a bundle isomorphism. -/
lemma base (he : E.HasRank n) {F : QC Y}
    {f : Y ⟶ X} {g : F.total ⟶ E.total}
    (s : IsPullback g F.totalProj E.totalProj f)
    (t : IsPullback f (z F) (z E) g) :
    (zeroEuler E).base t = zeroEuler F := by
  have h := he.bsmooth.strong.divide_base (rep he) (toTotal_proj 0)
    s t (toTotal_proj 0) (.id_vert f) (Op.unit X)
  rw [flatOp_base he.bsmooth.flat, Op.unit_base] at h
  exact h

omit [ChowBM k] [Biv (Space k)] [Orientation k] [FlatAPI k] [TotalChowAPI k] in
lemma zero_pullback (f : Y ⟶ X) (E : QC X) :
    IsPullback f (z ((QC.pull f).obj E)) (z E) (QC.totalPull f E) :=
  .of_bot (.id_vert f) rfl (QC.isPullback_total f E)

lemma pull (he : E.HasRank n) (f : Y ⟶ X) :
    (zeroEuler E).base (zero_pullback f E) = zeroEuler ((QC.pull f).obj E) :=
  base he (QC.isPullback_total f E) _

/-- Cutting on a space flat over the total bundle. -/
lemma cut (he : E.HasRank n) {m : ℕ}
    {f : Y ⟶ E.total} {g : Z ⟶ X} {i : Z ⟶ Y}
    {p : Y ⟶ X} (hf : BFlat f m) (s : IsPullback g i (z E) f)
    (eq : f ≫ E.totalProj = p) (w : i ≫ p = g) :
    (flatOp p).thenAs ((zeroEuler E).base s) w = flatOp g := by
  have endw : (g ≫ z E) ≫ E.totalProj = g := by
    rw [Category.assoc, toTotal_proj, Category.comp_id]
  have hg := hf.base s.flip
  rw [← flatOp_thenAs he.bsmooth.flat hf eq,
    assoc _ _ _ he.bsmooth.rep hf.rep ((rep he).base s) _ _ s.w.symm endw,
    interchange _ _ (rep he) hf.rep s rfl,
    flatOp_base hf,
    ← assoc _ _ _ he.bsmooth.rep (rep he) hg.rep (toTotal_proj 0) (Category.comp_id _),
    then_zeroEuler he, unit_thenAs _ hg.rep]

/-- Suppose `δ` becomes such a cut after an auxiliary smooth
base change, admitting a section on the support. -/
lemma unit_after (he : E.HasRank n) {r l m : ℕ}
    {d : X ⟶ Y} {δ : Op d} {p : Y ⟶ X}
    {f : T ⟶ Y} {g : Z ⟶ X} {i : Z ⟶ T}
    {a : X ⟶ Z} {b : T ⟶ E.total}
    (hp : BFlat p r) (w : d ≫ p = 𝟙 X)
    (hf : BSmooth f l) (s : IsPullback g i d f) (ha : a ≫ g = 𝟙 X)
    (hb : BFlat b m) (eq : b ≫ E.totalProj = f ≫ p) (t : IsPullback g i (z E) b)
    (h : δ.base s = (zeroEuler E).base t) :
    (flatOp p).thenAs δ w = Op.unit X := by
  have hg := hf.base s.flip
  have hd := hp.rep.of_section w
  have endw : (g ≫ d) ≫ p = g := by rw [Category.assoc, w, Category.comp_id]
  have e : i ≫ f ≫ p = g := by rw [← Category.assoc, ← s.w]; exact endw
  apply hg.strong.right_inj_section ha (.id _) (Category.comp_id _)
  dsimp only
  rw [unit_thenAs _ hg.rep,
    assoc _ _ _ hp.rep hd hg.rep _ _ rfl endw,
    ← flatOp_base hf.flat s.flip,
    ← interchange _ _ hd hf.rep s _ s.w.symm,
    ← assoc _ _ _ hp.rep hf.rep (hd.base s) rfl e,
    flatOp_thenAs hp hf.flat, h, cut he hb t eq, flatOp_base hf.flat]

variable [ProperCancel (Space k)]

lemma proper (he : E.HasRank n) : BProper (z E) :=
  QC.Sec.proper _ he

lemma overall_euler (he : E.HasRank n) (s : E.Sec) :
    (euler s).overall = A.pull s.toTotal (zeroEuler E).overall :=
  (pull_overall _ (proper he) s.zeros_pb).symm

lemma overall_pull (he : E.HasRank n) (f : Y ⟶ X) :
    (zeroEuler ((QC.pull f).obj E)).overall =
      A.pull (QC.totalPull f E) (zeroEuler E).overall := by
  rw [pull_overall _ (proper he) (zero_pullback f E), pull he]

lemma overall_taut (he : E.HasRank n) :
    (euler E.taut).overall = (zeroEuler E).overall := by
  rw [overall_euler (he.pull _), overall_pull he, ← A.pull_comp]
  exact A.pull_id _

lemma top_euler (he : E.HasRank n) (s : E.Sec)
    (h : (zeroEuler E).overall = A.pull E.totalProj (chern E n)) :
    (euler s).overall = chern E n := by
  rw [overall_euler he, h, ← A.pull_comp, toTotal_proj, A.pull_id]

end ZeroEuler
end OAI.NumberTheory.Langlands.AG
