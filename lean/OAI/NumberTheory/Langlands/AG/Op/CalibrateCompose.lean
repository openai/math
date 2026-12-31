module

public import OAI.NumberTheory.Langlands.AG.Op.Calibration
public import OAI.NumberTheory.Langlands.AG.Op.Post

/-! # Compatibility of calibration with acting further -/

public section
noncomputable section

open CategoryTheory Limits
namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
  {X Y X' Y' P : C} {f : Y ⟶ X} {f' : Y' ⟶ X'}
variable [HasPullbacks C]
variable {a : X' ⟶ X} {b : P ⟶ Y} {p : P ⟶ X'} {j : Y' ⟶ P}
  (s : IsPullback b p f a) (θ : Op j) (e : j ≫ p = f')


/-
      Z' --- k ---> Q --- c ---> Z
       |            |            |
      g'            q            g
       ↓            ↓            ↓
      Y' --- j ---> P --- b ---> Y
         \          |            |
          \         |            |
         f'\        p            f
            ↘       ↓            ↓
                   X' --- a ---> X
Both upper squares cartesian. Thus one calibrates operations
for h:Z⟶X, using the pullback of θ as operation for k.
-/

section
variable {Z Z' Q : C} {g : Z ⟶ Y} {c : Q ⟶ Z} {q : Q ⟶ P}
  {k : Z' ⟶ Q} {g' : Z' ⟶ Y'}
  (t : IsPullback c q g b) (u : IsPullback g' k j q)
  {h : Z ⟶ X} (ch : g ≫ f = h) {r : Q ⟶ X'} (cr : q ≫ p = r)
  {h' : Z' ⟶ X'} (ch' : g' ≫ f' = h') (v : IsPullback c r h a) (z : k ≫ r = h')


include cr in
/-- Calibrating after acting further is the same as acting (by the base
change of the operation) after calibrating. -/
lemma calibrate_thenAs (hf : BRep f) (hj : BRep j) (hg : BRep g)
    (α : Op f) (β : Op g) :
    calibrate v (θ.base u) z (α.thenAs β ch) =
      (calibrate s θ e α).thenAs (β.base (u.flip.paste_horiz t)) ch' := by
  have w : (k ≫ q) ≫ p = h' := by rw [Category.assoc, cr, z]
  rw [calibrate_apply, calibrate_apply, thenAs_base _ _ hf hg s t cr,
    assoc _ _ _ (hf.base s) (hg.base t) (hj.base u) _ _ rfl w,
    assoc _ _ _ (hf.base s) hj (hg.base (u.flip.paste_horiz t)) _ _ u.w w,
    interchange _ _ hj (hg.base t) u u.w _, base_base]


include t ch cr ch' s e in
/-- Compute a calibrated isomorphism via strong orientations. Thus if the
diagram admits a middle row as above with f and j strongly oriented, it suffices
to check that base change along Y' ⟶ Y gives an isomorphism for g. -/
lemma gradedIso_calibrate_of_strong {d d' : ℤ} (ht : θ.Strong d)
    {α : Op f} (ha : α.Strong d')
    (hg : BRep g)
    (hb : GradedIso (fun β : Op g => β.base (u.flip.paste_horiz t)) 0) :
    GradedIso (calibrate v (θ.base u) z) d := by
  have L := ha.gradedIso hg ch
  have R := ((ha.base s).thenAs ht e).gradedIso (hg.base (u.flip.paste_horiz t)) ch'
  have h := R.comp hb (H := fun β =>
    (calibrate s θ e α).thenAs (β.base (u.flip.paste_horiz t)) ch') (fun _ => rfl)
  rw [zero_add] at h
  exact L.cancel_right h (calibrate_thenAs s θ e t u ch cr ch' v z ha.rep ht.rep hg α)


include cr in
/-- Transfer a calibrated isomorphism down through coverings,
e.g. affine bundles. -/
lemma gradedIso_calibrate_of_cover {d d' : ℤ}
    (hv : GradedIso (calibrate v (θ.base u) z) d)
    (hf : BRep f) (hj : BRep j) (hg : BRep g)
    (β : Op g)
    (l : GradedIso (fun α : Op f => α.thenAs β ch) d')
    (r' : GradedIso (fun α : Op f' => α.thenAs (β.base (u.flip.paste_horiz t)) ch') d') :
    GradedIso (calibrate s θ e) d := by
  have H := hv.comp l (H := fun α => calibrate v (θ.base u) z (α.thenAs β ch)) (fun _ => rfl)
  rw [add_comm d' d] at H
  exact r'.cancel_left H fun α =>
    (calibrate_thenAs s θ e t u ch cr ch' v z hf hj hg α β).symm


include t cr in
lemma calibrate_post (hf : BRep f) (hj : BRep j) (hg : BProper g)
    (α : Op h) :
    calibrate s θ e (α.post g ch) =
      (calibrate v (θ.base u) z α).post g' ch' := by
  rw [calibrate_apply, calibrate_apply, post_base _ hg hf s t cr v]
  exact post_thenAs _ _ (hg.base t) (hf.base s) hj u cr e z ch'

end

/- Serial calibration. -/

variable {X'' Y'' Q R : C} {f'' : Y'' ⟶ X''}
  {x : X'' ⟶ X'} {y : Q ⟶ Y'} {z : R ⟶ P}
  {k : Y'' ⟶ Q} {q : Q ⟶ X''} {r : R ⟶ X''} {jj : Q ⟶ R} {l : Y'' ⟶ R}

lemma calibrate_calibrate (hf : BRep f) (hj : BRep j) (hk : BRep k)
    (t : IsPullback z r p x) (u : IsPullback y jj j z)
    (eq : jj ≫ r = q) (v : IsPullback y q f' x) (κ : Op k)
    (ek : k ≫ q = f'') (el : k ≫ jj = l) (er : l ≫ r = f'')
    (α : Op f) :
    calibrate v κ ek (calibrate s θ e α) =
      calibrate (t.paste_horiz s) ((θ.base u).thenAs κ el) er α := by
  rw [calibrate_apply, calibrate_apply, calibrate_apply,
    thenAs_base _ _ (hf.base s) hj t u eq,
    assoc _ _ _ ((hf.base s).base t) (hj.base u) hk _ _ el er,
    base_base]

end OAI.NumberTheory.Langlands.AG.Op
