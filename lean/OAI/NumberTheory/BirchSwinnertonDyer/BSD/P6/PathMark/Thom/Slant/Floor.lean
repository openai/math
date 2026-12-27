module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cells

/-!
# At the bottom of a tail
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant

open Plate Dia CategoryTheory

open scoped Classical


variable {C : Type*} [Category C] {D E : Dia C} {d n t : ℤ}

abbrev Strict (D : Dia C) (d) := D.stable_lt d
abbrev tail (D : Dia C) (d) := (Strict D d).high
abbrev exit (D : Dia C) (d) : D ⟶ᵈ tail D d := (Strict D d).π

def Floor (D : Dia C) (d : ℤ) : Prop := ∀ i, d ≤ D.deg i

lemma baseTail (D : Dia C) (d) : Floor (tail D d) d :=
  fun i => le_of_not_gt i.property

/-- At the floor. -/
def peg (lo : Floor E d) (j) (h : E.deg j = d) : (of (E.X j)).Hom E (-d) :=
  .quick (DMat.single (fun _ => j) fun _ => 𝟙 _) (.single fun _ => by rw [h,add_neg_cancel]; rfl)
    (by
      have v : E.δ j = 0 := (E.δ_deg j).eq_zero fun a => by
        have := lo a.1
        change E.deg j ≠ E.deg a.1 + 1; omega
      have m : (of (E.X j)).δ = 0 := rfl
      rw [m,DMat.zero_seq]
      convert (smul_zero (sg (-d))).symm
      funext i; simp [DMat.seq_apply,v])

lemma peg_mat (lo : Floor E d) (j) (h : E.deg j = d) (i) :
    (peg lo j h).mat i = Word.single ⟨j,𝟙 _⟩ := rfl

private lemma top_arrow (hi : ∀ i, D.deg i ≤ d) (i) (h : D.deg i = d)
    {X : C} (a : D.X i ⟶ X) :
    ∃ f : D.Hom (of X) d, f.mat = Pi.single i (Word.single ⟨(),a⟩) := by
  let m : DMat D.X (of X).X := Pi.single i (Word.single ⟨(),a⟩)
  have gm : m.Deg D.deg (of X).deg d := by
    intro j; unfold m
    by_cases e : j = i
    · rw [e,Pi.single_eq_same]; exact .single (h.trans (zero_add _).symm)
    · rw [Pi.single_eq_of_ne e]; exact .zero
  refine ⟨.quick m gm ?_,rfl⟩
  rw [show (of X).δ = 0 from rfl,DMat.seq_zero,smul_zero]
  funext j
  exact ((D.δ_deg.seq gm) j).eq_zero fun _ => by
    change D.deg j ≠ 0 + (1+d)
    have := hi j; omega

/-- When the source ceiling lines up with the target floor, arrows are generated
by components through cells there. -/
lemma floor_induction (lo : Floor E t) (hi : ∀ i, D.deg i ≤ d) (e : d + -t = n)
    (P : D.Hom E n → Prop)
    (step : ∀ j h (f : D.Hom (of (E.X j)) d), P ((f.seq (peg lo j h)).rez _ e))
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g)) (neg : ∀ f, P f → P (-f))
    (f) : P f := by
  have lift (i) : ∃ g, P g ∧ g.mat = Pi.single i (f.mat i) := by
    refine (f.deg i).induction (R := fun w => ∃ g, P g ∧ g.mat = Pi.single i w) ?_ ?_ ?_ ?_
    · rintro ⟨j,a⟩ ha
      change D.deg i = E.deg j + n at ha
      have := hi i; have := lo j
      obtain ⟨g,u⟩ := top_arrow hi i (by omega) a
      refine ⟨_,step j (by omega) g,?_⟩
      rw [Hom.mat_rez,Hom.mat_seq,u]
      funext l
      by_cases h : l = i
      · subst l; simp [DMat.seq_apply,peg_mat]
      · simp [DMat.seq_apply,h]
    · exact ⟨_,zero,by simp⟩
    · rintro _ _ ⟨g,h,e⟩ ⟨k,w,m⟩; exact ⟨_,add _ _ h w,by rw [Hom.mat_add,e,m,Pi.single_add]⟩
    · rintro _ ⟨g,h,e⟩; exact ⟨_,neg _ h,by rw [Hom.mat_neg,e,Pi.single_neg]⟩
  let := Fintype.ofFinite D.I
  choose g hg w using lift
  have v : (∑ i, g i) = f := by
    apply Hom.ext; funext i
    rw [Hom.mat_sum,Finset.sum_apply]
    simp_rw [w]
    exact Fintype.sum_pi_single i f.mat
  rw [← v]
  exact Finset.sum_induction _ P add zero (fun i _ => hg i)

/-- Restriction to an appropriate tail. -/
lemma factor (lo : Floor E t) (le : d ≤ t+n) (f : D.Hom E n) :
    ∃ g : (tail D d).Hom E n, g.pre (exit D d) = f ∧
      ∀ i, g.mat i = f.mat i.val := by
  let p := DMat.no (fun i => D.deg i < d)
  let m : DMat (tail D d).X E.X := fun i => f.mat i.val
  have sq : (exit D d).mat ≫ₘ m = f.mat := by
    funext i
    by_cases h : D.deg i < d
    · rw [Stable.mat_π,DMat.subOut_seq_neg m (show ¬p i from fun e => e h)]
      exact ((f.deg i).eq_zero (fun a => by
        change D.deg i ≠ E.deg a.1 + n
        have := lo a.1; omega)).symm
    · exact DMat.subOut_seq_pos m (show p i from h)
  refine ⟨.quick m (fun i => f.deg i.val) ?_,Hom.ext sq,fun _ => rfl⟩
  have h : (exit D d).mat ≫ₘ (tail D d).δ ≫ₘ m = (exit D d).mat ≫ₘ (sg n • m ≫ₘ E.δ) := by
    rw [← DMat.seq_assoc,← (exit D d).closed₀,DMat.seq_assoc,sq,f.closed,
      DMat.seq_zsmul,← DMat.seq_assoc,sq]
  replace h := congrArg (DMat.subIn D.X p ≫ₘ ·) h
  rw [← DMat.seq_assoc,← DMat.seq_assoc (DMat.subIn D.X p), Stable.mat_π,
    DMat.subIn_subOut, DMat.id_seq,DMat.id_seq] at h
  exact h

abbrev hitCell (i : D.I) (h : D.deg i = d) : (tail D d).I := ⟨i,not_lt_of_ge h.ge⟩

abbrev hit (i : D.I) (h : D.deg i = d) : (of (D.X i)).Hom (tail D d) (-d) :=
  peg (baseTail D d) (hitCell i h) h

/-- Projection to a tail consisting of a single top cell. -/
lemma tip_exit (j : D.I) (h : D.deg j = d) (top : ∀ i, d ≤ D.deg i → i = j)
    (g : D.Hom (of (D.X j)) d) (hg : g.mat j = Word.single ⟨(),𝟙 _⟩) :
    exit D d = (g.seq (hit j h)).rez _ (by omega) := by
  apply Hom.ext; funext i
  rw [Stable.mat_π,Hom.mat_rez,Hom.mat_seq,DMat.seq_apply]
  by_cases l : D.deg i < d
  · rw [DMat.subOut_neg _ (fun u => u l), (g.deg i).eq_zero (fun _ => by
      change D.deg i ≠ 0+d; omega)]
    rfl
  obtain rfl := top i (le_of_not_gt l)
  rw [DMat.subOut_pos _ (show DMat.no (fun i => D.deg i < d) i from l), hg,
    Word.single_bind,peg_mat,Word.map_single,Category.id_comp]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant
