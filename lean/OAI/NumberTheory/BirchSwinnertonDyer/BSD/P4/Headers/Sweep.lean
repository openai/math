module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Splitting.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push

/-! # Sweeping splittings up the countable tower -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headers

open CategoryTheory Limits Preadditive Category
open Wide

variable {C D : Type*} [Category* C] [Category* D]
variable {X Y Z : ℕ ⥤ C}

section
variable [Preadditive C]

private lemma adjust {a b c a' b' c' : C} {i : a ⟶ b} {p : b ⟶ c} {i' : a' ⟶ b'} {p' : b' ⟶ c'}
    (t : Splitting i p) (u : Splitting i' p') (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    (x : f ≫ i' = i ≫ g) (y : g ≫ p' = p ≫ h) (m : SplitMono h) :
    ∃ v : Splitting i' p', g ≫ v.r = t.r ≫ f ∧ h ≫ v.s = t.s ≫ g := by
  refine ⟨u.shear (m.retraction ≫ t.s ≫ g ≫ u.r), ?_, ?_⟩
  · simp only [Splitting.shear, comp_sub]
    rw [reassoc_of% y, m.id_assoc, sub_eq_iff_eq_add]
    rw [← comp_id f, ← u.i_r, reassoc_of% x, t.out]
  · simp only [Splitting.shear, comp_add, assoc, m.id_assoc]
    rw [add_comm, ← t.s_p_assoc (h ≫ u.s), ← reassoc_of% y]
    simpa only [assoc] using u.into (t.s ≫ g)

end

private lemma natural (r : ∀ n, X.obj n ⟶ Y.obj n)
    (h : ∀ n, X.map (homOfLE (Nat.le_succ n)) ≫ r (n+1) = r n ≫ Y.map (homOfLE (Nat.le_succ n))) :
    ∀ a b (f : a ⟶ b), X.map f ≫ r b = r a ≫ Y.map f := by
  suffices ∀ a b (f : a ≤ b), X.map (homOfLE f) ≫ r b = r a ≫ Y.map (homOfLE f) from
    fun _ _ f => this _ _ f.le
  intro a b f
  induction f with
  | refl => simp
  | @step b f ih =>
    rw [show homOfLE (Nat.le.step f) = homOfLE f ≫ homOfLE (Nat.le_succ b) from rfl,
      X.map_comp, Y.map_comp, assoc, h, reassoc_of% ih]

/-- The first-countable splitting argument. Need splitmono transitions
only at the right. -/
theorem sweep [Preadditive C] (u : X ⟶ Y) (v : Y ⟶ Z)
    (h : ∀ n, Splits (u.app n) (v.app n))
    (k : ∀ n, IsSplitMono (Z.map (homOfLE (Nat.le_succ n)))) :
    Splits u v := by
  choose next hr hs using fun n (t : Splitting (u.app n) (v.app n)) =>
    adjust t (h (n+1)).some _ _ _ (u.naturality (homOfLE (Nat.le_succ n))) (v.naturality _)
      (k n).exists_splitMono.some
  let z : ∀ n, Splitting (u.app n) (v.app n) := Nat.rec (h 0).some next
  exact ⟨{
    r := ⟨fun n => (z n).r, natural _ fun n => hr n (z n)⟩
    s := ⟨fun n => (z n).s, natural _ fun n => hs n (z n)⟩
    zero := by ext n; exact (z n).zero
    i_r := by ext n; exact (z n).i_r
    s_p := by ext n; exact (z n).s_p
    total := by ext n; exact (z n).total
  }⟩

/-- Simple colimit interface for realizing the towers. -/
structure Rise (F : C ⥤ D) (X : ℕ ⥤ C) (x : D) where
  ι n : F.obj (X.obj n) ⟶ x
  comm {i j} (p : i ≤ j) : F.map (X.map (homOfLE p)) ≫ ι j = ι i
  desc {w} (f : ∀ n, F.obj (X.obj n) ⟶ w)
    (h : ∀ {i j} (p : i ≤ j), F.map (X.map (homOfLE p)) ≫ f j = f i) :
    ∃ g, ∀ n, ι n ≫ g = f n
  ext {w} (g h : x ⟶ w) : (∀ n, ι n ≫ g = ι n ≫ h) → g = h

variable {F : C ⥤ D} {x y z : D}

lemma Rise.map (P : Rise F X x) (Q : Rise F Y y) (u : X ⟶ Y) :
    ∃ a, ∀ n, P.ι n ≫ a = F.map (u.app n) ≫ Q.ι n := by
  apply P.desc
  intro i j p
  rw [← F.map_comp_assoc, u.naturality, F.map_comp_assoc, Q.comm p]

theorem riseSplit [Preadditive C] [Preadditive D] [F.Additive]
    (P : Rise F X x) (Q : Rise F Y y) (R : Rise F Z z)
    {u : X ⟶ Y} {v : Y ⟶ Z} (t : Splitting u v)
    (a : x ⟶ y) (b : y ⟶ z)
    (ha : ∀ n, P.ι n ≫ a = F.map (u.app n) ≫ Q.ι n)
    (hb : ∀ n, Q.ι n ≫ b = F.map (v.app n) ≫ R.ι n) : Splits a b := by
  obtain ⟨r,hr⟩ := Q.map P t.r
  obtain ⟨s,hs⟩ := R.map Q t.s
  let T n := t.map ((evaluation ℕ C).obj n ⋙ F)
  refine ⟨⟨r,s,P.ext _ _ (fun n => ?_),P.ext _ _ (fun n => ?_),R.ext _ _ (fun n => ?_),
    Q.ext _ _ (fun n => ?_)⟩⟩
  · rw [reassoc_of% ha, hb, comp_zero]
    exact ((T n).zero_assoc _).trans (zero_comp ..)
  · rw [reassoc_of% ha, hr, comp_id]
    exact (T n).i_r_assoc _
  · rw [reassoc_of% hs, hb, comp_id]
    exact (T n).s_p_assoc _

  · rw [comp_add, reassoc_of% hr, reassoc_of% hb, ha, hs, comp_id]
    exact (T n).out _

section
variable [Preadditive C]

/-- Compatible sections already give compatible splitting. -/
lemma splits_of_section (u : X ⟶ Y) (v : Y ⟶ Z)
    (h : ∀ n, Splits (u.app n) (v.app n))
    (s : Z ⟶ Y) (hs : s ≫ v = 𝟙 _) :
    ∃ t : Splitting u v, t.s = s := by
  let f := 𝟙 _ - v ≫ s
  have hf : f ≫ v = 0 := by simp [f,sub_comp,hs]
  choose r hr using fun n => (h n).ses.kernel (f.app n) (NatTrans.congr_app hf n)
  let (n : ℕ) : Mono (u.app n) := (h n).ses.mono
  let p : Y ⟶ X := ⟨r,by
    intro a b g
    rw [← cancel_mono (u.app b), assoc, assoc, u.naturality, hr,
      reassoc_of% hr, f.naturality]⟩
  have hp : p ≫ u = 𝟙 _ - v ≫ s := by ext n; exact hr n
  have hu : u ≫ v = 0 := by ext n; exact (h n).ses.zero
  refine ⟨⟨p,s,hu,?_,hs,(eq_sub_iff_add_eq.mp hp)⟩,rfl⟩
  have : Mono u := NatTrans.mono_of_mono_app _
  rw [← cancel_mono u, assoc, hp, comp_sub, comp_id, reassoc_of% hu, zero_comp, sub_zero, id_comp]
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headers
