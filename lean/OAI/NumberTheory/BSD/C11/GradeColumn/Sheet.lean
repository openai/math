module

public import OAI.NumberTheory.BSD.C11.GradeColumn.Defs
public import OAI.NumberTheory.BSD.C11.GradeColumn.Transport
public import OAI.NumberTheory.BSD.C11.GradeColumn.Binary
public import OAI.NumberTheory.BSD.C11.Mural.Pi
public import OAI.NumberTheory.BSD.C11.Mural.Degree
import OAI.NumberTheory.BSD.C11.Mural.Map
import OAI.NumberTheory.BSD.C09.Chart.PiSheet

/-! # Column Murals, and transport of column chart grading -/

public section

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {C : Stage} {X Y X' Y' : C.Obj}
variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ]

/-! ### Mural on columns -/

namespace Mural

variable [Finite ι] [Finite κ] {m : Mural ι X X'} {m' : Mural κ Y Y'}
variable {s t : Sheet X} {s' t' : Sheet X'}
variable {e : s.idx ≃ s'.idx} {d : t.idx ≃ t'.idx}
variable {n : Mural ι s.obj s'.obj} {l : Mural ι t.obj t'.obj}

namespace Columns

variable (h : m.Columns s s' e n)
include h

lemma unique {n'} (h' : m.Columns s s' e n') : n = n' :=
  Mural.ext fun _ _ _ => (h ..).trans (h' ..).symm

lemma tracks (j : s.idx) : n.Tracks m id (s.coord j) (s'.coord (e j)) :=
  fun _ _ _ hi => (h ..).mp hi j

lemma pair (h' : m.Columns t t' d l) :
    m.Columns (s.pair t) (s'.pair t') (Equiv.sumCongr e d) (n.prod l) := by
  intro i x y
  rw [Mural.ink_prod, h, h']
  constructor
  · rintro ⟨h₁, h₂⟩ (j|j)
    · change m.Ink _ _ ((s'.pair t').coord (.inl (e j)) y)
      simpa using h₁ j
    · change m.Ink _ _ ((s'.pair t').coord (.inr (d j)) y)
      simpa using h₂ j
  · intro z
    constructor
    · intro j
      rw [← Sheet.coord_pair_inl s t, ← Sheet.coord_pair_inl s' t']
      exact z (.inl j)
    · intro j
      rw [← Sheet.coord_pair_inr s t, ← Sheet.coord_pair_inr s' t']
      exact z (.inr j)

lemma matches_source {k : t.idx ≃ s'.idx} {l : Mural ι t.obj s'.obj}
    (h' : m.Columns t s' k l) :
    n.Matches l (.refl _) (s.perm t (e.trans k.symm)) (.refl _) := by
  apply Matches.of_tracks
  intro i x y hi
  rw [h']
  intro j
  change m.Ink i (t.coord _ (s.perm t (e.trans k.symm) x)) (s'.coord (k j) y)
  rw [Sheet.coord_perm]
  simpa using (h ..).mp hi (e.symm (k j))

lemma matches_target (g : s'.idx ≃ t'.idx)
    {l : Mural ι s.obj t'.obj} (h' : m.Columns s t' (e.trans g) l) :
    n.Matches l (.refl _) (.refl _) (s'.perm t' g) := by
  apply Matches.of_tracks
  intro i x y hi
  rw [h']
  intro j
  change m.Ink i (s.coord j x) (t'.coord _ (s'.perm t' g y))
  rw [Sheet.coord_perm, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (h ..).mp hi j

lemma matches_along {r : ι ≃o κ} {f : X ≅ₒ Y} {g : X' ≅ₒ Y'}
    (hm : m.Matches m' r f g)
    {n' : Mural κ s.obj s'.obj}
    (h' : m'.Columns (s.along f) (s'.along g) e n') :
    n.Matches n' r (.refl _) (.refl _) := by
  apply Matches.of_tracks
  intro i x y hi
  rw [h']
  intro j
  exact hm.tracks ((h ..).mp hi j)

lemma matches_same {r : ι ≃o κ} {m' : Mural κ X X'}
    (hm : m.Matches m' r (.refl _) (.refl _))
    {n' : Mural κ s.obj s'.obj} (h' : m'.Columns s s' e n') :
    n.Matches n' r (.refl _) (.refl _) := by
  apply Matches.of_tracks
  intro i x y hi
  rw [h']
  intro j
  exact hm.tracks ((h ..).mp hi j)

end Columns

variable (m s s' e)

/-- Column lift: Mural on two sheets, along an identification of
their copy indices. -/
def sheet : Mural ι s.obj s'.obj :=
  (m.cp s.idx).change s.repr.symm (s'.perm (.copies X' s.idx) e.symm).symm

lemma matches_sheet :
    (m.cp s.idx).Matches (m.sheet s s' e) (.refl _)
      s.repr.symm (s'.perm (.copies X' s.idx) e.symm).symm :=
  matches_change ..

lemma columns_sheet : m.Columns s s' e (m.sheet s s' e) := by
  intro i x y
  refine ((m.matches_sheet s s' e).symm.ink_iff i x y).symm.trans ?_
  rw [ink_cp]
  refine forall_congr' fun j => ?_
  rw [Iso.symm_symm, Iso.symm_symm]
  change m.Ink i (s.coord j x)
    ((Sheet.copies X' s.idx).coord j ((s'.perm (.copies X' s.idx) e.symm) y)) ↔ _
  rw [Sheet.coord_perm]
  rfl

lemma ink_sheet (i x y) : (m.sheet s s' e).Ink i x y ↔
    ∀ j, m.Ink i (s.coord j x) (s'.coord (e j) y) :=
  m.columns_sheet s s' e i x y

lemma columns_cp (J : Type) [Finite J] :
    m.Columns (.copies X J) (.copies X' J) (.refl _) (m.cp J) :=
  fun _ _ _ => m.ink_cp ..

lemma linearize_sheet (r : ι ≃ κ) (hr : Monotone r) :
    (m.sheet s s' e).linearize r hr = (m.linearize r hr).sheet s s' e :=
  linearize_eq _ _ _ fun _ _ _ hi =>
    (ink_sheet ..).mpr fun j => m.tracks_linearize r hr ((ink_sheet ..).mp hi j)

variable {m s s' e}

lemma Columns.eq_sheet (h : m.Columns s s' e n) : n = m.sheet s s' e :=
  h.unique (m.columns_sheet _ _ _)

lemma Columns.of_tracks
    (h : ∀ j, n.Tracks m id (s.coord j) (s'.coord (e j))) :
    m.Columns s s' e n := by
  have h' : n.Matches (m.sheet s s' e) (.refl _) (.refl _) (.refl _) :=
    .of_tracks (fun _ _ _ hi => (ink_sheet ..).mpr fun j => h j hi)
  rw [h'.eq]
  exact m.columns_sheet _ _ _

lemma Columns.linearize (h : m.Columns s s' e n) (r : ι ≃ κ) (hr : Monotone r) :
    (m.linearize r hr).Columns s s' e (n.linearize r hr) := by
  rw [h.eq_sheet, linearize_sheet]
  exact columns_sheet _ _ _ _

end Mural

/-! ### What grading of columns gives; reduction to copies -/

namespace ColumnChart

open C11.GradeColumn

variable [C.Full]
variable {D : ColumnChart X} {D' : ColumnChart X'} {E : ColumnChart Y} {E' : ColumnChart Y'}
variable [Fintype ι] [Fintype κ]
variable {m : Mural ι X X'} {p : ι → ℝ} {n : Mural κ Y Y'} {q : κ → ℝ} {r : ι ≃o κ}

lemma Grades.sheet (h : D.Grades D' m p) (s t e) :
    (D.d s).Grades (D'.d t) (m.sheet s t e) p :=
  h.columns (m.columns_sheet s t e)

lemma Grades.unique (h : D.Grades D' m p) {F} (h' : D.Grades F m p) : D' = F :=
  D'.ext F fun t => (h.sheet (.copies X t.idx) t (.refl _)).unique (h'.sheet ..)

lemma Grades.of_matches (h : D.Grades D' m p) {n : Mural κ X X'}
    (hm : m.Matches n r (.refl _) (.refl _)) (hq : ∀ i, q (r i) = p i) :
    D.Grades D' n q where
  columns {s t e _} hc :=
    ((m.columns_sheet s t e).matches_same hm hc).grades
      (fun _ => by simp) hq (h.sheet ..) (fun _ => by simp)

lemma Follows.grades {f : X ≅ₒ Y} {g : X' ≅ₒ Y'} (h : D.Follows E f)
    (hD : D.Grades D' m p) (hE : E.Grades E' n q)
    (hm : m.Matches n r f g) (hq : ∀ i, q (r i) = p i) :
    D'.Follows E' g := by
  intro t
  let s := Sheet.copies X t.idx
  let e : s.idx ≃ t.idx := .refl _
  have hm' := (m.columns_sheet s t e).matches_along hm
    (n.columns_sheet (s.along f) (t.along g) e)
  have hd (U) : (E.d (s.along f)).extd ((Iso.refl _).cut U) = (D.d s).extd U := by
    rw [h s, Iso.cut_refl]
    rfl
  apply Degree.extd_ext
  intro V
  have := hm'.extd_grades hd hq (hD.sheet ..) (hE.sheet (s.along f) (t.along g) e) V
  rwa [Iso.cut_refl] at this

lemma Follows.grades_pull {f : X ≅ₒ Y} {g : X' ≅ₒ Y'}
    (h : D.Follows E f) (h' : D'.Follows E' g)
    (hm : m.Matches n r f g) (hq : ∀ i, q (r i) = p i)
    (hE : E.Grades E' n q) : D.Grades D' m p where
  columns {s t e _} hc := by
    have hnew := n.columns_sheet (s.along f) (t.along g) e
    exact (hc.matches_along hm hnew).symm.grades
      (fun _ => by rw [h s]; simp)
      (fun i => by rw [← hq, OrderIso.apply_symm_apply]) (hE.columns hnew)
      (fun _ => by rw [h' t]; simp)

lemma bipair (D : ColumnChart X) (s t) : Bipair (D.d s) (D.d t) (D.d (s.pair t)) :=
  D.valid.add s t

lemma Grades.chart_integral (h : D.Grades D' m p)
    {s t : Sheet X} {s' t' : Sheet X'} {e : s.idx ≃ s'.idx} {d : t.idx ≃ t'.idx}
    {n : Mural ι s.obj s'.obj} {l : Mural ι t.obj t'.obj}
    (hn : m.Columns s s' e n) (hl : m.Columns t t' d l)
    {f : s.obj ⟶ₒ t.obj} {g : s'.obj ⟶ₒ t'.obj}
    (ht : n.Tracks l id f g) (hi : D.chart.Integral s t f) :
    D'.chart.Integral s' t' g := by
  rw [D.chart_integral_iff] at hi
  rw [D'.chart_integral_iff]
  exact (D.bipair s t).integral_grades (h.columns hn) (h.columns hl)
    (h.columns (hn.pair hl)) ht hi

lemma Integral.grades {f : X ⟶ₒ X} {g : X' ⟶ₒ X'}
    (hi : D.Integral f) (h : D.Grades D' m p) (ht : m.Tracks m id f g) :
    D'.Integral g :=
  h.chart_integral m.columns_one m.columns_one ht hi

private abbrev source (X : C.Obj) (t : Sheet X') := Sheet.copies X t.idx

variable (D m p) (d : (t : Sheet X') → Degree t.obj.Cut)
variable (hd : ∀ t, (D.d (Sheet.copies X t.idx)).Grades (d t)
  (m.sheet (Sheet.copies X t.idx) t (.refl _)) p)
include hd

private lemma grades_all {s : Sheet X} {t : Sheet X'} {e : s.idx ≃ t.idx}
    {k : Mural ι s.obj t.obj} (hc : m.Columns s t e k) :
    (D.d s).Grades (d t) k p :=
  ((m.columns_sheet (source X t) t (.refl _)).matches_source hc).grades
    (D.valid.perm _ _ _) (fun _ => rfl) (hd t) (by simp)

lemma exists_of_copies : ∃ F : ColumnChart X', F.d = d ∧ D.Grades F m p := by
  have hc (t) := m.columns_sheet (source X t) t (.refl _)
  have valid : IsColumnChart d := by
    constructor
    · intro t u
      exact (D.bipair _ _).grades (hd t) (hd u)
        (grades_all D m p d hd ((hc t).pair (hc u)))
    · intro t
      exact (D.bipair _ _).integral_grades (hd t) (hd t)
        (grades_all D m p d hd ((hc t).pair (hc t))) (.refl _) (D.valid.diag _)
    · intro t u e
      let k := m.columns_sheet (source X t) u ((Equiv.refl _).trans e)
      exact ((hc t).matches_target e k).extd_grades
        (fun _ => by simp) (fun _ => rfl) (hd t) (grades_all D m p d hd k)
  exact ⟨⟨d, valid⟩, rfl, ⟨grades_all D m p d hd⟩⟩

end ColumnChart

/-! ### Flatness on columns and construction of grading -/

namespace Mural.Columns

variable [Finite ι] {m : Mural ι X X'}
variable {s : Sheet X} {t : Sheet X'} {e : s.idx ≃ t.idx}
variable {n : Mural ι s.obj t.obj} (h : m.Columns s t e n)
include h

lemma net (L : LowerSet ι) :
    n.net L = s.repr.symm.cut (Cut.pi (fun _ : s.idx => m.net L)) := by
  rw [h.eq_sheet, Iso.cut_eq_map]
  exact ((m.matches_sheet s t e).net (s := L) (t := L) (fun _ => Iff.rfl)).symm

lemma len_net (L : LowerSet ι) : len (n.net L) = Nat.card s.idx * len (m.net L) := by
  let := Fintype.ofFinite s.idx
  simp [h.net, Cut.len_pi, Nat.card_eq_fintype_card]

lemma wt (i : ι) : n.net.wt i = Nat.card s.idx * m.net.wt i := by
  rw [Net.wt, Net.wt, Net.hi, Net.lo, h.len_net, h.len_net, ← mul_sub]
  rfl

variable [C.Full] {D : ColumnChart X} (hd : m.net.Flat D.base)
include hd

lemma reg (L : LowerSet ι) : (D.d s).reg (n.net L) := by
  rw [h.net]
  exact ((D.isPi_one s).reg_cutPi (fun _ => m.net L)).mpr fun _ => hd.reg _

lemma d (L : LowerSet ι) : (D.d s).d (n.net L) = Nat.card s.idx * D.base.d (m.net L) := by
  let := Fintype.ofFinite s.idx
  rw [h.net]
  calc
    _ = ∑ _j : s.idx, D.base.d (m.net L) :=
      (D.isPi_one s).d_cutPi (U := fun _ => m.net L) (fun _ => hd.reg _)
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma dw (i : ι) : n.net.dw (D.d s) i = Nat.card s.idx * m.net.dw D.base i := by
  rw [Net.dw, Net.dw, Net.hi, Net.lo, h.d hd, h.d hd, ← mul_sub]
  rfl

lemma flat : n.net.Flat (D.d s) := by
  constructor
  intro L K
  refine ⟨h.reg hd L, h.reg hd K, ?_⟩
  rw [← map_inf, ← map_sup, h.d hd, h.d hd, h.d hd, h.d hd,
    ← mul_add, hd.eq L K, mul_add]

end Mural.Columns

namespace ColumnChart

variable [C.Full] [Fintype ι] [Fintype κ]
variable {D : ColumnChart X} {E : ColumnChart Y} {m : Mural ι X Y} {q : ι → ℝ}

lemma Scalars.grades {K : Type*} [Semiring K] {S : C.Scalars K}
    (hs : D.Scalars S) (g : D.Grades E m q) : E.Scalars S :=
  fun r => (hs r).grades g (m.tracks_scalar S r)

namespace Grades

variable (g : D.Grades E m q)
include g

lemma copies (J : Type) [Finite J] :
    (D.copies J).Grades (E.copies J) (m.cp J) q :=
  g.columns (m.columns_cp _)

lemma closed (hc : D.Closed) : E.Closed :=
  fun t => (g.sheet (.copies X t.idx) t (.refl _)).closed (hc _)

lemma linearize (e : ι ≃ κ) (he : Monotone e) :
    D.Grades E (m.linearize e he) (q ∘ e.symm) where
  columns {_ _ _ _} h := by
    rw [h.eq_sheet, ← Mural.linearize_sheet]
    exact (g.sheet ..).linearize e he

end Grades

variable (D m) (h : m.net.Flat D.base) (q : ι → ℝ)
include h

theorem exists_grades : ∃ F, D.Grades F m q := by
  have hd (t) := (D.d _).grades_grade _
    ((m.columns_sheet (source X t) t (.refl _)).flat h) q
  obtain ⟨F, _, g⟩ := D.exists_of_copies m q _ hd
  exact ⟨F, g⟩

/-- Grade a column chart, subtracting shifts q. -/
def grade : ColumnChart Y := (D.exists_grades m h q).choose

theorem grades_grade : D.Grades (D.grade m h q) m q :=
  (D.exists_grades m h q).choose_spec

omit h in
theorem Grades.eq_grade {D : ColumnChart X} {m : Mural ι X Y} {q}
    (g : D.Grades E m q) : E = D.grade m g.flat q :=
  g.unique (D.grades_grade m _ q)

theorem base_grade :
    (D.grade m h q).base = D.base.grade m h q :=
  (D.grades_grade m h q).base.eq_grade

theorem d_grade (s t e) :
    (D.grade m h q).d t = (D.d s).grade (m.sheet s t e)
      ((m.columns_sheet s t e).flat h) q :=
  ((D.grades_grade m h q).sheet s t e).eq_grade

theorem copies_grade (J : Type) [Finite J] :
    (D.grade m h q).copies J = (D.copies J).grade (m.cp J)
      ((m.columns_cp J).flat h) q :=
  ((D.grades_grade m h q).copies J).eq_grade

theorem grade_linearize (e : ι ≃ κ) (he : Monotone e) :
    D.grade (m.linearize e he) (h.push e he) (q ∘ e.symm) = D.grade m h q :=
  ((D.grades_grade m h q).linearize e he).eq_grade.symm

end ColumnChart

/-! ### Grade constructor aliases for Binary and Transport -/

variable [C.Full] [Fintype ι] [Fintype κ]
variable {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ×ₒ Y).Cut}
variable {m : Mural ι X X'}

namespace C11.GradeColumn.Bipair

variable {n : Mural ι Y Y'} (h : Bipair D E F)
variable (hm : m.net.Flat D) (hn : n.net.Flat E) (q : ι → ℝ)

theorem grade :
    Bipair (D.grade m hm q) (E.grade n hn q)
      (F.grade (m.prod n) (h.flat_prod hm hn) q) :=
  h.grades (D.grades_grade ..) (E.grades_grade ..) (F.grades_grade ..)

theorem integral_grade {f : X ⟶ₒ Y} {g : X' ⟶ₒ Y'} (ht : m.Tracks n id f g)
    (hi : F.extd f.graph = D.extd ⊤) :
    (F.grade (m.prod n) (h.flat_prod hm hn) q).extd g.graph = (D.grade m hm q).extd ⊤ :=
  h.integral_grades (D.grades_grade ..) (E.grades_grade _ hn _) (F.grades_grade ..) ht hi

end C11.GradeColumn.Bipair

theorem Mural.Matches.extd_grade {e : ι ≃o κ} {f g} {n : Mural κ Y Y'}
    (h : m.Matches n e f g) (he : ∀ U, E.extd (f.cut U) = D.extd U)
    {p q} (hq : ∀ i, q (e i) = p i)
    (hd : m.net.Flat D) (V) :
    (E.grade n (h.flat_extd he hd) q).extd (g.cut V) = (D.grade m hd p).extd V :=
  h.extd_grades he hq (D.grades_grade ..) (E.grades_grade ..) V

end OAI.NumberTheory.BSD
