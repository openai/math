module

public import OAI.NumberTheory.Langlands.ED.Pencil
public import OAI.NumberTheory.Langlands.ED.Row
import OAI.NumberTheory.Langlands.ED.RowLaws
import OAI.NumberTheory.Langlands.ED.Width.WidthPolar

/-!
# Framing with reversible pivots

Words are formed from section arrows and an extra operator z, commuting
with each section, by allowing also the inverses of the pivots s + z t
(assumed to be isomorphisms). The key fact is that loop words commute.
We also get isomorphisms identifying each width with width zero, via words.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Division
open scoped Ac

variable [Division] {d : Type} [Fintype d] {C : Ac}

@[expose] public section

structure Pivoting (A : Diagram d C) where
  z (W) : Mor (A W) (A W)
  step (W : Width d) (x : d → GaussRat) : IsoA (A W) (A (W + twice x))
  natural {W V} (a : Arrow W V) : z W ≫ₐ A.map a = A.map a ≫ₐ z V
  pivot (W x) : (step W x).hom = A.map (sqS W x) + (z W ≫ₐ A.map (sqT W x))
  map_comp {W V U} (a : Arrow W V) (b : Arrow V U) :
    A.map (comp a b) = A.map a ≫ₐ A.map b

omit [Division] in
@[elab_as_elim] theorem twice_induction {P : Width d → Prop} (W)
    (base : ∀ x, P (twice x)) (add : ∀ U V, P U → P V → P (U+V))
    (neg : ∀ U, P U → P (-U)) :
    P W := by
  have h (U) : P ((2 : ℚ) • U) := by
    induction U using Width.sq_induction with
    | square x => exact base x
    | add U V h i => rw [smul_add]; exact add _ _ h i
    | neg U h => rw [smul_neg]; exact neg _ h
  simpa using h ((2:ℚ)⁻¹ • W)

end

namespace Pivoting

variable {A : Diagram d C} (p : Pivoting A)

public inductive Word : ∀ {W V}, Mor (A W) (A V) → Prop
  | id (W) : Word (aid (A W))
  | arrow {W V} (a : Arrow W V) : Word (A.map a)
  | z (W) : Word (p.z W)
  | back (W x) : Word (p.step W x).inv
  | add {W V} {f g : Mor (A W) (A V)} : Word f → Word g → Word (f+g)
  | seq {W V U} {f : Mor (A W) (A V)} {g : Mor (A V) (A U)} :
      Word f → Word g → Word (f ≫ₐ g)
variable {W V U : Width d}

public lemma step_word (W x) : p.Word (p.step W x).hom := by
  rw [p.pivot]
  exact .add (.arrow _) (.seq (.z _) (.arrow _))


public lemma iso_word (W V) :
    ∃ e : IsoA (A W) (A V), p.Word e.hom ∧ p.Word e.inv := by
  suffices h : ∀ D X Y, Y = X + D → ∃ e : IsoA (A X) (A Y), p.Word e.hom ∧ p.Word e.inv from
    h (V-W) W V (by abel)
  intro D
  induction D using twice_induction with
  | base x =>
    rintro X _ rfl
    exact ⟨p.step X x, p.step_word .., .back ..⟩
  | add U V h i =>
    intro X Y he
    obtain ⟨a,ha,ha'⟩ := h X _ rfl
    obtain ⟨b,hb,hb'⟩ := i (X+U) Y (by rw [he, add_assoc])
    exact ⟨a.trans b, .seq ha hb, .seq hb' ha'⟩
  | neg U h =>
    intro X Y he
    obtain ⟨a,ha,ha'⟩ := h Y X (by rw [he, neg_add_cancel_right])
    exact ⟨a.symm, ha', ha⟩


variable [Laws]
open Division.Laws

lemma relocate {X Y : Width d} (a : Arrow W V) (h : Y-X = V-W) :
    ∃ b : Arrow X Y, symbol b = symbol a := by
  have e : W + (X-W) = X := by abel
  have e' : V + (X-W) = Y := by
    rw [show V + (X-W) = (V-W)+X by abel, ← h]
    abel
  refine ⟨castArrow e e' (tensor a (Division.id _)), ?_⟩
  rw [symbol_castArrow, symbol_tensor, symbol_id, mul_one]

structure Shift (f : Mor (A W) (A V)) where
  at' (X Y) (h : Y-X = V-W) : Mor (A X) (A Y)
  center : at' W V rfl = f
  natural {X X' Y Y' : Width d} (h h') (a : Arrow X X') (b : Arrow Y Y')
      (e : symbol a = symbol b) :
    A.map a ≫ₐ at' X' Y' h' = at' X Y h ≫ₐ A.map b
  commute (X Y h) : p.z X ≫ₐ at' X Y h = at' X Y h ≫ₐ p.z Y

lemma shift_arrow (a : Arrow W V) : Nonempty (p.Shift (A.map a)) := by
  choose b hb using fun X Y h => relocate (X := X) (Y := Y) a h
  refine ⟨⟨fun X Y h => A.map (b X Y h), ?_, ?_, fun _ _ _ => p.natural _⟩⟩
  · rw [symbol_injective (hb W V rfl)]
  · intro X X' Y Y' h h' c d e
    rw [← p.map_comp, ← p.map_comp]
    exact congrArg _ (symbol_injective (by rw [symbol_comp, symbol_comp, hb, hb, e, mul_comm]))


lemma shift_endo (q : ∀ X, Mor (A X) (A X))
    (hn : ∀ {X Y} (a : Arrow X Y), A.map a ≫ₐ q Y = q X ≫ₐ A.map a)
    (hc : ∀ X, p.z X ≫ₐ q X = q X ≫ₐ p.z X) :
    Nonempty (p.Shift (q W)) := by
  have r (X Y) (h : Y-X = W-W) : Y = X := sub_eq_zero.mp (h.trans (sub_self W))
  let g (X Y) (h) : Mor (A X) (A Y) := (r X Y h).symm ▸ q X
  have hg (X) (h) : g X X h = q X := rfl
  refine ⟨⟨g,hg W rfl,?_,?_⟩⟩
  · intro X X' Y Y' h h' a b e
    obtain rfl := (r X Y h).symm
    obtain rfl := (r X' Y' h').symm
    rw [symbol_injective e]
    exact hn b
  · intro X Y h
    obtain rfl := (r X Y h).symm
    exact hc X

omit [Division] [Laws] in
lemma slide_assoc {X Y Y' Z T : C} {a : Mor X Y} {b : Mor Y Z}
    {c : Mor X Y'} {d : Mor Y' Z} (e : a ≫ₐ b = c ≫ₐ d) (g : Mor Z T) :
    a ≫ₐ b ≫ₐ g = c ≫ₐ d ≫ₐ g := by rw [← Mor.seq_assoc, e, Mor.seq_assoc]


lemma shift_seq {f : Mor (A W) (A V)} {g : Mor (A V) (A U)}
    (hf : p.Shift f) (hg : p.Shift g) :
    Nonempty (p.Shift (f ≫ₐ g)) := by
  let m (X) := X + (V-W)
  have hm (X) : m X - X = V - W := by dsimp [m]; abel
  have hn (X Z) (h : Z-X = U-W) : Z - m X = U - V := by
    rw [show Z - m X = (Z-X)-(m X-X) by abel, h, hm]; abel
  refine ⟨⟨fun X Z h => hf.at' X (m X) (hm X) ≫ₐ hg.at' (m X) Z (hn _ _ h), ?_,?_,?_⟩⟩
  · suffices ∀ Y, Y = V → ∀ h h', hf.at' W Y h ≫ₐ hg.at' Y U h' = f ≫ₐ g from
      this _ (by dsimp [m]; abel) _ _
    rintro _ rfl h h'
    rw [hf.center, hg.center]
  · intro X X' Z Z' h h' a c e
    obtain ⟨b,hb⟩ := relocate (X := m X) (Y := m X') a (by dsimp [m]; abel)
    rw [slide_assoc (hf.natural (hm X) (hm X') a b hb.symm),
      hg.natural (hn _ _ h) (hn _ _ h') b c (hb.trans e), Mor.seq_assoc]
  · intro X Z h
    rw [slide_assoc (hf.commute X (m X) (hm X)), hg.commute (m X) Z (hn _ _ h),
      Mor.seq_assoc]


omit [Division] [Laws] in
lemma slide_inv {X Y X' Y' : C} {e : IsoA X Y} {e' : IsoA X' Y'}
    {a : Mor X X'} {b : Mor Y Y'}
    (h : a ≫ₐ e'.hom = e.hom ≫ₐ b) :
    b ≫ₐ e'.inv = e.inv ≫ₐ a := by
  calc
    _ = e.inv ≫ₐ e.hom ≫ₐ b ≫ₐ e'.inv := by rw [IsoA.inv_hom_seq]
    _ = _ := by rw [slide_assoc h.symm, IsoA.hom_inv, Mor.seq_aid]

lemma slide_square {W W'} (x) (a : Arrow W W')
    (b : Arrow (W + twice x) (W' + twice x)) (e : symbol a = symbol b) :
    A.map b ≫ₐ (p.step W' x).inv = (p.step W x).inv ≫ₐ A.map a := by
  apply slide_inv
  rw [p.pivot, p.pivot, Mor.seq_add, Mor.add_seq,
    slide_assoc (p.natural a).symm, Mor.seq_assoc]
  simp only [← p.map_comp]
  have e' : comp a (sqS W' x) = comp (sqS W x) b :=
    symbol_injective (by rw [symbol_comp, symbol_comp, symbol_sqS, symbol_sqS, e, mul_comm])
  have e'' : comp a (sqT W' x) = comp (sqT W x) b :=
    symbol_injective (by rw [symbol_comp, symbol_comp, symbol_sqT, symbol_sqT, e, mul_comm])
  rw [e', e'']

omit [Laws] in
lemma step_natural (W x) :
    p.z (W + twice x) ≫ₐ (p.step W x).inv = (p.step W x).inv ≫ₐ p.z W := by
  apply slide_inv
  rw [pivot, Mor.seq_add, Mor.add_seq, p.natural, Mor.seq_assoc, p.natural (sqT W x)]


lemma shift_back (W x) : Nonempty (p.Shift (p.step W x).inv) := by
  have r (X Y : Width d) (h : Y-X = W-(W + twice x)) : X = Y + twice x := by
    rw [show Y = (Y-X)+X by abel, h]; abel
  let g (X Y) (h) : Mor (A X) (A Y) := (r X Y h).symm ▸ (p.step Y x).inv
  refine ⟨⟨g,rfl,?_,?_⟩⟩
  · intro X X' Y Y' h h' a b e
    obtain rfl := r X Y h
    obtain rfl := r X' Y' h'
    exact p.slide_square x b a e.symm
  · intro X Y h
    obtain rfl := r X Y h
    exact p.step_natural Y x

lemma shift_word {f : Mor (A W) (A V)} (h : p.Word f) : Nonempty (p.Shift f) := by
  induction h with
  | id W => exact p.shift_endo (fun _ => aid _) (by simp) (by simp)
  | arrow a => exact p.shift_arrow a
  | z W => exact p.shift_endo _ (fun a => (p.natural a).symm) (fun _ => rfl)
  | back W x => exact p.shift_back W x
  | add _ _ hf hg =>
    obtain ⟨s⟩ := hf
    obtain ⟨t⟩ := hg
    refine ⟨⟨fun X Y h => s.at' X Y h + t.at' X Y h,
      by rw [s.center, t.center], ?_, ?_⟩⟩
    · intro X X' Y Y' h h' a b e
      rw [Mor.seq_add, Mor.add_seq, s.natural h h' a b e, t.natural h h' a b e]
    · intro X Y h
      rw [Mor.seq_add, Mor.add_seq, s.commute X Y h, t.commute X Y h]
  | seq _ _ hf hg => exact p.shift_seq hf.some hg.some

omit [Laws] in
public theorem word_natural (q : ∀ X, Mor (A X) (A X))
    (hn : ∀ {X Y} (a : Arrow X Y), q X ≫ₐ A.map a = A.map a ≫ₐ q Y)
    (hc : ∀ X, q X ≫ₐ p.z X = p.z X ≫ₐ q X)
    {f : Mor (A W) (A V)} (h : p.Word f) :
    q W ≫ₐ f = f ≫ₐ q V := by
  induction h with
  | id => simp
  | arrow a => exact hn a
  | z X => exact hc X
  | back X x =>
    apply slide_inv
    rw [pivot, Mor.seq_add, Mor.add_seq, slide_assoc (hc X), hn, hn, Mor.seq_assoc]
  | add _ _ hf hg => rw [Mor.seq_add, Mor.add_seq, hf, hg]
  | seq _ _ hf hg => rw [slide_assoc hf, hg, Mor.seq_assoc]

public theorem loop_comm {f g : Mor (A W) (A W)} (hf : p.Word f) (hg : p.Word g) :
    f ≫ₐ g = g ≫ₐ f := by
  obtain ⟨s⟩ := p.shift_word hf
  rw [← s.center]
  have r (X : Width d) : X-X = W-W := by simp
  exact p.word_natural (fun X => s.at' X X (r X))
    (fun a => (s.natural _ _ a a rfl).symm)
    (fun X => (s.commute X X (r X)).symm) hg

end Pivoting
end OAI.NumberTheory.Langlands.ED

