module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Yoke
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fund
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-! The unstaked motion charge. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drum

open LatticeModifications PIT Supply Cube Filter Coat
open scoped Ac

variable {I D ι : Type} {M : Machine I} {n : ℕ} {i : I}
variable (o : Office M D) (p : Paper M.R)
variable {H : I → Heart}
variable (w : ∀ i, Film (o.lamp i).eye (p.ink i).toMedium (H i))

abbrev naked (i : I) (g : Grade) :=
  (w i).v ((p.coat i).B.v g)

def face (i : I) (P : Plate o.lamp) (A : Tokens) : Sb (naked o p w i (deg A)) :=
  (w i).wash _ (((p.coat i).cameo (o.lamp i).eval (deg A)).pull
    (P.signed i A (Office.file M i A)))

abbrev over (i : I) (g : Grade) :=
  Car (p.coat i).B (M.bench i).A g (tUnit _) (tUnit _)

variable {g h j : Grade}

def tap {b : Bench} {R : Graded b.N Grade}
    (u : Car R b.A g (tUnit _) (tUnit _)) (e : h + g = j) :
    b.Arr (R.v h) (R.v j) :=
  b.F.map (tLUnit _).inv ≫ₐ u.act e ≫ₐ b.F.map (tLUnit _).hom

abbrev pin (i : I) (g : Grade) : Atom (M.N i) Grade := ⟨g,tUnit _⟩

abbrev release (i : I) (g : Grade) :
    IsoA (room o p w (pin i g)) (naked o p w i g) :=
  (w i).unseat _

theorem release_tap (u : over p i g) (hu : (p.ink i).ok u.arr) (e : h + g = j) :
    (release o p w i h).hom ≫ₐ (w i).sp (tap u e) =
      (w i).sp (u.act e) ≫ₐ (release o p w i j).hom := by
  rw [tap, (w i).seq ((p.ink i).lunit_inv _) ((p.ink i).seq
    ((p.ink i).act hu e) ((p.ink i).lunit _)),
    (w i).seq ((p.ink i).act hu _) ((p.ink i).lunit _)]
  exact (release o p w i h).hom_inv_seq _

variable (f : (o.lamp i).eye.Fitted) (s : (o.lamp i).eye.Rich)
include f s

theorem release_cut (P : Plate o.lamp) (A : Tokens) :
    (release o p w i (deg A)).hom.push (cut o p w P (pin i (deg A))) =
      face o p w i P A := by
  have r := (p.coat i).chart_cameo ((o.lamp i).attach f) (tUnit _) (deg A)
  erw [release, cut, (w i).unseat_wash, P.atom_deg _ f s, word, undeg_deg, face, r,
    ((o.lamp i).attach f).unstake_left]

theorem gap_face (P Q : Plate o.lamp) (A : Tokens) :
    gap (cut o p w P (pin i (deg A))) (cut o p w Q (pin i (deg A))) =
      gap (face o p w i P A) (face o p w i Q A) := by
  rw [← Coat.Film.gap_iso (release o p w i (deg A)), release_cut o p w f s, release_cut o p w f s]

omit f s in
theorem gap_takes
    {x y : Atom (M.N i) Grade} (a : Car (M.R i) (M.bench i).A g x.aux y.aux)
    (e : x.g + g = y.g)
    {t} (acts : Takes o p w (x:=x) (y:=y) (a.regrade (by rw [← e]; abel)) t)
    {u} (r : (p.coat i).Rep a u) (hu : (p.ink i).ok u.arr)
    (P Q : Plate o.lamp) :
    gap (t.push (cut o p w P x)) (cut o p w Q y) =
      gap (((w i).sp (u.act e)).push (cut o p w P x)) (cut o p w Q y) := by
  obtain ⟨v,r',hv,rfl⟩ := acts
  have d : g = y.g - x.g := by rw [← e]; abel
  subst g
  exact (w i).gap_choice (x := stage o p x) (y := stage o p y)
    ((p.ink i).act hv e) ((p.ink i).act hu e) (r'.square _ e) (r.square _ e) _ _


theorem gap_tap {A B : Tokens}
    (a : Car (M.R i) (M.bench i).A g (tUnit _) (tUnit _))
    (e : deg A + g = deg B)
    {t} (acts : Takes o p w (x:=pin i (deg A)) (y:=pin i (deg B))
      (a.regrade (show g = deg B - deg A by rw [← e]; abel)) t)
    {u} (r : (p.coat i).Rep a u) (hu : (p.ink i).ok u.arr)
    (P Q : Plate o.lamp) :
    gap (t.push (cut o p w P (pin i (deg A)))) (cut o p w Q (pin i (deg B))) =
      gap (((w i).sp (tap u e)).push (face o p w i P A)) (face o p w i Q B) := by
  refine (gap_takes o p w _ e acts r hu ..).trans ?_
  rw [← Coat.Film.gap_iso (release o p w i (deg B)), ← Mor.seq_push,
    ← release_tap o p w u hu, Mor.seq_push,
    release_cut o p w f s, release_cut o p w f s]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drum
