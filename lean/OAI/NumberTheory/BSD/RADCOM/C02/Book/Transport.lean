module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Page
import OAI.NumberTheory.HeckeWeil.AR.Flat
import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# Transport of pages along isometries
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.BookData.Page
open OAI.NumberTheory.HeckeWeil AR Information ProbabilityTheory

variable {A : Type} {X Y : Type*} [BTCone X] [BTCone Y]
  {p : X → Prop} {q : Y → Prop}

@[expose] public def map (P : Page A X p) (f : X → Y) (hz : f 0 = 0)
    (hd : ∀ x y, dist (f x) (f y) = dist x y)
    (law : ∀ x y v, displ x y = gaussianReal 0 v →
      displ (f x) (f y) = gaussianReal 0 v)
    (ok : ∀ x, p x → q (f x)) :
    Page A Y q where
  read r := f (P.read r)
  read_map hr e := congrArg _ (P.read_map hr e)
  read_joint h := by
    rw [P.read_joint h]
    exact similarity_cadd (c := 1) hz (fun _ _ => by rw [hd, one_mul]) ..
  read_ok hr := ok _ (P.read_ok hr)
  displ_zero hr := hz ▸ law _ _ _ (P.displ_zero hr)
  opp hr := by
    obtain ⟨y,hy,hl,ha⟩ := P.opp hr
    refine ⟨f y, ok y hy, hz ▸ law _ _ _ hl, ?_⟩
    rw [← similarity_cadd (c := 1) hz (fun _ _ => by rw [hd, one_mul]), ha, hz]
  displ_read hr hs := by
    rw [hd]
    exact law _ _ _ (P.displ_read hr hs)
  dist_le_info hr hs := by
    rw [hd]
    exact P.dist_le_info hr hs

/-- Reflection when every good point lifts. -/
public lemma reflect [Finite A] [Nonempty A] (P : Page A Y q) (f : X → Y) (hz : f 0 = 0)
    (hd : ∀ x y, dist (f x) (f y) = dist x y)
    (law : ∀ x y, displ (f x) (f y) = displ x y)
    (ok : ∀ y, q y → ∃ x, p x ∧ f x = y) :
    ∃ Q : Page A X p, ∀ {α : Type} {r : A → α}, Uniform r → f (Q.read r) = P.read r := by
  have inj := (isometry_iff_dist_eq.mpr hd).injective
  have add := similarity_cadd (c := 1) hz (fun _ _ => by rw [hd, one_mul])
  classical
  let back (y : Y) : X := if h : q y then (ok y h).choose else 0
  have good {y} (h : q y) : p (back y) ∧ f (back y) = y := by
    simpa only [back, dite_eq_left h] using (ok y h).choose_spec
  have read {α : Type} {r : A → α} (hr : Uniform r) :
      f (back (P.read r)) = P.read r := (good (P.read_ok hr)).2
  exact ⟨{
    read r := back (P.read r)
    read_map hr e := congrArg _ (P.read_map hr e)
    read_joint {α β r s} h := by
      apply inj
      rw [read h, add, read ((uniform_fst _ _).comp h), read ((uniform_snd _ _).comp h)]
      exact P.read_joint h
    read_ok hr := (good (P.read_ok hr)).1
    displ_zero hr := by rw [← law, hz, read hr, P.displ_zero hr]
    opp hr := by
      obtain ⟨y,hy,hl,ha⟩ := P.opp hr
      refine ⟨back y, (good hy).1, ?_, ?_⟩
      · rw [← law, hz, (good hy).2, hl]
      · apply inj; rw [add, read hr, (good hy).2, ha, hz]
    displ_read hr hs := by rw [← law, ← hd, read hr, read hs, P.displ_read hr hs]
    dist_le_info hr hs := by
      rw [← hd, read hr, read hs]
      exact P.dist_le_info hr hs
  }, fun hr => read hr⟩

public lemma displ_eq [StrikeAPI] [LawTheory X] [LawTheory Y]
    {x x' : X} {y y' : Y} (h : ∀ t, call x x' t = call y y' t) :
    displ x x' = displ y y' :=
  displ_unique (displ_int ..) (fun t => (h t).trans (displ_call ..).symm)

end OAI.NumberTheory.BSD.RADCOM.BookData.Page
