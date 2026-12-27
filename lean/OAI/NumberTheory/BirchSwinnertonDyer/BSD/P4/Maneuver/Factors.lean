module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAddMatch

/-!
# The chain factors in the finite maneuver

Two positive cellular complexes `V` (on C), `X` (on B);
negative cellular terms `L n` (indexed *backwards*). Vacuums
`u` on BA, `w` on AC. Juxtaposition is a specified exterior
product of terms (biadditive functor).
The data of the two factors η and e. Their through-negative
composite `pass : u·V → X·w`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver

open BSD.SharedCat CategoryTheory Category HomologicalComplex
open BiAdd

variable {B A C D E J : Type*} [Category* B] [Category* A] [Category* C]
  [Category* D] [Category* E] [Category* J] [Preadditive B] [Preadditive A]
  [Preadditive C] [Preadditive D] [Preadditive E] [Preadditive J]
  {F : BiAdd B A D} {G : BiAdd A C E}
  {X : CochainComplex B ℤ} {L : ℤ → A} {V : CochainComplex C ℤ} {u : D} {w : E}

variable (F G X L V u w) in
structure Links where
  /-- Signed negative differential, i.e., (-1)^n times the differential. -/
  δ (n : ℤ) : L (n+1) ⟶ L n
  /-- Coevaluation component. -/
  η (n : ℤ) : u ⟶ F.obj (X.X n) (L n)
  /-- Evaluation component. -/
  e (n : ℤ) : G.obj (L n) (V.X n) ⟶ w

variable (F G X L V u w) in
/-- Componentwise form of both chain factors. Signs arranged so
that both equations are unsigned. -/
structure Factors extends Links F G X L V u w where
  δδ (n) : δ (n+1) ≫ δ n = 0
  η_comm (n) : η n ≫ F.map (X.d n (n+1)) (𝟙 _) =
    η (n+1) ≫ F.map (𝟙 _) (δ n)
  e_comm (n) : G.map (𝟙 _) (V.d n (n+1)) ≫ e (n+1) =
    G.map (δ n) (𝟙 _) ≫ e n

variable {H : BiAdd D C J} {K : BiAdd B E J}

abbrev start (H : BiAdd D C J) (u : D) (V : CochainComplex C ℤ) :=
  ((H.left u).mapHomologicalComplex _).obj V

abbrev stop (K : BiAdd B E J) (X : CochainComplex B ℤ) (w : E) :=
  ((K.right w).mapHomologicalComplex _).obj X

namespace Factors

variable (f : Factors F G X L V u w) (σ : F.Assoc G H K)

def pass : start H u V ⟶ stop K X w where
  f n := H.map (f.η n) (𝟙 _) ≫ (σ.app _ _ _).hom ≫ K.map (𝟙 _) (f.e n)
  comm' := by
    rintro n _ rfl
    change (_ ≫ _ ≫ _) ≫ K.map (X.d _ _) (𝟙 _) =
      H.map (𝟙 _) (V.d _ _) ≫ _ ≫ _ ≫ _
    calc
      _ = H.map (f.η n) (𝟙 _) ≫ (σ.app _ _ _).hom ≫ K.map (X.d _ _) (f.e n) := by
        simp only [assoc, K.comp_map, comp_id, id_comp]
      _ = H.map (f.η n) (𝟙 _) ≫
          H.map (F.map (X.d _ _) (𝟙 _)) (𝟙 _) ≫ (σ.app _ _ _).hom ≫ K.map (𝟙 _) (f.e n) := by
        rw [σ.naturality_assoc, K.comp_map, G.map_id, id_comp, comp_id]
      _ = H.map (f.η (n+1)) (𝟙 _) ≫
          H.map (F.map (𝟙 _) (f.δ n)) (𝟙 _) ≫ (σ.app _ _ _).hom ≫ K.map (𝟙 _) (f.e n) := by
        rw [comp_map_assoc, η_comm, comp_map_assoc]
      _ = H.map (f.η (n+1)) (𝟙 _) ≫
          H.map (F.map (𝟙 _) (𝟙 _)) (V.d _ _) ≫ (σ.app _ _ _).hom ≫
          K.map (𝟙 _) (f.e (n+1)) := by
        simp only [σ.naturality_assoc, K.comp_map, e_comm]
      _ = _ := by simp only [comp_map_assoc, F.map_id, id_comp, comp_id]

lemma pass_f (n) :
    (f.pass σ).f n = H.map (f.η n) (𝟙 _) ≫ (σ.app _ _ _).hom ≫ K.map (𝟙 _) (f.e n) :=
  rfl

/-- The chain representative of through-negative realizes endpoint
restriction, up to homotopy. -/
def Turns {Y : CochainComplex J ℤ} (r : Y ⟶ start H u V) (s : Y ⟶ stop K X w) : Prop :=
  Nonempty (Homotopy (r ≫ f.pass σ) s)

end Factors

/-! Changing categories and/or coordinates. -/

open Tracks

variable {B' A' C' D' E' J' : Type*} [Category* B'] [Category* A'] [Category* C']
  [Category* D'] [Category* E'] [Category* J'] [Preadditive B'] [Preadditive A']
  [Preadditive C'] [Preadditive D'] [Preadditive E'] [Preadditive J']
  {F' : BiAdd B' A' D'} {G' : BiAdd A' C' E'}
  {X' : CochainComplex B' ℤ} {L' : ℤ → A'} {V' : CochainComplex C' ℤ} {u' : D'} {w' : E'}
  {P : A ⥤ A'} {Q : B ⥤ B'} {T : C ⥤ C'} {R : D ⥤ D'} {S : E ⥤ E'}
  [Q.Additive] [T.Additive]

/-- A change of coordinates at the two factors. -/
structure Retune (sF : F.Compare F' Q P R) (sG : G.Compare G' P T S)
    (X : CochainComplex B ℤ) (L : ℤ → A) (V : CochainComplex C ℤ) (u : D) (w : E)
    (X' : CochainComplex B' ℤ) (L' : ℤ → A') (V' : CochainComplex C' ℤ)
    (u' : D') (w' : E') where
  x : Replace Q X X'
  v : Replace T V V'
  neg (n : ℤ) : L' n ≅ P.obj (L n)
  ba : u' ≅ R.obj u
  ac : w' ≅ S.obj w

namespace Retune

variable {sF : F.Compare F' Q P R} {sG : G.Compare G' P T S}
  (c : Retune sF sG X L V u w X' L' V' u' w')

abbrev pairBA (n : ℤ) := sF.pair (c.x.term n) (c.neg n)
abbrev pairAC (n : ℤ) := sG.pair (c.neg n) (c.v.term n)

structure Tuned (p : Links F G X L V u w) (p' : Links F' G' X' L' V' u' w') : Prop where
  δ (n) : Tracks (c.neg (n+1)) (c.neg n) (p.δ n) (p'.δ n)
  η (n) : Tracks c.ba (c.pairBA n) (p.η n) (p'.η n)
  e (n) : Tracks (c.pairAC n) c.ac (p.e n) (p'.e n)

abbrev Fits (p : Factors F G X L V u w) (p' : Factors F' G' X' L' V' u' w') : Prop :=
  c.Tuned p.toLinks p'.toLinks

def sendLinks (p : Links F G X L V u w) : Links F' G' X' L' V' u' w' where
  δ n := out (c.neg (n+1)) (c.neg n) (p.δ n)
  η n := out c.ba (c.pairBA n) (p.η n)
  e n := out (c.pairAC n) c.ac (p.e n)

lemma tuned_sendLinks (p) : c.Tuned p (c.sendLinks p) :=
  ⟨fun _ => out_tracks .., fun _ => out_tracks .., fun _ => out_tracks ..⟩

def send [P.Additive] (p : Factors F G X L V u w) :
    Factors F' G' X' L' V' u' w' :=
  have h := c.tuned_sendLinks p.toLinks
  { toLinks := c.sendLinks p.toLinks
    δδ := fun n => ((h.δ (n+1)).comp (h.δ n)).eq (Tracks.zero ..) (p.δδ n)
    η_comm := fun n => Tracks.eq
      ((h.η n).comp (sF.tracks (c.x.tracks_d ..) (.id _)))
      ((h.η (n+1)).comp (sF.tracks (.id _) (h.δ n))) (p.η_comm n)
    e_comm := fun n => Tracks.eq
      ((sG.tracks (.id _) (c.v.tracks_d ..)).comp (h.e (n+1)))
      ((sG.tracks (h.δ n) (.id _)).comp (h.e n)) (p.e_comm n) }

lemma fits_send [P.Additive] (p) : c.Fits p (c.send p) :=
  c.tuned_sendLinks _

section

variable [P.Full] [R.Full] [S.Full]

def pullLinks (p : Links F' G' X' L' V' u' w') : Links F G X L V u w where
  δ n := back (c.neg (n+1)) (c.neg n) (p.δ n)
  η n := back c.ba (c.pairBA n) (p.η n)
  e n := back (c.pairAC n) c.ac (p.e n)

lemma tuned_pullLinks (p) : c.Tuned (c.pullLinks p) p :=
  ⟨fun _ => back_tracks .., fun _ => back_tracks .., fun _ => back_tracks ..⟩

variable [P.Faithful] [R.Faithful] [S.Faithful]

def pull [P.Additive] (p : Factors F' G' X' L' V' u' w') :
    Factors F G X L V u w :=
  have h := c.tuned_pullLinks p.toLinks
  { toLinks := c.pullLinks p.toLinks
    δδ := fun n => ((h.δ (n+1)).comp (h.δ n)).reflect (Tracks.zero ..) (p.δδ n)
    η_comm := fun n => Tracks.reflect
      ((h.η n).comp (sF.tracks (c.x.tracks_d ..) (.id _)))
      ((h.η (n+1)).comp (sF.tracks (.id _) (h.δ n))) (p.η_comm n)
    e_comm := fun n => Tracks.reflect
      ((sG.tracks (.id _) (c.v.tracks_d ..)).comp (h.e (n+1)))
      ((sG.tracks (h.δ n) (.id _)).comp (h.e n)) (p.e_comm n) }

lemma fits_pull [P.Additive] (p) : c.Fits (c.pull p) p :=
  c.tuned_pullLinks _

end

variable {H' : BiAdd D' C' J'} {K' : BiAdd B' E' J'} {U : J ⥤ J'}
  [U.Additive]
  (sH : H.Compare H' R T U) (sK : K.Compare K' Q S U)

def left : Replace U (start H u V) (start H' u' V') :=
  Replace.ofTerm (fun i => sH.pair c.ba (c.v.term i))
    (fun _ => sH.tracks (.id _) (c.v.tracks_d ..))

def right : Replace U (stop K X w) (stop K' X' w') :=
  Replace.ofTerm (fun i => sK.pair (c.x.term i) c.ac)
    (fun _ => sK.tracks (c.x.tracks_d ..) (.id _))

variable {c sH sK} {σ : F.Assoc G H K} {σ' : F'.Assoc G' H' K'}
  {p : Factors F G X L V u w} {p' : Factors F' G' X' L' V' u' w'}
  (h : c.Fits p p') (coh : sF.Coherent sG sH sK σ σ')

include h coh

lemma Fits.tracks_pass : Tracks (c.left sH) (c.right sK) (p.pass σ) (p'.pass σ') := by
  apply Tracks.of_term
  intro n
  exact (sH.tracks (h.η n) (.id (c.v.term n))).comp
    ((coh.tracks ..).comp (sK.tracks (.id _) (h.e n)))

variable {Y : CochainComplex J ℤ} {Y' : CochainComplex J' ℤ}
  {y : Replace U Y Y'} {r r' s s'}
  (hr : Tracks y (c.left sH) r r') (hs : Tracks y (c.right sK) s s')

include hr hs

lemma Fits.send_turns : p.Turns σ r s → p'.Turns σ' r' s' :=
  (hr.comp (h.tracks_pass coh)).send_homotopy hs

lemma Fits.reflect_turns [U.Full] [U.Faithful] :
    p'.Turns σ' r' s' → p.Turns σ r s :=
  (hr.comp (h.tracks_pass coh)).reflect_homotopy hs

end Retune
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver
