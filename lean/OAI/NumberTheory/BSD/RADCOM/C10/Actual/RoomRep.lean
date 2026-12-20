module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomLaws
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.UPRep
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Exit

/-!
# Compatibility with the limit Kit

Finite-kit slots, exits, atoms, etc. represent their counterparts
in the rank ultraproduct. Use `r.rep_board t A` etc.;
`(r.rep_board t A).fits`, `.eq`, `.rk`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} [UPTheory]
variable (r : Room W G a) [r.Atoms]

local notation "Rob" => UP.RepOb (U := NW.ul) (C := fun _ => W.N)
local notation "Rarr" => UP.RepArr (U := NW.ul) (C := fun _ => W.N)
local notation "Rcut" => UP.RepCut (U := NW.ul) (C := fun _ => W.N)

lemma rep_plug (c p) : Rob (fun x => (r.kit x).plug c p) (r.limit.plug c p) := by
  refine ⟨?_, rfl⟩
  cases p with
  | anc => exact ⟨1, .of_forall fun x => ((r.kit x).rk_plug_anc _).le⟩
  | spr w t => exact ⟨1, .of_forall fun x => (r.kit x).rk_plug_spr_le ..⟩
  | ind w l t => exact ⟨_, .of_forall fun x => (r.kit x).rk_plug_ind_le ..⟩

lemma rep_exit (c p q) :
    Rarr (fun x => (r.kit x).exit c p q) (r.limit.exit c p q) :=
  ⟨.of_on (r.rep_plug c p).fits (r.rep_plug c q).fits
    (.of_forall fun x => (r.kit x).exit_on ..), rfl⟩

lemma rep_retag (c d p) :
    Rarr (fun x => (r.kit x).retag c d p) (r.limit.retag c d p) :=
  ⟨.of_on (r.rep_plug c p).fits (r.rep_plug d p).fits
    (.of_forall fun x => (r.kit x).retag_on ..), rfl⟩

variable {I I' : Type} [Fintype I] [Fintype I']

lemma rep_passiveWindow (k b) :
    Rob (fun x => (r.kit x).passiveWindow k b) (r.limit.passiveWindow k b) :=
  r.rep_plug ..

lemma rep_window (v : Ind I) (k l u) :
    Rob (fun x => (r.kit x).window v k l u) (r.limit.window v k l u) :=
  r.rep_plug (.ind k) (r.fees.indPlug v l u)

lemma rep_full (v : Ind I) (k) :
    Rob (fun x => (r.kit x).full v k) (r.limit.full v k) :=
  r.rep_window v k _ _

lemma rep_project (v : Ind I) (k l u) :
    Rarr (fun x => (r.kit x).project v k l u) (r.limit.project v k l u) :=
  r.rep_exit (.ind k) (r.fees.indPlug v 0 v.h) (r.fees.indPlug v l u)

omit [Fintype I] in
lemma rep_ancOn (t : I ↪ ℕ) (S) :
    Rob (fun x => (r.kit x).ancOn t S) (r.limit.ancOn t S) :=
  .ten fun _ _ => r.rep_plug ..

lemma rep_anc (t : I ↪ ℕ) :
    Rob (fun x => (r.kit x).anc t) (r.limit.anc t) :=
  r.rep_ancOn t _

lemma rep_trayOn (A : Atom I) (S) :
    Rob (fun x => (r.kit x).trayOn A S) (r.limit.trayOn A S) :=
  .ten fun _ _ => r.rep_full ..

lemma rep_tray (A : Atom I) :
    Rob (fun x => (r.kit x).tray A) (r.limit.tray A) :=
  r.rep_trayOn A _

lemma rep_trayWindows (A : Atom I) (l u) :
    Rob (fun x => (r.kit x).trayWindows A l u) (r.limit.trayWindows A l u) :=
  .ten fun _ _ => r.rep_window ..

lemma rep_trayProject (A : Atom I) (l u) :
    Rarr (fun x => (r.kit x).trayProject A l u) (r.limit.trayProject A l u) :=
  .ten fun _ _ => r.rep_project ..

lemma rep_plateOn (P : Pins I) (c S) :
    Rob (fun x => (r.kit x).plateOn P c S) (r.limit.plateOn P c S) :=
  .ten fun i _ => r.rep_plug _ (r.fees.sprPlug P i 1)

lemma rep_plate (P : Pins I) (c) :
    Rob (fun x => (r.kit x).plate P c) (r.limit.plate P c) :=
  r.rep_plateOn P c _

lemma rep_pinWindows (P : Pins I) (c u) :
    Rob (fun x => (r.kit x).pinWindows P c u) (r.limit.pinWindows P c u) :=
  .ten fun i _ => r.rep_plug _ (r.fees.sprPlug P i (u i))

lemma rep_pinProject (P : Pins I) (c u) :
    Rarr (fun x => (r.kit x).pinProject P c u) (r.limit.pinProject P c u) :=
  .ten fun i _ => r.rep_exit _ (r.fees.sprPlug P i 1) (r.fees.sprPlug P i (u i))

lemma rep_panel (A : Atom I) :
    Rob (fun x => (r.kit x).panel A) (r.limit.panel A) :=
  (r.rep_plate ..).mul (r.rep_tray A)

lemma rep_board (t : I ↪ ℕ) (A : Atom I) :
    Rob (fun x => (r.kit x).board t A) (r.limit.board t A) :=
  (r.rep_anc t).mul (r.rep_panel A)

lemma rep_panelRest {A : Atom I} {B : Atom I'} {f : I ↪ I'} (e : AtomEmb f A B) :
    Rob (fun x => (r.kit x).panelRest e) (r.limit.panelRest e) :=
  (r.rep_plateOn ..).mul (r.rep_trayOn ..)

lemma rep_boardRest {A : Atom I} {B : Atom I'} {f : I ↪ I'} (t' : I' ↪ ℕ) (e : AtomEmb f A B) :
    Rob (fun x => (r.kit x).boardRest t' e) (r.limit.boardRest t' e) :=
  (r.rep_ancOn ..).mul (r.rep_panelRest e)

lemma rep_plateErase (P : Pins I) (c j) :
    Rob (fun x => (r.kit x).plateErase P c j) (r.limit.plateErase P c j) :=
  r.rep_plateOn P c _

lemma rep_trayErase (A : Atom I) (k) :
    Rob (fun x => (r.kit x).trayErase A k) (r.limit.trayErase A k) :=
  r.rep_trayOn A _

lemma rep_restInd (t : I ↪ ℕ) (A : Atom I) (k) :
    Rob (fun x => (r.kit x).restInd t A k) (r.limit.restInd t A k) :=
  (r.rep_anc t).mul ((r.rep_plate ..).mul (r.rep_trayErase A k))

lemma rep_restSpr (t : I ↪ ℕ) (A : Atom I) (j) :
    Rob (fun x => (r.kit x).restSpr t A j) (r.limit.restSpr t A j) :=
  (r.rep_anc t).mul ((r.rep_plateErase ..).mul (r.rep_tray ..))

lemma rep_exitInd (t : I ↪ ℕ) (A : Atom I) (k l u) :
    Rarr (fun x => (r.kit x).exitInd t A k l u) (r.limit.exitInd t A k l u) :=
  (r.rep_project ..).mul (r.rep_restInd t A k).id

lemma rep_exitSpr (t : I ↪ ℕ) (A : Atom I) (j u) :
    Rarr (fun x => (r.kit x).exitSpr t A j u) (r.limit.exitSpr t A j u) :=
  (r.rep_exit _ (r.fees.sprPlug A.spr j 1) (r.fees.sprPlug A.spr j u)).mul
    (r.rep_restSpr t A j).id

lemma rep_ancRetag (t : I ↪ ℕ) (s) :
    Rarr (fun x => (r.kit x).ancRetag t s) (r.limit.ancRetag t s) :=
  .ten fun _ _ => r.rep_retag ..

lemma rep_plateRetag (P : Pins I) (c d) :
    Rarr (fun x => (r.kit x).plateRetag P c d) (r.limit.plateRetag P c d) :=
  .ten fun i _ => r.rep_retag _ _ (r.fees.sprPlug P i 1)

lemma rep_trayRetag (A : Atom I) (d) :
    Rarr (fun x => (r.kit x).trayRetag A d) (r.limit.trayRetag A d) :=
  .ten fun i _ => r.rep_retag _ _ (r.fees.indPlug (A.ind i) 0 (A.ind i).h)

lemma rep_panelRetag (A : Atom I) (c d) :
    Rarr (fun x => (r.kit x).panelRetag A c d) (r.limit.panelRetag A c d) :=
  (r.rep_plateRetag ..).mul (r.rep_trayRetag A d)

lemma rep_boardRetag (t : I ↪ ℕ) (s) (A : Atom I) (c d) :
    Rarr (fun x => (r.kit x).boardRetag t s A c d) (r.limit.boardRetag t s A c d) :=
  (r.rep_ancRetag ..).mul (r.rep_panelRetag A c d)

omit [Fintype I'] in
lemma rep_panelMap {A : Atom I} {B : Atom I'} {f : I ↪ I'} (e : AtomEmb f A B) :
    Rarr (fun x => (r.kit x).panelMap e) (r.limit.panelMap e) :=
  r.rep_panelRetag A _ _

omit [Fintype I'] in
lemma rep_boardMap {A : Atom I} {B : Atom I'} {f : I ↪ I'}
    (t : I ↪ ℕ) (t' : I' ↪ ℕ) (e : AtomEmb f A B) :
    Rarr (fun x => (r.kit x).boardMap t t' e) (r.limit.boardMap t t' e) :=
  (r.rep_ancRetag ..).mul (r.rep_panelMap e)

lemma rep_between (v : Ind I) (k l u l' u') :
    Rarr (fun x => (r.kit x).between v k l u l' u') (r.limit.between v k l u l' u') :=
  r.rep_exit _ (r.fees.indPlug v l u) (r.fees.indPlug v l' u')

lemma rep_trayBetween (A : Atom I) (l u l' u') :
    Rarr (fun x => (r.kit x).trayBetween A l u l' u') (r.limit.trayBetween A l u l' u') :=
  .ten fun _ _ => r.rep_between ..

lemma rep_pinBetween (P : Pins I) (c u u') :
    Rarr (fun x => (r.kit x).pinBetween P c u u') (r.limit.pinBetween P c u u') :=
  .ten fun i _ => r.rep_exit _ (r.fees.sprPlug P i (u i)) (r.fees.sprPlug P i (u' i))

lemma rep_trayWindowsRetag (A : Atom I) (d l u) :
    Rarr (fun x => (r.kit x).trayWindowsRetag A d l u) (r.limit.trayWindowsRetag A d l u) :=
  .ten fun i _ => r.rep_retag _ _ (r.fees.indPlug (A.ind i) (l i) (u i))

lemma rep_pinWindowsRetag (P : Pins I) (c d u) :
    Rarr (fun x => (r.kit x).pinWindowsRetag P c d u) (r.limit.pinWindowsRetag P c d u) :=
  .ten fun i _ => r.rep_retag _ _ (r.fees.sprPlug P i (u i))

lemma rep_atom (t : I ↪ ℕ) (A : Atom I) :
    Rcut (fun x => (r.kit x).atom t A) (r.limit.atom t A) :=
  ⟨(r.rep_board t A).fits.cut (.of_forall fun x => (r.kit x).atom_le t A), rfl⟩

lemma rep_passive (k l b b' p) :
    Rcut (fun x => (r.kit x).passive k l b b' p) (r.limit.passive k l b b' p) :=
  ⟨((r.rep_passiveWindow k b).full.mul (r.rep_passiveWindow l b').full).fits.mono
    (.of_forall fun x => ((r.kit x).passive_grille k l b b' p).le), rfl⟩

lemma rep_passivePanel (A : Atom I) (i j p) :
    Rcut (fun x => (r.kit x).passivePanel A i j p) (r.limit.passivePanel A i j p) :=
  (r.rep_plate ..).full.mul ((r.rep_passive ..).mul (r.rep_trayOn ..).full)

end OAI.NumberTheory.BSD.RADCOM.C10.Room
