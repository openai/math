module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Detection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Obstruction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatAssembly

/-!
# Assembling the phase on a short seam through marking
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}
  {w : (hs.wx u).α → Wrd (hs.wx u).I} {ps : List (Cut (hs.wx u).T)}

abbrev further (P : Rail u) (hs : C.Zone s) :=
  (hs.ink u).further_extend (P.soft C s)

abbrev dab (P : Rail u) (hs : C.Zone s) :=
  (further P hs).da

lemma dab_res (P : Rail u) {qs} (k : QSlot.Restr ((hs.ink u).pa w) ps qs)
    (l : QSlot.Restr ((P.paint hs).pa w) ps qs) :
    (dab P hs w ps).map (dab P hs w qs) (QSlot.res _ _ _ k) = QSlot.res _ _ _ l :=
  (Dab.canon ((further P hs).pa w)).map_res k

lemma txn_res (P : Rail u) {qs} (k : QSlot.Restr ((hs.ink u).pa w) ps qs)
    (l : QSlot.Restr ((P.paint hs).pa w) ps qs) :
    (P.softTxn hs w ps).NatRel (P.softTxn hs w qs) (QSlot.res _ _ _ k) (QSlot.res _ _ _ l) := by
  rw [← dab_res P k l]
  exact (dab P hs w ps).natRel (dab P hs w qs) _

abbrev Clear (W : WX C) (w ps) := WX.Tray.Blank (W := W) ⟨w,ps⟩

def deck (P : Rail u) (clean : Clear (hs.wx u) w ps) : Deck P hs where
  X := (hs.ink u).slot w ps
  Y := (P.paint hs).slot w ps
  txn := P.softTxn hs w ps
  pm := (hs.ink u).trayPM clean
  pm' := (P.paint hs).trayPM clean

structure Dial (P : Rail u) (e : Crossing (hs.wx u)) (F : Flavor I) (w ps) : Prop where
  clean : Clear (hs.wx u) w ps
  tuned : Tuned (deck P clean) e F

namespace Dial
variable {w' : (hs.wx u).α → Wrd (hs.wx u).I} {qs : List (Cut (hs.wx u).T)}
  {e' : Crossing (hs.wx u)}

lemma marked (d : Dial P e F w ps) : Marked ((hs.ink u).slot w ps) e.x :=
  d.tuned.calibration.view.watch.xmark

def phase (d : Dial P e F w ps) : (P.paint hs).slot w ps ⟶ (P.paint hs).slot w ps :=
  d.tuned.phase

lemma central (d : Dial P e F w ps) (d' : Dial P e' F w' qs)
    (x : e.x = e'.x) (y : e.y = e'.y) {k}
    {α : Sat ((hs.ink u).slot w ps) ((hs.ink u).slot w' qs) k}
    {β : Sat ((P.paint hs).slot w ps) ((P.paint hs).slot w' qs) k}
    (r : (P.softTxn hs w ps).Rel (P.softTxn hs w' qs) α β) :
    β.prepend d.phase = β.append d'.phase :=
  d.tuned.central d'.tuned x y r

lemma natural (d : Dial P e F w ps) (d' : Dial P e' F w' qs)
    (x : e.x = e'.x) (y : e.y = e'.y)
    {α : (hs.ink u).slot w ps ⟶ (hs.ink u).slot w' qs}
    {β : (P.paint hs).slot w ps ⟶ (P.paint hs).slot w' qs}
    (r : (P.softTxn hs w ps).NatRel (P.softTxn hs w' qs) α β) :
    d.phase ≫ β = β ≫ d'.phase := by
  apply NatTrans.ext
  funext d₀
  simpa [Sat.prepend_app,Sat.append_app,Sat.ofNat_app] using congrArg
    (fun t => Sat.app t d₀ d₀ (add_zero _).le) (d.central d' x y r.ofNat)

end Dial

lemma light (hs : C.Zone s) (u : I → ℝ) : (hs.wx u).b.Light :=
  Log.Budget.light_basic u

lemma Ready.station (h : Ready P e f F) (hw : (hs.wx u).Valid w) (a : Marker (hs.wx u).b.u) :
    Dial P e F w [a.atCut e.x,e.cut] := by
  refine ⟨e.blank_at hw a,?_⟩
  let z := ink_sunlit (light hs u) _ (e.blankG_at hw _ a)
  have km : Marked ((hs.wx u).ink.slot w [a.atCut e.x,e.cut]) e.x :=
    ⟨a,QSlot.killed _ (by simp)⟩
  have ke : QSlot.Killed ((hs.wx u).ink.slot w [a.atCut e.x,e.cut]) e.cut :=
    QSlot.killed _ (by simp)
  exact ⟨h.suitable,⟨z,z.watches e ke km⟩,ke⟩

lemma Ready.open_sky (h : Ready P e f F) (hw : (hs.wx u).Valid w)
    (g : Complete (hs.wx u) ps) (k : Forced e w ps) :
    Dial P e F w ps := by
  refine ⟨((hs.wx u).loose_ord _).blankG hw g.forest,?_⟩
  let z : Sunlit ((hs.wx u).ink.slot w ps) :=
    ink_sunlit (light hs u) ⟨w,ps⟩ (((hs.wx u).loose_ord _).blankG hw g.forest)
  let m := g.marked z (fun _ hp => QSlot.killed _ hp) e.x
  exact ⟨h.suitable,⟨z,ink_watches e z m k⟩,(hs.wx u).ink.restrict k _ (by simp)⟩

lemma txn_mark (P : Rail u) (e : Crossing (hs.wx u)) (w) (a : Marker (hs.wx u).b.u) :
    (P.softTxn hs w [e.cut]).NatRel (P.softTxn hs w [a.atCut e.x,e.cut])
      (mark (hs.ink u) e w a) (mark (P.paint hs) e w a) :=
  txn_res P _ _

private lemma split_sound {W : WX C} {X Y : Daylit W} {m : X ⟶ Y} {e : Crossing W} {d : W.T}
    (h : Sounding m e 0 d) : IsSplitMono ((Γmap m).app d) := by
  have z : (e.pay 0).val = 0 := by simp [Crossing.pay,LegTwist.pinCut]
  have s := h.split
  rw [z,add_zero] at s
  exact s

private lemma txn_split
    {L T : Type} [Finite L] [LinearOrder L] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {A : Type*} {B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {G : A ⥤ B}
    {X X' : Sh L T A} {Y Y' : Sh L T B}
    {c : Txn G (TMap.id T) X Y} {c' : Txn G (TMap.id T) X' Y'}
    {m : X ⟶ X'} {n : Y ⟶ Y'} (rel : c.NatRel c' m n)
    {d : T} (split : IsSplitMono ((Γmap m).app d)) :
    IsSplitMono ((Γmap n).app d) := rel.splitTransfer split

lemma high_split (P : Rail u) (e : Crossing (hs.wx u)) (hw : (hs.wx u).Valid w) :
    ∀ᶠ d in (hs.wx u).rays.high, ∀ᶠ a in Marker.far (hs.wx u).b.u,
      IsSplitMono ((Γmap (mark (P.paint hs) e w a)).app d) := by
  refine (ink_sounding hw (light hs u) e 0).mono fun d hd => hd.mono fun a h => ?_
  apply txn_split (txn_mark P e w a)
  have k := split_sound h
  exact k

lemma cover (P : Rail u) (e : Crossing (hs.wx u)) (hw : (hs.wx u).Valid w) :
    AssemblyCover (hs.wx u).rays (mark (P.paint hs) e w) :=
  (high_split P e hw).mono fun _ h => h.exists

section Protect
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {A : Type*} [Category* A] {X Y Z : T ⥤ A} {k : T}

/-- A phase with cost booked. -/
def book (hk : 0 ≤ k) (x : X ⟶ Y) := (Sat.ofNat x).relax hk

lemma book_app (hk : 0 ≤ k) (x : X ⟶ Y) (d b : T) (w : d + k ≤ b) :
    (book hk x).app d b w = X.map (homOfLE ((le_add_of_nonneg_right hk).trans w)) ≫ x.app b :=
  (x.naturality _).symm

lemma book_append (hk : 0 ≤ k) (x : X ⟶ Y) (y : Y ⟶ Z) :
    (book hk x).append y = book hk (x ≫ y) := by
  refine Sat.ext fun _ _ _ => ?_
  rw [Sat.append_app,book_app,book_app, Category.assoc,NatTrans.comp_app]

lemma book_prepend (hk : 0 ≤ k) (x : X ⟶ Y) (y : Y ⟶ Z) :
    (book hk y).prepend x = book hk (x ≫ y) := by
  refine Sat.ext fun _ _ _ => ?_
  rw [Sat.prepend_app,book_app,book_app, ← Category.assoc,← x.naturality,
    Category.assoc,NatTrans.comp_app]

end Protect

private lemma book_section
    {L T : Type} [Finite L] [LinearOrder L] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {A : Type*} [Category* A] [Abelian A] {X Y Z : Sh L T A} {k : T}
    (hk : 0 ≤ k) (x : X ⟶ Y) (y : Y ⟶ Z) (d : T) :
    (book hk (x ≫ y)).Γ.app d (d+k) le_rfl =
      (Γ X).map (homOfLE (le_add_of_nonneg_right hk)) ≫
        (Γmap x).app (d+k) ≫ (Γmap y).app (d+k) := by
  rw [book, Sat.Γ_relax,Sat.Γ_ofNat, ← book,book_app, Γmap_comp,NatTrans.comp_app]

private lemma book_lift
    {L T : Type} [Finite L] [LinearOrder L] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {A : Type*} [Category* A] [Abelian A] {X Y : Sh L T A} {k : T}
    {hk : 0 ≤ k} {x : X ⟶ Y} {p : Y ⟶ Y} {d : T} (h : LiftAt hk x p d) :
    ∃ a, a ≫ (Γmap x).app (d+k) = (book hk (x ≫ p)).Γ.app d (d+k) le_rfl := by
  rw [book_section]
  exact h

private lemma mark_restrict {a b : Marker (hs.wx u).b.u} (h : a.pole ≤ b.pole)
    {D : Type*} [Category.{0} D] [Preadditive D] (p : (hs.wx u).Paint D) (e : Crossing (hs.wx u)) (w) :
    QSlot.Restr (p.pa w) [b.atCut e.x,e.cut] [a.atCut e.x,e.cut] := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | l
  · exact (QSlot.killed _ List.mem_cons_self).mono (a.atCut_mono b _ h)
  · exact QSlot.killed _ (List.mem_cons_of_mem _ l)

/-- The phase characterized by marking. -/
def Performed (h : Ready P e f F) (hw : (hs.wx u).Valid w)
    (p : Sat ((P.paint hs).slot w [e.cut]) ((P.paint hs).slot w [e.cut]) (charge e f)) :=
  ∀ a, p.append (mark (P.paint hs) e w a) =
    book h.charge_nonneg (mark (P.paint hs) e w a ≫ (h.station hw a).phase)

theorem Ready.exists_performed (h : Ready P e f F) (hw : (hs.wx u).Valid w) :
    ∃ p, Performed h hw p := by
  have sheaf := ((free_edge e).pm hw (P.paint hs)).toIsSheaf
  refine (cover P e hw).assemble_directed sheaf sheaf
    (fun a => ((P.paint hs).trayPM (e.blank_at hw a)).toIsSheaf)
    (fun a => book h.charge_nonneg (mark (P.paint hs) e w a ≫ (h.station hw a).phase))
    (fun a b => a.pole ≤ b.pole) ?_ ?_
  · intro a b le
    let r := QSlot.res _ _ _ (mark_restrict le (P.paint hs) e w)
    have s : mark (P.paint hs) e w b ≫ r = mark (P.paint hs) e w a := QSlot.res_comp ..
    have t : (h.station hw b).phase ≫ r = r ≫ (h.station hw a).phase :=
      (h.station hw b).natural _ rfl rfl (txn_res P (mark_restrict le _ e w) _)
    refine ⟨r,s,?_⟩
    rw [book_append, Category.assoc,t, ← Category.assoc,s]
  · refine (ink_sounding hw (light hs u) e h.cap).mono ?_
    intro d hd a b
    obtain ⟨c,le,test⟩ := Marker.exists_more hd (a+b)
    refine ⟨c,(a.left b).trans le,(a.right b).trans le,?_⟩
    refine book_lift ?_
    have lift := ((h.station hw c).tuned.lift h
      (c := deck P (show Clear (hs.wx u) w [e.cut] from e.blank hw))
      (d := d) (m := mark (hs.ink u) e w c) (n := mark (P.paint hs) e w c)
      (txn_mark P e w c) test).2
    exact lift

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
