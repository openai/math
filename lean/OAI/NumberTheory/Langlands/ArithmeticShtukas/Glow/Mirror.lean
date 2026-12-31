module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Offer
import OAI.NumberTheory.Langlands.TriCat.StableImage
import OAI.NumberTheory.Langlands.DG.Induct
import OAI.NumberTheory.Langlands.DG.DGShrink
import OAI.NumberTheory.Langlands.DG.DGCat.PiStable
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.BUP.SendD
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Quotes
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.DelayArrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.BenchNear
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Turning the film

With footage representing an enhanced diagram of operations, we can
equivalently turn it, obtaining an operation with values in enhanced
diagrams. A comparison on the turned footage suffices for a relay.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG

variable {A B C D : DGCat.{0}}

namespace Mirror

def turn (F : Enh A (B ⇉ C)) : Enh B (A ⇉ C) :=
  (swapDiag _ _ _).obj F

lemma round (F : Enh A (B ⇉ C)) : turn (turn F) = F :=
  congrArg (fun t => Strict.obj t F) (swapDiag_swapDiag ..)


set_option backward.isDefEq.lazyProjDelta false

lemma run (F : Enh A (B ⇉ C)) (b) {x y} (f : x ⟶ y) :
    ((turn F).ob b).h.map f = atV (F.h.map f) b := by
  have e : (turn F).ob b = ((vert C b).post A.bar).obj F :=
    congrArg (fun t => Strict.obj t F) (vert_swap ..)
  exact (Aligned.enh e f).eq.trans ((vert C b).post_h_map ..)

lemma flow (F : Enh A (B ⇉ C)) (a) {x y} (f : x ⟶ y) :
    atV ((turn F).h.map f) a = (F.ob a).h.map f := by
  have e : ((vert C a).post B.bar).obj (turn F) = F.ob a :=
    congrArg (fun t => Strict.obj t F) (post_vert_swap ..)
  exact ((vert C a).post_h_map ..).symm.trans (Aligned.enh e f).eq


/-- The arrow represented by turning. -/
def scan (F : Enh A (B ⇉ C)) :=
  DMap.mk (turn F)

lemma project (F : Enh A (B ⇉ C)) (a) :
    scan F ≫ (vert C a).arr = DMap.mk (F.ob a) := by
  have e : ((vert C a).post B.bar).obj (turn F) = F.ob a :=
    congrArg (fun t => Strict.obj t F) (post_vert_swap ..)
  rw [scan,Strict.arr, ← DMap.mk_comp, Strict.enh_comp,e]

lemma onto (b : B ⟶ (A ⇉ C)) : ∃ F, scan F = b :=
  ⟨turn b.rep, by rw [scan,round,DMap.mk_rep]⟩

variable {E : DGCat.{0}}
    (f : Enh A (B ⇉ C)) (g : Enh A (D ⇉ E))
    (i : B ⟶ D) (j : C ⟶ E)

/-- Comparison square, read uncurried. -/
structure View where
  iso a x : j.obj ((f.ob a).ob x) ≅ (g.ob a).ob (i.obj x)
  action a {x y} (u : x ⟶ y) :
    j.h.map ((f.ob a).h.map u) ≫ (iso a y).hom =
      (iso a x).hom ≫ (g.ob a).h.map (i.h.map u)
  walk {a b} (l : a ⟶ b) x :
    j.h.map (atV (f.h.map l) x) ≫ (iso b x).hom =
      (iso a x).hom ≫ atV (g.h.map l) (i.obj x)

variable {f g i j}

lemma spelling (h : scan f ≫ j.diag _ = i ≫ scan g) :
    Nonempty (((j.rep.post A.bar).comp (turn f)) ≅ (turn g).comp i.rep) := by
  apply DMap.mk_eq.mp
  rw [DMap.mk_comp,DMap.mk_comp, ← DMap.diag_mk,DMap.mk_rep,DMap.mk_rep]
  exact h

private lemma seeing
    (e : ((j.rep.post A.bar).comp (turn f)) ≅ (turn g).comp i.rep) :
    Nonempty (View f g i j) := by
  refine ⟨⟨fun a x => isoV (isoV e x) a,?_,?_⟩⟩
  · intro a x y u
    have s := congrArg (fun w => atV w a) (atV_nat e.hom u)
    rw [atV_comp,atV_comp,DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map,
      atV_post_enh,flow,flow] at s
    exact s
  · intro a b l x
    let m : j.rep.comp ((turn f).ob x) ⟶ (turn g).ob (i.obj x) :=
      atV e.hom x
    have s := atV_nat m l
    rw [DGCat.Obj.comp_h_map,run,run] at s
    exact s

lemma view (h : scan f ≫ j.diag _ = i ≫ scan g) :
    Nonempty (View f g i j) :=
  seeing (spelling h).some


end Mirror
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Cube Day

namespace Mirror
variable {A B C D : DGCat.{0}} {n : ℕ}

lemma relay {f : Footage (Vtx n) A B} {g : Footage (Vtx n) C D} {i : A ⟶ C} {j : B ⟶ D}
    (h : scan f ≫ j.diag _ = i ≫ scan g) :
    Nonempty (Relay (stills (frames f)) (stills (frames g)) i.h j.h) := by
  obtain ⟨v⟩ := view h
  exact ⟨⟨fun _ => v.iso _, fun _ => v.action _, fun l => v.walk ((frame _).map l)⟩⟩

end Mirror
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Deferring the film: a BUP lemma

Via the canonical diagonal. Suffices to check admission at the
frames, provided the BUP membership predicates are iso-stable.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG

namespace Mirror
variable {J : Type} {U : UFrame J} {C : J → DGCat.{0}}
  (L : BUP U C)

/-- The two essential images. -/
def Zone (P : Prop) (x) := L.Bulk x ∧ (P → L.Neg x)

def Flexible : Prop :=
  ∀ {P x y}, (∀ j, Nonempty (x j ≅ y j)) → Zone L P x → Zone L P y

variable [∀ j, Stable (C j)] {L}

private lemma stable (v : L.Valid) (k : Flexible L) (P) :
    (DGCat.pi C).triCat.Stable (Zone L P) := by
  let := v.pre_stable
  have h : L.pre.triCat.Stable (fun x => P → L.kernel x) :=
    TriCat.stable_forall (fun _ => ((TriCat.stable_zero _).comap L.q.exact).congr
      fun x => v.verdier.isZero_iff (X := x))
  have : L.inc.h.Full := ((DGCat.pi C).reindex_qff _).full
  apply (h.image L.inc.exact).congr
  intro y
  constructor
  · rintro ⟨x,s,⟨i⟩⟩
    exact k (fun j => ⟨(DGCat.piProj C j).h.mapIso i⟩) ⟨x.2,s⟩
  · intro a
    exact ⟨⟨y,a.1⟩,a.2,⟨Iso.refl _⟩⟩

variable {S : Type} [SmallCategory S]

private lemma span {p : (Reel S).Obj → Prop}
    (h : (Reel S).triCat.Stable p)
    (g : ∀ s, p ((frame S).obj s)) (x) : p x :=
  tw.induction p (fun _ => h.via_zero) (fun t => h.right ⟨_,_,t⟩) x
    (fun _ => ((tw.shift _ _).stable_iff h).mpr (g _))

private lemma zone_seq (v : L.Valid) (k : Flexible L) (P)
    (d : ∀ j, Enh (Reel S) (C j))
    (g : ∀ s, Zone L P (fun j => (d j).ob ((frame S).obj s))) (x) :
    Zone L P (fun j => (d j).ob x) :=
  span ((stable v k P).comap (Diag.pi d).exact) g x


variable {D : J → DGCat.{0}} [∀ j, Stable (D j)] {K : BUP U D}

omit [∀ j, Stable (D j)] in
lemma admits (v : L.Valid) (k : Flexible L) {f : ∀ j, D j ⟶ Reel S ⇉ C j}
    (h : ∀ s, K.Admits L id (fun j => f j ≫ (vert _ ((frame S).obj s)).arr)) :
    K.AdmitsD L _ id f := by
  have zone {x} (t : K.Bulk x) (a : (Reel S).Obj) :
      Zone L (K.Neg x) (fun j => ((f j).obj (x j)).ob a) := by
    refine zone_seq v k _ _ (fun s => ?_) a
    exact k (fun j => ⟨DMap.objComp _ _ _ ≪≫
      (vert (C j) (K := (Reel S).bar) ((frame S).obj s)).hArr.app ((f j).obj (x j))⟩)
      ⟨(h s).bulk x t,fun b => (h s).neg x t b⟩
  exact ⟨fun _ h a => (zone h a).1,fun _ h t a => (zone h a).2 t⟩

def Floats (K : BUP U D) (L : BUP U C)
    (f : ∀ j, Footage S (D j) (C j)) (g : Footage S K.cat L.cat) :=
  K.ViaD L _ id (fun j => scan (f j)) (scan g)

lemma Floats.via {f : ∀ j, Footage S (D j) (C j)} {g}
    (h : Floats K L f g) (s) :
    K.Via L id (fun j => DMap.mk ((f j).ob s)) (DMap.mk (g.ob s)) := by
  simpa only [project] using BUP.ViaD.atV h s

lemma float (w : K.Valid) (v : L.Valid) (k : Flexible L)
    {f : ∀ j, Footage S (D j) (C j)}
    (h : ∀ s, K.Admits L id (fun j => DMap.mk ((frames (f j)).obj s))) :
    ∃ g, Floats K L f g := by
  obtain ⟨g,e⟩ := onto (K.sendD L _ id (fun j => scan (f j)))
  refine ⟨g,?_⟩
  rw [Floats,e]
  refine (admits v k (fun s => ?_)).via w v
  simp only [project]
  exact h s

end Mirror

namespace Mirror
open Cube Day

lemma follow {n : ℕ} {J : Type} {u : UFrame J} {A B : DGCat.{0}}
    {a b : J → DGCat.{0}} [∀ j, Stable (a j)] [∀ j, Stable (b j)]
    {K : BUP u a} {L : BUP u b}
    (f : Footage (Vtx n) A B)
    {d : ∀ j, Footage (Vtx n) (a j) (b j)} {g} (w : Mirror.Floats K L d g)
    {x y i j} (l : K.Exec x i) (r : L.Exec y j)
    (h : ∀ t, Mirror.scan f ≫ (y t).diag _ = x t ≫ Mirror.scan (d t)) :
    Nonempty (Relay (stills (frames f)) (stills (frames g)) i.h j.h) := by
  apply Mirror.relay
  have z := (r.diag _).pre (Mirror.scan f)
  simp only [h] at z
  exact z.unique (BUP.ViaD.after w l)

end Mirror
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Movie on the move

Moving the full venue, then the deferred venue. If an operation on
the full venue acts on the closed tube by translation parallel
to a route, one obtains a Van on the deferred venue carrying the same
fares. Works in a cube of such operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Cube Day LatticeModifications Lab _root_.Filter

variable {ι κ : Type} {M : Lab κ} (L : Lab ι) (p : Route ι κ)
  {U V : Venue M} {b c : ℕ}

def Pace (p : Route ι κ) (U V : Venue M)
    (x : ι → ℝ) (F : U.C ⟶ V.C) :=
  ∀ ⦃z⦄, z ∈ M.ctube → U.P.Quotes V.P F.obj z (z + p.lin (rc x)) 1

private lemma flexible (V : Venue M) :
    Mirror.Flexible (V.deferCat L p).bup := by
  rintro P x y i ⟨⟨⟨a,b,v⟩,k,g⟩,n⟩

  let B := V.deferCat L p
  have m j := congrArg Fare.m (B.bid_iso L.base (i j).some)
  exact ⟨⟨⟨a,b,v.mono fun j h =>
    ⟨(B.basePrice j).high_iso h.1 (i j).some,(B.basePrice j).low_iso h.2 (i j).some⟩⟩,
    k,g.mono fun j h => (m j).ge.trans h⟩, fun h => Tendsto.congr m (n h)⟩

namespace Pace
variable {L p} {x : ι → ℝ} {F : U.C ⟶ V.C}
    (w : Pace p U V x F)
include w

lemma send (s : p.Safe L M) {z} (h : z ∈ L.ctube) :
    (U.deferCat L p).Send (V.deferCat L p) id (fun _ => F) z (z + rc x) 1 :=
  Catalog.Send.of_quotes tendsto_id one_pos tendsto_const_nhds (t := fun _ => 1)
    (.of_forall fun _ => rfl) (.of_forall fun _ => by
      change U.P.Quotes V.P F.obj (p z) (p (z + rc x)) 1
      rw [p.move]
      exact w (s.maps_closed h))

variable [Price.InitialAPI]
  (u : U.P.Bench b) (v : V.P.Bench c)
include u v

lemma band (L : Lab ι) :
    (U.deferCat L p).SendBand (V.deferCat L p) id (fun _ => F) := by
  have t : M.base + p.lin (rc x) ∈ M.tube :=
    add_mem_tube M.base_mem (by rw [p.real]; simp [mem_ctube,nn_zero])
  have d := DMap.shows_one.mp ((w (M.tube_subset_ctube M.base_mem)).shows u v M.base_mem t)
  exact Catalog.SendBand.of_sends tendsto_id (.of_forall fun _ =>
    d.sends.trans (v.disp t M.base_mem).sends)

variable [BookLaw] [Finite ι] [Finite κ]

lemma admits (s : p.Safe L M) :
    (U.deferCat L p).bup.Admits (V.deferCat L p).bup id (fun _ => F) :=
  (w.send s (L.tube_subset_ctube L.base_mem)).admits
    (Venue.stock_deferCat u s).inPrint (Venue.stock_deferCat v s).inPrint
    (L.tube_subset_ctube L.base_mem)
    (add_mem_tube L.base_mem (by simp [mem_ctube,nn_zero])) (w.band u v L)

omit [Price.InitialAPI] in
lemma van (s : p.Safe L M) {G}
    (a : (U.deferCat L p).bup.Via (V.deferCat L p).bup id (fun _ => F) (DMap.mk G)) :
    Van (U.defer L p) (V.defer L p) x G.h := by
  intro z hz
  have t := L.tube_subset_ctube hz
  have y := (Venue.stock_deferCat u s).inPrint
  have y' := (Venue.stock_deferCat v s).inPrint
  have h : z + rc x ∈ L.tube := add_mem_tube hz (by simp [mem_ctube,nn_zero])
  have q := (w.send s t).quotes y y' t (L.tube_subset_ctube h) a
  exact (DMap.shows_one.mp (q.shows y.bench y'.bench hz h)).of_iso (DMap.hMk _)

end Pace

variable {n : ℕ}

structure DriveIn (U V : Venue M) (x : Vtx n → ι → ℝ)
    (f : Footage (Vtx n) U.C V.C)
    (g : Footage (Vtx n) (U.defer L p).C (V.defer L p).C) : Prop where
  fleet : Fleet (U.defer L p) (V.defer L p) x g
  relay : Nonempty (Relay (stills (frames f)) (stills (frames g))
    (U.delay L p).h (V.delay L p).h)
  via s : (U.deferCat L p).bup.Via (V.deferCat L p).bup id
    (fun _ => DMap.mk (f.ob s)) (DMap.mk (g.ob s))

private lemma frame_eq {A B : DGCat.{0}} (f : Footage (Vtx n) A B) (t) :
    (frames f).obj t = f.ob ((frame _).obj t) := rfl

variable [BookLaw] [Price.InitialAPI] [Finite ι] [Finite κ] {p}

set_option backward.isDefEq.lazyProjDelta false in
theorem motor (u : U.P.Bench b) (v : V.P.Bench c) (s : p.Safe L M)
    {x : Vtx n → ι → ℝ}
    (f : Footage (Vtx n) U.C V.C)
    (h : ∀ t, Pace p U V (x t) (DMap.mk ((frames f).obj t))) :
    ∃ g, DriveIn L p U V x f g := by
  obtain ⟨g,r⟩ := Mirror.float (K := (U.deferCat L p).bup)
    (L := (V.deferCat L p).bup) (Venue.stock_deferCat u s).inPrint.valid
    (Venue.stock_deferCat v s).inPrint.valid (flexible L p V)
    (f := fun _ => f) (fun t => (h t).admits u v s)
  exact ⟨g,fun t => (h t).van u v s (by rw [frame_eq,frame_eq]; exact r.via _),
    Mirror.follow f r (U.exec_delay L p) (V.exec_delay L p) (fun _ => by
      change Mirror.scan f ≫ DMap.diag (𝟙 V.C) _ = 𝟙 U.C ≫ Mirror.scan f
      rw [DMap.diag_id, Category.comp_id, Category.id_comp]),
    r.via⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
