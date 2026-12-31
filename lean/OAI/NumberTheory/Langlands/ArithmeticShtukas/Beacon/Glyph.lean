module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Call
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Teacup
import OAI.NumberTheory.Langlands.DG.SwapDiag

/-! # Reading the gamma comparisons -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG

variable {K L : Shape} {A B D : DGCat.{0}}

theorem vert_arr_eq {x y : A.Obj} (e : x ≅ y) :
    (vert D (K := A.bar) x).arr = (vert D (K := A.bar) y).arr := by
  let E := A ⇉ D
  let r : Enh A (E ⇉ D) :=
    (swapDiag E.bar A.bar D).obj E.eta
  have h (u : A.Obj) : r.ob u = (vert D (K := A.bar) u).enh :=
    congrArg (fun F => Strict.obj F E.eta) (vert_swap E.bar A.bar D u)
  rw [Strict.arr, Strict.arr, ← h, ← h]
  exact DMap.mk_eq.mpr ⟨r.h.mapIso e⟩

@[reassoc] theorem pre_vert (p : Diag K A) (B : DGCat.{0}) (a : K.Obj) :
    (p.pre B).arr ≫ (vert B a).arr = (vert B (K := A.bar) (p.ob a)).arr := by
  rw [← Strict.arr_comp]
  exact congrArg Strict.arr (p.barMap.vert_pull B a)

@[reassoc] theorem pre_diag (p : Diag K A) (f : B ⟶ D) :
    (p.pre B).arr ≫ f.diag K = f.diag _ ≫ (p.pre D).arr :=
  (DMap.diag_pull f p.barMap).symm

/-- Restricting a comparison on a pencil to a vertex.
Used with a quasi-equation (`S`-γ) supplied by the cleaving lemma. -/
theorem ray {C X Y : DGCat.{0}} {sx : C ⟶ (X ⇉ Y)} {p : Diag K X}
    {θ : Y ⟶ B} {pack : C ⟶ (K ⤇ A)} {f : A ⟶ B}
    (h : sx ≫ (p.pre Y).arr ≫ θ.diag K = pack ≫ f.diag K) (a : K.Obj) :
    sx ≫ (vert Y (K := X.bar) (p.ob a)).arr ≫ θ =
      pack ≫ (vert A a).arr ≫ f := by
  have w := congrArg (fun g => g ≫ (vert B a).arr) h
  simp only [Category.assoc, DMap.diag_vert, pre_vert_assoc] at w
  exact w

/-- The crossing on rays. Here:
* `K, L` are shapes of two physical pencils.
* `M` is a shared price ground, `post` changes ground.
* `A, B` are paid test categories.
* `X` is a bare test category. `Y` is not `B`: it is a bare *space*.
* `sx` is the bare `S` rack operation (at seed level) complexified.
* `f, g` are entries from paid sections to the respective faces.
* `i, j` are glances from each face to its probe.
* `pack` is the paid oxygen delta in direction `Y`.
* `slot` is one slice of the paid oxygen delta in direction `X`.

No pricing is needed here. -/
theorem through
    {C M X Y E F : DGCat.{0}} {sx : C ⟶ (X ⇉ Y)} {θ : Y ⟶ F}
    {p : Diag K X} {q : Diag K A} {r : Diag L B}
    {post : M ⟶ D} {f : (A ⇉ M) ⟶ E} {g : (B ⇉ M) ⟶ F}
    {i : E ⟶ (K ⤇ D)} {j : F ⟶ (L ⤇ D)}
    {pack : C ⟶ (K ⤇ (B ⇉ M))} {slot : C ⟶ (A ⇉ M)} {y : L.Obj}
    (sgamma : sx ≫ (p.pre Y).arr ≫ θ.diag K = pack ≫ g.diag K)
    (delayX : f ≫ i = (q.pre M).arr ≫ post.diag K)
    (delayY : g ≫ j = (r.pre M).arr ≫ post.diag L)
    (sip : pack ≫ (vert M (K := B.bar) (r.ob y)).arr.diag K =
      slot ≫ (q.pre M).arr) :
    sx ≫ (θ ≫ j ≫ (vert D y).arr).diag _ ≫ (p.pre D).arr =
      slot ≫ f ≫ i := by
  have h : g ≫ j ≫ (vert D y).arr =
      (vert M (K := B.bar) (r.ob y)).arr ≫ post := by
    rw [← Category.assoc, delayY, Category.assoc, DMap.diag_vert, pre_vert_assoc]
  rw [← pre_diag, DMap.diag_comp, ← Category.assoc (p.pre _).arr, ← Category.assoc,
    sgamma, Category.assoc, ← DMap.diag_comp, h, DMap.diag_comp, ← Category.assoc,
    sip, Category.assoc, delayX]

/-- Changing from enhanced to diagrammatic convention in a comparison. -/
theorem pour {C : DGCat.{0}}
    {pack : Enh C (K ⤇ A)} {slot : Enh C B} {f : Strict A D}
    {g : Strict B (K ⤇ D)}
    (h : Nonempty ((f.post K).enh.comp pack ≅ g.enh.comp slot)) :
    DMap.mk pack ≫ f.arr.diag K = DMap.mk slot ≫ g.arr := by
  rw [DMap.diag_arr, Strict.arr, Strict.arr,
    ← DMap.mk_comp, ← DMap.mk_comp]
  exact DMap.mk_eq.mpr h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open PIT Supply Wall Rees Kiosk Cleaver

variable {r : Roster} {S : Wall.Shape r} {ι : Type} {B : Machine ι} {x y : Pod S B}
  {w : Kiosk B} {H : Heart} {A : Mint H} {K : Type} {b : Bourse x y H K}

namespace Call

variable {L : Call w A b}
  {h a : ℚ} {px : Deck x} {py : Deck y} {t : Twins w A b (L.cost h) a px py}

variable {T : DGCat.{0}}

/-- Comparison in direction S, in `DMap` notation, convenient for
restricting along the other axis. -/
def Glyph (t : Twins w A b (L.cost h) a px py)
    (p : Diag px.shape T) (sx : cpx w.Seed ⟶ (T ⇉ L.Y.C)) : Prop :=
  sx ≫ (p.pre _).arr ≫ L.θy.diag _ =
    DMap.mk t.lox.pack ≫ L.showy.diag _

theorem glyph {sx : Enh (cpx w.Seed) (T ⇉ L.Y.C)} {p : Diag px.shape T}
    (sgamma : t.SGamma L.showy.rep <|
      (L.θy.rep.post _).comp ((p.pre _).enh.comp sx)) :
    Glyph t p (DMap.mk sx) := by
  have he := DMap.mk_eq.mpr sgamma
  erw [DMap.mk_comp, DMap.mk_comp, DMap.mk_comp, Category.assoc] at he
  exact he

theorem Glyph.tap {p : Diag px.shape T} {sx : cpx w.Seed ⟶ (T ⇉ L.Y.C)}
    (g : Glyph t p sx)
    {m : px.Line} {u : T.Obj} (e : u ≅ p.ob (px.point m)) :
    sx ≫ (vert _ (K := T.bar) u).arr ≫ L.θy = DMap.mk (L.playY t m) := by
  erw [vert_arr_eq e, ray g, playY, DMap.mk_comp, DMap.mk_rep]
  exact (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem playX_of_gamma {tx : Cache.Nick K (cpx w.Seed) L.X.C} {m : py.Line}
    (tgamma : t.TGamma L.showx.rep m (tx.post L.θx.rep)) :
    DMap.mk tx.tgt ≫ L.θx = DMap.mk (L.playX t m) := by
  obtain ⟨bets, same, _, ⟨e⟩⟩ := tgamma
  have r : DMap.mk (L.θx.rep.comp tx.tgt) = DMap.mk (L.showx.rep.comp bets.tgt) :=
    DMap.mk_eq.mpr ⟨Cache.Row.tgtIso e⟩
  rw [DMap.mk_comp, DMap.mk_rep, DMap.mk_comp, DMap.mk_eq.mpr same] at r
  rw [r, playX, DMap.mk_comp]

/-- The joint comparison at an arbitrary y-ray, by sipping
and then reading through the deferred faces. -/
theorem Glyph.cross [MoritaLaw]
    {p : Diag px.shape T} {sx : cpx w.Seed ⟶ (T ⇉ L.Y.C)}
    (g : Glyph t p sx)
    (okayX : (w.rack x y (L.cost h) .Y px).Valid)
    (okayY : (w.rack x y (L.cost h) .X py).Valid)
    (both : Both (b := b) t.left t.right)
    {F : Diag px.shape x.test.T} {G : Diag py.shape y.test.T}
    (liftX : px.Lift F) (liftY : py.Lift G)
    {D : DGCat.{0}} {d : A.metal.C ⟶ D}
    {fx : L.Rx.C ⟶ (px.shape ⤇ D)}
    {fy : L.Ry.C ⟶ (py.shape ⤇ D)}
    (delayX : L.showx ≫ fx = (F.pre _).arr ≫ d.diag _)
    (delayY : L.showy ≫ fy = (G.pre _).arr ≫ d.diag _)
    (m : py.Line) :
    sx ≫ (L.θy ≫ fy ≫ (vert D (py.point m)).arr).diag _ ≫ (p.pre D).arr =
      DMap.mk (L.playX t m) ≫ fx := by
  erw [playX, DMap.mk_comp, DMap.mk_rep, Category.assoc]
  refine through g delayX delayY ?_
  exact pour (both.sip okayX okayY t.lox t.rox liftX liftY m)

variable {v : L.X.C.Obj} {Z : Diag DG.seq (cpx w.Seed)} {s : Score}

/-- The `S` quote. `u` is the action at one x-point. -/
theorem Scored.quoteY
    (sc : L.Scored v Z s) (c : L.Clear) (ha : 0 < a) (le : a ≤ h) (g : px.Good)
    {m z} (one : px.One m z)
    {u : Enh L.X.C L.Y.C} (mb : (L.X.price I).MapBounded (L.Y.price I) u.h)
    (over : DMap.mk L.j ≫ DMap.mk u ≫ L.θy = DMap.mk (L.playY t m)) :
    Answer L.q.K (fares L.X v) s .Y a (L.turn z) (L.amount a)
      (fares L.Y (u.ob v)) (L.billy (L.θy.obj (u.ob v))) :=
  (sc.hearY t ha le g one).echo c.fully c.congy sc.arrives c.tickety mb over

/-- The `T` quote (for use where the operation is defined). -/
theorem Scored.quoteX
    (sc : L.Scored v Z s) (c : L.Clear) (ha : 0 < a) (le : a ≤ h) (g : py.Good)
    {m z} (one : py.One m z)
    {u : Enh L.X.C L.X.C} (mb : (L.X.price I).MapBounded (L.X.price I) u.h)
    (over : DMap.mk L.j ≫ DMap.mk u ≫ L.θx = DMap.mk (L.playX t m)) :
    Answer L.q.K (fares L.X v) s .X a (L.turn z) (L.amount a)
      (fares L.X (u.ob v)) (L.billx (L.θx.obj (u.ob v))) :=
  (sc.hearX t ha le g one).echo c.fullx c.congx sc.arrives c.ticketx mb over

/-- The static quote in a detector `R`. Doesn't identify the bill. -/
theorem Scored.quoteStatic
    (sc : L.Scored v Z s) (ha : 0 < a) (le : a ≤ h) (g : py.Good)
    {m z} (one : py.One m z)
    {R : Dial} (full : (R.price I).Complete)
    {u : L.X.C ⟶ R.C} (mb : (L.X.price I).MapBounded (R.price I) u.h)
    {d : L.Rx.C ⟶ R.C} (shows : L.Rx.Shows R d 1)
    (over : DMap.mk L.j ≫ u = DMap.mk (L.playX t m) ≫ d) :
    ∃ bill, Answer L.q.K (fares L.X v) s .X a (L.turn z) (L.amount a)
      (fares R (u.obj v)) bill :=
  (sc.hearX t ha le g one).static sc.arrives full shows mb over

end Call

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
