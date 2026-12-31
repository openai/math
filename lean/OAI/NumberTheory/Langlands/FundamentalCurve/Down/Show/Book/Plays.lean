module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Lot
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Mirror
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Track.Venue
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Book.Moves
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.CamBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-! Plays of the display. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Book

open scoped Ac
open ArithmeticIntersections Arith Spindle Var

variable {I : Type} {U : UFrame I} {R T L : Arith} {m : Map T L}
variable [Serre.Available.{0}] [U.CI]
variable {l : ALim U (fun _ => R) m} [R.NeutralTensor]
variable {H : Type} [Group H] [TopologicalSpace H] {D : R.wires.SubRightAct (TimeGroup H)}
variable {v : Place R} {p : House l D v}
variable {M : ModeAlg} {w : Tree} {X : Clear U R}
variable {G : Ac.{0}} [Abel G] [Measured G]
variable {S : Atelier G (Ticket M w)} {g : AF G (Clear U R)}
variable (b : Book p X S g)
variable {t : Preset D X M w}

variable {b}
variable {Y Y' : G} {B B' : Clear U R}
variable {y : S.M Y} {i : Lens g Y B} {a : Port D B}
variable {y' : S.M Y'} {i' : Lens g Y' B'} {a' : Port D B'}
variable {r : Track l} {x : r.Visit B} {x' : r.Visit B'}

theorem Owned.price (h : b.Owned t y i a) (ht : b.Active t) (V) :
    a.d ((amber U R).sub (i.cut V)) = S.d t.hit y V := by
  obtain ⟨c,q,pres,la⟩ := h.present
  have e := b.hp.sat_pull b.law (col_valid ht c) h.ha
    ((Port.col_c ..).trans h.fee.symm) la.sat ((amber U R).sub (i.cut V))
  rw [← (amber_exact U R).sub_sq_pull, route_pull, route_lo,
    raw_price ht, raw_price ht] at e
  have hp : (S.proto t.hit).Sat (S.col c b.z) y q := Atelier.sat_all pres _
  have ep := hp.pull V
  simp only [Atelier.proto_d] at ep
  rw [ep] at e
  simpa only [EReal.add_sub_cancel_left] using
    congrArg (· - (S.d t.hit (S.col c b.z) q.lo : EReal)) e.symm

private theorem Owned.plus (h : b.Owned t y i a) (h' : b.Owned t y' i' a') (ht : b.Active t) :
    b.Owned t (S.plus y y') (i.plus i') (a.plus a') := by
  obtain ⟨c,q,pres,la⟩ := h.present
  obtain ⟨c',q',pres',la'⟩ := h'.present
  have pq : S.Presentation b.z (S.plus y y') (c := c.plus c') (q.prod q') :=
    ProtoAdd.Sat.prod pres pres'
  apply Lot.own _ pq
  refine ⟨b.law.plus h.ha h'.ha (h.fee.trans h'.fee.symm), h.fee, ?_⟩
  rw [Lens.col, route_prod]
  exact b.hp.sat_prod b.law (col_valid ht c) h.ha (col_valid ht c') h'.ha
    (by rw [h.fee]; exact Port.col_c ..)
    ((Port.col_c ..).trans h'.fee.symm) (by simp [printCol]) la.sat la'.sat

private theorem plays_of_good (ht : b.Active t) (h : (b.display r).reads t y i x)
    (h' : (b.display r).reads t y' i' x') (f) (hf : S.Good t.hit y y' f) :
    Track.Plays x x' (i.send i' f) := by
  obtain ⟨a,o,h⟩ := h
  obtain ⟨a',o',h'⟩ := h'
  have top := o.price ht ⊤
  rw [Lens.cut_top, AF.sub_top] at top
  rw [Track.plays_iff_le b.hp b.law h h' (o.fee.trans o'.fee.symm),
    ← amber_graph, ← i.cut_graph i' b.tight.exact, (o.plus o' ht).price ht, top]
  exact hf

private theorem plays_id (ht : b.Active t) (h : (b.display r).reads t y i x) {j : Lens g Y B'}
    (h' : (b.display r).reads t y j x') : Track.Plays x x' (i.send j (aid _)) :=
  plays_of_good ht h h' _ ((S.proto _).intg_aid y)

omit [U.CI] [Abel G] [Measured G] in
private theorem dominates {j : Lens g Y B'} {x₀ : r.Visit B}
    (h : Track.Plays x x' (i.send j (aid _)))
    (k : Track.Plays x' x₀ (j.send i (aid _))) :
    (r.boat x).form ≤ (r.boat x₀).form := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  have H : Track.Plays x x₀ (aid _) := by
    refine ⟨u ≫ₐ v,?_⟩
    rw [Cam.send_seq _ x', hu, hv, ← AF.map_seq, ← Lens.send_seq,
      Mor.aid_seq, Lens.send_aid]
  rwa [Track.plays_iff, AF.map_aid, AF.map_aid, ← Form.le_iff] at H

private theorem match_fit (ht : b.Active t) (h : (b.display r).reads t y i x)
    {j : Lens g Y B'}
    (e : IsoA x.obj x'.obj) (he : x.send x' e.hom = (amber U R).map (i.send j (aid _)))
    (o : b.Owned t y j a') : r.Fit p a' x' := by
  obtain ⟨x₀,k⟩ := (Track.venue (r := r) b.hp b.law).has a' o.ha
  have h₀ : (b.display r).reads t y j x₀ := ⟨_,o,k⟩
  refine ⟨o.ha, Eq.trans ?_ k.2⟩
  refine (dominates ⟨e.inv,?_⟩ (plays_id ht h h₀)).antisymm
    (dominates (plays_id ht h₀ h) ⟨e.hom,he⟩)
  calc
    _ = x'.send x e.inv ≫ₐ x.send x' e.hom ≫ₐ (amber U R).map (j.send i (aid _)) := by
      rw [he, ← AF.map_seq, ← Lens.send_seq, Mor.aid_seq, Lens.send_aid,
          AF.map_aid, Mor.seq_aid]
    _ = _ := by rw [← Mor.seq_assoc, ← Cam.send_seq, e.inv_hom, Cam.send_aid, Mor.aid_seq]

theorem fits (ht : b.Active t) (h : (b.display r).reads t y i x)
    (o : b.Owned t y i a) : r.Fit p a x :=
  match_fit ht h (.refl _) (by simp) o

variable [T.Coherent] [L.Coherent]

theorem degree (hx : r.Fit p a x) (K) (b : Book p X S g) :
    a.d (x.lens.cut K) = x.bundle.d K := by
  rw [← b.hp.degree _ hx.1, ← hx.2]
  have e := r.boat_covers x K
  unfold Boat.Covers at e
  rw [← e, Boat.form, Form.d_reframe_push, Bundle.d_form, l.strong.d]
  rfl

private theorem neutral (ht : b.Active t) (o : b.Owned t b.z b.o (roll t))
    {x : r.Visit (w.eval X)} (hx : r.Fit p (roll t) x) : x.bundle.Neutral := by
  constructor
  · have e := o.price ht ⊤
    rw [Lens.cut_top, AF.sub_top, b.ill.total,
      ← x.lens.cut_top, degree hx _ b, Bundle.d_top] at e
    exact EReal.coe_eq_coe_iff.mp e
  · intro K
    rw [← degree hx _ b]
    have h := (b.hk.realize _ Col.one _ _ _ ht).1
      ((Spindle.compare ..).inv.push (x.lens.cut K))
    rw [Cabinet.price, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push] at h
    exact h

theorem plays (ht : b.Active t) : (b.display r).Plays p b.z b.o t where
  valid := valid ht
  root x hx := by
    have o : b.Owned t b.z b.o (roll t) := by
      have pq : S.Presentation b.z b.z (c := Col.one) (.refl b.Z) :=
        (S.proto _).sat_refl b.z
      apply Lot.own _ pq
      refine ⟨hx.1,rfl,?_⟩
      erw [Lens.col, route_refl _ b.o]
      exact (b.hp.alike_iff b.law hx.1 hx.1 rfl).mpr rfl
    exact ⟨⟨_,o,hx⟩, neutral ht o hx⟩
  idle h {_} {_} y i _ hx := ⟨_,b.owns_idle h y i,hx⟩
  read y i := by
    obtain ⟨_,q,pres⟩ := b.ill.generate y
    obtain ⟨_,la⟩ := lot ht i q
    obtain ⟨x,hx⟩ := (Track.venue (r := r) b.hp b.law).has _ la.ha
    exact ⟨x,_,la.own pres,hx⟩
  iso := by
    intro _ _ _ y _ j _ _ e h he
    obtain ⟨_,q,pres⟩ := b.ill.generate y
    obtain ⟨_,la⟩ := lot ht j q
    exact ⟨_,la.own pres, match_fit ht h e he (la.own pres)⟩
  plus h h' := by
    obtain ⟨_,o,h⟩ := h
    obtain ⟨_,o',h'⟩ := h'
    exact ⟨_,o.plus o' ht,h.plus b.hp b.law h' (o.fee.trans o'.fee.symm)⟩
  degree h V K eq := by
    obtain ⟨_,o,h⟩ := h
    rw [← degree h _ b, eq, o.price ht]
  lift h h' := plays_of_good ht h h'

end OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Book
