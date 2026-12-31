module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Paper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Span
import OAI.NumberTheory.Langlands.WireSys.FlagSpec

/-!
# Pocket cuts

Annual packet markers (Hi and Lo before the scale clips), on the K pocket.
We compute them after an arbitrary canvas specialization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

section
variable {C : Ac} [Abel C] {A B A' B' X Y : C}

/-- Reorient a subquotient. -/
abbrev head (e : IsoA A B) (s : Sq B X) : Sq A X :=
  (Sq.epi e.hom e.hom_epic).seq s

lemma head_has (e : IsoA A B) (s : Sq B X) {a x} :
    (head e s).has a x ↔ s.has (e.hom a) x := by
  simp only [head, Sq.seq_has, Sq.epi_has, exists_eq_left']

lemma head_square (e : IsoA A B) (d : IsoA A' B')
    {s : Sq B X} {t : Sq B' Y} {i : Mor A A'} {f : Mor B B'} {g : Mor X Y}
    (he : i ≫ₐ d.hom = e.hom ≫ₐ f) (h : s.Square t f g) :
    (head e s).Square (head d t) i g := by
  intro a x hx
  rw [head_has, ← Mor.seq_apply, he, Mor.seq_apply]
  exact h ((head_has ..).mp hx)

abbrev hem (q : Sq A X) : Bool → Sb A
  | true => q.hi
  | false => q.lo

lemma hems {q : Sq A X} {r : Sq B Y} {f : Mor A B} {g}
    (h : q.Square r f g) (b : Bool) :
    f.push (hem q b) ≤ hem r b := by
  cases b
  · exact h.carries.lo
  · exact h.carries.hi

end

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}
variable {X Y Z : K} {g h k : Grade}

namespace Camera
variable (a : Camera x r T) (v : x.View)

abbrev tone (b : Bool) (g : Grade) : (tags x v).pred ((sky E T).v g) :=
  match b with
  | true => (hang a.jacket).hi v g
  | false => (hang a.jacket).lo v g

abbrev lining (Y : x.B.N) (g : Grade) :=
  (a.jacket.coat.plate (x.eye v) Y g).q

lemma change_lining {U V} (f : Mor U V) (g : Grade) :
    (a.lining v U g).Square (a.lining v V g)
      ((x.eye v).eval.map (f ▷ₐ (x.backdrop T).v g))
      ((x.eye v).eval.map (f ▷ₐ (x.gear r).v g)) := by
  change (a.jacket.coat.chart (x.eye v).eval U g).Square
    (a.jacket.coat.chart (x.eye v).eval V g) _ _
  intro y z h
  rw [Coat.chart_has] at h ⊢
  erw [← Mor.seq_apply, ← Mor.seq_apply _ _ y, ← AF.map_seq, ← AF.map_seq _ _ (V ◁ₐ _)]
  erw [wr_seq_wl, wr_seq_wl, ← wl_seq_wr, ← wl_seq_wr f (a.jacket.coat.π.app g)]
  erw [AF.map_seq, AF.map_seq _ (U ◁ₐ _) _, Mor.seq_apply, Mor.seq_apply _ _ y]
  exact congrArg _ h

abbrev shield (s : Tab x Y) (g : Grade) :=
  head ((x.eye v).eval.iso (s.bed T g).iso.symm) (a.lining v s.aux g)

lemma align (s t : Tab x Y) (g : Grade) (b : Bool) :
    hem (a.shield v s g) b ≤ hem (a.shield v t g) b := by
  let f := s.trace t (aid Y)
  have e : (t.bed T g).iso.inv =
      (s.bed T g).iso.inv ≫ₐ f ▷ₐ (x.backdrop T).v g := by
    have u := ((s.traced t (aid Y)).wr (leaf x T g)).via_inv
    have h : (aid Y ▷ₐ (sky E T).v g) = aid _ := by simp
    erw [h, x.wire.map_aid, Mor.aid_seq] at u
    exact u
  have k : (a.shield v s g).Square (a.shield v t g)
      (aid _) ((x.eye v).eval.map (f ▷ₐ (x.gear r).v g)) :=
    head_square _ _ (by
      change aid _ ≫ₐ (x.eye v).eval.map (t.bed T g).iso.inv = _
      rw [Mor.aid_seq, e]
      exact (x.eye v).eval.map_seq ..) (a.change_lining v f g)
  rw [← Mor.aid_push (hem (a.shield v s g) b)]
  exact hems k b

lemma shield_has (Y : K) (g : Grade) (y z) :
    (a.shield v (Tab.pure x Y) g).has y z ↔
    ((hang a.jacket).floor v Y g).i z = ((hang a.jacket).floor v Y g).π y :=
  (head_has ..).trans ((hang a.jacket).chart_has v Y g y z)

lemma shield_eq (s : Tab x Y) (g : Grade) (b) :
    (tagPort x v).tag (hem (a.shield v s g) b) =
      (tags x v).ten.lcyl Y (a.tone v b g) := by
  erw [le_antisymm (a.align v s (Tab.pure x Y) g b) (a.align v _ s g b)]
  cases b
  · refine (congrArg (tagPort x v).tag ?_).trans ((hang a.jacket).floor_lo v Y g)
    ext y
    erw [hem, Sq.mem_lo, a.shield_has, Mor.map_zero, eq_comm,
      Leg.lo, Mor.mem_ker]
  · refine (congrArg (tagPort x v).tag ?_).trans ((hang a.jacket).floor_hi v Y g)
    ext y
    erw [hem, Sq.mem_hi, Leg.hi_iff]
    exact exists_congr fun z => a.shield_has ..

variable {P : Pattern K} (p : Ticket x P)

abbrev page := head (a.place p v) (a.packet p v).q

abbrev chip (y : P.idx) := a.shield v (p.tab y) (P.term y).g

lemma chip_in (y) :
    (a.chip v p y).Square (a.page v p)
      ((live x v).see.map (bipro.incl (tiles E T P) y))
      ((x.eye v).eval.map (p.pkt.incl _ y)) :=
  head_square _ _ (by
    change (x.eye v).eval.map (x.wire.map _) ≫ₐ (x.eye v).eval.map (a.gate p).hom =
      (x.eye v).eval.map (p.tile T y).iso.inv ≫ₐ _
    erw [← AF.map_seq, a.gate_in, AF.map_seq]; rfl) (a.incl v p y)

lemma chip_out (y) :
    (a.page v p).Square (a.chip v p y)
      ((live x v).see.map (bipro.proj _ y))
      ((x.eye v).eval.map (p.pkt.proj _ y)) :=
  head_square _ _ (by
    change _ = (x.eye v).eval.map (a.gate p).hom ≫ₐ (x.eye v).eval.map _
    erw [← (x.eye v).eval.map_seq (a.gate p).hom, a.gate_out, AF.map_seq]; rfl) (a.proj v p y)

end Camera

/-- Formula for packet cuts, purely on the pocket. -/
abbrev stripe (E : Costumer K) (T : Tray) (P : Pattern K)
    (W : WireSys K) (u : ∀ g, W.pred ((sky E T).v g)) : W.pred (pocket E T P) :=
  bundle (X := tiles E T P) W.toPP fun y => W.ten.lcyl _ (u (P.term y).g)

namespace Camera
variable (a : Camera x r T) (v : x.View) {P : Pattern K} (p : Ticket x P)

lemma page_eq (b) :
    (tagPort x v).tag (hem (a.page v p) b) =
      stripe E T P (tags x v) (a.tone v b) := by
  apply le_antisymm
  · refine Finset.le_inf fun y _ => ((tags x v).toPP.map_le_iff ..).mp ?_
    dsimp only
    erw [← a.shield_eq v (p.tab y)]
    exact hems (a.chip_out v p y) b
  · refine bundle_le (fun y => ?_)
    erw [← a.shield_eq v (p.tab y)]
    exact hems (a.chip_in v p y) b

lemma strip {W : WireSys K} (σ : (tags x v).Spec W) (b) :
    σ.sp ((tagPort x v).tag (hem (a.page v p) b)) =
      stripe E T P W (fun g => σ.sp (a.tone v b g)) := by
  rw [page_eq, stripe]
  erw [sp_bundle _ W.toPP]
  unfold stripe
  exact congrArg _ (funext fun y => σ.sp_lcyl _ _)

end Camera

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
