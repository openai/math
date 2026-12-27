module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Lane

/-!
# Return landing

The detour at a joint tier, from a rectangle globals wire via restriction
to S, ending on the y marker after a positive increase on both axes.

The geometric step is division through Q. On the y marker the x
increase π is divisible by Q. For readability on that marker use
the audience shade X. To read division's result, compose with tail to
the shade X+Q (in addition to the y marker); split by the stripe rule.
This time the x increase still reads from X because X+π guards X+Q
on that marker. Thus division is readable.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Response
open P2 Log SharedCat Short Net

variable {α K : Type} {b : Budget α} {N : Net b} {s : Audience N}
  {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}

/-- A convenient all-axes fit on two-axis slots. -/
lemma duet (X : Focus s) {V} (L : Duration b.bump) :
    (X.mark x).Fits V [iarch y L] :=
  (X.duo x_ne_y L).mono fun i _ => axes i

lemma keys {V : Set Ax} : V ⊆ (Plus.ends ()).set := fun i _ => axes i

section
variable {I : Type} [Finite I] [LinearOrder I]
  {A : Walls α K} {B : Walls α I} {w : N.Fabric I}
  (h : Ready C B w) (t : Tier N (.ordinary R) A B)
  {u v : N.Weft I} {ps qs : N.Ps I}

lemma blank_hop {π : Cut (OTb b.bump I)}
    (hu : UpBy u v π) (g : ∀ i : N.Pt, (i.see qs).Guard (i.pinCut π))
    (e : Ride R B u ps v qs) :
    t.hop w e = 0 :=
  Graph.Rep.hom_ext (fun i =>
    (congrArg (t.echo i).F.map ((g i).arrow_zero (e.atPt i) (hu i).le)).trans
      ((t.echo i).F.map_zero ..))

variable {p : Reading s w.keys ps} {q : Reading s w.keys qs}

lemma hop_strong (e : Ride R B u ps v qs)
    (stripe : ∀ i a, ∃ P, Chamber w.keys P ∧ (p.atPt i a).shield.Armed Set.univ ∧
      Stripe (u i) (v i) (p.atPt i a).shield (q.atPt i a).shield P) :
    (h.look t p u).Strong (h.look t q v) (t.hop w e) := by
  refine Mural.Clear.lens t (f:=w.ride e) ?_
  intro i a
  obtain ⟨P,r,b,st⟩ := stripe i a
  exact ⟨_, ((h.here i).split (p.atPt i a).chamber (q.atPt i a).chamber r st
    ((h.here i).warm_all (p.atPt i a).chamber.safe b)).1,
    (h.here i).covers (p:=p.atPt i a) (q:=q.atPt i a) (e.atPt i) _⟩

lemma hop_reads (e : Ride R B u ps v qs)
    (step : ∀ i a, Step R (i.pre B) (u i) (p.atPt i a).shield (v i) (q.atPt i a).shield) :
    (h.look t p u).Reads (h.look t q v) (t.hop w e) :=
  (h.reads e step).lens t

end

variable {A : Walls α K} {B : Walls α Ax} {w : N.Fabric Ax}
  (h : Ready C B w) (t : Tier N (.ordinary R) A B) (X : Focus s)

/-- π divides by Q on a y marker (of duration d). -/
structure Clear (N : Net b) (Q : Cut (OTb b.bump Ax)) (d π : Duration b.bump) : Prop where
  rule (i : N.Pt) : FrameRule (i.pinCut Q) (i.pinCut (iarch y d)) (i.pinCut (iarch x π))

variable {Q : Cut (OTb b.bump Ax)} {d π : Duration b.bump}
local notation "Y" => iarch y d

namespace Clear
variable (g : Clear N Q d π)
include g

lemma guard (i : N.Pt) : (i.see [Q,Y]).Guard (i.pinCut (iarch x π)) :=
  Panel.guard_rule (g.rule i)

lemma chamber (i : N.Pt) : Chamber Set.univ (i.see [Q,Y]) :=
  ⟨Panel.safe_rule (g.rule i), armed (s:=i.dur π) (t:=i.dur d)
    (g.guard i) (Panel.guard_mem (.tail _ (.head _)))⟩

lemma secure : N.Secure [Q,Y] := fun i => (g.chamber i).safe

lemma after (i : N.Pt) (a : s i) :
    Chamber Set.univ ((i.see [Y]).cons (iarch x (X i a) + i.pinCut Q)) := by
  apply Chamber.add
  · exact (duet X d i a).perm (List.Perm.swap ..)
  · exact g.chamber i

def rear {V} : Reading s V [Y] :=
  ⟨fun i a =>
    ⟨_, (g.after X i a).mono (Set.subset_univ _),
     List.subset_cons_of_subset _ (List.Subset.refl _)⟩⟩

variable {F G J : N.Weft Ax}
  (hp : UpBy F J (iarch x π)) (hq : UpBy G J Q)

lemma tail_strong :
    (h.port t (duet X d) G).Strong (h.look t (g.rear X) J) (t.hop w hq.ride) := by
  apply hop_strong
  intro i a
  refine ⟨_,(g.chamber i).mono (Set.subset_univ _),(duet X d i a).armed,?_⟩
  exact QSlot.Stripe.perm
    (QSlot.Stripe.tail (p:=iarch x (X i a)) (q:=i.pinCut Q) (s:=[i.pinCut Y]) (hq i) rfl)
    (List.Perm.swap ..) (.refl _) (.refl _)

lemma up_reads :
    (h.port t (duet X d) F).Reads (h.look t (g.rear X) J) (t.hop w hp.ride) := by
  apply hop_reads
  intro i a
  apply Panel.step (hp.le i)
  intro p hp'
  let X' := iarch x (X i a)
  let π' := i.pinCut (iarch x π)
  change p ∈ [i.pinCut Y, X'] at hp'
  rw [show (⟨J i - F i,_⟩ : Cut _) = π' from Subtype.ext (by
    change J i - F i = _
    rw [← hp i, add_sub_cancel_left]
    rfl)]
  change ((i.see [Y]).cons (X' + i.pinCut Q)).Guard _
  rcases List.mem_cons.mp hp' with rfl|hp'
  · exact (Panel.guard_mem (.tail _ (.head _))).mono (le_add_of_nonneg_right π'.2)
  · rw [List.mem_singleton.mp hp']
    exact (Panel.guard_mem (.head _)).add (g.guard i)

/-- Transport through Q by paying π. Includes readability with
the spectator stencil. -/
lemma divide :
    Mono (t.hop w (ps:=[Y]) hq.ride) ∧
    ∃ f, (h.port t (duet X d) F).Reads (h.port t (duet X d) G) f ∧
      f ≫ t.hop w hq.ride = t.hop w hp.ride := by
  have hm := hq.cut.mono t w g.secure
  have e := hq.cut.exact t w g.secure
  have hz : t.hop w (ps:=[Y]) hp.ride ≫ t.hop w hq.cut.last = 0 := by
    rw [t.hops]
    exact blank_hop t hp g.guard _
  refine ⟨hm,_,(g.tail_strong h t X hq).cancel ?_, e.lift_f _ hz⟩
  exact (g.up_reads h t X hp).congr (e.lift_f _ hz).symm

end Clear

variable {S : Cut (OTb b.bump Ax)} {H L r : Duration b.bump} {T F D : N.Weft Ax}
    {X} (c : Lane (Plus.ends ()) S H L r T F D X)

lemma tap_edge (Z) :
    (h.scope t (duet X L) Z).Reads (h.port t (c.enter keys) Z) (t.tap w Z [S]) := by
  apply hop_reads
  intro i a
  apply Panel.step_of_guard
  intro p hp
  change p ∈ [i.pinCut (iarch y L), iarch x (X i a)] at hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact c.snag.guard i a
  · rw [List.mem_singleton.mp hp]
    exact Panel.guard_mem (.tail _ (.head _))

lemma tap_y (hd : d ≤ L) (F) :
    (h.scope t (duet X L) F).Reads (h.port t (duet X d) F) (t.tap w F [Y]) := by
  have step : Ride R B F [iarch y L] F [Y] := .snip (iarch_mono _ hd)
  apply hop_reads
  exact fun i _ => (step.atPt i).append _

/-- Posting Q from the initial rectangle Z to reach T.
The landing twist G is Z plus the x increase π and y increase H. -/
structure Landing
    (_c : Lane (Plus.ends ()) S H L r T F D X)
    (Q : Cut (OTb b.bump Ax)) (d π : Duration b.bump) (Z G : N.Weft Ax) : Prop where
  clear : Clear N Q d π
  post : UpBy Z T Q
  reach : d ≤ L
  out (i) : Z i + i.pin (iarch x π).val + i.pin (iarch y H).val = G i

namespace Landing

variable {c} {Z G : N.Weft Ax} (l : Landing c Q d π Z G)
include l

lemma le (i) : Z i ≤ G i :=
  ((le_add_of_nonneg_right (i.pinCut (iarch x π)).2).trans
    (le_add_of_nonneg_right (i.pinCut (iarch y H)).2)).trans (l.out i).le

lemma ride : Ride R B Z [] G [Y] :=
  (Ride.inc l.le).trans (.sub (List.nil_subset _))

lemma pay : UpBy F (G.up Q.val) (iarch x π) := by
  intro i
  have hh : T i + i.pin (iarch y H).val = F i := c.shift i
  rw [Weft.up_val, ← hh, ← l.out i, ← l.post i]
  abel

lemma detour (he : c.Opens h t keys) :
    Detour (h.scope t (duet X L) Z) (h.port t (c.enter keys) Z)
      (h.port t (duet X d) G) (t.hop w l.ride) := by
  have hq : UpBy G (G.up Q.val) Q := fun _ => rfl
  obtain ⟨hm,f,hf,ef⟩ := l.clear.divide h t X l.pay hq
  obtain ⟨e,_,ee,re⟩ := he
  refine ⟨_,_, tap_edge h t c Z, (h.hop t _ (c.enter keys) l.post.ride).comp
    (re.comp ((tap_y h t l.reach F).comp hf)), ?_⟩
  have swap : t.tap w Z [S] ≫ t.hop w l.post.ride =
      t.hop w l.post.ride ≫ t.tap w T [S] := by simp only [Tier.tap,t.hops]
  rw [← Category.assoc, swap, Category.assoc, ← Category.assoc (t.tap w T _), ee]
  rw [← cancel_mono (t.hop w hq.ride)]
  simp only [Category.assoc, ef]
  simp only [Tier.tap,t.hops]

end Landing

end BSD.P4.Response

namespace BSD.P4.Response
open P2 Log Short Net

variable {α K I : Type} {b : Budget α} (S : ViewSet b)

def focus : Focus (tests S) :=
  byView (fun t => t.val)

variable [Finite I] [LinearOrder I] {R : Realization} [R.World]
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {A : Walls α K} {B : Walls α I} {w : (pair b).Fabric I}
    {ps : (pair b).Ps I} {i : I}
    (a : Channel C B w ps i) (t : Tier (pair b) (.ordinary R) A B)
    {S} (h : ((focus S).mark i).Fits w.keys ps)
    (d : (pair b).Weft I)

namespace Channel

lemma perm : ∀ j v,
    ((a.reading S).atPt j v).shield.cuts.Perm (h.read.atPt j v).shield.cuts :=
  byView (fun _ => List.perm_append_comm (l₁ := [_]))

lemma port :
    (a.lens t S d).Both (a.ready.port t h d) (.refl _) := by
  have e : Ride R B d ps d ps := .inc (fun _ => le_rfl)
  constructor
  · exact (hop_reads _ _ e (fun j v => .sub (a.perm h j v).subset)).congr (t.stays w e)
  · exact (hop_reads _ _ e (fun j v => .sub (a.perm h j v).symm.subset)).congr (t.stays w e)

end Channel

namespace Detour

variable {D : Type*} [Category* D] {s : Scene D} {x y z x' z' : D}
    {p : Lens s x} {q q' : Lens s y} {r : Lens s z}
    {p' : Lens s x'} {r' : Lens s z'} {f : x ⟶ z} {g : x' ⟶ z'}

lemma whisker (h : Detour p q r f) {a b}
    (ha : p'.Reads p a) (hb : r.Reads r' b) (e : a ≫ f ≫ b = g) :
    Detour p' q r' g :=
  let ⟨_,_,u,v,w⟩ := h
  ⟨_,_,ha.comp u,v.comp hb, by rw [Category.assoc, ← e, ← w, Category.assoc]⟩

lemma iso (h : Detour p q r f) {a b}
    (ha : p'.Both p a) (hb : r'.Both r b) (e : a.hom ≫ f = g ≫ b.hom) :
    Detour p' q r' g :=
  h.whisker ha.hom hb.inv (by rw [← Category.assoc, e, Category.assoc, b.hom_inv_id, Category.comp_id])

lemma revise {u : Lens s x} {v : Lens s z} (h : Detour p q r f)
    (hu : u.Both p (.refl _)) (hq : q'.Both q (.refl _)) (hv : v.Both r (.refl _)) :
    Detour u q' v f :=
  let ⟨_,_,h₁,h₂,h₃⟩ := h.iso hu hv (g:=f) (by simp)
  ⟨_,_,h₁.comp hq.inv,hq.hom.comp h₂, by simpa⟩

end Detour
end BSD.P4.Response

end OAI.NumberTheory.BirchSwinnertonDyer
