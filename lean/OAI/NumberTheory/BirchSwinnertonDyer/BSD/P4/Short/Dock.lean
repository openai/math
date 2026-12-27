module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Tack

/-!
# The empty end

When one end is empty and has the right width, restriction to the
short edge is an isomorphism in the mist. Compare the windows on
the other end by restriction.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short
open P2 Log SharedCat

variable {α I : Type} [Finite I] {u v : α → ℝ}

/-- The end j is occupied; we can enter from the wires because
the other end is empty and set to the right width. -/
structure Slip (v : α → ℝ) (o : Ends I) (j : I) (E : Edge u)
    (D : Tw u I) (m : Profile u I) : Prop where
  mem : j ∈ o.set
  hot : Hot v ∅ D m [o.cut E]
  tiny : ∃ k ∈ o.set, k ≠ j ∧ (D - (o.cut E).val).width k + m k ≤ 4*E.ε*E.w

variable {o : Ends I} {j : I} {E : Edge u} {D : Tw u I} {m : Profile u I}

lemma Vacant.slip (h : Vacant v o E D m) (free : m o.x = 0) :
    Slip v o o.y E D m := by
  refine ⟨o.y_mem,h.hot,o.x,o.x_mem,o.ne,?_⟩
  rw [free,add_zero,Twist.width_sub,Pi.sub_apply,h.width,Ends.cut_val]
  simpa [o.ne] using sub_le_comm.mp E.left.thin

lemma Slip.unflip (h : Slip v o.flip j E.flip D m) :
    Slip v o j E D m :=
  ⟨by simpa using h.mem, by simpa using h.hot,
    by simpa using h.tiny⟩

lemma Gate.slip {x : I} (h : Gate v E x D m) :
    Slip v (Plus.ends x) (Plus.old x) E (hang D E.w) (append m 0) := by
  classical
  let := Fintype.ofFinite I
  exact (h.vacant.slip rfl).unflip

lemma Slip.coast (h : Slip v o j E D m) : Coast v o E D m :=
  ⟨h.hot.enlarge (Set.empty_subset _)⟩

end BSD.P4.Short


namespace BSD.P4.Short.Echo

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I]
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {b : Budget α} {o : Ends I}
    {A : Net.Walls α K} {B : Net.Walls α I} {n : α × ℕ → ℕ}
    {E : Edge b.bump.u} {D x : OTb b.bump I} {m : Cost b I}
    {w : α × ℕ → Wrd I} {j : I}
    (e : Echo Φ b A B n)
    (gust : Gust b n E) (hw : Meter b w m)
    (h : Slip (rate₀ b) o j E D m) (eq : x = D-(o.cut E).val)

include gust hw h eq

lemma narrow : e.Spent w m x .nil := by
  subst x
  obtain ⟨k,_,_,hk⟩ := h.tiny
  exact ⟨⟨∅,Chamber.empty Panel.safe_nil,h.hot.sub⟩,
    e.hush_thin hw gust (Chamber.empty Panel.safe_nil) h.hot.sub k id hk⟩

lemma narrow_mark {W P} (g : Wing b o W P)
    {d : Net.Duration b.bump} (small : Small (rate₀ b) d.val) :
    e.Spent w m x (P.cons (iarch j d)) := by
  have hot : Hot (rate₀ b) ({j} ∪ W) x m (P.cons (iarch j d)).cuts := by
    rw [Panel.cuts_cons,iarch_eq,eq]
    exact (g.hot (h.hot.sub.enlarge (Set.empty_subset ({j} : Set I)))).mark (.inl rfl) small
  have c := g.chamber_mark h.mem d
  obtain ⟨k,hk,ne,tiny⟩ := h.tiny
  rw [← eq] at tiny
  exact ⟨⟨_,c,hot⟩,e.hush_thin hw gust c hot k (fun hp => hp.elim ne (g.out hk)) tiny⟩

end BSD.P4.Short.Echo

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I K J : Type} [Finite I] [LinearOrder I] [Preorder J]
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {b : Budget α} {N : Net b}

def Slipway (o : Ends I) (j : I) (E : Edge b.bump.u) (D : N.Weft I) (m : Cost b I) :=
  ∀ i, Slip i.v o j (i.ed E) (D i) (i.profile m)

variable {o : Ends I} {j : I} {E : Edge b.bump.u} {D : N.Weft I} {m : Cost b I}
    {A : Walls α K} {B : Walls α I}

omit [LinearOrder I] in
lemma Slipway.surf (h : Slipway o j E D m) : Surf o E D m :=
  fun _ => (h _).coast

variable {t : Tier N Φ A B} {w : N.Fabric I}
    {s : Audience N} {W : Set I} {L : Stencil s I}

omit [Finite I] [LinearOrder I] in
lemma Pt.down_edge (i : N.Pt) (D : N.Weft I) (o : Ends I) (E : Edge b.bump.u) :
    D.down (o.cut E).val i = D i - (o.cut (i.ed E)).val := by
  rw [← i.pinCut_edge]; rfl

namespace Tier

variable (gust : Gust b t.n E) (hw : Meter b w.word m) (h : Slipway o j E D m)
include gust hw h

lemma tap_edge :
    IsIso (t.tap w D [o.cut E]) :=
  t.last_iso (ps:=[]) (upBy_down D (o.cut E)).cut (secure_one _ _) hw
    (fun i => (t.echo i).narrow (gust.comp i.r) (hw.point i) (h i) (i.down_edge ..))

lemma bare_slip (k : Kite o W L) {d : Duration b.bump} (hd : Small (rate₀ b) d.val) :
    t.Bare w m L (D.down (o.cut E).val) [iarch j d] :=
  fun i a => (t.echo i).narrow_mark (gust.comp i.r) (hw.point i) (h i) (i.down_edge ..)
    (k i a) (d:=i.dur d) (i.amt_small hd)

end Tier

namespace Cruise

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    (c : Cruise C t o E W L w m)
    (hj : j ∈ o.set) (k : w.keys ⊆ {j} ∪ W)

abbrev pier (l : Schedule b.bump J) (D : N.Weft I) :=
  c.ready.window t (c.kite.wingGlass hj k l) D

lemma dock (h : Slipway o j E D m)
    (l : Schedule b.bump J) (tame : l.Tame) :
    ∃ e : c.pier hj k l D ≅ c.deck hj l D, e.hom.wire = t.tap w D [o.cut E] := by
  have r (a) : Ribbon (D.down (o.cut E).val) D [l.cuts j a] [l.cuts j a]
      [l.cuts j a,o.cut E] :=
    (upBy_down D (o.cut E)).cut.perm (.refl _) (.refl _) (.swap ..)
  let f := c.ready.roll t (c.kite.wingGlass hj k l) (c.glass hj l)
    (.sub (List.nil_subset _)) fun a => (r a).last
  have : IsIso f :=
    c.ready.iso_roll t _ _ _ _
      (Tier.tap_edge c.gust c.paid.meter h) fun a =>
      ⟨t.last_iso (r a) (secure_edge hj E _) c.paid.meter
          (Tier.bare_slip c.gust c.paid.meter h (Kite.blank o) (tame a)).spent,
        c.ready.last_strong t (r a) (c.kite.wingGlass hj k l a) _ _ c.paid
          (Tier.bare_slip c.gust c.paid.meter h c.kite (tame a))⟩
  exact ⟨asIso f,rfl⟩

end Cruise
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
