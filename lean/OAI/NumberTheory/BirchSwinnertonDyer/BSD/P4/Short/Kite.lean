module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Bleed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Glass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place

/-!
# Edge windows alongside a spectator

When reading a window we may have to read through one extra marker on
a spectator axis. It will ride along as a stencil; here we check that
windows and marker panels stay safe and warm.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {o : Ends I} {E : Edge b.bump.u}


namespace Ends

lemma safe_triple_y (o : Ends I) {k} (hk : k ∉ o.set)
    (E : Edge b.u) (r s : Cut (Ctrl b.u Pole)) :
    (Panel.ofList (b:=b) [unaryCut o.y r, o.cut E, unaryCut k s]).Safe := by
  simp [set] at hk
  apply Panel.safe_forest Pays.edgeFrame
  refine ⟨[o.y,o.x,k], fun t => if t = o.x then 1 else 0,
    .cons (.mark ⟨r,rfl⟩) (by simp [o.ne.symm,Ne.symm hk.2]) <|
    .cons (.edge o.y (by simp [o.ne.symm]) ⟨⟨_,E.nonneg⟩,E.short,rfl⟩) (by simp [Ne.symm hk.1]) <|
    .cons (.mark ⟨s,rfl⟩) (by simp) .nil⟩

lemma safe_triple {j k} (hj : j ∈ o.set) (hk : k ∉ o.set)
    (E : Edge b.u) (d f) :
    (Panel.ofList (b:=b) [iarch j d, o.cut E, iarch k f]).Safe := by
  rw [iarch_eq,iarch_eq,archMark_eq,archMark_eq]
  revert j
  rw [forall_ends]
  constructor
  · rw [← o.cut_flip E]
    exact o.flip.safe_triple_y (by simpa) E.flip _ _
  · exact o.safe_triple_y hk E _ _

lemma chamber {j} (hj : j ∈ o.set) (E : Edge b.u) (d) :
    Chamber o.set ((o.panel E).cons (iarch j d)) := by
  rw [iarch_eq]
  exact ⟨o.safe_arch hj E d, o.armed hj E d⟩

end Ends


/-- Possibly a spectator marker. -/
inductive Wing (b : Budget α) (o : Ends I) : Set I → Panel b.bump I → Prop where
  | none : Wing b o ∅ .nil
  | mark {k} (hk : k ∉ o.set) {d : Net.Duration b.bump} (h : Small (rate₀ b) d.val) :
      Wing b o {k} (.ofList [iarch k d])


omit [LinearOrder I] in
lemma Hot.suffix [LinearOrder I]
    {V : Set I} {D : OTb b.bump I} {m : Cost b I} {ps qs}
    (h : Hot (rate₀ b) V D m (qs ++ ps)) :
    Hot (rate₀ b) V D m (ps ++ qs) :=
  h.subperm List.perm_append_comm.subperm

namespace Wing

omit [Finite I] [LinearOrder I] in
lemma out [Finite I] [LinearOrder I] {o : Ends I} {W : Set I} {P : Panel b.bump I}
    (g : Wing b o W P) {j} (hj : j ∈ o.set) : j ∉ W := by
  cases g with
  | none => exact id
  | mark hk => exact fun h => hk ((Set.mem_singleton_iff.mp h) ▸ hj)

omit [Finite I] [LinearOrder I] in
lemma flip [Finite I] [LinearOrder I] {o : Ends I} {W : Set I} {P : Panel b.bump I}
    (g : Wing b o W P) : Wing b o.flip W P := by
  cases g
  · exact .none
  · exact .mark (by simpa) ‹_›

variable {W : Set I} {P : Panel b.bump I} (g : Wing b o W P)
include g

lemma chamber : Chamber W P := by
  cases g
  · exact .empty Panel.safe_nil
  · exact .arch ..

lemma chamber_mark {j} (hj : j ∈ o.set) (d) :
    Chamber ({j} ∪ W) (P.cons (iarch j d)) := by
  cases g with
  | none =>
    rw [Set.union_empty]
    exact Chamber.arch ..
  | mark hk =>
    rw [Set.union_comm,Set.singleton_union]
    exact Chamber.arch_pair (by rintro rfl; contradiction) _ _

lemma edge {j} (hj : j ∈ o.set) (E : Edge b.bump.u) (d) :
    Chamber (o.set ∪ W) ((P.cons (o.cut E)).cons (iarch j d)) := by
  have c := o.chamber hj E d
  refine ⟨?_,(c.armed.subset (List.subset_append_left ..)).union
    (g.chamber.armed.subset (fun _ hm => .tail _ (.tail _ hm)))⟩
  cases g with
  | none => exact c.safe
  | mark hk => exact o.safe_triple hj hk E d _

variable {D : OTb b.bump I} {m : Cost b I}

lemma hot {V ps} (h : Hot (rate₀ b) V D m ps) :
    Hot (rate₀ b) (V ∪ W) D m (ps ++ P.cuts) := by
  apply Hot.suffix
  have h' := h.enlarge (Set.subset_union_left (t:=W))
  cases g with
  | none => exact h'
  | mark _ hd =>
    rw [Panel.cuts_ofList,iarch_eq]
    exact h'.mark (.inr rfl) hd

lemma body_mark {j} (hj : j ∈ o.set)
    {d : Net.Duration b.bump} (small : Small (rate₀ b) d.val)
    (r : Room (rate₀ b) {j} D m) :
    Body m D (P.cons (iarch j d)) := by
  refine ⟨_, g.chamber_mark hj d, ?_⟩
  rw [Panel.cuts_cons,iarch_eq]
  exact (g.hot (Hot.nil.mpr r)).mark (.inl rfl) small

lemma body {j} (hj : j ∈ o.set)
    {d : Net.Duration b.bump} (small : Small (rate₀ b) d.val)
    (c : Coast (rate₀ b) o E D m) :
    Body m D ((P.cons (o.cut E)).cons (iarch j d)) := by
  refine ⟨_, g.edge hj E d, ?_⟩
  rw [Panel.cuts_cons,iarch_eq]
  exact (g.hot c.hot).mark (.inl hj) small

end Wing
end BSD.P4.Short

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {N : Net b} {s : Audience N}


def Kite (o : Ends I) (W : Set I) (L : Stencil s I) : Prop :=
  ∀ i a, Wing i.budget o W (L.panel i a)

namespace Kite

omit [Finite I] [LinearOrder I] in
lemma blank [Finite I] [LinearOrder I] {N : Net b} {s : Audience N} (o : Ends I) : Kite o ∅ (.blank s I) :=
  fun _ _ => .none

variable {o : Ends I} {W : Set I} {L : Stencil s I}

omit [Finite I] [LinearOrder I] in
lemma focus [Finite I] [LinearOrder I] {N : Net b} {s : Audience N} {o : Ends I}
    {k} (hk : k ∉ o.set) {X : Focus s} (tidy : X.Tidy) :
    Kite o {k} (X.mark k) :=
  fun i a => .mark hk (tidy i a)

variable (g : Kite o W L) {j : I} (hj : j ∈ o.set) {E : Edge b.bump.u}

include g

lemma flip : Kite o.flip W L := fun i a => (g i a).flip

lemma fits : L.Fits W [] := fun i a => (g i a).chamber

include hj

lemma wing (d : Duration b.bump) :
    L.Fits ({j} ∪ W) [iarch j d] :=
  fun i a => (g i a).chamber_mark hj (i.dur d)

lemma drag (E : Edge b.bump.u) (d) :
    L.Fits (o.set ∪ W) [iarch j d, o.cut E] := by
  intro i a
  change Chamber _ (((L.panel i a).cons (i.pinCut _)).cons (i.pinCut _))
  rw [Pt.pinCut_iarch,Pt.pinCut_edge]
  exact (g i a).edge hj _ _

variable {D : N.Weft I} {m : Cost b I}

lemma body_mark {d : Duration b.bump} (small : Small (rate₀ b) d.val)
    (r : ∀ i, Room i.v {j} (D i) (i.profile m)) (i a) :
    Body (i.profile m) (D i) (L.add [iarch j d] i a) :=
  (g i a).body_mark hj (d:=i.dur d) (i.amt_small small) (r i)

lemma body {d : Duration b.bump} (small : Small (rate₀ b) d.val)
    (c : Surf o E D m) (i a) :
    Body (i.profile m) (D i) (L.add [iarch j d,o.cut E] i a) := by
  change Body _ _ (((L.panel i a).cons (i.pinCut _)).cons (i.pinCut _))
  rw [Pt.pinCut_iarch,Pt.pinCut_edge]
  exact (g i a).body hj (i.amt_small small) (c i)

variable {J : Type} [Preorder J] {V : Set I}

lemma wingGlass (k : V ⊆ {j} ∪ W) (l : Schedule b.bump J) :
    Glass L V [] (l.cuts j) :=
  fun _ => (g.wing hj _).mono k

lemma dragGlass (k : V ⊆ o.set ∪ W) (E : Edge b.bump.u)
    (l : Schedule b.bump J) :
    Glass L V [o.cut E] (l.cuts j) :=
  fun _ => (g.drag hj E _).mono k

end Kite
end BSD.P4.Short.Net

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I K : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {N : Net b} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {A : Walls α K} {B : Walls α I}

omit [Finite I] [LinearOrder I] in
lemma Stencil.blank_add (ps : N.Ps I) (i) :
    (Stencil.blank (fun _ => Unit) I).add ps i () = i.see ps :=
  Panel.ext (List.append_nil _)

lemma secure_blank {W} {ps : N.Ps I}
    (h : (Stencil.blank (fun _ => Unit) I).Fits W ps) :
    N.Secure ps :=
  fun i => Stencil.blank_add ps i ▸ (h i ()).safe

lemma Tier.Bare.spent {t : Tier N Φ A B} {w : N.Fabric I} {D m ps}
    (h : t.Bare w m (Stencil.blank (fun _ => Unit) I) D ps) :
    t.Spent w m D ps :=
  fun i => Stencil.blank_add ps i ▸ (h i ())


lemma secure_edge {o : Ends I} {j} (hj : j ∈ o.set) (E : Edge b.bump.u) (d) :
    N.Secure [iarch j d, o.cut E] :=
  secure_blank ((Kite.blank o).drag hj E d)

end BSD.P4.Short.Net

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I K J : Type} {b : Budget α} [Preorder J] [Finite I] [LinearOrder I]
    {N : Net b} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {A : Walls α K} {B : Walls α I}
    {s : Audience N}
    {M : ModelPlan} {n : ℕ∞}

/-- Setup for window calculations along a short edge. -/
structure Cruise (C : Catalog R M n) (t : Tier N Φ A B)
    (o : Ends I) (E : Edge b.bump.u) (W : Set I) (L : Stencil s I)
    (w : N.Fabric I) (m : Cost b I) : Prop where
  ready : Ready C B w
  kite : Kite o W L
  keys : w.keys ⊆ o.set ∪ W
  paid : PaidFor M w m
  gust : Gust b t.n E

variable {C : Catalog R M n} {t : Tier N Φ A B}
    {o : Ends I} {E : Edge b.bump.u} {W : Set I} {L : Stencil s I}
    {w : N.Fabric I} {m : Cost b I}
    (c : Cruise C t o E W L w m) {j : I}

namespace Cruise

include c

lemma drag (hj : j ∈ o.set) (d) :
    L.Fits w.keys [iarch j d,o.cut E] :=
  (c.kite.drag hj E d).mono c.keys

lemma glass (hj : j ∈ o.set) (l : Schedule b.bump J) :
    Glass L w.keys [o.cut E] (l.cuts j) :=
  c.kite.dragGlass hj c.keys E l

/-- Marker window. -/
abbrev deck (hj : j ∈ o.set) (l : Schedule b.bump J) (D) :=
  c.ready.window t (c.glass hj l) D

lemma fever (hj : j ∈ o.set) {d : Duration b.bump}
    {D} (small : Small (rate₀ b) d.val) (surf : Surf o E D m) :
    c.ready.Fever L D [iarch j d,o.cut E] :=
  fun i a => (c.kite.body hj small surf i a).warm _ (c.paid.point i)

end Cruise

namespace Schedule

def Tame (l : Schedule b.bump J) :=
  ∀ a, Small (rate₀ b) (l a).val

lemma Tame.delay {l : Schedule b.bump J} (h : l.Tame)
    {d : Duration b.bump} (hd : Small (rate₀ b) d.val) : (l.delay d).Tame :=
  fun a => (h a).add hd

lemma tame_through {d : Duration b.bump} (hd : Small (rate₀ b) d.val) :
    (through d).Tame :=
  fun a => hd.le a.val.2 a.2

end Schedule

namespace Cruise

def cap [OrderBot J] (hj : j ∈ o.set)
    {d : Duration b.bump} {l : Schedule b.bump J} {x y : N.Weft I}
    (tame : l.Tame) (bot : l ⊥ = 0)
    (surf : Surf o E x m)
    (shift : UpBy x y (iarch j d)) :
    Window.Tail ⊥ (c.deck hj l x) (c.deck hj (l.delay d) y) :=
  c.ready.capTail t bot _ _ shift (secure_edge hj E d)
    (fun _ => c.fever hj (tame _) surf)

end Cruise
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
