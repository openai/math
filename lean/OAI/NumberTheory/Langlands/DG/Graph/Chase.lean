module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
public import Mathlib.Order.Filter.Basic

/-! # The one-step zigzag lemma -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.Graph
open CategoryTheory Filter

/-!
A companion to `Rep/Span`. The small graph wants all large span generators
on its vertices. We change words using paths, the reverse edges
(`rev`) being unit comparisons. We prove it suffices to solve **one
backward step**, not the whole path:

* Given a forward edge out of a small (single) vertex, followed by a
  reversed edge, we can (after changing source via small span)
  get a forward edge to a **translated** target.
* These solutions are available arbitrarily fresh. Fresh means: for
  a fixed edge, eventually that translation post-whiskers this edge;
  for a fixed reverse, eventually its translation is still a reverse; and
  eventually each small vertex stays represented in the small graph under
  translation.

Then any path between small vertices is in small span, inductively by the
number of reverses. The remaining ingredients are covering on vertices,
the straight-path case, and padding to singles (retract of a finite sum).
-/

variable {C : Type} [Category.{0} C] [Preadditive C] {G H : Graph}

structure Chase (X : G.Rep C) where
  rev : ∀ {i j}, G.edge i j → Prop
  unit {i j} {e : G.edge i j} : rev e → IsIso (X.map e)
  id (i) : ∃ e : G.edge i i, X.map e = 𝟙 _
  comp {i j k} (e : G.edge i j) (f : G.edge j k) :
    ∃ g, X.map g = X.map e ≫ X.map f

namespace Chase

variable {X : G.Rep C} (K : Chase X) (u : Map H G)

def iso {i j} {e : G.edge i j} (h : K.rev e) : X.obj i ≅ X.obj j :=
  @asIso _ _ _ _ _ (K.unit h)

/-- Trail normal form; `n` reverses. -/
inductive Trail : ℕ → {i j : G.Obj} → (X.obj i ⟶ X.obj j) → Prop where
  | edge {i j} (e : G.edge i j) : Trail 0 (X.map e)
  | cons {i b c j} (e : G.edge i b) {f : G.edge c b} (hf : K.rev f)
      {n} {g : X.obj c ⟶ X.obj j} (hg : Trail n g) :
      Trail (n+1) (X.map e ≫ (K.iso hf).inv ≫ g)

/-- Connected by trails that are mutually inverse. -/
def Reach (i j : G.Obj) : Prop :=
  ∃ p : X.obj i ≅ X.obj j, ∃ n k, K.Trail n p.hom ∧ K.Trail k p.inv

variable {A : Type}

structure Move (A : Type) (X : G.Rep C) where
  tail : Filter A
  fresh : tail.NeBot
  «to» : A → ∀ {i j}, (X.obj i ≅ X.obj j) → Prop

def Move.Hits (M : Move A X) (i : G.Obj) (a : A) : Prop :=
  ∃ j, ∃ s : X.obj i ≅ X.obj j, M.to a s

structure Fresh (M : Move A X) : Prop where
  hits (i) : ∀ᶠ a in M.tail, M.Hits i a
  small (z) : ∀ᶠ a in M.tail,
    ∃ y, ∃ s : X.obj (u.obj z) ≅ X.obj (u.obj y),
    M.to a s ∧ (X.pre u).Span s.hom
  edge {i j} (e : G.edge i j) : ∀ᶠ a in M.tail,
    ∀ ⦃i' j'⦄ {s : X.obj i ≅ X.obj i'} {t : X.obj j ≅ X.obj j'},
      M.to a s → M.to a t →
        ∃ e' : G.edge i' j', X.map e' = s.inv ≫ X.map e ≫ t.hom ∧
          (K.rev e → K.rev e')

def Clears {i b c} (e : G.edge (u.obj i) b) {f : G.edge c b} (hf : K.rev f) : Prop :=
  ∃ (A : Type) (M : Move A X), K.Fresh u M ∧ ∀ᶠ a in M.tail,
    ∃ (r : H.Obj) (v : X.obj (u.obj r) ≅ X.obj (u.obj i))
      (d : G.Obj) (s : X.obj c ≅ X.obj d),
      (X.pre u).Span v.hom ∧ M.to a s ∧
      ∃ h : G.edge (u.obj r) d,
        X.map h = v.hom ≫ X.map e ≫ (K.iso hf).inv ≫ s.hom

def Padded (single : H.Obj → Prop) : Prop :=
  ∀ i, ∃ n, ∃ r : Fin n → H.Obj, (∀ k, single (r k)) ∧
    ∃ (e : ∀ k, H.edge (r k) i) (p : ∀ k,
        (X.pre u).obj i ⟶ (X.pre u).obj (r k)),
      (∀ k, (X.pre u).Span (p k)) ∧
      ∑ k, p k ≫ (X.pre u).map (e k) = 𝟙 _

structure Kit (single : H.Obj → Prop) : Prop where
  cover (i) : ∃ j, K.Reach (u.obj j) i
  pads : Padded (X := X) u single
  straight {i j} (h : single i) (e : G.edge (u.obj i) (u.obj j)) :
    (X.pre u).Span (X.map e)
  clears {i b c} (h : single i) (e) {f : G.edge c b} (hf : K.rev f) :
    K.Clears u (i := i) e hf


omit [Preadditive C] in
theorem trail_id (i) : K.Trail 0 (𝟙 (X.obj i)) := by
  obtain ⟨e,h⟩ := K.id i
  rw [← h]
  exact .edge _

variable {K u} {i j k : G.Obj}

namespace Trail

variable {n m : ℕ} {x : X.obj i ⟶ X.obj j}

theorem span (h : K.Trail n x) : X.Span x := by
  induction h with
  | edge e => exact .edge e
  | cons e hf _ ih => exact .comp (.edge e) (.comp (.inv (K.iso hf) (.edge _)) ih)

omit [Preadditive C]
theorem pre (h : K.Trail n x) (p : G.edge k i) :
    K.Trail n (X.map p ≫ x) := by
  cases h with
  | edge e =>
    obtain ⟨f,s⟩ := K.comp p e
    rw [← s]
    exact .edge _
  | cons e hf h =>
    obtain ⟨f,s⟩ := K.comp p e
    rw [← Category.assoc, ← s]
    exact .cons _ hf h

theorem comp (h : K.Trail n x) {y : X.obj j ⟶ X.obj k}
    (h' : K.Trail m y) : K.Trail (m+n) (x ≫ y) := by
  induction h with
  | edge e => exact h'.pre e
  | cons e hf _ ih =>
    rw [Category.assoc, Category.assoc]
    exact .cons e hf (ih h')

end Trail

namespace Reach
omit [Preadditive C]

theorem refl (K : Chase X) (i) : K.Reach i i :=
  ⟨Iso.refl _, _, _, K.trail_id i, K.trail_id i⟩

theorem symm (h : K.Reach i j) : K.Reach j i := by
  obtain ⟨p,_,_,x,y⟩ := h
  exact ⟨p.symm,_,_,y,x⟩

theorem trans (h : K.Reach i j) (h' : K.Reach j k) : K.Reach i k := by
  obtain ⟨p,_,_,x,y⟩ := h
  obtain ⟨q,_,_,x',y'⟩ := h'
  exact ⟨p ≪≫ q,_,_,x.comp x',y'.comp y⟩

theorem edge {e : G.edge i j} (h : K.rev e) : K.Reach i j := by
  obtain ⟨f,hf⟩ := K.id j
  refine ⟨K.iso h,0,1,.edge e,?_⟩
  simpa [hf] using Trail.cons f h (K.trail_id i)

end Reach

theorem Fresh.trail {M : Move A X} (fr : K.Fresh u M)
    {x : X.obj i ⟶ X.obj j} {n}
    (h : K.Trail n x) : ∀ᶠ a in M.tail,
      ∀ ⦃i' j'⦄ {s : X.obj i ≅ X.obj i'} {t : X.obj j ≅ X.obj j'},
      M.to a s → M.to a t → K.Trail n (s.inv ≫ x ≫ t.hom) := by
  induction h with
  | edge e =>
    filter_upwards [fr.edge e] with a he
    intro _ _ _ _ h h'
    obtain ⟨_,eq,_⟩ := he h h'
    rw [← eq]
    exact .edge _
  | @cons i b c j e f hf n g _ ih =>
    filter_upwards [fr.edge e, fr.edge f, ih, fr.hits b, fr.hits c]
      with a h1 h2 h3 hb hc
    intro _ _ _ _ h h'
    obtain ⟨_,p,hp⟩ := hb
    obtain ⟨_,q,hq⟩ := hc
    obtain ⟨e',eq,_⟩ := h1 h hp
    obtain ⟨f',eq',hr⟩ := h2 hq hp
    have eq'' : K.iso (hr hf) = q.symm ≪≫ K.iso hf ≪≫ p := Iso.ext eq'
    simpa [eq,eq''] using Trail.cons e' (hr hf) (h3 hq h')

namespace Kit

variable {single : H.Obj → Prop} (kt : K.Kit u single)
include kt

def Seen (X : G.Rep C) (K : Chase X) (u : Map H G) (n : ℕ) : Prop :=
  ∀ ⦃i j⦄ {x : X.obj (u.obj i) ⟶ X.obj (u.obj j)},
    K.Trail n x → (X.pre u).Span x

theorem of_pads {n} (hs : ∀ ⦃i j⦄, single i →
    ∀ {x : X.obj (u.obj i) ⟶ X.obj (u.obj j)},
    K.Trail n x → (X.pre u).Span x) : Seen X K u n := by
  intro i j x h
  obtain ⟨n',r,hr,e,p,hp,eq⟩ := kt.pads i
  have hg : (X.pre u).Span (∑ l, (p l ≫ (X.pre u).map (e l)) ≫ x) := by
    apply Rep.Span.sum
    intro l
    rw [Category.assoc]
    exact (hp l).comp (hs (hr l) (h.pre (u.map (e l))))
  rw [← Preadditive.sum_comp, eq, Category.id_comp] at hg
  exact hg

theorem seen (n) : Seen X K u n := by
  induction n with
  | zero =>
    apply kt.of_pads
    intro i j hi x h
    cases h with
    | edge e => exact kt.straight hi e
  | succ n ih =>
    apply kt.of_pads
    intro i j hi x h
    cases h with
    | @cons _ b c _ e f hf _ g hg =>
      obtain ⟨_,M,fr,w⟩ := kt.clears hi e hf
      have := M.fresh
      obtain ⟨_, hw,tail,q⟩ := (w.and ((fr.trail hg).and (fr.small j))).exists
      obtain ⟨_,v,_,s,hv,hs,g',eq⟩ := hw
      obtain ⟨_,t,ht,tt⟩ := q
      have r := ih ((tail hs ht).pre g')
      simpa [eq] using (hv.inv _).comp (r.comp (tt.inv _))

theorem resolves : X.Resolves u := by
  choose r p n m hn hm using kt.cover
  apply X.resolves_of u r p
  · exact fun i => (hn i).span
  · exact fun i => kt.seen _ (hn _)
  · intro i j e
    exact kt.seen _ ((hn i).comp ((hm j).pre e))

end Kit
end Chase
end OAI.NumberTheory.Langlands.DG.Graph
