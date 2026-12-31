module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span

/-!
# Resolving via finite diagrams

Consider a graph represented in a preadditive category, and a full subgraph
of "old" vertices. We give a sufficient condition for the old graph to
resolve (`Graph.Rep.Resolves`, about fractional additive spans).

Condition: every finite diagram in the graph can be transported to an old
one, using as legs of the transport edges which become isomorphisms in the
representation. (Squares need only commute in the representation.)

Proof idea: use this first on points to give choices of old representatives.
Use it on *forks* of edges to compare choices. Thus edges transport to the
old span for the *fixed* choices of representatives, as desired for
`resolves_of`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Graph.Rep

open CategoryTheory

variable {G H : Graph} {C : Type*} [Category* C]
    (X : G.Rep C) (u : Map H G) {i j : G.Obj}

namespace FiniteTransport

/-- Chosen representative in the old graph, via an edge mapping to an iso. -/
structure Pad (i : G.Obj) where
  old : H.Obj
  via : G.edge i (u.obj old)
  isIso : IsIso (X.map via)

variable {X u}

def Pad.iso (p : Pad X u i) : X.obj i ≅ X.obj (u.obj p.old) :=
  have := p.isIso
  asIso (X.map p.via)

variable [Preadditive C]

abbrev Moves (p : Pad X u i) (q : Pad X u j) (f : G.edge i j) : Prop :=
  (X.pre u).Span (p.iso.inv ≫ X.map f ≫ q.iso.hom)

structure Supply (X : G.Rep C) (u : Map H G) : Prop where
  kept (i : H.Obj) (p : Pad X u (u.obj i)) : (X.pre u).Span p.iso.hom
  point (i : G.Obj) : Nonempty (Pad X u i)
  fork {i j k : G.Obj} (f : G.edge i j) (g : G.edge i k) :
    ∃ p q r, Moves (X := X) (u := u) p q f ∧ Moves p r g

namespace Supply

variable (s : Supply X u)
include s

/-- If in moving the representative edge of `p` we used a different
representative `a` at its source, we can now compare `a` to `p`. -/
lemma leg {p a : Pad X u i} {b : Pad X u (u.obj p.old)}
    (m : Moves a b p.via) : (X.pre u).Span (a.iso.inv ≫ p.iso.hom) := by
  have t := Span.comp m (.inv (X := X.pre u) b.iso (s.kept _ b))
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id] at t
  exact t

lemma compare (p q : Pad X u i) : (X.pre u).Span (p.iso.inv ≫ q.iso.hom) := by
  obtain ⟨a, b, c, f, g⟩ := s.fork p.via q.via
  -- Both p and q now compare with a
  have t := (Span.inv (X := X.pre u) (a.iso.symm ≪≫ p.iso) (s.leg f)).comp (s.leg g)
  simpa only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc] using t

lemma moves (p : Pad X u i) (q : Pad X u j) (f : G.edge i j) : Moves p q f := by
  obtain ⟨a, b, _, h, _⟩ := s.fork f f
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
    (s.compare p a).comp (Span.comp h (s.compare b q))

theorem resolves : X.Resolves u := by
  let p (i) := (s.point i).some
  exact X.resolves_of u (fun i => (p i).old) (fun i => (p i).iso.symm)
    (fun i => .inv (p i).iso (.edge (p i).via))
    (fun i => .inv _ (s.kept i _))
    (fun f => s.moves _ _ f)

end Supply

lemma moves (p : Pad X u i) (q : Pad X u j) (f : G.edge i j)
    (sq : ∃ g : H.edge p.old q.old, X.map f ≫ q.iso.hom = p.iso.hom ≫ X.map (u.map g)) :
    Moves p q f := by
  obtain ⟨g, e⟩ := sq
  unfold Moves
  rw [e, Iso.inv_hom_id_assoc]
  exact Span.edge (X := X.pre u) g

end FiniteTransport

open FiniteTransport

variable [Preadditive C]

public theorem resolves_of_finite_transport
    (full : ∀ {i j : H.Obj}, Function.Surjective (u.map (i := i) (j := j)))
    (move : ∀ (J E : Type) [Finite J] [Finite E]
      (v : J → G.Obj) (s t : E → J) (f : ∀ e, G.edge (v (s e)) (v (t e))),
      ∃ (w : J → H.Obj) (d : ∀ j, G.edge (v j) (u.obj (w j))),
        (∀ j, IsIso (X.map (d j))) ∧
        ∀ e, ∃ g : H.edge (w (s e)) (w (t e)),
          X.map (f e) ≫ X.map (d (t e)) = X.map (d (s e)) ≫ X.map (u.map g)) :
    X.Resolves u := by
  apply Supply.resolves
  constructor
  · intro i p
    obtain ⟨g, e⟩ := full p.via
    change (X.pre u).Span (X.map p.via)
    rw [← e]
    exact Span.edge (X := X.pre u) g
  · intro i
    obtain ⟨w, d, h, _⟩ := move Unit Empty (fun _ => i) Empty.elim Empty.elim (fun e => nomatch e)
    exact ⟨⟨w (), d (), h ()⟩⟩
  · intro i j k f g
    let v : Option Bool → G.Obj
      | none => i
      | some false => j
      | some true => k
    let edges : ∀ b : Bool, G.edge (v none) (v (some b))
      | false => f
      | true => g
    obtain ⟨w, d, h, sq⟩ := move _ _ v (fun _ => none) some edges
    let p (b) : Pad X u (v b) := ⟨w b, d b, h b⟩
    exact ⟨p none, p (some false), p (some true),
      moves _ _ _ (sq false), moves _ _ _ (sq true)⟩

/-- If a composite resolves, to get resolution through the intermediate
graph it suffices to check coverage there. -/
public theorem Resolves.intermediate {J : Graph} {v : Map J H}
    {X : G.Rep C} {u : Map H G} (h : X.Resolves (v.comp u))
    (covers : ∀ i, ∃ j, ∃ p : (X.pre u).obj i ≅ (X.pre u).obj (v.obj j),
      (X.pre u).Span p.hom) :
    X.Resolves u := by
  constructor
  · intro i
    obtain ⟨j, p, r⟩ := h.cover i
    exact ⟨v.obj j, p, r⟩
  · intro i j f r
    obtain ⟨a, p, g⟩ := covers i
    obtain ⟨b, q, k⟩ := covers j
    have t : ((X.pre u).pre v).Span (p.inv ≫ f ≫ q.hom) :=
      h.full (i := a) (j := b) (((Span.inv p g).of_pre u).comp (r.comp (k.of_pre u)))
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
      g.comp ((t.of_pre v).comp (Span.inv q k))

end OAI.NumberTheory.Langlands.DG.Graph.Rep
