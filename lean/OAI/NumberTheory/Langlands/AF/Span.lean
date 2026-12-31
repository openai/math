module

public import OAI.NumberTheory.Langlands.BiAF
public import OAI.NumberTheory.Langlands.AF.SubquotDense
import OAI.NumberTheory.Langlands.AFExact

/-!
# Transferring identities through subquotients

Transfer identities like the pentagon through subquotient-dense functors,
given biexact operations compatible with the functors.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.AF

variable {A B C A' B' C' : Ac} [Abel A'] [Abel B'] [Abel C']
  {i : AF A A'} {j : AF B B'} {k : AF C C'}

/-- Subquotient of a generator. -/
structure Span (i : AF A A') (x : A) (x' : A') where
  src : A'
  incl : Mor src (i x)
  proj : Mor src x'
  monic : incl.Monic
  epic : proj.Epic

theorem SubquotDense.span (h : i.SubquotDense) (x' : A') :
    ∃ x, Nonempty (i.Span x x') := by
  obtain ⟨x, w, f, g, hf, hg⟩ := h x'
  exact ⟨x, ⟨w, f, g, hf, hg⟩⟩

namespace Span

variable {x y z : A} {x' y' z' : A'}

/-- A morphism of spans. -/
def Rel (p : i.Span x x') (q : i.Span y y') (f : Mor x y) (f' : Mor x' y') : Prop :=
  ∃ g : Mor p.src q.src,
    g ≫ₐ q.incl = p.incl ≫ₐ i.map f ∧
    g ≫ₐ q.proj = p.proj ≫ₐ f'

theorem relAid (p : i.Span x x') : p.Rel p (aid _) (aid _) :=
  ⟨aid _, by simp, by simp⟩

variable {p : i.Span x x'} {q : i.Span y y'} {r : i.Span z z'}
  {f : Mor x y} {f' : Mor x' y'}

theorem Rel.seq (a : p.Rel q f f') {g g'} (b : q.Rel r g g') :
    p.Rel r (f ≫ₐ g) (f' ≫ₐ g') := by
  obtain ⟨s, hs, hs'⟩ := a
  obtain ⟨t, ht, ht'⟩ := b
  exact ⟨s ≫ₐ t,
    by rw [Mor.seq_assoc, ht, ← Mor.seq_assoc, hs, Mor.seq_assoc, i.map_seq],
    by rw [Mor.seq_assoc, ht', ← Mor.seq_assoc, hs', Mor.seq_assoc]⟩

theorem Rel.transfer (a : p.Rel q f f') {g g'} (b : p.Rel q g g') (e : f = g) :
    f' = g' := by
  obtain ⟨s, hs, hs'⟩ := a
  obtain ⟨t, ht, ht'⟩ := b
  have : s = t := q.monic.cancel.mp (by rw [hs, ht, e])
  exact p.epic.cancel.mp (by rw [← hs', ← ht', this])

end Span

/-- A compatible pair of operations. -/
structure BiLink (i : AF A A') (j : AF B B') (k : AF C C') (F : BiAF A B C) (F' : BiAF A' B' C') where
  app : ∀ x y, IsoA (F' (i x) (j y)) (k (F x y))
  natural : ∀ {x y u v} (f : Mor x y) (g : Mor u v),
    F'.map (i.map f) (j.map g) ≫ₐ (app _ _).hom =
      (app _ _).hom ≫ₐ k.map (F.map f g)
  exact_left : ∀ x', (F'.left x').Exact
  exact_right : ∀ y', (F'.right y').Exact

namespace BiLink

variable {F : BiAF A B C} {F' : BiAF A' B' C'} (w : BiLink i j k F F')
  {x y : A} {u v : B} {x' y' : A'} {u' v' : B'}

omit [Abel A'] [Abel B'] [Abel C'] in
theorem splitMap (F' : BiAF A' B' C') (f : Mor x' y') (g : Mor u' v') :
    F'.map f g = (F'.right u').map f ≫ₐ (F'.left y').map g := by
  change _ = F'.map f (aid u') ≫ₐ F'.map (aid y') g
  rw [← F'.map_seq, Mor.seq_aid, Mor.aid_seq]

@[instance_reducible] def span (p : i.Span x x') (q : j.Span u u') :
    k.Span (F x u) (F' x' u') where
  src := F' p.src q.src
  incl := F'.map p.incl q.incl ≫ₐ (w.app _ _).hom
  proj := F'.map p.proj q.proj
  monic := by
    rw [splitMap]
    exact (((w.exact_right _).map_monic p.monic).seq ((w.exact_left _).map_monic q.monic)).seq
      (w.app _ _).hom_monic
  epic := by
    rw [splitMap]
    exact ((w.exact_right _).map_epic p.epic).seq ((w.exact_left _).map_epic q.epic)

theorem rel {p : i.Span x x'} {q : i.Span y y'} {r : j.Span u u'} {s : j.Span v v'}
    {f f' g g'} (a : p.Rel q f f') (b : r.Rel s g g') :
    (w.span p r).Rel (w.span q s) (F.map f g) (F'.map f' g') := by
  obtain ⟨m, hm, hm'⟩ := a
  obtain ⟨n, hn, hn'⟩ := b
  refine ⟨F'.map m n, ?_, ?_⟩
  · dsimp only [span]
    rw [← Mor.seq_assoc, ← F'.map_seq, hm, hn, F'.map_seq, Mor.seq_assoc, w.natural,
      Mor.seq_assoc]
  · dsimp only [span]
    rw [← F'.map_seq, hm', hn', F'.map_seq]

@[instance_reducible] def flip : BiLink j i k F.flip F'.flip where
  app _ _ := w.app _ _
  natural _ _ := w.natural ..
  exact_left := w.exact_right
  exact_right := w.exact_left

end BiLink

@[instance_reducible] def ofIsoSpan {x : A} {x' : A'} (u : IsoA x' (i x)) : i.Span x x' where
  src := x'
  incl := u.hom
  proj := aid x'
  monic := by exact u.hom_monic
  epic := by exact (IsoA.refl _).hom_epic

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.AF.BiLink

variable {A B A' B' : Ac} [Abel A'] [Abel B'] {i : AF A A'} {j : AF B B'}
  {F : BiAF A B A} {G : BiAF B B B} {F' : BiAF A' B' A'} {G' : BiAF B' B' B'}
  (w : BiLink i j i F F') (t : BiLink j j j G G')

/-- Data and naturality of an associator. -/
structure Assoc (F : BiAF A B A) (G : BiAF B B B) where
  app : ∀ x y z, IsoA (F (F x y) z) (F x (G y z))
  natural : ∀ {x x' y y' z z'} (f : Mor x x') (g : Mor y y') (h : Mor z z'),
    F.map (F.map f g) h ≫ₐ (app _ _ _).hom =
      (app _ _ _).hom ≫ₐ F.map f (G.map g h)

def Compatible (a : Assoc F G) (a' : Assoc F' G') : Prop :=
  ∀ x y z,
    F'.map (w.app x y).hom (aid (j z)) ≫ₐ (w.app _ _).hom ≫ₐ i.map (a.app x y z).hom =
      (a'.app (i x) (j y) (j z)).hom ≫ₐ F'.map (aid _) (t.app y z).hom ≫ₐ (w.app _ _).hom

variable {w t} {a : Assoc F G} {a' : Assoc F' G'}


theorem Compatible.rel (h : w.Compatible t a a')
    {x y z x' y' z'} (p : i.Span x x') (q : j.Span y y') (r : j.Span z z') :
    (w.span (w.span p q) r).Rel (w.span p (t.span q r))
      (a.app x y z).hom (a'.app x' y' z').hom := by
  refine ⟨(a'.app p.src q.src r.src).hom, ?_, (a'.natural p.proj q.proj r.proj).symm⟩
  dsimp only [span]
  have e₁ := F'.map_seq (F'.map p.incl q.incl) (w.app _ _).hom r.incl (aid _)
  have e₂ := F'.map_seq p.incl (aid _) (G'.map q.incl r.incl) (t.app _ _).hom
  rw [Mor.seq_aid] at e₁ e₂
  rw [e₁, e₂]
  simp only [Mor.seq_assoc, h x y z]
  rw [← Mor.seq_assoc, ← a'.natural, Mor.seq_assoc]

def Assoc.Pentagon (a : Assoc F G) (g : Assoc G G) : Prop :=
  ∀ x y z u,
    F.map (a.app x y z).hom (aid u) ≫ₐ (a.app x (G y z) u).hom ≫ₐ
      F.map (aid x) (g.app y z u).hom =
    (a.app (F x y) z u).hom ≫ₐ (a.app x y (G z u)).hom

theorem Compatible.pentagon {g : Assoc G G} {g' : Assoc G' G'}
    (h : w.Compatible t a a') (hg : t.Compatible t g g')
    (hi : i.SubquotDense) (hj : j.SubquotDense)
    (hp : a.Pentagon g) : a'.Pentagon g' := by
  intro x y z u
  obtain ⟨_, ⟨p⟩⟩ := hi.span x
  obtain ⟨_, ⟨q⟩⟩ := hj.span y
  obtain ⟨_, ⟨r⟩⟩ := hj.span z
  obtain ⟨_, ⟨s⟩⟩ := hj.span u
  exact ((w.rel (h.rel p q r) s.relAid).seq
    ((h.rel p _ s).seq (w.rel p.relAid (hg.rel q r s)))).transfer
    ((h.rel _ r s).seq (h.rel p q _)) (hp ..)

end OAI.NumberTheory.Langlands.AF.BiLink

namespace OAI.NumberTheory.Langlands.AF.BiLink

variable {A B A' B' : Ac} [Abel A'] [Abel B'] {i : AF A A'} {j : AF B B'}
  {F : BiAF A B A} {G : BiAF B B B} {F' : BiAF A' B' A'} {G' : BiAF B' B' B'}
  (w : BiLink i j i F F') (t : BiLink j j j G G')
  {e : B} {e' : B'}

/-- Compatibility of right unitors. For left unitor use flipped operation. -/
def Unit (u : IsoA e' (j e))
    (r : AI (F.right e) (id A)) (r' : AI (F'.right e') (id A')) : Prop :=
  ∀ x, F'.map (aid (i x)) u.hom ≫ₐ (w.app _ _).hom ≫ₐ i.map (r.app x).hom =
    (r'.app (i x)).hom

variable {w t} {u : IsoA e' (j e)} {a : Assoc F G} {a' : Assoc F' G'}
  {r : AI (F.right e) (id A)} {r' : AI (F'.right e') (id A')}

theorem Unit.rel (h : w.Unit u r r') {x x'} (p : i.Span x x') :
    (w.span p (ofIsoSpan u)).Rel p (r.app x).hom (r'.app x').hom := by
  refine ⟨(r'.app p.src).hom, ?_, (r'.natural p.proj).symm⟩
  dsimp only [span, ofIsoSpan]
  have k := F'.map_seq p.incl (aid _) (aid _) u.hom
  rw [Mor.seq_aid, Mor.aid_seq] at k
  rw [k]
  simp only [Mor.seq_assoc, h x]
  exact (r'.natural p.incl).symm

def Assoc.Triangle (a : Assoc F G)
    (r : AI (F.right e) (id A)) (l : AI (G.left e) (id B)) : Prop :=
  ∀ x y, (a.app x e y).hom ≫ₐ F.map (aid x) (l.app y).hom = F.map (r.app x).hom (aid y)

theorem Compatible.triangle {l : AI (G.left e) (id B)} {l' : AI (G'.left e') (id B')}
    (h : w.Compatible t a a') (hr : w.Unit u r r') (hl : t.flip.Unit u l l')
    (hi : i.SubquotDense) (hj : j.SubquotDense)
    (ht : a.Triangle r l) : a'.Triangle r' l' := by
  intro x y
  obtain ⟨_, ⟨p⟩⟩ := hi.span x
  obtain ⟨_, ⟨q⟩⟩ := hj.span y
  exact ((h.rel p (ofIsoSpan u) q).seq (w.rel p.relAid (hl.rel q))).transfer
    (w.rel (hr.rel p) q.relAid) (ht ..)

end OAI.NumberTheory.Langlands.AF.BiLink
