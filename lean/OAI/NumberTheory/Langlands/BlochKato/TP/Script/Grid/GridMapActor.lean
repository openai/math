module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridView
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridPlays

/-!
# Actors by functors

Pushforward by exact functors (`Grid.mapActor`).
Restriction through a view by a fully faithful functor (`View.pullHom`).
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
noncomputable section

open scoped Ac

variable {C D : Ac.{0}} [Abel C] [Abel D]
  {P Q : Type} [Nonempty P] [SemilatticeSup P] [Nonempty Q] [SemilatticeSup Q]
  (g : Grid C P) (F : AF C D) (e : F.Exact)

private def mapScore : Score g.Actor (g.map F e) where
  edge a p q t := ∃ f : Mor (g.obj p) (g.obj q), a.Plays f ∧ F.map f = t
  total a p := by
    obtain ⟨q,h⟩ := a.exists_sends p
    exact ⟨q,_,_,h.plays,rfl⟩
  unique := by
    rintro _ _ _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
    rw [h.unique k]
  inc h := ⟨_,.inc h,rfl⟩
  add := by
    rintro _ _ _ _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
    exact ⟨_,h.add k,F.map_add ..⟩
  mul := by
    rintro _ _ _ _ _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
    exact ⟨_,h.mul k,F.map_seq ..⟩

def mapActor : g.Actor →+* (g.map F e).Actor :=
  (mapScore g F e).play

variable {g}

theorem Actor.Plays.mapActor {a : g.Actor} {p q} {f : Mor (g.obj p) (g.obj q)}
    (h : a.Plays f) :
    (g.mapActor F e a).Plays (p := p) (q := q) (F.map f) :=
  (mapScore g F e).plays ⟨_,h,rfl⟩

theorem Actor.Sends.mapActor {a : g.Actor} {p q} (h : a.Sends p q) :
    (g.mapActor F e a).Sends p q :=
  (h.plays.mapActor F e).sends

namespace View

variable {F} {g' : Grid D Q} {j : P → Q} (v : g.View g' j F)

/-- Actor seen by an actor of the viewed grid, on cells. -/
@[expose] def Seen (a : g.Actor) (b : g'.Actor) : Prop :=
  ∀ p, ∃ q f t, F.Carries (v.frame p) (v.frame q) f t ∧ a.Plays f ∧ b.Plays t

variable {v} {a x : g.Actor} {b y : g'.Actor}

theorem Seen.mul (h : v.Seen a b) (k : v.Seen x y) :
    v.Seen (a*x) (b*y) := by
  intro p
  obtain ⟨q,_,_,u,h₁,h₂⟩ := k p
  obtain ⟨r,_,_,w,k₁,k₂⟩ := h q
  exact ⟨r,_,_,u.seq w,k₁.mul h₁,k₂.mul h₂⟩

theorem Seen.unique (h : v.Seen a b) (k : v.Seen x b) (hf : F.Faithful) :
    a = x := by
  apply Actor.ext_plays
  intro p
  obtain ⟨q,_,_,u,h₁,h₂⟩ := h p
  obtain ⟨r,_,_,w,k₁,k₂⟩ := k p
  have u' := u.seq (v.natural (le_sup_left (b := r)))
  have w' := w.seq (v.natural (le_sup_right (a := q)))
  have eq := (u'.eq_iff w' hf).mp ((h₂.widen _).unique (k₂.widen _))
  exact ⟨q ⊔ r, _, h₁.widen le_sup_left, eq.symm ▸ k₁.widen le_sup_right⟩

theorem Seen.commute (h : v.Seen a b) (k : v.Seen x y) (hf : F.Faithful)
    (c : Commute b y) : Commute a x :=
  (h.mul k).unique (c.eq.symm ▸ k.mul h) hf

variable (v) (fl : F.Full) (hf : F.Faithful)

include fl in
private theorem back {p q} (t : Mor (g'.obj (j p)) (g'.obj (j q))) :
    ∃ f, F.Carries (v.frame p) (v.frame q) f t := by
  obtain ⟨f,h⟩ := fl ((v.frame p).hom ≫ₐ t ≫ₐ (v.frame q).inv)
  exact ⟨f, by simp [AF.Carries, h]⟩

variable {R : Type*} [Semiring R] (b : R →+* g'.Actor)
  (k : ∀ a p, ∃ q, (b a).Sends (j p) (j q))

private def pullScore : Score R g where
  edge a p q f := ∃ t, F.Carries (v.frame p) (v.frame q) f t ∧ (b a).Plays t
  total a p := by
    obtain ⟨q,h⟩ := k a p
    obtain ⟨f,u⟩ := back v fl h.mor
    exact ⟨q,f,_,u,h.plays⟩
  unique := by
    rintro _ _ _ _ _ ⟨_,u,h⟩ ⟨_,w,z⟩
    exact (u.eq_iff w hf).mp (h.unique z)
  inc h := ⟨_,v.natural h,by rw [map_one]; exact .inc _⟩
  add := by
    rintro _ _ _ _ _ _ ⟨_,u,h⟩ ⟨_,w,z⟩
    exact ⟨_,u.add w,by rw [map_add]; exact h.add z⟩
  mul := by
    rintro _ _ _ _ _ _ _ ⟨_,u,h⟩ ⟨_,w,z⟩
    exact ⟨_,w.seq u,by rw [map_mul]; exact h.mul z⟩

/-- Pull back any action sending each viewed cell into a viewed cell. -/
def pullHom : R →+* g.Actor :=
  (pullScore v fl hf b k).play

theorem seen_pullHom (a) : v.Seen (v.pullHom fl hf b k a) (b a) := by
  intro p
  obtain ⟨q,h⟩ := k a p
  obtain ⟨f,u⟩ := back v fl h.mor
  exact ⟨q,f,_,u,(pullScore v fl hf b k).plays ⟨_,u,h.plays⟩,h.plays⟩

theorem pullHom_sends {a p q} (h : (b a).Sends (j p) (j q)) :
    (v.pullHom fl hf b k a).Sends p q := by
  obtain ⟨f,u⟩ := back v fl h.mor
  exact ((pullScore v fl hf b k).plays ⟨_,u,h.plays⟩).sends

end View

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
