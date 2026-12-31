module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Strict

/-!
# Prescriptions on overlaps
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


section

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
  {N : Submodule R M} {a b d : M}

lemma sub_flip (h : a - b ∈ N) : b - a ∈ N := by simpa using N.neg_mem h

lemma sub_chain (h : a - b ∈ N) (k : b - d ∈ N) : a - d ∈ N := by
  simpa using N.add_mem h k

lemma sub_end (h : a - b ∈ N) (k : b ∈ N) : a ∈ N := by simpa using N.add_mem h k

end

variable {E : Point} {X : Sys E.R Area} {D : Deck} {c : Run X D}
  {I J : Finset ℕ} {A B C : Pack D} {t : Times} {T : Tag D} {S : Stage D c.toll}

abbrev Verse (X : Sys E.R Area) (D : Deck) (I) := Pack D → ambient X I

/-- u agrees with the overlap prescription from earlier coordinates of x. -/
def Echo (S : Stage D c.toll) (x : Verse X D I) (A : Pack D) (u : ambient X I) : Prop :=
  ∀ B, B < A → u - x B ∈ zeroOn X I (S.spot I A (.cut B))

def Talk (S : Stage D c.toll) (x : Verse X D I) : Prop :=
  ∀ A, Echo S x A (x A)

variable {x y : Verse X D I} {u v : ambient X I}

namespace Echo

lemma congr (h : Echo S x A u) (e : ∀ B, B < A → x B = y B) : Echo S y A u :=
  fun B lt => e B lt ▸ h B lt

lemma zero : Echo S (0 : Verse X D I) A 0 :=
  fun _ _ => by simp

lemma add (h : Echo S x A u) (k : Echo S y A v) :
    Echo S (x+y) A (u+v) := by
  intro B lt
  rw [Pi.add_apply,add_sub_add_comm]
  exact Submodule.add_mem _ (h B lt) (k B lt)

lemma sub (h : Echo S x A u) (k : Echo S y A v) :
    Echo S (x-y) A (u-v) := by
  intro B lt
  rw [Pi.sub_apply,sub_sub_sub_comm]
  exact Submodule.sub_mem _ (h B lt) (k B lt)

lemma smul (h : Echo S x A u) (r : E.R) :
    Echo S (r • x) A (r • u) := by
  intro B lt
  rw [Pi.smul_apply,← smul_sub]
  exact Submodule.smul_mem _ _ (h B lt)

lemma earlier {S' : Stage D c.toll} (h : Echo S x A u)
    (le : S'.seat A ≤ S.seat A) : Echo S' x A u :=
  fun _ lt => zeroOn_down (Seat.bed_mono le) (h _ lt)

/-- Echoes are unique modulo the full kernel on the wall. -/
lemma iff (h : Echo S x A u) :
    Echo S x A v ↔ v - u ∈ zeroOn X I (S.spot I A .wall) := by
  refine ⟨fun k => c.vanish_glue (Seat.bed_cover _ _ _) (fun B => ?_),
    fun k B lt => sub_chain (zeroOn_down Seat.bed_wall k) (h B lt)⟩
  apply zeroOn_down inf_le_right
  exact c.vanish_here fun t i =>
    local_hush (sub_chain (k B i.trigger.1) (sub_flip (h B i.trigger.1)))

end Echo

/-- An earlier state high enough for comparison as a trigger. -/
structure Witness (S : Stage D c.toll) (I : Finset ℕ) (t : Times) (A B : Pack D) : Prop where
  score : B.Score I t (S.seat A).d.trig
  ltq : B.q < A.q
  drop : D.δ / 2 ≤ B.refTime t - A.refTime t

namespace Witness

lemma lt (h : Witness S I t A B) : B < A := Pack.lt_of_q h.ltq

lemma possible (h : Witness S I t A B) : B.Possible I t :=
  h.score.weaken (S.seat A).d.trig_lb

lemma restrict (h : Witness S J t A B) (bi : B.U ⊆ I) (ij : I ⊆ J) :
    Witness S I t A B :=
  ⟨h.score.restrict bi ij,h.ltq,h.drop⟩

lemma flight (h : Witness S I t A B) : Flight S I t B A :=
  ⟨h.score.weaken (S.link A B).low,h.drop⟩

end Witness

lemma Here.has (h : Here I t (S.spot I A (.cut B))) :
    Witness S I t A B := by
  have g := h.trigger.2
  have p := g.weaken (S.seat A).d.trig_lb
  refine ⟨g,h.possible.strict p h.trigger.1,?_⟩
  linarith [h.possible.drop p h.trigger.1,D.δ_pos]

/-- Full compatibility below A. -/
def Before (S : Stage D c.toll) (x : Verse X D I) (A : Pack D) :=
  ∀ B, B < A → Echo S x B (x B)

lemma Talk.before (h : Talk S x) : Before S x A :=
  fun B _ => h B

lemma Flight.compare (f : Flight S I t C A)
    (ij : I ⊆ J) (fj : J ⊆ D.base) (lt : B < C)
    (score : B.Score I t ((S.seat C).d.trig + D.η))
    (h : Echo S x C (x C)) :
    rp X ij (x C) - rp X ij (x B) ∈ hush X J t (S.spot J A T) := by
  rw [← map_sub]
  exact f.cut ij fj lt score (local_hush (h B lt))

namespace Before

lemma compare (h : Before S x A) (ij : I ⊆ J) (fj : J ⊆ D.base)
    (b : Witness S I t A B) (k : Witness S I t A C) :
    rp X ij (x B) - rp X ij (x C) ∈ hush X J t (S.spot J A T) := by
  rcases lt_trichotomy B C with lt|rfl|lt
  · exact sub_flip (k.flight.compare ij fj lt
      (b.score.weaken ((S.link A C).trig k.ltq)) (h C k.lt))
  · simp
  · exact b.flight.compare ij fj lt
      (k.score.weaken ((S.link A B).trig b.ltq)) (h B b.lt)

lemma echo (h : Before S x A) (fi : I ⊆ D.base) : ∃ u, Echo S x A u := by
  obtain ⟨u,hu⟩ := c.sew (c.loose fi) (fun _ => Seat.bed_wall)
    ((S.seat A).bed_cover A I) x (by
      intro B C
      refine c.vanish_here fun t i => hush_down inf_le_left ?_
      simpa only [rp_self] using h.compare (T:=.cut B) le_rfl fi
        (i.up inf_le_left).has (i.up inf_le_right).has)
  exact ⟨u,fun B _ => hu B⟩

end Before

lemma heard_full (fi : I ⊆ D.base)
    (hx : u ∈ zeroOn X I (S.spot I B .all)) :
    u ∈ zeroOn X I (S.spot I A (.cut B)) := by
  refine c.vanish_here fun t k => ?_
  simpa only [rp_self] using k.has.flight.fly (T:=.cut B) le_rfl fi (local_hush hx)

lemma heard (fi : I ⊆ D.base)
    (hx : u ∈ c.mode S I B .all) :
    u ∈ c.mode S I A (.cut B) := by
  refine Run.transport le_rfl fi (fun t k => ?_)
  exact ⟨_,k.has.flight,_,hx,fun _ _ _ => by simp [rp_self]⟩

lemma Echo.wall (h : Echo S x A u) (fi : I ⊆ D.base)
    (quiet : ∀ B, B < A → x B ∈ c.mode S I B .all) :
    u ∈ c.mode S I A .wall := by
  refine c.still_cover (fun B => ?_)
  by_cases lt : B < A
  · exact sub_end (c.of_sheet (h B lt)) (heard fi (quiet B lt))
  exact c.of_sheet (c.vanish_here (fun _ i => (lt i.trigger.1).elim))

lemma Talk.earlier {S' : Stage D c.toll} (h : Talk S x) (le : S' ≤ S) :
    Talk S' x :=
  fun A => (h A).earlier (Stage.mono le A)

lemma Talk.zero : Talk S (0 : Verse X D I) := fun _ => Echo.zero

lemma Talk.add (h : Talk S x) (k : Talk S y) : Talk S (x+y) :=
  fun _ => (h _).add (k _)

lemma Talk.sub (h : Talk S x) (k : Talk S y) : Talk S (x-y) :=
  fun _ => (h _).sub (k _)

lemma Talk.smul (h : Talk S x) (r : E.R) : Talk S (r • x) :=
  fun _ => (h _).smul r

lemma Talk.constant (u : ambient X I) : Talk S (fun _ => u) :=
  fun _ _ _ => by simp

def Silent (S : Stage D c.toll) (x : Verse X D I) :=
  ∀ A, x A ∈ c.mode S I A .all

lemma Silent.earlier {S' : Stage D c.toll} (h : Silent S x) (le : S' ≤ S) :
    Silent S' x :=
  fun A => c.still_anti (Stage.mono le A) (h _)

lemma Silent.full (f : S.Full) :
    Silent S x ↔ ∀ A, x A ∈ zeroOn X I (S.spot I A .all) := by
  simp_rw [Silent,Run.mode,c.still_top (f _)]

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
