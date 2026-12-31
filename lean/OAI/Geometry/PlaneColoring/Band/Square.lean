module

public import OAI.Geometry.PlaneColoring.BandScene

/-!
# Square projections

We can ask, for a particular atlas square, if it can occur with
prescribed ports at some corners. For communication between constraints
we work with a canonical port at a chosen tree epoch.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Square
open Book Pipes Angular

variable {H : Cover} {s : Score H} {d : Tree}

def Ready (d : Tree) (c : CanonicalCosets) (e : Epoch) (b : Port) : Prop :=
  d.front e b.i ∧ canon d c b = b

def reached (A : Atlas) (u : SqId) (i : Ix) : Bool :=
  ((A.square u).corner i).reached

/-- The square occurs. -/
def Any (A : Atlas) (s : Score H) (u : SqId) : Prop :=
  ∃ (z : Place) (_m : Match s z (A.square u)), u.ult A.ns

variable (A : Atlas) (p : PreferredFrames d s) (c : CanonicalCosets)

def Full (e : Epoch) (x : Scene) : Prop :=
  Played A p x ∧ ∀ i, reached A x.sq i → Ready d c e (x.port i)

def Touch (e : Epoch) {u : SqId} {z : Place} (m : Match s z (A.square u))
    (i : Ix) (b : Port) : Prop :=
  ∃ h : reached A u i, p.docks (m.view i h) b ∧ Ready d c e b

/-- Occurrence prescribing a single corner. -/
def One (e : Epoch) (u : SqId) (i : Ix) (b : Port) : Prop :=
  ∃ (z : Place) (m : Match s z (A.square u)), u.ult A.ns ∧ Touch A p c e m i b

/-- Occurrence prescribing two corners. -/
def Two (e : Epoch) (u : SqId) (i : Ix) (b : Port) (j : Ix) (a : Port) : Prop :=
  ∃ (z : Place) (m : Match s z (A.square u)),
    u.ult A.ns ∧ Touch A p c e m i b ∧ Touch A p c e m j a ∧ (i = j → b = a)

lemma any_valid (s : Score H) (u : SqId) : Any A s u → u.ult A.ns := by
  rintro ⟨_, _, h⟩; exact h

lemma one_any (e u i b) :
    One A p c e u i b → Any A s u := by
  rintro ⟨z, m, hu, -⟩; exact ⟨z, m, hu⟩

lemma one_double (e u i b) :
    One A p c e u i b → Two A p c e u i b i b := by
  rintro ⟨z, m, hu, hb⟩
  exact ⟨z, m, hu, hb, hb, fun _ => rfl⟩

lemma two_one (e u i b j a) :
    Two A p c e u i b j a →
      One A p c e u i b ∧ One A p c e u j a := by
  rintro ⟨z, m, hu, hb, ha, -⟩
  exact ⟨⟨z, m, hu, hb⟩, ⟨z, m, hu, ha⟩⟩

lemma two_swap (e u i b j a) :
    Two A p c e u i b j a → Two A p c e u j a i b := by
  rintro ⟨z, m, hu, hb, ha, hab⟩
  exact ⟨z, m, hu, ha, hb, fun h => (hab h.symm).symm⟩

lemma full_any (e x) :
    Full A p c e x → Any A s x.sq := by
  rintro ⟨⟨z, m, h⟩, -⟩
  exact ⟨z, m, h.ult⟩

lemma full_one (e x i) :
    Full A p c e x → reached A x.sq i → One A p c e x.sq i (x.port i) := by
  rintro ⟨⟨z, m, h⟩, hr⟩ hi
  exact ⟨z, m, h.ult, hi, h.docks _ hi, hr _ hi⟩

lemma full_two (e x i j) :
    Full A p c e x → reached A x.sq i → reached A x.sq j →
      Two A p c e x.sq i (x.port i) j (x.port j) := by
  rintro ⟨⟨z, m, h⟩, hr⟩ hi hj
  exact ⟨z, m, h.ult,
         ⟨hi, h.docks _ hi, hr _ hi⟩,
         ⟨hj, h.docks _ hj, hr _ hj⟩, congrArg _⟩

lemma full_played (e x) :
    Full A p c e x → Played A p x := And.left

lemma full_dummy (e x i) :
    Full A p c e x → ¬ reached A x.sq i → x.port i = default := by
  rintro ⟨⟨_, _, h⟩, -⟩
  exact h.dummy i

section Fill

variable {A p c}

lemma fill {e : Epoch} {u : SqId} (hu : u.ult A.ns)
    {z : Place} (m : Match s z (A.square u))
    (P : Ix → Port → Prop)
    (h : ∀ i, reached A u i → ∃ b, P i b ∧ Touch A p c e m i b) :
    ∃ f, Realized A p (.tabulate u f) m ∧ Full A p c e (.tabulate u f) ∧
      ∀ i, reached A u i → P i (f i) := by
  obtain ⟨f, hr, hp⟩ := exists_realized (p := p) hu m
    (fun i b => P i b ∧ Ready d c e b) (by
      intro i hi
      obtain ⟨b, hb, _, hd, hc⟩ := h i hi
      exact ⟨b, ⟨hb, hc⟩, hd⟩)
  refine ⟨f, hr, ⟨hr.played, ?_⟩, fun i hi => (hp i hi).1⟩
  intro i hi
  rw [Scene.port_tabulate]
  exact (hp i hi).2

end Fill

variable [Sound] [d.Good] [CanonicalCosets.Good d c]

lemma exists_touch (e : Epoch) {u : SqId} {z : Place}
    (m : Match s z (A.square u)) (i : Ix) (hi : reached A u i) :
    ∃ b, Touch A p c e m i b := by
  obtain ⟨b, hd, hr⟩ := p.normal_front c (m.view i hi) e
  exact ⟨b, hi, hd, hr⟩

lemma any_extend (u e) :
    Any A s u → ∃ x : Scene, x.sq = u ∧ Full A p c e x := by
  rintro ⟨z, m, hu⟩
  obtain ⟨f, -, hf, -⟩ := fill (p := p) (c := c) (e := e) hu m (fun _ _ => True)
    (fun i hi => by simpa using exists_touch A p c e m i hi)
  exact ⟨_, rfl, hf⟩

lemma two_extend (e u i b j a) :
    Two A p c e u i b j a →
      ∃ x : Scene, x.sq = u ∧ x.port i = b ∧ x.port j = a ∧ Full A p c e x := by
  rintro ⟨z, m, hu, hb, ha, hba⟩
  obtain ⟨f, -, hf, hp⟩ := fill (p := p) (c := c) (e := e) hu m
    (fun k r => (k = i → r = b) ∧ (k = j → r = a)) (by
      intro k hk
      by_cases hi : k = i
      · subst k
        exact ⟨b, ⟨fun _ => rfl, hba⟩, hb⟩
      by_cases hj : k = j
      · subst k
        exact ⟨a, by simp [hi], ha⟩
      simpa [hi, hj] using exists_touch A p c e m k hk)
  refine ⟨_, rfl, ?_, ?_, hf⟩
  · rw [Scene.port_tabulate]; exact (hp i hb.choose).1 rfl
  · rw [Scene.port_tabulate]; exact (hp j ha.choose).2 rfl

lemma one_extend (e u i b) :
    One A p c e u i b →
      ∃ x : Scene, x.sq = u ∧ x.port i = b ∧ Full A p c e x := by
  intro hb
  obtain ⟨x, h, r, -, f⟩ := two_extend A p c _ _ _ _ _ _ (one_double A p c _ _ _ _ hb)
  exact ⟨x, h, r, f⟩

lemma any_one (u e i) :
    Any A s u → ∃ b, reached A u i → One A p c e u i b := by
  intro h
  obtain ⟨x, rfl, hx⟩ := any_extend A p c u e h
  exact ⟨_, full_one A p c e x i hx⟩

end OAI.Geometry.PlaneColoring.Band.Square
