module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Splice

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Stain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Sonic.Choir
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Catenation

/-!
Ringed comparison. Reading calibration, and coherence with the interpretation
on arbitrary objects via song.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

namespace Sonic

open Function Opposite Limits

variable {k l : Type} [Field k] [Field l]
variable {D : Display k} {E : Display l}
variable {C : Type 2} [Category.{1} C]

variable [IsPrest D] [IsPrest E]
variable {p : C ⥤ D.Sh} {q : C ⥤ E.Sh}

/-- Choose realization of both sites along a ringed comparison,
with field retagging. -/
structure Concert (w : Across p q) where
  c : Chime p
  d : Chime q
  e : Retag k l
  line (A) (x : k) : w.ring A (algebraMap k _ x) = algebraMap l _ (e.equiv x)

omit [IsPrest D] [IsPrest E] in
theorem hasConcert (w : Across p q) [HasTerminal C] [p.IsEquivalence] [q.IsEquivalence]
    (g : D.Global) (g' : E.Global) : Nonempty (Concert w) := by
  obtain ⟨c⟩ := hasChime p
  obtain ⟨d⟩ := hasChime q
  obtain ⟨e,h⟩ := chime_scalars c d w g g'
  exact ⟨⟨c,d,Retag.ofEquiv e,h⟩⟩

namespace Concert

variable {w : Across p q} (s : Concert w)

abbrev left : Voice q where
  k := k
  D := D
  p := p
  c := s.c
  w := w
  e := s.e
  line := s.line

abbrev right : Voice q where
  k := l
  D := E
  p := q
  c := s.d
  w := ⟨fun _ => RingEquiv.refl _,fun _ _ => rfl⟩
  e := Retag.refl l
  line _ _ := rfl

abbrev choir : Choir q where
  I := Bool
  b
  | false => s.left
  | true => s.right

abbrev enter : View s.e D s.choir.site := s.choir.add false
abbrev leave : View (Retag.refl l) E s.choir.site := s.choir.add true

omit [IsPrest E] in
private lemma denseAux (n : Choir q) (i : n.I) : IsDenseView (n.add i) := inferInstance

instance : IsDenseView s.enter := denseAux s.choir false
instance : IsDenseView s.leave := denseAux s.choir true

lemma jointly {T : DisplayMap D D} {U : DisplayMap E E} (h : w.Action T U) :
    ∃ V, Square s.enter s.enter T V ∧ Square s.leave s.leave U V := by
  obtain ⟨F,r,t,e⟩ := h
  let m : s.choir.Conductor := {
    F := F
    turn
    | false => T
    | true => U
    run
    | false => r
    | true => t
    wave := t.start
    lock
    | false => e
    | true => fun _ => rfl
  }
  exact ⟨m.map,fun _ => rfl, fun _ => rfl⟩

variable {G H : Ground}
variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E}

/-- The witness comparison: ordinary ideals and opens matched on
the joint site of realized tests. -/
def witness (φ : G.Z ≃* H.Z) (h : ∀ g, w.Action (T g) (S (φ g))) :
    UnaryWitness T S where
  toTraceIso := across s.enter s.leave
  motion := φ
  turn_patch g := by obtain ⟨_,a,b⟩ := s.jointly (h g); exact across_patch_square a b
  turn_eqn g := by obtain ⟨_,a,b⟩ := s.jointly (h g); exact across_eqn_square a b

/-- The cospan of realized tests for unary ringed recovery. -/
abbrev splice (φ : G.Z ≃* H.Z) (h : ∀ g, w.Action (T g) (S (φ g))) :
    Splice s.e (s.witness φ h) where
  hub := s.choir.site
  L := s.enter
  R := s.leave
  patch := across_patch
  eqn := across_eqn
  jointly g := s.jointly (h g)

variable [G.Places] [H.Places] [G.OrbitRules] [H.OrbitRules]
variable [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]

theorem readback [HaveReadback] {M : Marks G.Pt D} {N : Marks H.Pt E}
    (m : M.Unary T) (n : N.Unary S)
    (φ : G.Z ≃* H.Z) (h : ∀ g, w.Action (T g) (S (φ g))) :
    Nonempty (Readback (s.witness φ h) M N) :=
  HaveReadback.readback m n _

end Concert

/-- For a function on A in a site topos: all its values on tests.
Thus In ideal = section belongs to that ideal;
Within open = all domain points lie there (regardless of function). -/
def song {A : D.Sh} (a : notes A) : Stain D :=
  fun _ x => ∃ t, val t a = x

namespace Choir

variable (n : Choir q)
omit [IsPrest E]

/-- On the joint site. -/
def chorus {A : C} (a : notes (q.obj A)) : Stain n.site :=
  fun X x => ∃ u : (n.mark X).obj ⟶ A, (n.mark X).hear (sub (q.map u) a) = x

lemma stable {A : C} (a : notes (q.obj A)) : Stain.Stable (n.chorus a) := by
  rintro X Y f _ ⟨u,rfl⟩
  exact ⟨n.arr f ≫ u,by rw [q.map_comp,sub_comp,Pulse.raw_acts]; rfl⟩

lemma along (i) {A} (x : notes ((n.b i).p.obj A)) :
    Stain.Along (n.chorus ((n.b i).w.ring A x)) (n.add i) (song x) := by
  intro X t
  change (∃ u : (n.b i).c.obj X ⟶ A, (n.b i).ring (𝟙 ((n.b i).c.obj X))
    (sub (q.map u) ((n.b i).w.ring A x)) = t) ↔ _
  simp_rw [← (n.b i).ring_post,Category.id_comp,(n.b i).ring_note]
  symm; exact (n.b i).c.point_bij.2.exists

lemma detects (X : n.site.Test) (a : notes (q.obj (n.mark X).obj)) :
    Stain.Detects (n.chorus a) X ((n.mark X).hear a) := by
  apply Stain.detects
  · exact ⟨𝟙 _,by rw [q.map_id,sub_id]⟩
  · rintro Y _ ⟨u,rfl⟩
    exact ⟨u,(Pulse.raw_acts u a).symm⟩

lemma enough (i) (X : (n.b i).D.Test) (x : X.base.unop) :
    ∃ (A : C) (a : notes ((n.b i).p.obj A)), Stain.Detects (song a) X x := by
  obtain ⟨y,rfl⟩ := (n.mark ((n.add i).obj X)).bij.2 x
  obtain ⟨a,rfl⟩ := ((n.b i).w.ring _).surjective y
  exact ⟨_,a,Stain.Stable.detects (n.stable _) (n.along i a) (n.detects _ _)⟩

end Choir

namespace Concert

variable {w : Across p q} (s : Concert w)

/-- Membership predicates preserved across the ringed comparison,
for functions on arbitrary objects. -/
theorem coherent {A} (a : notes (p.obj A)) :
    Stain.Coheres (song a) (song (w.ring A a)) (across s.enter s.leave) :=
  Stain.Stable.simultaneous (s.choir.stable _) (s.choir.along false a) (s.choir.along true _)

include s

theorem enough_left (X : D.Test) (x : X.base.unop) :
    ∃ (A : C) (a : notes (p.obj A)), Stain.Detects (song a) X x :=
  s.choir.enough false X x

theorem enough_right (X : E.Test) (x : X.base.unop) :
    ∃ (A : C) (a : notes (q.obj A)), Stain.Detects (song a) X x :=
  s.choir.enough true X x
