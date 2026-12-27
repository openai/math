module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Fence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Read

/-!
# Opening a gate

Transfer an affordable spoke sector, clipped to a small interval,
to an arithmetic gate on the box by MV.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P3.Stars P4 SharedCat

variable {s : Setting} {g : Gate s} {q : Motif}

/-- Arrange the spectator rim for this gate. -/
structure Opening (g : Gate s) (q : Motif) where
  p : Stamp
  rim : Rim g.rest (p.mark g.d.root) q

lemma Gate.Fits.rim {p} (h : g.Fits q p) :
    Nonempty (Rim g.rest (p.mark g.d.root) q) := by
  cases p with
  | none => exact ⟨.right (Ware.exists h).some⟩
  | some c =>
    change q = _ at h
    subst q
    exact ⟨.left (Ware.exists (Y:=g.rest) (r:=.stripe) True.intro).some⟩

namespace Opening
variable (o : Opening g q)

abbrev slot (w) : Blank (g.scene w) q :=
  (g.scene w).pick q (o.rim.fits (g.joint w) (g.badge o.p w))

abbrev stage (w : Window) : Ply o.rim :=
  ⟨_,_,g.joint w,g.badge o.p w,o.slot w⟩

abbrev side (w v) := (o.slot w).res (o.slot v)

lemma side_eq {v w} (h : v ≤ w) :
    o.side w v = (o.stage w).map (o.stage v) (g.side o.p w v) :=
  (o.stage w).res (o.stage v) (g.d.shrink h).inc
    (Venue.badge_refines (g.restrict _ h) rfl)

abbrev Square :=
  SplitSquare (o.side g.full g.a) (o.side g.full g.other)
    (o.side g.a g.y) (o.side g.other g.y)

lemma square : ∃ j : o.Square, s.Over g.B.face j.a := by
  obtain ⟨j,x,y,z⟩ := g.smallSquare o.p
  have d {v w} (h : v ≤ w) : s.Over g.d.face (g.side o.p w v) :=
    (g.d.shrink h).inc.over _ _
  unfold Square
  rw [o.side_eq g.a_full,o.side_eq g.other_full,o.side_eq g.y_a,o.side_eq g.y_other]
  refine ⟨⟨?_, (o.stage _).map (o.stage _) j.s, ?_,
    (o.stage _).map (o.stage _) j.a, (o.stage _).map (o.stage _) j.b, ?_, ?_, ?_, ?_, ?_⟩,?_⟩
  · rw [Ply.comp _ _ _ (d g.a_full), Ply.comp _ _ _ (d g.other_full), j.w]
  · rw [Ply.comp _ _ _ z,j.s_p,Ply.map_id]
  · rw [Ply.comp _ _ _ x,Ply.comp _ _ _ (d g.y_a),j.a_f,Ply.map_sub,Ply.map_id]
  · rw [Ply.comp _ _ _ x,j.a_g,Ply.map_zero]
  · rw [Ply.comp _ _ _ y,Ply.comp _ _ _ (d g.y_other),j.b_f]
  · rw [Ply.comp _ _ _ y,j.b_g,Ply.map_id]
  · rw [Ply.comp _ _ _ (d g.a_full),Ply.comp _ _ _ (d g.other_full),
      ← Ply.map_add,j.total,Ply.map_id]
  · exact ((o.stage g.a).map_over (o.stage g.full) rfl x).mono (g.face g.full).le

/-- The sharp action on the short pair at the desired event. -/
abbrev ray (U) := (o.slot g.a).mask.cut (g.phase U)

/-- Affordable spoke sharp actions on the small pair. -/
def Offer (U : ℕ → Set ℝ) :=
  s.Token g.d.face (fun n =>
    s.peek (((g.d.pair g.a).sharp o.p g.calm).cut (g.target (U n))))

lemma token_ray {U : ℕ → Set ℝ} (h : ∀ n, U n ⊆ g.interval)
    (m : ∀ n, MeasurableSet (g.phase (U n)))
    (c : ∀ n, IsSector g.d.face (g.target (U n))) (a : o.Offer U) :
    s.Token g.B.face (fun n => o.ray (U n)) := by
  rw [← g.face g.a]
  refine (Venue.sector_token o.p g.calm o.rim (g.joint _) (o.slot _) c a).congr (fun n => ?_)
  exact (o.slot g.a).supported.congr ((g.d.pair g.a).on_listen (c n)).meas (m n)
    (fun _ x => g.detect (h n) (c n) (g.matched _ x))

/-- MV lift to the full edge. -/
def rayLift (j : o.Square) (U) := o.ray U ≫ s.peek j.a

section
variable (j : o.Square) {U : Set ℝ} (h : U ⊆ g.interval)
  (m : MeasurableSet (g.phase U))

@[reassoc]
lemma rayLift_c (U) : o.rayLift j U ≫ (o.slot g.full).give (o.slot g.c) = 0 := by
  rw [← (g.inc g.other_full).give (g.inc g.c_other) _ (o.slot g.other)]
  have z : o.rayLift j U ≫ s.peek (o.side g.full g.other) = 0 := by
    rw [rayLift, Category.assoc, ← s.peek_comp, j.a_g, s.peek_zero, Limits.comp_zero]
  rw [← Category.assoc,z,Limits.zero_comp]

include h m

lemma avoid : o.ray U ≫ (o.slot g.a).give (o.slot g.y) = 0 := by
  rw [((g.inc g.y_a).mask_twine (o.slot _) (o.slot _) rfl).comm m,
    (o.slot _).supported m (Set.disjoint_left.mpr (fun _ x y =>
      g.avoid (h x) (g.matched _ y))),Limits.comp_zero]

@[reassoc]
lemma rayLift_a : o.rayLift j U ≫ (o.slot g.full).give (o.slot g.a) = o.ray U := by
  change _ ≫ s.peek (o.side _ _) = _
  rw [rayLift,Category.assoc, ← s.peek_comp,j.a_f,s.peek_sub,s.peek_id,s.peek_comp,
      Preadditive.comp_sub,← Category.assoc, o.avoid h m, Limits.zero_comp, sub_zero,
      Category.comp_id]

/-- Verification, after precomposing by a deeper box. -/
lemma test {X : Scene s} (fx : X.face = (g.scene g.full).face)
    (b : X.Inc g.B.scene) (v : X.Inc (g.scene g.full))
    (D : Blank X q) (C : Blank g.B.scene q)
    {r} (e : r ≫ D.give (o.slot g.full) = 𝟙 _) :
    D.give (o.slot g.a) ≫ o.rayLift j U ≫ r ≫ D.give C =
      D.give C ≫ C.mask.cut (g.phase U) := by
  have a : Passage X _ _ _ := ⟨v.trans (g.inc g.a_full),b,fx,s.readable g.meas,g.read_a⟩
  have c : Passage X _ _ _ := ⟨v.trans (g.inc g.c_full),b,fx,s.readable g.meas.compl,g.read_c⟩
  have step {w} {E} (p : Passage X (g.scene w) g.B (s.time ⁻¹' E)) (l : w ≤ g.full) :
      r ≫ D.give C ≫ C.mask.cut E =
        (o.slot g.full).give (o.slot w) ≫ p.read _ C := by
    rw [← p.time (o.slot w), ← v.give (g.inc l) D (o.slot g.full),
      Category.assoc,← Category.assoc,e,Category.id_comp]
  have rest :
      o.rayLift j U ≫ r ≫ D.give C ≫ C.mask.cut g.eventᶜ = 0 := by
    rw [step c g.c_full, o.rayLift_c_assoc, Limits.zero_comp]
  rw [C.mask.compl g.meas,Preadditive.comp_sub,Category.comp_id,
      Preadditive.comp_sub,Preadditive.comp_sub,sub_eq_zero] at rest
  have sub : g.phase U ⊆ g.event := fun _ x => g.on (h x)
  rw [rest, step a g.a_full, o.rayLift_a_assoc j h m,
    (a.mask _ C).comm m,a.time_assoc,
    ← C.mask.inter g.meas m,Set.inter_eq_self_of_subset_right sub]

end

/-- Affordable arithmetic gate on the box. -/
theorem token {U : ℕ → Set ℝ} (h : ∀ n, U n ⊆ g.interval)
    (m : ∀ n, MeasurableSet (g.phase (U n)))
    (c : ∀ n, IsSector g.d.face (g.target (U n))) (a : o.Offer U)
    (C : Blank g.B.scene q) :
    s.Token g.B.face (fun n => C.mask.cut (g.phase (U n))) := by
  obtain ⟨d,fx,b,v⟩ := (g.scene g.full).deeper_pair (g.face _).symm
  have db := Chest.inc b
  have fd : d.scene.face = g.B.face := fx.trans (g.face _)
  let D := d.scene.pick q (C.fits.mono fd.ge)
  obtain ⟨r,x,e⟩ := v.hasLift fx D (o.slot g.full)
  obtain ⟨j,z⟩ := o.square
  apply (db.hasLift fd D C).ofToken
  have t : s.Token g.B.face (fun n => o.rayLift j (U n)) :=
    (o.token_ray h m c a).comp z.token
  refine Setting.Token.congr
    ((((v.trans (g.inc g.a_full)).over D (o.slot _)).token.mono (g.face _).le).comp
      (t.comp ((x.token.mono (g.face _).le).comp (db.over D C).token))) ?_
  intro n
  exact o.test j (h n) (m n) fx db v D C
    (r:=s.peek r) (by rw [Blank.give, ← s.peek_comp,e,s.peek_id])

end Opening

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
