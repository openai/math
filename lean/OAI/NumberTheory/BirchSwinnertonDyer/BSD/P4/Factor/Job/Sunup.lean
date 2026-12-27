module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Multitude
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Morning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realize

/-!
# Restoring ordinary rigs and assembling the frame of an insertion

On any wide wire we can restore the XP rig to a rig with full
sector structure (`Seen`). Indeed this can be checked point by
point; after reindexing to a singleton, even a wide wire can be
detected by a short marker.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot Dawn
open scoped NNReal

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {C : Catalog R M n} {j : Job R M n b I (.ordinary R)}
    {D E : OTb b I} {s t : Span b.u}

def one (i : α) (_ : Unit) : α := i

omit [Finite I] [LinearOrder I] in
lemma catches (j : Job R M n b I (.ordinary R)) (D : OTb b I) (i : α) :
    ∃ s : Span b.u, Slate j.c s.val ∧
      (j.pull (one i)).Detect (higherTw (one i) D) (retick (one i) s) := by
  let w := ((j.pull (one i)).margin j.x + (higherTw (one i) D).width j.x) ()
  let k := w / Real.exp (j.c i)
  refine ⟨j.dur ⟨|k|, abs_nonneg _⟩, Slate.mult .., fun _ => ?_⟩
  exact (div_le_iff₀ (Real.exp_pos _)).mp (le_abs_self k)

lemma Wide.read_one (d : j.Wide D) (a : Sonde R b j.B) :
    ∃ s : Span b.u, Slate j.c s.val ∧ Mono (j.p.hop (rd j.x D s) a) := by
  obtain ⟨s,h,e⟩ := j.catches D a.i
  let f := (j.pull (one a.i)).p.hop (rd j.x (higherTw (one a.i) D) (retick (one a.i) s))
  have : IsSplitMono f := (d.pull (one a.i)).p_split e
  exact ⟨s,h,without_expected_type
    (Pi.mono_iff f).mp inferInstance ((),a.p,a.n)⟩

abbrev Spindle (j : Job R M n b I (.ordinary R)) (D) :=
  Rig (saw R b j.B) (j.p (wire D))

namespace Course

variable (p : j.Course C)

abbrev yard (C : Catalog R M n) := (sunrise R).yard C (sunrise_fits R)
abbrev patch := (yard C).patch p
abbrev tie (d : j.Wide D) := p.patch.tie d

private lemma rosy_detector (d : j.Wide D) (hs : Slate j.c s.val) (h : j.Detect D s)
    {u} (e : Rig.Same u (p.tie d)) :
    Rig.Rosy (x := j.p (wire D)) u := by
  refine Rig.rosy_mono (v := (j.pm C D s).extract (d.pm_repr C s)) (d.p_split h) ?_
  have l := ((yard C).samples p s hs).pixel d
  have a := l.lsm ((add_comm ..).le.trans h)
  rw [Rig.tint_eq] at a
  exact a.replace e.symm (Rig.lIso_refl _)

lemma rosy (d : j.Wide D) :
    Rig.Rosy (x := j.p (wire D)) (p.tie d) := by
  apply Rig.rosy
  intro i
  obtain ⟨s,h,e⟩ := j.catches D i
  exact (p.pull (one i)).rosy_detector (d.pull _) (s := retick (one i) s)
    (h.reindex (one i) (.refl _)) e ((yard C).matches_pull p _ d)

abbrev wake (d : j.Wide D) := Rig.awake (x := j.p (wire D)) (p.tie d) (p.rosy d)

lemma sun (d : j.Wide D) : (p.wake d).sun = p.tie d :=
  Rig.awake_sun _ _

abbrev pen (d : j.Wide D) : j.Spindle D := (p.wake d).post

abbrev canvas : j.Wides ⥤ House R b j.B := p.patch.canvas

lemma wake_map {U V : j.Wides} (l : U ⟶ V) :
    (p.wake U.prop).ap (p.wake V.prop) (p.canvas.map l) =
      rise R j.B j.P .nil l.le := by
  erw [rise_eq]
  apply Rig.awake_ap
  exact p.patch.ap_map ((sunrise R).sense_faithful ..) l

def net : Scan.Net j.Wide j.flare where
  rig _ d := p.pen d
  represented _ d := (p.wake d).represented_post
  conc a _ d := d.lit a
  pm := j.flare_pm
  lift {D E} d e l :=
    Rig.lift_post_iff.mpr ⟨_, p.wake_map (U := ⟨D,d⟩) (V := ⟨E,e⟩) (homOfLE l)⟩

def netIso : p.canvas ⋙ reps _ ≅ p.net.V :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {U V} l => by
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    apply p.net.ap_injective U V
    rw [p.net.ap_V]
    exact p.wake_map l)

lemma scan :
    ∃ Y, ∃ T : Scan (.ord b I) Y j.flare,
      p.net.Exhibits T ∧ IsFrame j.margin j.margin FrameRule (RΓ Y) := by
  have h : IsProjectiveFrame j.margin j.margin FrameRule p.canvas := (yard C).frame p
  have w := h.crSquares
  obtain ⟨T,c⟩ := p.net.exhibits_of_outputs j.tail.high (w.isSheaf_matrix (atlas _))
    ((w.calculates_matrix _).toOutputs.of_iso p.netIso)
  exact ⟨_, T,c,h.matrix_isFrame _⟩

variable {u : j.Spindle D}

/-- The invariant on sector rigs. -/
def Sharp (d : j.Wide D) (u : j.Spindle D) : Prop :=
  u.Same (p.pen d)

namespace Sharp

variable {p} {d : j.Wide D} (h : p.Sharp d u)

include h in
lemma tint (hu : u.Represented) :
    ((sunrise R).tint u hu).Same (p.tie d) := by
  erw [← p.sun]
  exact (Rig.tint_same hu).mpr h

lemma of_tint (hu : u.Represented) (l : ((sunrise R).tint u hu).Same (p.tie d)) :
    p.Sharp d u := by
  erw [← p.sun] at l
  exact (Rig.tint_same hu).mp l

include h

lemma pull (hu : u.Represented) (q : β → α) :
    (p.pull q).Sharp (d.pull q) (u.pull q .rfl) :=
  of_tint (hu.pull q .rfl) <|
    ((sunrise R).tint_pull q .rfl hu).symm.same_trans <|
      ((h.tint hu).push_same _).same_trans ((yard C).matches_pull p q d)

lemma chime (hu : u.Represented) (z : Kit (sunrise R) C j) :
    (j.kp (sunrise R) u hu).Same (z.near.tie d) :=
  ((sunrise R).echo_tint u hu).symm.same_trans <|
    ((h.tint hu).push_same _).same_trans
      ((p.haveKit (sunrise_fits R)).some.chime_patch z d)

lemma read (l : Slate j.c s.val) :
    u.Lift (j.pm C D s) (j.p.hop (rd ..)) := by
  have g := ((yard C).samples p s l).pixel d
  have a := g.lift
  erw [Rig.tint_eq, (show ((yard C).patch p).tie d = _ from (p.sun d).symm)] at a
  exact (Rig.lift_post_iff.mpr (Rig.of_sun a)).replace (Rig.LIso.symm h)
    (Rig.lIso_extract (d.pm_repr C s))

lemma read_lse (l : Slate j.c s.val) (w : j.Wide (j.before D s)) :
    u.LSE (j.pm C D s) (j.p.hop (rd ..)) := by
  have a := (((yard C).samples p s l).pixel d).lse w
  erw [Rig.tint_eq, (show ((yard C).patch p).tie d = _ from (p.sun d).symm)] at a
  exact (Rig.lse_post_iff.mpr (Rig.of_sun_lse a)).replace (Rig.LIso.symm h)
    (Rig.lIso_extract (d.pm_repr C s))

end Sharp
end Course
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
