module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.LES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Ops

/-!
# Exact pairs, weak triangles, periodic long exact sequences
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits

variable {X : Land} {A B C A' B' C' T : Box X} {i j k : ℤ}

/--
A weak kernel-cokernel pair, i.e. exact both upon mapping in and upon
mapping out. For homogeneous arrows, either condition suffices.
-/
structure Exact (f : A ⟶ B) (g : B ⟶ C) : Prop where
  post (T : Box X) : Function.Exact (post (A:=T) f) (post g)
  pre (T : Box X) : Function.Exact (pre (C:=T) g) (pre f)

/-- Three arrows forming a periodic exact sequence. -/
structure LES (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ A) : Prop where
  left : Exact h f
  middle : Exact f g
  right : Exact g h

/--
A **weak** triangle: just degree conditions and Hom exactness.
More flexible than distinguished triangles, e.g. signs needn't track
canonical connecting morphisms. Sufficient for long exact sequences;
not using any triangle completion (TR3).
-/
structure Triangle (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ A) :
    Prop extends LES f g h where
  df : Deg 0 f
  dg : Deg 0 g
  dh : Deg 1 h

/-! ## Additive LES tools -/

section

variable {M N P M' N' P' : Type}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
  {f : M →+ N} {g : N →+ P} {h : P →+ M}
  {f' : M' →+ N'} {g' : N' →+ P'} {h' : P' →+ M'}

/-- Exactness transfers across a commutative diagram of additive maps. -/
theorem add_exact_equiv (u : M →+ M') (v : N →+ N') (w : P →+ P')
    (ef : ∀ x, v (f x) = f' (u x)) (eg : ∀ x, w (g x) = g' (v x))
    (a : Function.Bijective u) (b : Function.Bijective v) (c : Function.Bijective w) :
    Function.Exact f g ↔ Function.Exact f' g' :=
  DG.exact_equiv (f:=DG.singleMap 0 f) (f':=DG.singleMap 0 f')
    (g:=DG.singleMap 0 g) (g':=DG.singleMap 0 g')
    (DG.singleMap 0 u) (DG.singleMap 0 v) (DG.singleMap 0 w)
    (fun x => (ef x).symm) (fun x => (eg x).symm) a.2 b c.1

structure AddLES (f : M →+ N) (g : N →+ P) (h : P →+ M) : Prop where
  left : Function.Exact h f
  middle : Function.Exact f g
  right : Function.Exact g h

private theorem AddLES.single (s : AddLES f g h) :
    DG.LES (DG.singleMap 0 f) (DG.singleMap 0 g) (DG.singleMap 0 h) :=
  ⟨s.left, s.middle, s.right⟩

theorem AddLES.rotate (s : AddLES f g h) : AddLES g h f :=
  ⟨s.middle, s.right, s.left⟩

theorem AddLES.bijective_iff (s : AddLES f g h) :
    Function.Bijective f ↔ ∀ x : P, x = 0 :=
  s.single.bijective_iff

theorem AddLES.five (s : AddLES f g h) (s' : AddLES f' g' h')
    (u : M →+ M') (v : N →+ N') (w : P →+ P')
    (ef : ∀ x, v (f x) = f' (u x)) (eg : ∀ x, w (g x) = g' (v x))
    (eh : ∀ x, u (h x) = h' (w x))
    (a : Function.Bijective u) (c : Function.Bijective w) :
    Function.Bijective v :=
  s.single.bijective_middle s'.single
    (DG.singleMap 0 u) (DG.singleMap 0 v) (DG.singleMap 0 w)
    (fun x => (ef x).symm) (fun x => (eg x).symm) (fun x => (eh x).symm)
    a c

end

/-! ## Exactness API -/

variable {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}
  {f' : A' ⟶ B'} {g' : B' ⟶ C'} {h' : C' ⟶ A'}

/-- The covariant exactness formulated as existence of lifts. -/
theorem post_exact_iff : (∀ T, Function.Exact (post (A:=T) f) (post g)) ↔
    f ≫ g = 0 ∧ ∀ {T} (t : T ⟶ B), t ≫ g = 0 → ∃ s, s ≫ f = t := by
  constructor
  · intro p
    refine ⟨?_, fun t => (p _ t).mp⟩
    simpa using (p A).apply_apply_eq_zero (𝟙 A)
  · rintro ⟨z,l⟩ T t
    refine ⟨l t, ?_⟩
    rintro ⟨s,rfl⟩
    simp [z]

theorem pre_exact_iff : (∀ T, Function.Exact (pre (C:=T) g) (pre f)) ↔
    f ≫ g = 0 ∧ ∀ {T} (t : B ⟶ T), f ≫ t = 0 → ∃ s, g ≫ s = t := by
  constructor
  · intro p
    refine ⟨?_, fun t => (p _ t).mp⟩
    simpa using (p C).apply_apply_eq_zero (𝟙 C)
  · rintro ⟨z,l⟩ T t
    refine ⟨l t, ?_⟩
    rintro ⟨s,rfl⟩
    rw [pre_apply, pre_apply, ← Category.assoc, z, zero_comp]

namespace Exact

variable (e : Exact f g)
include e

@[reassoc] theorem zero : f ≫ g = 0 := (post_exact_iff.mp e.post).1

theorem lift (t : T ⟶ B) (z : t ≫ g = 0) : ∃ s, s ≫ f = t :=
  (e.post T t).mp z

theorem desc (t : B ⟶ T) (z : f ≫ t = 0) : ∃ s, g ≫ s = t :=
  (e.pre T t).mp z

theorem lift_deg (df : Deg i f) {t : T ⟶ B} (dt : Deg k t) (z : t ≫ g = 0) :
    ∃ s, Deg (k-i) s ∧ s ≫ f = t := by
  obtain ⟨s,rfl⟩ := e.lift _ z
  exact ⟨_, deg_part _ s, by rw [← df.comp_part, dt.eq]⟩

theorem desc_deg (dg : Deg j g) {t : B ⟶ T} (dt : Deg k t) (z : f ≫ t = 0) :
    ∃ s, Deg (k-j) s ∧ g ≫ s = t := by
  obtain ⟨s,rfl⟩ := e.desc _ z
  exact ⟨_, deg_part _ s, by rw [← dg.part_comp, dt.eq]⟩

theorem post_deg (df : Deg i f) (dg : Deg j g) (T : Box X) :
    Function.Exact (df.post T) (dg.post T) := e.post _

theorem pre_deg (df : Deg i f) (dg : Deg j g) (T : Box X) :
    Function.Exact (dg.pre T) (df.pre T) := e.pre _

theorem isZero (a : IsZero A) (c : IsZero C) : IsZero B := by
  obtain ⟨s,hs⟩ := e.lift (𝟙 B) (c.eq_of_tgt ..)
  rw [IsZero.iff_id_eq_zero, ← hs, a.eq_of_tgt s 0, zero_comp]

end Exact

section
variable (u : A ⟶ A') (v : B ⟶ B') (w : C ⟶ C')
  [IsIso u] [IsIso v] [IsIso w]
  (ef : f ≫ v = u ≫ f') (eg : g ≫ w = v ≫ g')
include ef eg

theorem post_exact_equiv (T : Box X) :
    Function.Exact (post (A:=T) f) (post g) ↔ Function.Exact (post (A:=T) f') (post g') :=
  add_exact_equiv (post u) (post v) (post w)
    (by simp [ef]) (by simp [eg]) (bij_post ..) (bij_post ..) (bij_post ..)

theorem pre_exact_equiv (T : Box X) :
    Function.Exact (pre (C:=T) g) (pre f) ↔ Function.Exact (pre (C:=T) g') (pre f') := by
  symm
  refine add_exact_equiv (pre w) (pre v) (pre u) ?_ ?_
    (bij_pre ..) (bij_pre ..) (bij_pre ..)
  · simp only [pre_apply, ← Category.assoc, eg, implies_true]
  · simp only [pre_apply, ← Category.assoc, ef, implies_true]

theorem exact_equiv : Exact f g ↔ Exact f' g' := by
  have p := post_exact_equiv u v w ef eg
  have q := pre_exact_equiv u v w ef eg
  exact ⟨fun e => ⟨fun _ => (p _).mp (e.post _), fun _ => (q _).mp (e.pre _)⟩,
    fun e => ⟨fun _ => (p _).mpr (e.post _), fun _ => (q _).mpr (e.pre _)⟩⟩

theorem Exact.equiv (e : Exact f g) : Exact f' g' :=
  (exact_equiv u v w ef eg).mp e

variable (eh : h ≫ u = w ≫ h')
include eh

theorem les_equiv : LES f g h ↔ LES f' g' h' :=
  let a := exact_equiv w u v eh ef
  let b := exact_equiv u v w ef eg
  let c := exact_equiv v w u eg eh
  ⟨fun s => ⟨a.mp s.left, b.mp s.middle, c.mp s.right⟩,
    fun s => ⟨a.mpr s.left, b.mpr s.middle, c.mpr s.right⟩⟩

theorem LES.equiv (s : LES f g h) : LES f' g' h' :=
  (les_equiv u v w ef eg eh).mp s

theorem Triangle.equiv (s : Triangle f g h)
    (du : Deg i u) (dv : Deg i v) (dw : Deg i w) : Triangle f' g' h' :=
  ⟨s.toLES.equiv u v w ef eg eh,
    (du.cancel_left (ef ▸ s.df.comp dv)).cast (by omega),
    (dv.cancel_left (eg ▸ s.dg.comp dw)).cast (by omega),
    (dw.cancel_left (eh ▸ s.dh.comp du)).cast (by omega)⟩

end

namespace Exact

theorem tw_left (e : Exact f g) (i) : Exact (tw i f) g :=
  e.equiv (tw i (𝟙 A)) (𝟙 B) (𝟙 C) (by simp) (by simp)

theorem tw_right (e : Exact f g) (i) : Exact f (tw i g) :=
  e.equiv (𝟙 A) (𝟙 B) (tw i (𝟙 C)) (by simp) (by simp)

theorem neg_left (e : Exact f g) : Exact (-f) g := e.tw_left 1

theorem neg_right (e : Exact f g) : Exact f (-g) := e.tw_right 1

theorem pre_iso (e : Exact f g) (u : A' ⟶ A) [IsIso u] : Exact (u ≫ f) g :=
  e.equiv (inv u) (𝟙 B) (𝟙 C) (by simp) (by simp)

theorem post_iso (e : Exact f g) (w : C ⟶ C') [IsIso w] : Exact f (g ≫ w) :=
  e.equiv (𝟙 A) (𝟙 B) w (by simp) (by simp)

end Exact

/-! ## Long exact sequences -/

namespace LES

variable (s : LES f g h)
include s

theorem rotate : LES g h f := ⟨s.middle, s.right, s.left⟩

theorem tw_left (i) : LES (tw i f) g h :=
  ⟨s.left.tw_right i, s.middle.tw_left i, s.right⟩

theorem tw_middle (i) : LES f (tw i g) h :=
  (s.rotate.tw_left i).rotate.rotate

theorem tw_right (i) : LES f g (tw i h) :=
  (s.rotate.rotate.tw_left i).rotate

theorem neg_left : LES (-f) g h := s.tw_left 1

theorem neg_middle : LES f (-g) h := s.tw_middle 1

theorem neg_right : LES f g (-h) := s.tw_right 1

theorem add_post (T : Box X) : AddLES (post (A:=T) f) (post g) (post h) :=
  ⟨s.left.post T, s.middle.post T, s.right.post T⟩

theorem add_pre (T : Box X) : AddLES (pre (C:=T) g) (pre f) (pre h) :=
  ⟨s.right.pre T, s.middle.pre T, s.left.pre T⟩

theorem post_deg (df : Deg i f) (dg : Deg j g) (dh : Deg k h) (T : Box X) :
    DG.LES (df.post T) (dg.post T) (dh.post T) :=
  ⟨s.left.post T, s.middle.post T, s.right.post T⟩

theorem pre_deg (df : Deg i f) (dg : Deg j g) (dh : Deg k h) (T : Box X) :
    DG.LES (dg.pre T) (df.pre T) (dh.pre T) :=
  ⟨s.right.pre T, s.middle.pre T, s.left.pre T⟩

theorem isIso_iff : IsIso f ↔ IsZero C := by
  rw [isIso_iff_post]
  simp_rw [(s.add_post _).bijective_iff]
  exact ⟨fun h => (IsZero.iff_id_eq_zero _).mpr (h _ _), fun h _ x => h.eq_of_tgt x 0⟩

variable (s' : LES f' g' h')
  (u : A ⟶ A') (v : B ⟶ B') (w : C ⟶ C')
  (ef : f ≫ v = u ≫ f') (eg : g ≫ w = v ≫ g') (eh : h ≫ u = w ≫ h')
include s' ef eg eh

/-- Five lemma. -/
theorem iso_middle [IsIso u] [IsIso w] : IsIso v :=
  isIso_iff_post.mpr fun T => (s.add_post T).five (s'.add_post T) (post u) (post v) (post w)
    (by simp [ef]) (by simp [eg]) (by simp [eh]) (bij_post ..) (bij_post ..)

theorem iso_left [IsIso v] [IsIso w] : IsIso u :=
  s.rotate.rotate.iso_middle s'.rotate.rotate w u v eh ef eg

theorem iso_right [IsIso u] [IsIso v] : IsIso w :=
  s.rotate.iso_middle s'.rotate v w u eg eh ef

end LES

namespace Triangle

variable (s : Triangle f g h)
include s

theorem les : LES f g h := s.toLES

theorem tw_left (i) : Triangle (tw i f) g h :=
  ⟨s.les.tw_left i, s.df.tw i, s.dg, s.dh⟩

theorem tw_middle (i) : Triangle f (tw i g) h :=
  ⟨s.les.tw_middle i, s.df, s.dg.tw i, s.dh⟩

theorem tw_right (i) : Triangle f g (tw i h) :=
  ⟨s.les.tw_right i, s.df, s.dg, s.dh.tw i⟩

theorem neg_left : Triangle (-f) g h := s.tw_left 1

theorem neg_middle : Triangle f (-g) h := s.tw_middle 1

theorem neg_right : Triangle f g (-h) := s.tw_right 1

theorem post (T : Box X) : DG.LES (s.df.post T) (s.dg.post T) (s.dh.post T) :=
  s.les.post_deg ..

theorem pre (T : Box X) : DG.LES (s.dg.pre T) (s.df.pre T) (s.dh.pre T) :=
  s.les.pre_deg ..

end Triangle

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
