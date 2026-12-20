module
import OAI.NumberTheory.BSD.RADCOM.HMat.Countable
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Shape
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Dimension
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic

/-!
# Shapes of grids: basic API

Widths and wall-domains parallel `OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic`.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05
namespace Shape

variable {k : Kinds} {s t u : Shape k} {rw : Bool} {A B : HMat ℕ}

@[simp] theorem I_inj : s.I = t.I ↔ s = t := I_injective.eq_iff

@[simp] theorem I_eq_zero : s.I = 0 ↔ s = 0 := I_inj (t := 0)

@[simp] theorem dim_zero : (0 : Shape k).dim = 0 := QMat.rank_zero

theorem dim_eq_zero : s.dim = 0 ↔ s = 0 :=
  QMat.rank_eq_zero.trans <| HMat.mat_inj.trans (I_inj (t := 0))

@[refl] theorem Fits.refl (s : Shape k) : s.Fits s := QMat.RowLE.refl _

theorem Fits.trans (h : s.Fits t) (g : t.Fits u) : s.Fits u := QMat.RowLE.trans h g

theorem Fits.dim_le (h : s.Fits t) : s.dim ≤ t.dim := h.rank_le

theorem Fits.symm_of_dim_le (h : s.Fits t) (g : t.dim ≤ s.dim) : t.Fits s :=
  h.symm_of_rank_le g

@[simp] theorem zero_fits (s : Shape k) : (0 : Shape k).Fits s := QMat.zero_rowLE _

@[simp] theorem fits_zero : s.Fits 0 ↔ s = 0 :=
  QMat.rowLE_zero.trans <| HMat.mat_inj.trans (I_inj (t := 0))

theorem valid_self (s : Shape k) (rw : Bool) : s.Valid rw s.I :=
  ⟨.refl _, s.width.ofRat _⟩

theorem Fits.valid (rw : Bool) (h : s.Fits t) : t.Valid rw s.I := ⟨h, s.width.ofRat _⟩

namespace Valid

theorem entries (h : s.Valid rw A) : A.EntriesIn (WallDom.field rw) := h.width.entries

theorem mono (h : s.Valid rw A) (hst : s.Fits t) : t.Valid rw A :=
  ⟨h.rowLE.trans hst, h.width⟩

theorem ofRat (rw : Bool) (h : s.Valid false A) : s.Valid rw A := ⟨h.rowLE, h.width.ofRat _⟩

theorem real (h : s.Valid rw A) : s.Valid true A := ⟨h.rowLE, h.width.real⟩

theorem real_entries (h : s.Valid rw A) : A.EntriesIn qReal := h.real.entries

theorem zero : s.Valid rw 0 := ⟨QMat.zero_rowLE _, .zero⟩

theorem add (h : s.Valid rw A) (g : s.Valid rw B) : s.Valid rw (A + B) :=
  ⟨h.rowLE.add g.rowLE, h.width.add g.width⟩

theorem neg (h : s.Valid rw A) : s.Valid rw (-A) := ⟨h.rowLE.neg, h.width.neg⟩

theorem sub (h : s.Valid rw A) (g : s.Valid rw B) : s.Valid rw (A - B) :=
  ⟨h.rowLE.sub g.rowLE, h.width.sub g.width⟩

theorem smul (h : s.Valid rw A) {r} (hr : WallDom.scalar rw r) : s.Valid rw (r • A) :=
  ⟨h.rowLE.smul _, h.width.smul_scalar hr⟩

theorem real_smul (h : s.Valid true A) (r : ℝ) : s.Valid true (r • A) :=
  h.smul trivial

theorem rat_smul (h : s.Valid rw A) (r : ℚ) : s.Valid rw (r • A) := by
  have hr : WallDom.scalar rw (r : ℝ) := by
    cases rw
    · exact ⟨r, rfl⟩
    · trivial
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul hr

theorem zsmul (h : s.Valid rw A) (n : ℤ) : s.Valid rw (n • A) := by
  simpa only [Int.cast_smul_eq_zsmul] using h.rat_smul (n : ℚ)

theorem nsmul (h : s.Valid rw A) (n : ℕ) : s.Valid rw (n • A) := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.rat_smul (n : ℚ)

theorem sum {ι : Type*} {f : ι → HMat ℕ} {I : Finset ι} (h : ∀ i ∈ I, s.Valid rw (f i)) :
    s.Valid rw (∑ i ∈ I, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Valid

variable {v : QRow ℕ} {p : Wall ℤ}

theorem Ray.entries (h : s.Ray v) : v.EntriesIn qRat := h.ray.entries

theorem Ray.ne (h : s.Ray v) : v ≠ 0 := h.ray.ne

theorem Ray.mono (h : s.Ray v) (hst : s.Fits t) : t.Ray v := ⟨h.rowLE.trans hst, h.ray⟩

theorem Ray.sq (h : s.Ray v) : s.Valid false v.sq :=
  ⟨h.rowLE.mul_left _, h.ray.sq⟩

theorem wall_closed (s : Shape k) (rw : Bool) : (s.wall rw).Closed where
  rat h := (k.dom_closed ∅ rw).rat h
  add h := (k.dom_closed ∅ rw).add h
  neg h := (k.dom_closed ∅ rw).neg h
  step' ha hv ht := ha.add ((hv.sq.ofRat rw).smul ht)

theorem Fits.wall_le (rw : Bool) (h : s.Fits t) : s.wall rw ≤ t.wall rw where
  valid g := g.mono h
  ray g := g.mono h
  scalar := id

theorem wall_rat_le (s : Shape k) (rw : Bool) : s.wall false ≤ s.wall rw where
  valid h := h.ofRat rw
  ray := id
  scalar h := (wall_closed ..).rat h

theorem wall_le_real (s : Shape k) (rw : Bool) : s.wall rw ≤ s.wall true where
  valid h := h.real
  ray := id
  scalar _ := trivial

theorem Step.valid_wt (h : s.Step rw p) : s.Valid rw p.wt :=
  (h.ray.sq.ofRat rw).smul h.scalar

theorem Step.mono_fits (h : s.Step rw p) (hst : s.Fits t) : t.Step rw p :=
  ⟨h.ray.mono hst, h.scalar, h.nonneg⟩

theorem Step.ofRat (rw : Bool) (h : s.Step false p) : s.Step rw p :=
  ⟨h.ray, (wall_closed ..).rat h.scalar, h.nonneg⟩

theorem Step.real (h : s.Step rw p) : s.Step true p := ⟨h.ray, trivial, h.nonneg⟩

theorem Valid.add_wt (h : s.Valid rw A) (hp : s.Step rw p) :
    s.Valid rw (A + p.wt) := h.add hp.valid_wt

theorem Valid.sub_wt (h : s.Valid rw A) (hp : s.Step rw p) :
    s.Valid rw (A - p.wt) := h.sub hp.valid_wt

namespace Allows

theorem valid (rw : Bool) (h : s.Allows A) : s.Valid rw A := ⟨h.rowLE, h.mark.width.ofRat _⟩

theorem entries (h : s.Allows A) : A.EntriesIn qRat := h.mark.entries

theorem mono (h : s.Allows A) (hst : s.Fits t) : t.Allows A := ⟨h.rowLE.trans hst, h.mark⟩

theorem zero : s.Allows 0 := ⟨QMat.zero_rowLE _, .zero⟩

theorem add (h : s.Allows A) (g : s.Allows B) : s.Allows (A + B) :=
  ⟨h.rowLE.add g.rowLE, h.mark.add g.mark⟩

theorem neg (h : s.Allows A) : s.Allows (-A) := ⟨h.rowLE.neg, h.mark.neg⟩

theorem sub (h : s.Allows A) (g : s.Allows B) : s.Allows (A - B) :=
  ⟨h.rowLE.sub g.rowLE, h.mark.sub g.mark⟩

theorem rat_smul (h : s.Allows A) (r : ℚ) : s.Allows (r • A) :=
  ⟨((h.valid false).rat_smul r).rowLE, h.mark.rat_smul r⟩

end Allows

theorem Valid.add_mark (h : s.Valid rw A) (g : s.Allows B) :
    s.Valid rw (A + B) := h.add (g.valid rw)

theorem Valid.sub_mark (h : s.Valid rw A) (g : s.Allows B) :
    s.Valid rw (A - B) := h.sub (g.valid rw)

variable {F : Face}

theorem face_empty (s : Shape k) : s.IsFace ∅ where
  step := by simp
  pos := by simp
  rank := by simp

theorem IsFace.step' (h : s.IsFace F) (hp : p ∈ F) : s.Step false p := h.step hp

theorem IsFace.step_bool (rw : Bool) (h : s.IsFace F) (hp : p ∈ F) : s.Step rw p :=
  (h.step' hp).ofRat rw

theorem IsFace.ofRat (rw : Bool) (h : s.IsFace F) : (s.wall rw).IsFace F :=
  ⟨fun _ => h.step_bool rw, h.pos, h.rank⟩

theorem IsFace.mono_fits (h : s.IsFace F) (hst : s.Fits t) : t.IsFace F :=
  ⟨fun _ hp => (h.step' hp).mono_fits hst, h.pos, h.rank⟩

theorem IsFace.valid_cost (h : s.IsFace F) : s.Valid false F.cost :=
  .sum fun _ hp => (h.step' hp).valid_wt

theorem IsFace.card_le (h : s.IsFace F) : F.card ≤ s.dim :=
  h.rank ▸ h.valid_cost.rowLE.rank_le

theorem Node.cases (h : s.Node F) : s.Point F ∨ s.Curve F := by
  rcases h.face.card_le.eq_or_lt with h' | h'
  · exact .inl ⟨h.face, h'⟩
  · exact .inr ⟨h.face, (Nat.succ_le_of_lt h').antisymm h.le⟩

theorem point_zero : (0 : Shape k).Point ∅ := ⟨face_empty _, by simp⟩

theorem Point.rowLE (h : s.Point F) : s.I.mat.RowLE F.cost.mat :=
  h.face.valid_cost.rowLE.symm_of_rank_le (h.face.rank.trans h.card).ge

end Shape

namespace Kinds

variable {k : Kinds} {s : Shape k} {p q : Finset ℕ} {rw : Bool} {A : HMat ℕ} {v : QRow ℕ}

@[simp] theorem coord_empty (k : Kinds) : k.coord ∅ = 0 :=
  Shape.ext HMat.diagId_empty

@[simp] theorem dim_coord (k : Kinds) (p : Finset ℕ) : (k.coord p).dim = p.card :=
  QMat.rank_diagId _

theorem coord_union (k : Kinds) (h : Disjoint p q) : k.coord (p ∪ q) = k.coord p + k.coord q :=
  Shape.ext (HMat.diagId_union h)

theorem fits_coord_iff : s.Fits (k.coord p) ↔ s.I.On p :=
  QMat.rowLE_diagId.trans ⟨HMat.on_of_cols, fun h => h.cols⟩

theorem exists_fits_coord (s : Shape k) : ∃ p, s.Fits (k.coord p) :=
  s.I.exists_on.imp fun _ => fits_coord_iff.mpr

theorem fits_coord (k : Kinds) (h : p ⊆ q) : (k.coord p).Fits (k.coord q) :=
  fits_coord_iff.mpr ((HMat.on_diagId ..).mono h)

theorem valid_coord : (k.coord p).Valid rw A ↔ k.Valid p rw A :=
  ⟨fun h => ⟨HMat.on_of_cols (QMat.rowLE_diagId.mp h.rowLE), h.width⟩,
   fun h => ⟨QMat.rowLE_diagId.mpr h.on.cols, h.width⟩⟩

theorem ray_coord : (k.coord p).Ray v ↔ k.RayOn p v :=
  ⟨fun h => ⟨QMat.rowLE_diagId.mp h.rowLE, h.ray⟩, fun h => ⟨QMat.rowLE_diagId.mpr h.cols, h.ray⟩⟩

theorem allows_coord : (k.coord p).Allows A ↔ k.Allows p A :=
  ⟨fun h => ⟨HMat.on_of_cols (QMat.rowLE_diagId.mp h.rowLE), h.mark⟩,
   fun h => ⟨QMat.rowLE_diagId.mpr h.on.cols, h.mark⟩⟩

theorem Valid.coord (h : k.Valid p rw A) : (k.coord p).Valid rw A := valid_coord.mpr h

theorem RayOn.coord (h : k.RayOn p v) : (k.coord p).Ray v := ray_coord.mpr h

theorem Allows.coord (h : k.Allows p A) : (k.coord p).Allows A := allows_coord.mpr h

theorem wall_coord (k : Kinds) (p : Finset ℕ) (rw : Bool) : (k.coord p).wall rw = k.dom p rw :=
  (WallDom.mk.injEq ..).mpr
    ⟨funext fun _ => propext valid_coord, funext fun _ => propext ray_coord, rfl⟩

theorem step_coord {w : Wall ℤ} : (k.coord p).Step rw w ↔ (k.dom p rw).Step w := by
  rw [Shape.Step, wall_coord]

theorem face_coord {F : Face} : (k.coord p).IsFace F ↔ (k.dom p false).IsFace F := by
  rw [Shape.IsFace, wall_coord]

end Kinds

namespace Shape

variable {k : Kinds} {p : Finset ℕ} {rw : Bool} {A : HMat ℕ} {v : QRow ℕ} {s : Shape k}

theorem Valid.coord (h : (k.coord p).Valid rw A) : k.Valid p rw A := Kinds.valid_coord.mp h

theorem Ray.coord (h : (k.coord p).Ray v) : k.RayOn p v := Kinds.ray_coord.mp h

theorem Allows.coord (h : (k.coord p).Allows A) : k.Allows p A := Kinds.allows_coord.mp h

theorem Ray.unitRow {i : ℕ} (hi : i ∈ p) : (k.coord p).Ray (QMat.unitRow i) :=
  (Kinds.RayOn.unitRow hi).coord

theorem valid_zero_iff : (0 : Shape k).Valid rw A ↔ A = 0 := by
  rw [← k.coord_empty, Kinds.valid_coord, Kinds.valid_empty]

theorem allows_zero_iff : (0 : Shape k).Allows A ↔ A = 0 := by
  rw [← k.coord_empty, Kinds.allows_coord, Kinds.allows_empty]

theorem not_ray_zero : ¬ (0 : Shape k).Ray v :=
  fun h => h.ne (QMat.rowLE_zero.mp h.rowLE)

theorem face_zero_iff {F : Face} : (0 : Shape k).IsFace F ↔ F = ∅ := by
  constructor
  · intro h
    simpa using h.card_le
  · rintro rfl
    exact face_empty _

/-! ## Countability -/

variable (s)

theorem countable_valid : {A | s.Valid false A}.Countable :=
  (HMat.countable_entriesIn qRat).mono fun _ h => h.entries

theorem countable_allows : {A | s.Allows A}.Countable :=
  s.countable_valid.mono fun _ h => h.valid false

theorem countable_ray : {v | s.Ray v}.Countable :=
  (QMat.countable_entriesIn qRat).mono fun _ h => h.entries

theorem countable_step : {w | s.Step false w}.Countable := by
  have : Countable {v // s.Ray v} := s.countable_ray.to_subtype
  let f : {v // s.Ray v} × ℤ × ℚ → Wall ℤ :=
    fun x => ⟨x.1, x.2.1, x.2.2⟩
  refine (Set.countable_range f).mono ?_
  intro w hw
  obtain ⟨q, hq⟩ := hw.scalar
  exact ⟨(⟨w.v, hw.ray⟩, w.j, q), Wall.ext rfl rfl hq⟩

theorem countable_face : {F | s.IsFace F}.Countable := by
  have : Countable {w // s.Step false w} := s.countable_step.to_subtype
  let f : Finset {w // s.Step false w} → Face := fun P => P.map (Function.Embedding.subtype _)
  refine (Set.countable_range f).mono ?_
  intro F hF
  classical
  refine ⟨F.subtype _, ?_⟩
  simpa [f] using (show ∀ x ∈ F, s.Step false x from fun _ => hF.step')

end Shape
end OAI.NumberTheory.BSD.RADCOM.C05
