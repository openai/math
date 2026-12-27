module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Syntax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Span


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
open CategoryTheory
open Dia

universe u v

/-! ### Cone transposition -/

section

variable {C : Type u} [Category.{v} C]
open DMat

/-- A shifted cone decomposition. -/
structure Fiber (X M : Dia C) (F : DMat X.X M.X) (Y : Dia C)
    extends Biprod X.X M.X Y.X where
  inl_deg : inl.Deg X.deg Y.deg 0
  inr_deg : inr.Deg M.deg Y.deg 1
  fst_deg : fst.Deg Y.deg X.deg 0
  snd_deg : snd.Deg Y.deg M.deg (-1)
  inl_δ : inl ≫ₘ Y.δ = X.δ ≫ₘ inl - F ≫ₘ inr
  inr_δ : inr ≫ₘ Y.δ = -(M.δ ≫ₘ inr)

namespace Fiber

variable {X M M' Y : Dia C} {F : DMat X.X M.X}

lemma δ_snd (y : Fiber X M F Y) :
    Y.δ ≫ₘ y.snd = -(y.fst ≫ₘ F + y.snd ≫ₘ M.δ) := by
  apply y.toBiprod.ext
  · rw [after y.inl_δ]
    simp
  · rw [after y.inr_δ]
    simp

/-- Shift a cone. -/
def fromCone {f : X ⟶ᵈ M} (y : ConeView f Y) :
    Fiber X M f.mat (Y.raise (-1)) where
  toBiprod := y.toBiprod
  inl_deg := y.inl_deg.adjust fun i j h => by rw [deg_raise, h]; simp
  inr_deg := y.inr_deg.adjust fun i j h => by rw [deg_raise, h]; simp
  fst_deg := y.fst_deg.adjust fun i j h => by rw [deg_raise, h]; simp
  snd_deg := y.snd_deg.adjust fun i j h => by rw [deg_raise, h]; simp
  inl_δ := by
    erw [δ_raise, seq_zsmul, y.inl_δ]
    simp [sub_eq_add_neg, add_comm]
  inr_δ := by erw [δ_raise, seq_zsmul, y.inr_δ]; simp

def unraise {f : X ⟶ᵈ M} (y : Fiber (X.raise 1) (M.raise 1) f.mat Y) :
    ConeView f Y where
  inl := -y.inl
  inr := y.inr
  fst := -y.fst
  snd := y.snd
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := y.inr_snd
  total := by simpa using y.total
  inl_deg := y.inl_deg.neg.adjust fun i j h => by rw [deg_raise] at h; omega
  inr_deg := y.inr_deg.adjust fun i j h => by rw [deg_raise] at h; omega
  fst_deg := y.fst_deg.neg.adjust fun i j h => by rw [deg_raise] at h; omega
  snd_deg := y.snd_deg.adjust fun i j h => by rw [deg_raise] at h; omega
  inl_δ := by
    erw [neg_seq, y.inl_δ, δ_raise, zsmul_seq, seq_neg]
    simp [add_comm]
  inr_δ := by erw [y.inr_δ, δ_raise, zsmul_seq]; simp

private lemma iso_cancel (e : M.Iso M') :
    e.hom.mat ≫ₘ e.inv.mat = DMat.id _ :=
  congrArg Hom.mat e.hom_inv

/-- Identify the target. -/
def target (y : Fiber X M F Y) (e : M.Iso M') :
    Fiber X M' (F ≫ₘ e.hom.mat) Y where
  inl := y.inl
  inr := e.inv.mat ≫ₘ y.inr
  fst := y.fst
  snd := y.snd ≫ₘ e.hom.mat
  inl_fst := y.inl_fst
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by
    simp only [DMat.seq_assoc, Biprod.inr_snd_assoc]
    exact iso_cancel e.symm
  total := by simpa [after (iso_cancel e)] using y.total
  inl_deg := y.inl_deg
  inr_deg := e.inv.deg.seq y.inr_deg
  fst_deg := y.fst_deg
  snd_deg := y.snd_deg.seq e.hom.deg
  inl_δ := by simp [y.inl_δ, after (iso_cancel e)]
  inr_δ := by simp [y.inr_δ, after e.inv.closed₀]

/-- Invertible change of splitting by a homotopy and a sign. -/
def shear (y : Fiber X M F Y) {S : DMat X.X M.X}
    (h : DMat X.X M.X)
    (deg : h.Deg X.deg M.deg (-1))
    (boundary : X.δ ≫ₘ h + h ≫ₘ M.δ = F + S) :
    Fiber X M S Y where
  inl := y.inl - h ≫ₘ y.inr
  inr := -y.inr
  fst := y.fst
  snd := -(y.snd + y.fst ≫ₘ h)
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := by apply y.toBiprod.ext <;> simp
  inl_deg := y.inl_deg.sub (deg.seq y.inr_deg)
  inr_deg := y.inr_deg.neg
  fst_deg := y.fst_deg
  snd_deg := (y.snd_deg.add (y.fst_deg.seq deg)).neg
  inl_δ := by
    have h' : h ≫ₘ M.δ = F + S - X.δ ≫ₘ h := eq_sub_of_add_eq' boundary
    simp [y.inl_δ, y.inr_δ, after h', sub_eq_add_neg, add_assoc]
    exact add_comm _ _
  inr_δ := by simp [y.inr_δ]

variable {B D D' : Dia C} {e : B ⟶ᵈ D} {e' : B ⟶ᵈ D'} {A : DMat D.X M.X}

/-- Reassociate. -/
def rotate (x : ConeView e X) (d : Fiber D M A D')
    (y : Fiber X M (x.snd ≫ₘ A) Y)
    (he : e'.mat = e.mat ≫ₘ d.inl) :
    ConeView e' Y where
  inl := x.inl ≫ₘ y.inl
  inr := d.fst ≫ₘ x.inr ≫ₘ y.inl + d.snd ≫ₘ y.inr
  fst := y.fst ≫ₘ x.fst
  snd := y.fst ≫ₘ x.snd ≫ₘ d.inl + y.snd ≫ₘ d.inr
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp [d.total]
  total := by
    apply y.toBiprod.ext
    · apply x.toBiprod.ext <;> simp
    · simp
  inl_deg := x.inl_deg.seq y.inl_deg
  inr_deg := (d.fst_deg.seq (x.inr_deg.seq y.inl_deg)).add (d.snd_deg.seq y.inr_deg)
  fst_deg := y.fst_deg.seq x.fst_deg
  snd_deg := (y.fst_deg.seq (x.snd_deg.seq d.inl_deg)).add (y.snd_deg.seq d.inr_deg)
  inl_δ := by simp [y.inl_δ, after x.inl_δ, he]
  inr_δ := by
    apply d.toBiprod.ext
    · simp [y.inl_δ, y.inr_δ, after x.inr_δ, after d.inl_δ, sub_eq_add_neg]
    · simp [y.inl_δ, y.inr_δ, after d.inr_δ]

end Fiber

variable {B D D' P Z M X Y : Dia C}
    {e : B ⟶ᵈ D} {e' : B ⟶ᵈ D'}
    {g : P ⟶ᵈ Z} {A : DMat D.X M.X}

lemma forced
    (m : ConeView g M)
    (d : Fiber D M A D')
    (low : ∀ i j, Z.deg j ≤ B.deg i)
    (r : DMat Z.X P.X) (split : g.mat ≫ₘ r = DMat.id _)
    (first : e'.mat ≫ₘ d.fst = e.mat)
    (zero : e.mat ≫ₘ A = 0) :
    e'.mat = e.mat ≫ₘ d.inl := by
  have hz : (e'.mat ≫ₘ d.snd) ≫ₘ m.snd = 0 := by
    funext i
    apply ((e'.deg.seq d.snd_deg).seq m.snd_deg i).eq_zero
    intro a h
    specialize low i a.1
    omega
  have hc : B.δ ≫ₘ (e'.mat ≫ₘ d.snd) = -((e'.mat ≫ₘ d.snd) ≫ₘ M.δ) := by
    simp [after e'.closed₀, d.δ_snd, after first, zero]
  have hw : e'.mat ≫ₘ d.snd = 0 := by
    generalize e'.mat ≫ₘ d.snd = w at *
    apply m.toBiprod.ext'
    · have h : B.δ ≫ₘ w ≫ₘ m.snd = 0 := by simp [hz]
      simp [after hc, m.δ_snd, after hz] at h
      simpa [split] using congrArg (· ≫ₘ r) h
    · simp [hz]
  apply d.toBiprod.ext'
  · simp [first]
  · simp [hw]

def transposeAux
    {F : DMat X.X M.X}
    (x : ConeView e X)
    (m : ConeView g M)
    (d : Fiber D M A D')
    (y : Fiber X M F Y)
    (t : DMat B.X P.X) (f : DMat D.X Z.X)
    (sq : e.mat ≫ₘ f = t ≫ₘ g.mat)
    (fl : x.inl ≫ₘ F = t ≫ₘ m.inl)
    (fr : x.inr ≫ₘ F = f ≫ₘ m.inr)
    (u : D ⟶ᵈ P)
    (unit : e.mat ≫ₘ u.mat = t)
    (arm : A = -((f - u.mat ≫ₘ g.mat) ≫ₘ m.inr))
    (low : ∀ i j, Z.deg j ≤ B.deg i)
    (r : DMat Z.X P.X) (split : g.mat ≫ₘ r = DMat.id _)
    (first : e'.mat ≫ₘ d.fst = e.mat) :
    ConeView e' Y :=
  Fiber.rotate x d
    (y.shear (x.snd ≫ₘ u.mat ≫ₘ m.inl)
      (x.snd_deg.seq (u.deg.seq m.inl_deg)) (by
        apply x.toBiprod.ext
        · simp [after x.δ_snd, after unit, fl]
        · simp [after x.δ_snd, m.inl_δ, after u.closed₀, arm, fr]))
    (forced m d low r split first (by simp [arm, after sq, after unit]))

/-- Cone transposition. X is the cone of e : B → D. Replacing X by the
shifted cone Y of `X.nat η` corresponds to replacing D by D', itself built
from D by two mapping cones with a normalization. -/
def transpose {H : C ⥤ C} (η : 𝟭 C ⟶ H) {g : B.map H ⟶ᵈ D.map H}
    (x : ConeView e X)
    (m : ConeView g M)
    (d : Fiber D M A D')
    (y : Fiber X (X.map H) (X.nat η).mat Y)
    (u : D ⟶ᵈ B.map H)
    (r : D.map H ⟶ᵈ B.map H)
    (hg : e.map H = g)
    (unit : e ≫ᵈ u = B.nat η)
    (split : g ≫ᵈ r = (B.map H).id)
    (arm : A = -(((show D ⟶ᵈ D.map H from D.nat η).mat - u.mat ≫ₘ g.mat) ≫ₘ m.inr))
    (first : e'.mat ≫ₘ d.fst = e.mat)
    (low : ∀ i j, D.deg j ≤ B.deg i) :
    ConeView e' Y := by
  subst g
  refine transposeAux x m d (y.target ((x.map H).iso m))
    (B.nat η).mat (D.nat η).mat (DMat.naturality e.mat η) ?_ ?_
    u (congrArg Hom.mat unit) arm low r.mat (congrArg Hom.mat split) first
  · erw [after (DMat.naturality x.inl η), DMat.seq_assoc, (x.map H).inl_iso]
    rfl
  · erw [after (DMat.naturality x.inr η), DMat.seq_assoc, (x.map H).inr_iso]
    rfl

end

/-! ### The cube in slot syntax -/

open Ar Hat

abbrev kernelPoint := Dia.of root

@[instance_reducible] def forkCube (D : Dia Hat) :=
  (D.nat feed).cone.raise (-1)

/-- Seal steps for reduction performance. -/
noncomputable opaque packedCube (D : Dia Hat) :
    { T // T = forkCube D } :=
  ⟨_, rfl⟩

/-- Incidence cube with n faces. -/
@[instance_reducible] def sheet (n : ℕ) : Dia Hat :=
  Nat.rec (kernelPoint.raise 1) (fun _ D => (packedCube D).1) n

lemma sheet_zero : sheet 0 = kernelPoint.raise 1 := rfl

lemma sheet_succ (n) : sheet (n+1) = forkCube (sheet n) :=
  (packedCube _).2

@[instance_reducible] def basePoint : Ar ⥤ Hat :=
  (Functor.const _).obj root

def resetRoot : basePoint ⟶ emb where
  app _ := ()
  naturality _ _ _ := rfl

variable (s : Span)

/-- The bar's evaluator at the initial context. -/
def mark : kernelPoint ⟶ᵈ s.D.map emb :=
  s.e.map basePoint ≫ᵈ s.D.nat resetRoot

lemma e_seed : s.e.map constEmpty ≫ᵈ s.D.nat seed = s.e := by
  have he : point.nat seed = point.id :=
    congrArg ofHom ((Subsingleton.elim (𝟙 Ar.empty) (seed.app Ar.empty)).symm)
  refine (naturality₀ s.e seed).trans ?_
  erw [he, s.reset_e, Hom.id_post]

lemma e_seeded : s.e.map constEmpty ≫ᵈ s.D.nat seeded = s.g := by
  change s.e.map constEmpty ≫ᵈ s.D.nat seed ≫ᵈ s.f.map reset = _
  erw [← Hom.post_assoc, e_seed]
  rfl

lemma mark_g : (mark s).map freshen = s.g.map emb := by
  unfold mark
  erw [Hom.map_post, ← e_seeded, Hom.map_post]
  rfl

lemma mark_post (Z : Dia Ar) (f : s.D ⟶ᵈ Z) :
    mark s ≫ᵈ f.map emb =
    (s.e ≫ᵈ f.map reset).map basePoint ≫ᵈ Z.nat resetRoot := by
  rfl

lemma mark_unit : mark s ≫ᵈ s.u.map emb = kernelPoint.nat feed := by
  erw [mark_post, s.split, Hom.map_id, Hom.id_post]
  rfl

lemma mark_next : mark s.next ≫ᵈ s.nextI.map emb = mark s := by
  erw [mark_post, s.nextEI]
  rfl

lemma mark_zero : mark .zero = kernelPoint.nat feed := by
  rfl

lemma low_next (h : ∀ j, s.D.deg j ≤ 0) :
    ∀ j, s.next.D.deg j ≤ 0 := by
  rintro (j|(_|j))
  · change s.D.deg j + 1 + -1 ≤ 0
    specialize h j
    omega
  · exact le_refl _
  · change s.D.deg j + -1 ≤ 0
    specialize h j
    omega

lemma low_spans (d) : ∀ j, (spans d).D.deg j ≤ 0 := by
  induction d with
  | zero => exact fun _ => le_refl _
  | succ d ih =>
    change ∀ j, (spans d).step.tip.D.deg j ≤ 0
    rw [Span.step_eq]
    exact low_next _ ih

lemma split_g :
    s.g.map emb ≫ᵈ s.leav.map emb = (point.map emb).id := by
  rw [← Hom.map_post, s.g_leav, Hom.map_id]

lemma arm_eq :
    (s.arm.map emb).mat = -(((s.f.map emb).mat -
      (s.u.map emb).mat ≫ₘ (s.g.map emb).mat) ≫ₘ (s.g.view.map emb).inr) := by
  rw [Span.arm, s.face_id]
  erw [Hom.map_neg, Hom.map_post, Hom.map_sub, Hom.map_post]
  rfl

lemma mark_first : (mark s.next).mat ≫ₘ (s.arm.view.map emb).fst = (mark s).mat := by
  have h : (s.nextI.map emb).mat = (s.arm.view.map emb).fst := by
    erw [Hom.mat_map, Span.nextI, Span.shiftPi_mat]
    rfl
  erw [← h]
  exact congrArg Hom.mat (mark_next s)

def cap_next (low : ∀ j, s.D.deg j ≤ 0)
    {X} (x : ConeView (mark s) X) :
    ConeView (mark s.next) (forkCube X) :=
  transpose feed x (s.g.view.map emb)
    (Fiber.fromCone (s.arm.view.map emb))
    (Fiber.fromCone (X.nat feed).view)
    (s.u.map emb) (s.leav.map emb)
    (mark_g s) (mark_unit s) (split_g s)
    (arm_eq s) (mark_first s)
    (fun _ j => low j)

def cap_zero : ConeView (mark .zero) (forkCube (sheet 0)) :=
  Fiber.unraise (Fiber.fromCone ((sheet 0).nat feed).view)

/-- The incidence cube is a cone on the evaluator at the initial context. -/
def cap (d : ℕ) :
    ConeView (mark (spans d)) (sheet (d+1)) :=
  Nat.rec (motive := fun n => ConeView (mark (spans n)) (sheet (n+1)))
    (by rw [sheet_succ]; exact cap_zero)
    (fun n ih => by
      change ConeView (mark (spans n).step.tip) _
      rw [Span.step_eq, sheet_succ]
      exact cap_next _ (low_spans n) ih)
    d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
