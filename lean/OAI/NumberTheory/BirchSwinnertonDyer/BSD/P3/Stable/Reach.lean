module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Coast.Harbor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AbelianJoin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES

/-!
# Transfer along a stroke
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {C : Type*} [Category* C] [Abelian C]
variable {A B : Sample p}

attribute [local instance] Abelian.hasFiniteBiproducts

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
variable {V : Type}

variable [LinearOrder ι] [Finite V]
variable {ℓ : ℝ} {bw : ι → ℝ} {fee : V → ℝ → ℝ → ℝ} {U W Fin : C → Prop}

section

variable {j j' : Join A B} {X Y Z : Subtype p ⥤ C}
  (R : j.View X) (S : j.View Y) (T : j.View Z)
  (R' : j'.View X) (S' : j'.View Y)

lemma view_map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    R.map (-1) S f ≫ S.map (-1) T g = R.map (-1) T (f ≫ g) := by
  have e : R.change S f ≫ S.change T g = R.change T (f ≫ g) := by
    ext i
    exact (R.read i).send_comp (S.read i) (T.read i) le_rfl le_rfl f g
  let D := ((Mix.cell A.block B.block).offset (-1)).cochainFunctor (C:=C)
  exact (D.map_comp _ _).symm.trans (congrArg D.map e)

private lemma view_res_map (f : X ⟶ Y) (d : j.Arrow j') :
    R.res (-1) R' d ≫ R'.map (-1) S' f = R.map (-1) S f ≫ S.res (-1) S' d :=
  (((Mix.inclMap d.source.sub d.target.sub).offset (-1)).resWith_naturality
    (X:=R.diagram) (X':=S.diagram) (R.compare R' d) (S.compare S' d)
    (R.change S f) (R'.change S' f) (fun i =>
      ((R.read _).send_res (S.read _) (S'.read i) le_rfl (d.le i) f).trans
        ((R.read _).res_send (R'.read i) (S'.read i) (d.le i) le_rfl f).symm)).symm

private lemma view_source (d : j.Arrow j') :
    R.res (-1) R' d ≫ R'.source (-1) = R.source (-1) := by
  rw [R.res_source]
  exact (congrArg (_ ≫ ·) ((Sample.tower (-1) X).map_id _)).trans (Category.comp_id _)

private lemma view_target (d : j.Arrow j') :
    R.res (-1) R' d ≫ R'.target (-1) = R.target (-1) := by
  rw [R.res_target]
  exact (congrArg (_ ≫ ·) ((Sample.tower (-1) X).map_id _)).trans (Category.comp_id _)

end

namespace Manifest.Hom

omit [Finite V]

open mappingFiber

variable {X Y : Manifest V (CochainComplex C ℤ)} {b : ℤ}

private lemma sum_edges (f : X.Hom Y) (hl : ∀ v, Edges (f.left v) b) :
    Edges f.total b := by
  constructor
  · intro k hk
    let H := homologyFunctor C (.up _) k
    change Mono (H.map _)
    rw [← f.total_post]
    exact Parts.diag_mono _ _ (f.post H).left (fun v => (hl v).mono k hk)
  · intro k hk
    let H := homologyFunctor C (.up _) k
    change Epi (H.map _)
    rw [← f.total_post]
    exact Parts.diag_epi _ _ (f.post H).left (fun v => (hl v).epi k hk)

lemma edges (f : X.Hom Y) (hl : ∀ v, Edges (f.left v) b) (hr : Edges f.right b) :
    Edges f.fiber b := by
  have hs := sum_edges f hl
  constructor
  · intro k hk
    exact ExactPair.four_mono
      (exact₃' _ (k-1) k (by omega)) (exact₁' _ _ _ _)
      (exact₃' _ (k-1) k (by omega)) (exact₁' _ _ _ _) _ _ _ _
      (homologyMap_square f.square _) (δ'_natural ..) (π_natural ..)
      (hs.epi (k-1) (by omega)) (hr.mono _ (by omega)) (hs.mono k hk)
  · intro k hk
    exact ExactPair.four_epi
      (exact₁' _ (k-1) k (by omega)) (exact₂ _ _)
      (exact₁' _ (k-1) k (by omega)) (exact₂ _ _) _ _ _ _
      (δ'_natural _ _ _ _ f.square _ _ _) (π_natural ..) (homologyMap_square f.square _)
      (hr.epi (k-1) (by omega)) (hs.epi k hk) (hr.mono k (by omega))

end Manifest.Hom

namespace Coast

variable {F : Coast p V C} {j j' : Join A B} {a a' : F.Cut A} {b b' : F.Cut B}

/-- A stroke uses a join to push from one cutoff to another. -/
structure Stroke (j : Join A B) (a : F.Cut A) (b : F.Cut B) where
  y : j.View F.Y
  z : j.View F.Z
  read (v : V) : j.View (F.tide v).L
  guard (v : V) : (F.tide v).Guarded (a.level v) (b.level v) j

namespace Stroke

variable (s : Stroke j a b)

def manifest : Manifest V (CochainComplex C ℤ) :=
  .of (fun v => (s.guard v).jet (s.read v)) (s.y.cochain (-1))
    (fun v => (s.guard v).arrow (s.read v) ≫ (s.read v).map (-1) s.y (F.arrow v))

lemma map (v) :
    s.manifest.map v = (s.guard v).arrow (s.read v) ≫ (s.read v).map (-1) s.y (F.arrow v) :=
  rfl

def source : s.manifest.Hom a.simplexManifest where
  left v := (s.guard v).source (s.read v)
  right := s.y.source (-1)
  comm v := by
    rw [Cut.simplexMap, s.map]
    exact (CommSq.vert_comp ⟨(s.guard v).source_arrow (s.read v)⟩
      ⟨((s.read v).map_source (-1) s.y (F.arrow v)).symm⟩).w

def target : s.manifest.Hom b.simplexManifest where
  left v := (s.guard v).target (s.read v)
  right := s.y.target (-1)
  comm v := by
    rw [Cut.simplexMap, s.map]
    exact (CommSq.vert_comp ⟨(s.guard v).target_arrow (s.read v)⟩
      ⟨((s.read v).map_target (-1) s.y (F.arrow v)).symm⟩).w

lemma edges (h : F.Fair ℓ bw fee U W Fin)
    {u w η l : ℝ} (d : Drift ℓ bw u w η l j) :
    Edges s.source.fiber (bnd A B) :=
  s.source.edges (fun v => (s.guard v).edges (s.read v) (h.motion v) d) (h.tested.edges d s.y)

/-- Comparing two strokes when each receiving piece has a direct sender. -/
lemma compare (t : Stroke j' a' b') (d : j.Direct j') (ha : a' ≤ a) (hb : b' ≤ b) :
    ∃ f, f ≫ t.source.fiber = s.source.fiber ≫ Cut.res ha ∧
      f ≫ t.target.fiber = s.target.fiber ≫ Cut.res hb := by
  choose g hg using fun v => (s.guard v).exists_res (s.read v) (t.guard v) (t.read v)
    (ha v) (hb v) d
  let r : s.manifest.Hom t.manifest :=
    { left := g
      right := s.y.res (-1) t.y d.arrow
      comm := fun v => (CommSq.vert_comp ⟨hg v⟩
        ⟨view_res_map (s.read v) s.y (t.read v) t.y (F.arrow v) d.arrow⟩).w }
  refine ⟨r.fiber, r.fiber_sq t.source s.source (Cut.resHom ha) (fun v => ?_)
      ((view_source s.y t.y d.arrow).trans (Category.comp_id _).symm),
    r.fiber_sq t.target s.target (Cut.resHom hb) (fun v => ?_)
      ((view_target s.y t.y d.arrow).trans (Category.comp_id _).symm)⟩
  · change g v ≫ (t.guard v).source _ = (s.guard v).source _ ≫ Depth.Level.res (ha v)
    rw [← cancel_mono (a'.level v).arrow, Category.assoc, Category.assoc, Depth.Level.res_arrow,
      Depth.Guarded.source_arrow, ← Category.assoc, hg, Category.assoc, view_source,
      Depth.Guarded.source_arrow]
  · change g v ≫ (t.guard v).target _ = (s.guard v).target _ ≫ Depth.Level.res (hb v)
    rw [← cancel_mono (b'.level v).arrow, Category.assoc, Category.assoc, Depth.Level.res_arrow,
      Depth.Guarded.target_arrow, ← Category.assoc, hg, Category.assoc, view_target,
      Depth.Guarded.target_arrow]

end Stroke

/-- A stroke with source projection invertible in degree k. -/
structure Run (j : Join A B) (a : F.Cut A) (b : F.Cut B) (k : ℤ) extends Stroke j a b where
  iso : IsIso (homologyMap toStroke.source.fiber k)

namespace Run

variable {k : ℤ} (s : Run j a b k)

/-- Transfer along the run. -/
def send : a.Q k ⟶ b.Q k :=
  have := s.iso
  without_expected_type inv (homologyMap s.source.fiber k) ≫ homologyMap s.target.fiber k

@[reassoc]
lemma source_send : homologyMap s.source.fiber k ≫ s.send = homologyMap s.target.fiber k :=
  have := s.iso
  IsIso.hom_inv_id_assoc (homologyMap s.source.fiber k) (homologyMap s.target.fiber k)

lemma natural (t : Run j' a' b' k) (d : j.Direct j') (ha : a' ≤ a) (hb : b' ≤ b) :
    s.send ≫ Cut.resQ hb k = Cut.resQ ha k ≫ t.send := by
  have := s.iso
  obtain ⟨f, e, e'⟩ := s.compare t.toStroke d ha hb
  erw [← cancel_epi (homologyMap s.source.fiber k), s.source_send_assoc, ← Category.assoc
    (homologyMap s.source.fiber k)]
  unfold Cut.resQ
  erw [← homologyMap_square e, ← homologyMap_square e', Category.assoc, t.source_send]

lemma eq_of_direct (t : Run j' a b k) (d : j.Direct j') : s.send = t.send := by
  simpa only [Cut.resQ_id, Category.id_comp, Category.comp_id] using s.natural t d le_rfl le_rfl

end Run

lemma Fair.run {base : Base ι G} (h : F.Fair ℓ bw fee U W Fin) (hp : Domain base p)
    {k : ℤ} (hk : k < bnd A B - 1)
    {u w η l : ℝ} (d : Drift ℓ bw u w η l j)
    (guard : ∀ v, (F.tide v).Guarded (a.level v) (b.level v) j) :
    Nonempty (Run j a b k) :=
  let s : Stroke j a b :=
    { y := (j.hasView hp h.tested.toSubdivision).some
      z := (j.hasView hp h.tested'.toSubdivision).some
      read v := (j.hasView hp (h.motion v).tested.toSubdivision).some
      guard := guard }
  ⟨⟨s, (s.edges h d).iso k hk⟩⟩

end Coast
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
