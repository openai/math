import OAI.Geometry.Manifold.Gluing.ClosedSpan
import OAI.Geometry.Manifold.Gluing.SmoothStructure

/-!
Gluing two corners along one face gives a collared manifold whose boundary is obtained by gluing the
remaining faces.
-/

/-! ## The interval factors for smooth collars -/

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology Function _root_.Manifold
open scoped ContDiff
noncomputable section

abbrev realLine : SmoothStructure ℝ 1 := SmoothStructure.self ℝ (Module.finrank_self ℝ)

abbrev openInterval (s t : ℝ) : Opens ℝ := ⟨Ioo s t, isOpen_Ioo⟩

abbrev intervalAtlas (s t : ℝ) := realLine.restrict (openInterval s t)

abbrev unitIntervalAtlas : SmoothStructure OpenUnit 1 := intervalAtlas 0 1

abbrev bandAtlas : SmoothStructure Band 1 := intervalAtlas (-1) 1

abbrev openUnitInterval : OpenManifold 1 := ⟨OpenUnit, unitIntervalAtlas⟩

abbrev openBand : OpenManifold 1 := ⟨Band, bandAtlas⟩

abbrev posBand := Band.pos ∘ toHalf

abbrev negBand := Band.neg ∘ toHalf

theorem localDiffeo_val (s t) :
    (intervalAtlas s t).LocalDiffeo realLine (Subtype.val : Ioo s t → ℝ) :=
  SmoothStructure.localDiffeoAt_inclusion (openInterval s t)

theorem localDiffeo_posBand : unitIntervalAtlas.LocalDiffeo bandAtlas posBand :=
  fun x => SmoothStructure.cancel_left (localDiffeo_val (-1) 1 (posBand x)) (Subtype.val_injective)
    (localDiffeo_val 0 1 x)

lemma reflect_smooth : bandAtlas.SmoothMap bandAtlas Band.reflect :=
  fun x => SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val (-1) 1 (Band.reflect x))
    (Subtype.val_injective)
    (((show ContMDiff realLine.I realLine.I ∞ (fun x : ℝ => -x) from by
        change ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞ _
        exact (show ContDiff ℝ ∞ (fun x : ℝ => -x) from contDiff_neg).contMDiff) ((x : Band) : ℝ)).comp x
      (IsLocalDiffeomorphAt.contMDiffAt (localDiffeo_val _ _ x)))

def reflection : bandAtlas.Diffeo bandAtlas where
  toEquiv := Band.reflect
  contMDiff_toFun := reflect_smooth
  contMDiff_invFun := reflect_smooth

lemma localDiffeo_negBand : unitIntervalAtlas.LocalDiffeo bandAtlas negBand :=
  SmoothStructure.LocalDiffeo.comp localDiffeo_posBand reflection.isLocalDiffeomorph

lemma Band.exists_toHalf {t : Half} (h : t ≠ 0) : ∃ u, toHalf u = t :=
  ⟨⟨t, Half.coe_gt_of_ne_zero h, t.property.2⟩, rfl⟩

-- Maps on the smooth interiors.
variable {A : Type} [TopologicalSpace A] {n : ℕ}

abbrev positiveSide : A × OpenUnit → A × Band := Prod.map id posBand

abbrev negativeSide : A × OpenUnit → A × Band := Prod.map id negBand

lemma localDiffeo_positiveSide (P : SmoothStructure A n) :
    (P.prod unitIntervalAtlas).LocalDiffeo (P.prod bandAtlas) positiveSide :=
  SmoothStructure.LocalDiffeo.prod P.id_local localDiffeo_posBand

lemma localDiffeo_negativeSide (P : SmoothStructure A n) :
    (P.prod unitIntervalAtlas).LocalDiffeo (P.prod bandAtlas) negativeSide :=
  SmoothStructure.LocalDiffeo.prod P.id_local localDiffeo_negBand

lemma isOpenEmbedding_positiveSide : IsOpenEmbedding (positiveSide : A × OpenUnit → A × Band) :=
  IsOpenEmbedding.id.prodMap Band.open_pos

lemma isOpenEmbedding_negativeSide : IsOpenEmbedding (negativeSide : A × OpenUnit → A × Band) :=
  IsOpenEmbedding.id.prodMap Band.open_neg

end

end OAI.Geometry.Manifold.Gluing

/-!
## Fibred-boundary bodies

Here the entire boundary has a single smooth structure, and a single body uses it as a
collar face.
-/

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology Filter _root_.Manifold Function
open scoped ContDiff
noncomputable section
variable {X Y Z A M : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace A] [TopologicalSpace M] {m n : ℕ}
variable {B : OpenManifold n}
namespace Patch
variable (P : Patch X m)

variable {f : Y → X}

def pull (f : Y → X) (h : ∀ x, f x ∈ range P.f) (x : Y) : P.domain.X := (h x).choose

omit [TopologicalSpace Y] in
@[simp]
theorem map_pull (h : ∀ x, f x ∈ range P.f) (x) : P.f (P.pull f h x) = f x := (h x).choose_spec

lemma match_of_sides (Q : Patch X m) (K : SmoothStructure Y n) {s : Y → P.domain.X}
    {t : Y → Q.domain.X}
    (L : K.LocalDiffeo P.domain.atlas s) (R : K.LocalDiffeo Q.domain.atlas t) (h : ∀ z,
        P.f (s z) = Q.f (t z))
    (all : ∀ (z : Q.domain.X), Q.f z ∈ range P.f → z ∈ range t) : P.Compatible Q := by
  intro x y e
  obtain ⟨z, rfl⟩ := all y ⟨x, e⟩
  obtain rfl : x = s z := P.open_emb.injective (e.trans (h z).symm)
  exact common K (L _) (R _) h

end Patch

structure CollaredManifold (M : Type) [TopologicalSpace M] (B : OpenManifold n) where
  collar : Collar B.X M
  inner : Patch M (n+1)
  mem_inner_iff (x : M) : x ∈ range inner.f ↔ x ∉ range collar.boundary
  collar_local : (B.atlas.prod unitIntervalAtlas).LocalDiffeo inner.domain.atlas
    (inner.pull collar.inside fun x => (mem_inner_iff _).2 (collar.inside_away x))

namespace CollaredManifold
variable (P : CollaredManifold M B)

-- Common patch maps.

def innerCollar (x : B.X × OpenUnit) : P.inner.domain.X :=
  P.inner.pull P.collar.inside (fun x => (P.mem_inner_iff _).2 (P.collar.inside_away x)) x

theorem innerCollar_local :
    (B.atlas.prod unitIntervalAtlas).LocalDiffeo P.inner.domain.atlas P.innerCollar :=
  P.collar_local

@[simp] theorem map_innerCollar (x : B.X × OpenUnit) :
    P.inner.f (P.innerCollar x) = P.collar.inside x :=
  P.inner.map_pull ..

lemma inner_not_boundary (x : P.inner.domain.X) : P.inner.f x ∉ range P.collar.boundary :=
  (P.mem_inner_iff _).1 (mem_range_self _)

lemma inner_or_boundary (x : M) : x ∈ range P.inner.f ∨ x ∈ range P.collar.boundary := by
  rw [P.mem_inner_iff]; exact (Classical.em _).symm

end CollaredManifold
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology Function _root_.Manifold
open scoped ContDiff
noncomputable section
variable {X Y M A W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] [TopologicalSpace W] [TopologicalSpace M]
variable {n : ℕ}

/-- Three patches, corresponding to the seam and the two adjacent pieces. The complement of the
seam central cross-section is the disjoint union of the left and right patches. This lemma
glues with an abstract description of the overlap to the seam patch, used for both ordinary
and cornered bodies. -/
structure SeamAtlas (L C R : Patch X n) : Prop where
  left : L.Compatible C
  right : R.Compatible C
  separate : ∀ x y, L.f x ≠ R.f y
  covers : ∀ p : X, p ∈ range L.f ∨ p ∈ range R.f ∨ p ∈ range C.f

namespace SeamAtlas
variable {L C R : Patch X n} (D : SeamAtlas L C R)

abbrev Index := Option Bool

variable (L C R) in
def patch : Index → Patch X n
| Option.none => C
| Option.some false => L
| Option.some true => R

def patchAtlas : PatchAtlas X n Index where
  patch := patch L C R
  onto p := by
    rcases D.covers p with h | h | h
    exact ⟨some false, h⟩; exact ⟨some true, h⟩; exact ⟨none, h⟩
  agrees := by
    have h : L.Compatible R := fun x y p => (D.separate x y p).elim
    rintro (_|(_|_))
    all_goals rintro (_|(_|_))
    all_goals first
      | exact L.compatible_self | exact C.compatible_self | exact R.compatible_self
      | exact D.left | exact D.left.rev | exact D.right | exact D.right.rev
      | exact h | exact h.rev

def atlas : SmoothStructure X n := D.patchAtlas.atlas

theorem local_left : L.domain.atlas.LocalDiffeo D.atlas L.f := D.patchAtlas.localDiffeo (some false)

theorem local_right : R.domain.atlas.LocalDiffeo D.atlas R.f := D.patchAtlas.localDiffeo (some true)

theorem local_middle : C.domain.atlas.LocalDiffeo D.atlas C.f := D.patchAtlas.localDiffeo none

-- Verify hypotheses by parametrized side.
variable {Y' : Type} [TopologicalSpace Y'] {k l : ℕ}

lemma of_overlaps (P : SmoothStructure Y k) (Q : SmoothStructure Y' l) {p : Y → C.domain.X}
    {q : Y' → C.domain.X}
    {s : Y → L.domain.X} {t : Y' → R.domain.X}
    (hp : P.LocalDiffeo C.domain.atlas p) (hq : Q.LocalDiffeo C.domain.atlas q)
    (hs : P.LocalDiffeo L.domain.atlas s) (ht : Q.LocalDiffeo R.domain.atlas t)
    (u : ∀ x, L.f (s x) = C.f (p x)) (v : ∀ y, R.f (t y) = C.f (q y))
    (shared : ∀ x : C.domain.X, x ∈ range p ∨ x ∈ range q ∨ C.f x ∉ (range L.f ∪ range R.f))
    (disj : ∀ x y, L.f x ≠ R.f y)
    (onto : ∀ w : X, w ∈ range L.f ∨ w ∈ range R.f ∨ w ∈ range C.f) : SeamAtlas L C R := by
  refine ⟨Patch.match_of_sides L C P hs hp u (fun x hx => ?_),
          Patch.match_of_sides R C Q ht hq v (fun x hx => ?_), disj, onto⟩
  · rcases shared x with h|⟨y,rfl⟩|h
    · exact h
    · obtain ⟨z, h⟩ := hx; exact (disj _ _ (h.trans (v y).symm)).elim
    exact (h (Or.inl hx)).elim
  rcases shared x with ⟨y,rfl⟩|h|h
  · obtain ⟨z, h⟩ := hx; exact (disj _ _ ((u y).trans h.symm)).elim
  · exact h
  exact (h (Or.inr hx)).elim

end SeamAtlas

-- Collar patch sides decomposition.
omit [TopologicalSpace A] in
lemma band_cases (x : A × Band) : x ∈ range negativeSide ∨ x ∈ range positiveSide ∨ x.2 = 0 := by
  rcases x with ⟨x, u⟩
  cases Band.pos_or_neg u with
  | inr h =>
    obtain ⟨z, rfl⟩ := h
    by_cases k : z = 0
    · subst z; exact Or.inr <| Or.inr Band.neg_zero
    obtain ⟨z, rfl⟩ := Band.exists_toHalf k; exact Or.inl ⟨(x, z), rfl⟩
  | inl h =>
    obtain ⟨z, rfl⟩ := h
    by_cases k : z = 0
    · subst z; exact Or.inr <| Or.inr Band.pos_zero
    obtain ⟨z,rfl⟩ := Band.exists_toHalf k; exact Or.inr <| Or.inl ⟨(x,z),rfl⟩

namespace Collar
variable {T : Collar A X} {S : Collar A Y}
  {i : X → W} {j : Y → W} (F : (T.span S).IsPushout i j)

-- Open tube maps.
omit [TopologicalSpace W] in
lemma bridge_negativeSide (z : A × OpenUnit) :
    Collar.collarBridge T S (i := i) (j := j) (negativeSide z) = i (T.inside z) :=
  collarBridge_neg T S (z.1, toHalf z.2)

include F
lemma bridge_positiveSide (z : A × OpenUnit) :
    Collar.collarBridge T S (i := i) (j := j) (positiveSide z) = j (S.inside z) :=
  collarBridge_pos T S F (z.1, toHalf z.2)

omit F [TopologicalSpace W] in
lemma bridge_zero (x : A) :
    Collar.collarBridge T S (i := i) (j := j) (x, 0) = i (T.boundary x) := by
  rw [show ((x, (0 : Band))) = intoL (x, 0) from Prod.ext rfl Band.neg_zero.symm, collarBridge_neg ..]; rfl

end Collar

namespace CollaredManifold
variable {B : OpenManifold n} (L : CollaredManifold X B) (R : CollaredManifold Y B)
  {i : X → W} {j : Y → W} (F : (L.collar.span R.collar).IsPushout i j)

def leftPatch : Patch W (n+1) :=
  ⟨L.inner.domain, i ∘ L.inner.f, F.isOpenEmbedding_off_seam L.inner.open_emb L.inner_not_boundary⟩

def rightPatch : Patch W (n+1) :=
  ⟨R.inner.domain, j ∘ R.inner.f, F.flip.isOpenEmbedding_off_seam R.inner.open_emb
      R.inner_not_boundary⟩

def seamPatch : Patch W (n+1) :=
  ⟨B.prod openBand, L.collar.collarBridge R.collar, L.collar.tube_open R.collar F⟩

theorem seamAtlas : SeamAtlas (leftPatch L R F) (seamPatch L R F) (rightPatch L R F) := by
  refine SeamAtlas.of_overlaps (B.atlas.prod unitIntervalAtlas) (B.atlas.prod unitIntervalAtlas)
    (localDiffeo_negativeSide B.atlas) (localDiffeo_positiveSide B.atlas) L.innerCollar_local R.innerCollar_local (fun z => ?_) (fun z => ?_)
    ?_ (fun x y h => ?_) (fun w => ?_)
  · change i (L.inner.f (L.innerCollar z)) = _
    rw [L.map_innerCollar]; exact (Collar.bridge_negativeSide _).symm
  · change j (R.inner.f (R.innerCollar z)) = _
    rw [R.map_innerCollar]; exact (Collar.bridge_positiveSide F _).symm
  · rintro ⟨x, u⟩
    rcases band_cases (x,u) with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h)
    right; right; rw [show u = 0 from h]
    rintro (⟨a,H⟩|⟨a,H⟩)
    · change i (L.inner.f a) = L.collar.collarBridge R.collar (x, 0) at H
      rw [Collar.bridge_zero] at H; exact L.inner_not_boundary a ⟨x, F.closed_left.injective H.symm⟩
    · change j (R.inner.f a) = L.collar.collarBridge R.collar (x, 0) at H
      rw [Collar.bridge_zero, (show i (L.collar.boundary x) =
            j (R.collar.boundary x) from F.commutes x)] at H
      exact R.inner_not_boundary a ⟨x, F.closed_right.injective H.symm⟩
  · exact L.inner_not_boundary x ((F.mem_right_iff _).1 ⟨_, h.symm⟩)
  · rcases F.onto w with ⟨w,rfl⟩|⟨w,rfl⟩
    · rcases L.inner_or_boundary w with ⟨x,rfl⟩|⟨x,rfl⟩
      exact Or.inl ⟨_, rfl⟩; exact Or.inr (Or.inr ⟨(x, 0), Collar.bridge_zero _⟩)
    · rcases R.inner_or_boundary w with ⟨x,rfl⟩|⟨x,rfl⟩
      exact Or.inr (Or.inl ⟨_, rfl⟩); exact Or.inr (Or.inr ⟨(x, 0), (Collar.bridge_zero _).trans (F.commutes x)⟩)

/-- The resulting dimension n+1 smooth atlas. -/
def gluedAtlas : SmoothStructure W (n+1) := (seamAtlas L R F).atlas

lemma left_loc : L.inner.domain.atlas.LocalDiffeo (gluedAtlas L R F) (i ∘ L.inner.f) :=
  (seamAtlas L R F).local_left

lemma right_loc : R.inner.domain.atlas.LocalDiffeo (gluedAtlas L R F) (j ∘ R.inner.f) :=
  (seamAtlas L R F).local_right

lemma collar_loc :
    (B.atlas.prod bandAtlas).LocalDiffeo (gluedAtlas L R F) (L.collar.collarBridge (i := i)
        (j := j) R.collar) :=
  (seamAtlas L R F).local_middle

end CollaredManifold
end

end OAI.Geometry.Manifold.Gluing

/-! A given collar is used over each face, with product coordinates in the overlap near the
joint. This is a body **before** rounding corners. -/

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology Function _root_.Manifold
open scoped ContDiff
noncomputable section
variable {M X Y T : Type} [TopologicalSpace M] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace T] {n : ℕ}

structure CornerCollars (M : Type) [TopologicalSpace M] (r : Collar T X) (b : Collar T Y) where
  red : Collar X M
  blue : Collar Y M
  overlap_iff : ∀ x y t u, red.map (x, t) = blue.map (y, u) ↔ ∃ k : T, r.map (k, u) = x ∧ b.map (k, t) = y

namespace CornerCollars
variable {r : Collar T X} {b : Collar T Y}
variable (L : CornerCollars M r b)

def swap : CornerCollars M b r where
  red := L.blue
  blue := L.red
  overlap_iff x y t u := by rw [eq_comm, L.overlap_iff]; simp_rw [@and_comm _ (_ = x)]

lemma commutes (x t y) : L.red.map (r.map (x, t), y) = L.blue.map (b.map (x, y), t) :=
  (L.overlap_iff ..).2 ⟨_, rfl, rfl⟩

lemma mem_blue_iff (x t) : L.red.map (x, t) ∈ range L.blue.boundary ↔ x ∈ range r.boundary := by
  constructor
  · rintro ⟨y, e⟩; obtain ⟨x, H, -⟩ := (L.overlap_iff ..).1 e.symm; exact ⟨_, H⟩
  rintro ⟨x, rfl⟩; exact ⟨_, (L.commutes x 0 t).symm⟩

theorem corner_eq (x : T) : L.red.boundary (r.boundary x) = L.blue.boundary (b.boundary x) :=
  L.commutes x 0 0

def faces : Set M := range L.red.boundary ∪ range L.blue.boundary

lemma isClosed_faces : IsClosed L.faces := L.red.closed.union L.blue.closed

lemma faces_swap : L.swap.faces = L.faces := union_comm _ _

lemma mem_faces_iff (x : X) (t : Half) :
    L.red.map (x, t) ∈ L.faces ↔ t = 0 ∨ x ∈ range r.boundary :=
  or_congr L.red.mem_boundary_iff (L.mem_blue_iff x t)

variable {K : OpenManifold n} {R : CollaredManifold X K} {B : CollaredManifold Y K}

def innerCollar (L : CornerCollars M R.collar B.collar) : R.inner.domain.X × OpenUnit → M :=
  L.red.map ∘ Prod.map R.inner.f toHalf

lemma innerCollar_not_faces (L : CornerCollars M R.collar B.collar)
    (x : R.inner.domain.X × OpenUnit) :
    L.innerCollar x ∉ L.faces := by
  intro e; exact ((L.mem_faces_iff _ _).1 e).elim (toHalf_ne_zero _) (R.inner_not_boundary _)

end CornerCollars

variable {K : OpenManifold n} {L : CollaredManifold X K} {R : CollaredManifold Y K}

structure Corner (M : Type) [TopologicalSpace M] (L : CollaredManifold X K)
    (R : CollaredManifold Y K) extends CornerCollars M L.collar R.collar where
  inner : Patch M (n+2)
  range_iff : ∀ x, x ∈ range inner.f ↔ x ∉ toCornerCollars.faces
  red_local : (L.inner.domain.atlas.prod unitIntervalAtlas).LocalDiffeo inner.domain.atlas
    (inner.pull toCornerCollars.innerCollar fun x => (range_iff _).2 (toCornerCollars.innerCollar_not_faces _))
  blue_local : (R.inner.domain.atlas.prod unitIntervalAtlas).LocalDiffeo inner.domain.atlas
    (inner.pull toCornerCollars.swap.innerCollar fun x => (range_iff _).2 (by rw [← toCornerCollars.faces_swap]; exact toCornerCollars.swap.innerCollar_not_faces _))

namespace Corner
variable (D : Corner M L R)

def swap : Corner M R L where
  toCornerCollars := D.toCornerCollars.swap
  inner := D.inner
  range_iff x := by rw [D.range_iff,D.toCornerCollars.faces_swap]
  red_local := D.blue_local
  blue_local := D.red_local

lemma inner_not_faces (x : D.inner.domain.X) : D.inner.f x ∉ D.toCornerCollars.faces :=
  (D.range_iff _).1 (mem_range_self _)

lemma inner_not_red (x : D.inner.domain.X) : D.inner.f x ∉ range D.red.boundary :=
  fun h => D.inner_not_faces x (Or.inl h)

def innerCollar : L.inner.domain.X × OpenUnit → D.inner.domain.X :=
  D.inner.pull D.toCornerCollars.innerCollar fun _ => (D.range_iff _).2
    (D.toCornerCollars.innerCollar_not_faces _)

lemma map_innerCollar (x : L.inner.domain.X × OpenUnit) :
    D.inner.f (D.innerCollar x) = D.red.map (L.inner.f x.1, toHalf x.2) :=
  D.inner.map_pull ..

lemma local_innerCollar :
    (L.inner.domain.atlas.prod unitIntervalAtlas).LocalDiffeo D.inner.domain.atlas D.innerCollar :=
      D.red_local

end Corner
end

end OAI.Geometry.Manifold.Gluing

/-! ## Seam sewing removing a joint -/

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology Function _root_.Manifold
open scoped ContDiff
noncomputable section
variable {M N X B C K W Z : Type} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace K]
  [TopologicalSpace W] [TopologicalSpace Z]

variable {r : Collar K X} {b : Collar K B} {c : Collar K C} {L : CornerCollars M r b}
  {R : CornerCollars N r c}

structure CornerGluing (L : CornerCollars M r b) (R : CornerCollars N r c) (W Z : Type)
    [TopologicalSpace W] [TopologicalSpace Z] where
  i : M → W
  j : N → W
  p : B → Z
  q : C → Z
  pushout : (L.red.span R.red).IsPushout i j
  boundaryPushout : (b.span c).IsPushout p q

namespace CornerGluing
variable (D : CornerGluing L R W Z)

def canonical (L : CornerCollars M r b) (R : CornerCollars N r c) :
    CornerGluing L R (L.red.span R.red).Pushout (b.span c).Pushout where
  i := (L.red.span R.red).inl
  j := (L.red.span R.red).inr
  p := (b.span c).inl
  q := (b.span c).inr
  pushout := (L.red.span R.red).isPushout
  boundaryPushout := (b.span c).isPushout

abbrev swap : CornerGluing R L W Z := ⟨D.j, D.i, D.q, D.p, D.pushout.flip, D.boundaryPushout.flip⟩

def collarMap : Z × Half → W :=
  (D.boundaryPushout.product ↑Half).desc (D.i ∘ L.blue.map) (D.j ∘ R.blue.map)

variable (L R) in
lemma collarEmbedding :
    ((b.span c).prod ↑Half).Embedding (L.red.span R.red) r.map L.blue.map R.blue.map := by
  refine ⟨L.blue.emb.injective, R.blue.emb.injective, fun s => ?_, fun s => ?_, ?_, ?_⟩
  · exact L.swap.commutes s.1 0 s.2
  · exact R.swap.commutes s.1 0 s.2
  · rintro ⟨v, t⟩ h; obtain ⟨x, rfl⟩ := (L.swap.mem_blue_iff v t).1 h
    exact ⟨(x, t), rfl⟩
  · rintro ⟨v, t⟩ h; obtain ⟨x, rfl⟩ := (R.swap.mem_blue_iff v t).1 h
    exact ⟨(x, t), rfl⟩

lemma collarMap_left (x t) : D.collarMap (D.p x, t) = D.i (L.blue.map (x, t)) :=
  (D.boundaryPushout.product ↑Half).desc_left (x, t)

lemma collarMap_right (x t) : D.collarMap (D.q x, t) = D.j (R.blue.map (x, t)) :=
  (D.boundaryPushout.product ↑Half).desc_right ((collarEmbedding L R).commutes D.pushout) (x, t)

lemma isOpenEmbedding_collarMap : IsOpenEmbedding D.collarMap :=
  (collarEmbedding L R).isOpenEmbedding (D.boundaryPushout.product ↑Half) D.pushout
  (fun w => D.collarMap_left w.1 w.2) (fun w => D.collarMap_right w.1 w.2) L.blue.emb R.blue.emb

omit [TopologicalSpace K] [TopologicalSpace W] in
lemma comp_zeroSection (f : K → W) :
    (Prod.map f id) ⁻¹' (range (zeroSection : W → W × Half)) = range (zeroSection : K → K ×
        Half) := by
  ext ⟨x, t⟩; constructor
  · rintro ⟨y, e⟩; exact ⟨x, Prod.ext rfl (congrArg (Prod.snd : W × Half → _) e)⟩
  rintro ⟨z, e⟩; rw [← e]; exact mem_range_self (f z)

lemma preimage_left_boundary :
    D.i ⁻¹' (range (D.collarMap ∘ zeroSection)) = range L.blue.boundary := by
  rw [range_comp, (collarEmbedding L R).preimage_image_left (D.boundaryPushout.product ↑Half)
      D.pushout (fun w => D.collarMap_left w.1 w.2) (fun w => D.collarMap_right w.1 w.2),
      comp_zeroSection, ← range_comp]; rfl

lemma preimage_right_boundary :
    D.j ⁻¹' (range (D.collarMap ∘ zeroSection)) = range R.blue.boundary := by
  rw [range_comp, (collarEmbedding L R).preimage_image_right (D.boundaryPushout.product ↑Half)
      D.pushout (fun w => D.collarMap_left w.1 w.2) (fun w => D.collarMap_right w.1 w.2),
      comp_zeroSection, ← range_comp]; rfl

def boundary : Collar Z W where
  map := D.collarMap
  emb := D.isOpenEmbedding_collarMap
  closed := (D.pushout.isClosed_iff _).2 (by rw [D.preimage_left_boundary, D.preimage_right_boundary]; exact ⟨L.blue.isClosedEmbedding_boundary.isClosed_range, R.blue.isClosedEmbedding_boundary.isClosed_range⟩)

lemma overlap (x t u) : D.boundary.map (b.collarBridge c (i := D.p) (j := D.q) (x, t), u) =
    L.red.collarBridge R.red (i := D.i) (j := D.j) (r.map (x, u), t) := by
  change D.collarMap _ = _
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [(show b.collarBridge c (i := D.p) (j := D.q) (x, Band.pos t) = D.q (c.map (x, t)) from
           Collar.collarBridge_pos b c D.boundaryPushout (x, t)), D.collarMap_right]
    exact (congrArg D.j (R.commutes x u t).symm).trans (Collar.collarBridge_pos _ _ D.pushout
        (r.map (x, u), t)).symm
  rw [(show b.collarBridge c (i := D.p) (j := D.q) (x, Band.neg t) = D.p (b.map (x, t)) from
         Collar.collarBridge_neg b c (x, t)), D.collarMap_left]
  exact (congrArg D.i (L.commutes x u t).symm).trans (Collar.collarBridge_neg _ _ (r.map (x, u),
        t)).symm

-- Interior open set for the resulting body.

def interiorSet : Opens W := ⟨(range D.boundary.boundary)ᶜ, D.boundary.closed.isOpen_compl⟩

lemma left_mem_interior (x) : D.i x ∈ D.interiorSet ↔ x ∉ range L.blue.boundary := by
  rw [← D.preimage_left_boundary]; rfl

lemma right_mem_interior (x) : D.j x ∈ D.interiorSet ↔ x ∉ range R.blue.boundary := by
  rw [← D.preimage_right_boundary]; rfl

end CornerGluing
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set _root_.Topology TopologicalSpace Function _root_.Manifold
open scoped ContDiff
noncomputable section
variable {M N X B C W Z : Type} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace W] [TopologicalSpace Z] {n : ℕ}

/-- Narrow the target preserving full open embedding. -/
def Patch.restrict (P : Patch X n) (U : Opens X) (h : range P.f ⊆ U) : Patch U n where
  domain := P.domain
  f x := ⟨P.f x, h (mem_range_self _)⟩
  open_emb := (IsOpenEmbedding.of_comp_iff _ U.2.isOpenEmbedding_subtypeVal).mp P.open_emb

variable {K : OpenManifold n} {r : CollaredManifold X K} {b : CollaredManifold B K}
  {c : CollaredManifold C K}
  {L : Corner M r b} {R : Corner N r c}
variable (D : CornerGluing L.toCornerCollars R.toCornerCollars W Z)
namespace CornerGluing

def leftPatch : Patch D.interiorSet (n+2) :=
  (Patch.mk L.inner.domain (D.i ∘ L.inner.f) (D.pushout.isOpenEmbedding_off_seam L.inner.open_emb
        L.inner_not_red)).restrict D.interiorSet
    (by rintro x ⟨v, rfl⟩; exact (D.left_mem_interior _).2 (L.swap.inner_not_red v))

def rightPatch : Patch D.interiorSet (n+2) :=
  (Patch.mk R.inner.domain (D.j ∘ R.inner.f) (D.pushout.flip.isOpenEmbedding_off_seam
        R.inner.open_emb R.inner_not_red)).restrict D.interiorSet
    (by rintro x ⟨v, rfl⟩; exact (D.right_mem_interior _).2 (R.swap.inner_not_red v))

def seamMap : r.inner.domain.X × Band → W :=
  L.red.collarBridge R.red (i := D.i) (j := D.j) ∘ Prod.map r.inner.f id

lemma seamMap_left (t : r.inner.domain.X) (x : Half) :
    D.seamMap (t, Band.neg x) = D.i (L.red.map (r.inner.f t, x)) := Collar.collarBridge_neg _ _
      (r.inner.f t, x)

lemma seamMap_right (t : r.inner.domain.X) (x : Half) :
    D.seamMap (t, Band.pos x) = D.j (R.red.map (r.inner.f t, x)) :=
      Collar.collarBridge_pos _ _ D.pushout (r.inner.f t, x)

lemma seamMap_zero_left (t : r.inner.domain.X) :
    D.seamMap (t, 0) = D.i (L.red.boundary (r.inner.f t)) := Collar.bridge_zero _

lemma seamMap_zero_right (t : r.inner.domain.X) :
    D.seamMap (t, 0) = D.j (R.red.boundary (r.inner.f t)) := D.seamMap_right t 0

lemma seamMap_into_interior : range D.seamMap ⊆ D.interiorSet := by
  rintro x ⟨⟨v, t⟩, rfl⟩
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [D.seamMap_right]; exact (D.right_mem_interior _).2 fun h => r.inner_not_boundary v ((R.toCornerCollars.mem_blue_iff _ _).1 h)
  rw [D.seamMap_left]; exact (D.left_mem_interior _).2 fun h => r.inner_not_boundary v ((L.toCornerCollars.mem_blue_iff _ _).1 h)

def seamPatch : Patch D.interiorSet (n+2) :=
  (Patch.mk (r.inner.domain.prod openBand) D.seamMap ((Collar.tube_open _ _ D.pushout).comp
    (r.inner.open_emb.prodMap IsOpenEmbedding.id))).restrict D.interiorSet D.seamMap_into_interior

theorem seamAtlas : SeamAtlas D.leftPatch D.seamPatch D.rightPatch := by
  refine SeamAtlas.of_overlaps (r.inner.domain.atlas.prod unitIntervalAtlas)
    (r.inner.domain.atlas.prod unitIntervalAtlas)
    (localDiffeo_negativeSide _) (localDiffeo_positiveSide _) L.local_innerCollar R.local_innerCollar ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, t⟩; apply Subtype.ext
    exact (congrArg D.i (L.map_innerCollar (x, t))).trans (D.seamMap_left x (toHalf t)).symm
  · rintro ⟨x, t⟩; apply Subtype.ext
    exact (congrArg D.j (R.map_innerCollar (x, t))).trans (D.seamMap_right x (toHalf t)).symm
  · rintro ⟨x,t⟩; rcases band_cases (x,t) with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h)
    right; right; rw [show t = 0 from h]
    rintro (⟨y,e⟩|⟨y,e⟩)
    · have e : D.i (L.inner.f y) = D.seamMap (x, 0) := congrArg Subtype.val e
      rw [D.seamMap_zero_left] at e; exact L.inner_not_red y ⟨_, D.pushout.closed_left.injective e.symm⟩
    · have e : D.j (R.inner.f y) = D.seamMap (x, 0) := congrArg Subtype.val e
      rw [D.seamMap_zero_right] at e; exact R.inner_not_red y ⟨_, D.pushout.closed_right.injective e.symm⟩
  · intro x y e
    have e : D.i (L.inner.f x) = D.j (R.inner.f y) := congrArg Subtype.val e
    exact L.inner_not_red x ((D.pushout.mem_right_iff _).1 ⟨_, e.symm⟩)
  · rintro ⟨x, hx⟩
    rcases D.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
    · have k := (D.left_mem_interior _).1 hx
      by_cases h : x ∈ range L.red.boundary
      · obtain ⟨x, rfl⟩ := h
        obtain ⟨a, rfl⟩ :=
          (r.mem_inner_iff _).2 (fun h => k ((L.toCornerCollars.mem_blue_iff x 0).2 h))
        exact Or.inr <| Or.inr ⟨(a,0),Subtype.ext (D.seamMap_zero_left a)⟩
      obtain ⟨a, rfl⟩ := (L.range_iff _).2 (show x ∉ L.toCornerCollars.faces from not_or.mpr ⟨h, k⟩)
      exact Or.inl ⟨a, rfl⟩
    · have k := (D.right_mem_interior _).1 hx
      by_cases h : x ∈ range R.red.boundary
      · obtain ⟨x, rfl⟩ := h
        obtain ⟨a, rfl⟩ :=
          (r.mem_inner_iff _).2 (fun h => k ((R.toCornerCollars.mem_blue_iff x 0).2 h))
        exact Or.inr <| Or.inr ⟨(a,0),Subtype.ext (D.seamMap_zero_right a)⟩
      obtain ⟨a, rfl⟩ := (R.range_iff _).2 (show x ∉ R.toCornerCollars.faces from not_or.mpr ⟨h, k⟩)
      exact Or.inr <| Or.inl ⟨a,rfl⟩

abbrev interiorManifold : OpenManifold (n+2) := ⟨D.interiorSet, D.seamAtlas.atlas⟩

def interiorPatch : Patch W (n+2) :=
  ⟨D.interiorManifold, Subtype.val, D.interiorSet.2.isOpenEmbedding_subtypeVal⟩

lemma mem_interior_iff (x) : x ∈ range D.interiorPatch.f ↔ x ∉ range D.boundary.boundary := by
  exact ⟨by rintro ⟨y, rfl⟩; exact (show (y : D.interiorSet).1 ∈ D.interiorSet from y.2), fun h => ⟨Subtype.mk x h, rfl⟩⟩

abbrev boundaryManifold : OpenManifold (n+1) :=
  ⟨Z, CollaredManifold.gluedAtlas b c D.boundaryPushout⟩

def innerCollar : Z × OpenUnit → D.interiorSet :=
  D.interiorPatch.pull D.boundary.inside fun x => (D.mem_interior_iff _).2
    (D.boundary.inside_away x)

lemma innerCollar_left (x : b.inner.domain.X × OpenUnit) :
    D.innerCollar (D.p (b.inner.f x.1), x.2) = D.leftPatch.f (L.swap.innerCollar x) := by
  apply Subtype.ext
  exact calc
    (D.interiorPatch.f (D.innerCollar (D.p (b.inner.f x.1), x.2))) = _ := D.interiorPatch.map_pull ..
    _ = D.i (L.blue.map (b.inner.f x.1, toHalf x.2)) := D.collarMap_left _ _
    _ = _ := congrArg D.i (L.swap.map_innerCollar x).symm

lemma innerCollar_right (x : c.inner.domain.X × OpenUnit) :
    D.innerCollar (D.q (c.inner.f x.1), x.2) = D.rightPatch.f (R.swap.innerCollar x) := by
  apply Subtype.ext
  exact calc
    (D.interiorPatch.f (D.innerCollar (D.q (c.inner.f x.1), x.2))) = _ := D.interiorPatch.map_pull ..
    _ = D.j (R.blue.map (c.inner.f x.1, toHalf x.2)) := D.collarMap_right _ _
    _ = _ := congrArg D.j (R.swap.map_innerCollar x).symm

lemma innerCollar_seam (x : K.X) (u : Band) (t : OpenUnit) :
    D.innerCollar (b.collar.collarBridge c.collar (i := D.p) (j := D.q) (x, u), t) =
      D.seamPatch.f (r.innerCollar (x, t), u) := by
  apply Subtype.ext
  refine Eq.trans (D.interiorPatch.map_pull _ (b.collar.collarBridge c.collar (i := D.p) (j := D.q)
        (x, u), t))
    ((D.overlap x u (toHalf t)).trans ?_)
  exact congrArg (fun x => L.red.collarBridge R.red (i := D.i) (j := D.j) (x, u))
    (r.map_innerCollar (x, t)).symm

lemma permutation :
    ((K.atlas.prod bandAtlas).prod unitIntervalAtlas).LocalDiffeo
      ((K.atlas.prod unitIntervalAtlas).prod bandAtlas)
    (fun x => ((x.1.1, x.2), x.1.2)) := by
  -- Permuting product factors.
  let e :=
    Diffeomorph.prodAssoc K.atlas.I bandAtlas.I unitIntervalAtlas.I K.X (Band : Type)
      (OpenUnit : Type) ∞
  let e' :=
    Diffeomorph.prodAssoc K.atlas.I unitIntervalAtlas.I bandAtlas.I K.X (OpenUnit : Type)
      (Band : Type) ∞
  let f := Diffeomorph.prodComm bandAtlas.I unitIntervalAtlas.I (Band : Type) (OpenUnit : Type) ∞
  exact ((e.trans ((Diffeomorph.refl K.atlas.I K.X ∞).prodCongr f)).trans
      e'.symm).isLocalDiffeomorph

lemma local_innerCollar :
    (D.boundaryManifold.atlas.prod unitIntervalAtlas).LocalDiffeo D.interiorManifold.atlas
      D.innerCollar := by
  rintro ⟨x, t⟩
  rcases (CollaredManifold.seamAtlas b c D.boundaryPushout).covers x with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · refine SmoothStructure.LocalDiffeoAt.cancel_right (SmoothStructure.LocalDiffeoAt.prod
        ((CollaredManifold.left_loc b c D.boundaryPushout) u) (unitIntervalAtlas.id_local t)) ?_
    rw [show D.innerCollar ∘ Prod.map (D.p ∘ b.inner.f) id = D.leftPatch.f ∘
        L.swap.innerCollar from funext D.innerCollar_left]
    exact SmoothStructure.LocalDiffeoAt.comp (L.swap.local_innerCollar (u, t))
      (D.seamAtlas.local_left _)
  · refine SmoothStructure.LocalDiffeoAt.cancel_right (SmoothStructure.LocalDiffeoAt.prod
        ((CollaredManifold.right_loc b c D.boundaryPushout) u) (unitIntervalAtlas.id_local t)) ?_
    rw [show D.innerCollar ∘ Prod.map (D.q ∘ c.inner.f) id = D.rightPatch.f ∘
        R.swap.innerCollar from funext D.innerCollar_right]
    exact SmoothStructure.LocalDiffeoAt.comp (R.swap.local_innerCollar (u, t))
      (D.seamAtlas.local_right _)
  · refine SmoothStructure.LocalDiffeoAt.cancel_right (SmoothStructure.LocalDiffeoAt.prod
        ((CollaredManifold.collar_loc b c D.boundaryPushout) u) (unitIntervalAtlas.id_local t)) ?_
    let g : (K.X × (Band : Type)) × (OpenUnit : Type) → (K.X × (OpenUnit : Type)) × (Band : Type) :=
      fun x => ((x.1.1, x.2), x.1.2)
    rw [show D.innerCollar ∘ Prod.map (b.collar.collarBridge c.collar (i := D.p) (j := D.q)) id =
        (D.seamPatch.f ∘ Prod.map r.innerCollar id) ∘ g from funext fun x => D.innerCollar_seam _ _ _]
    exact SmoothStructure.LocalDiffeo.comp permutation
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod r.innerCollar_local bandAtlas.id_local) D.seamAtlas.local_middle) _

def gluedManifold : CollaredManifold W D.boundaryManifold :=
  ⟨D.boundary, D.interiorPatch, D.mem_interior_iff, D.local_innerCollar⟩

end CornerGluing
end

end OAI.Geometry.Manifold.Gluing
