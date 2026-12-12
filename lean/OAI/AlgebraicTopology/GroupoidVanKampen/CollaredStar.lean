import OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
import OAI.AlgebraicTopology.GroupoidVanKampen.StarCover

/-!
Choose one attaching component in each outer piece as a tree edge. When both sides have trivial
holonomy, the remaining components freely generate the fundamental group of the gluing.
-/

/-! The attachments as represented on the compact spaces (`Collar`s). The overlap `A` on a
single row has one component per `δ`. Allow empty `ι` (then `C` empty). Covers several of
our uses here, particularly for W and X. Uses the descent proof for
`OAI.AlgebraicTopology.GroupoidVanKampen.Transport` so the computation may be run directly on the
closed pieces. -/

namespace OAI

open OAI.Geometry.Manifold.Gluing Set Function Filter unitInterval TopologicalSpace _root_.Topology
open scoped PathOrder
open Path.Homotopic.Quotient OAI.AlgebraicTopology.GroupoidVanKampen.Transport
noncomputable section
universe u
variable {A B C X : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
 [TopologicalSpace X]
 {G H ι δ : Type*} [Group G] [Group H]
variable {L : Collar A B} {R : Collar A C} {i : B → X} {j : C → X} (P : (L.span R).IsPushout i j)

/-- Use a finite star for W. -/
structure AlgebraicTopology.GroupoidVanKampen.CollarGluing.AttachmentComponents {A C : Type u}
    [TopologicalSpace A] [TopologicalSpace C] (f : C(A, C)) (ι δ : Type*) where
  baseIndex : δ
  basepoint : ι → δ → A
  covers_seam (x : A) : ∃ k : ι × δ, Joined (basepoint k.1 k.2) x
  index_injective : ∀ k m l n, Joined (basepoint k m) (basepoint l n) → k = l ∧ m = n
  covers_pieces (x : C) : ∃ k, Joined (f (basepoint k baseIndex)) x
  joined_iff_same_piece (k l m n) : Joined (f (basepoint k m)) (f (basepoint l n)) ↔ k = l

namespace AlgebraicTopology.GroupoidVanKampen.CollarGluing.AttachmentComponents
variable {f : C(A, C)} (D : AttachmentComponents f ι δ)

def seamIndex (x : A) : ι × δ := (D.covers_seam x).choose

lemma joined_seamBasepoint (x : A) : Joined (D.basepoint (D.seamIndex x).1 (D.seamIndex x).2) x :=
  (D.covers_seam x).choose_spec

def pieceIndex (x : C) : ι := (D.covers_pieces x).choose

abbrev seamBasepoint (k : ι) := D.basepoint k D.baseIndex

abbrev pieceBasepoint (k : ι) := f (D.seamBasepoint k)

lemma joined_pieceBasepoint (x : C) : Joined (D.pieceBasepoint (D.pieceIndex x)) x :=
  (D.covers_pieces x).choose_spec

lemma seamIndex_eq (x y : A) (h : Joined x y) : D.seamIndex x = D.seamIndex y := by
  obtain ⟨e, g⟩ := D.index_injective _ _ _ _ ((D.joined_seamBasepoint x).trans (h.trans (D.joined_seamBasepoint y).symm)); exact Prod.ext e g

lemma pieceIndex_eq (x y : C) (h : Joined x y) : D.pieceIndex x = D.pieceIndex y :=
  (D.joined_iff_same_piece ..).1
  ((D.joined_pieceBasepoint x).trans (h.trans (D.joined_pieceBasepoint y).symm))

lemma pieceIndex_attach (x : A) : D.pieceIndex (f x) = (D.seamIndex x).1 :=
  (D.joined_iff_same_piece ..).1
  ((D.joined_pieceBasepoint (f x)).trans ((D.joined_seamBasepoint x).symm.map f.continuous))

@[simp] lemma seamIndex_basepoint (k : ι) (m : δ) : D.seamIndex (D.basepoint k m) = (k, m) :=
  let ⟨e, g⟩ := D.index_injective _ _ _ _ (D.joined_seamBasepoint (D.basepoint k m)); Prod.ext e g

def connector (k : ι) (m : δ) : PathClass (D.pieceBasepoint k) (f (D.basepoint k m)) := by
  classical
  exact if h : m = D.baseIndex then (Path.Homotopic.Quotient.refl _).cast rfl
    (congrArg (f ∘ D.basepoint k) h) else
    Classical.choice (joined_iff_pathClass.mp ((D.joined_iff_same_piece _ _ _ _).2 rfl))

lemma connector_baseIndex (k : ι) : D.connector k D.baseIndex = Path.Homotopic.Quotient.refl _ := by
  classical simp [connector, pieceBasepoint, seamBasepoint]

def pathFromBase {k : ι} (x : C) (h : D.pieceIndex x = k) : PathClass (D.pieceBasepoint k) x :=
  Classical.choice (joined_iff_pathClass.mp (h ▸ D.joined_pieceBasepoint x))

end AlgebraicTopology.GroupoidVanKampen.CollarGluing.AttachmentComponents

namespace AlgebraicTopology.GroupoidVanKampen.CollarGluing.Star

variable (D : AttachmentComponents R.boundaryMap ι δ)
include P D
lemma joined_center [PathConnectedSpace B] {x : X} (b : B) : Joined (i b) x := by
  rcases P.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact (PathConnectedSpace.joined b x).map P.closed_left.continuous
  obtain ⟨k, h⟩ := D.covers_pieces x
  apply ((PathConnectedSpace.joined b (L.boundary (D.seamBasepoint k))).map
      P.closed_left.continuous).trans
  rw [show i (L.boundary (D.seamBasepoint k)) = j (R.boundary (D.seamBasepoint k)) from P.commutes
      _]
  exact h.map P.closed_right.continuous

lemma pathConnected [PathConnectedSpace B] : PathConnectedSpace X := by
  obtain ⟨b⟩ := (show Nonempty B from PathConnectedSpace.nonempty)
  exact { nonempty := ⟨i b⟩
          joined (x y) := (joined_center P D b).symm.trans (joined_center P D b) }

variable [PathConnectedSpace B] (b : B) (T : Transport X G)

abbrev pathToSeam (x : A) : PathClass b (L.boundary x) := basedPaths b _

def centerGauge (x : B) : G := (T.pull P.i').eval (basedPaths b x)
omit D
lemma centerGauge_start : centerGauge P b T b = 1 := by rw [centerGauge, basedPaths_refl, eval_refl]
include D
def baseGauge (k : ι) : G := centerGauge P b T (L.boundary (D.seamBasepoint k))

def edgeValue (k : ι) (e : δ) : G :=
   baseGauge P D b T k * (T.pull P.j').eval (D.connector k e) *
     (centerGauge P b T (L.boundary (D.basepoint k e)))⁻¹

lemma edgeValue_baseIndex (k : ι) : edgeValue P D b T k D.baseIndex = 1 := by
  simp [edgeValue, D.connector_baseIndex, baseGauge, AttachmentComponents.seamBasepoint]

def edgeLoop (k : ι) (e : δ) : LoopGroup X (i b) := closePath
  ((pathToSeam (L := L) b (D.seamBasepoint k)).map P.i')
    ((pathToSeam (L := L) b (D.basepoint k e)).map P.i')
  (((D.connector k e).map P.j').cast (P.commutes _) (P.commutes _))

lemma rep_edgeLoop (k : ι) (e : δ) : T.rep (i b) (edgeLoop P D b k e) = edgeValue P D b T k e := by
  unfold edgeValue baseGauge centerGauge edgeLoop pathToSeam
  simp only [T.rep_apply]; change T.eval (_ ◇> _ ◇> _) = _
  erw [eval_trans, eval_trans, eval_cast, T.eval_symm, pull_eval, pull_eval, pull_eval]

variable (K : Subgroup G)

def ContainsPieceHolonomy :=
  ∀ k p, MulAut.conj (baseGauge P D b T k) ((T.pull P.j').eval (p : PathClass (D.pieceBasepoint k)
        (D.pieceBasepoint k))) ∈ K

def pieceGauge (x : C) : G :=
  baseGauge P D b T (D.pieceIndex x) * (T.pull P.j').eval (D.pathFromBase x rfl)

lemma pieceGauge_eq {x k} (h : D.pieceIndex x = k) :
    pieceGauge P D b T x = baseGauge P D b T k * (T.pull P.j').eval (D.pathFromBase x h) := by
  subst h; rfl

variable (u : ContainsPieceHolonomy P D b T K)
include u
lemma adjusted_eval_mem {x y : C} {k : ι} (U : PathClass (D.pieceBasepoint k) x)
    (V : PathClass (D.pieceBasepoint k) y) (p : PathClass x y) :
    (baseGauge P D b T k * (T.pull P.j').eval U) * (T.pull P.j').eval p *
      (baseGauge P D b T k * (T.pull P.j').eval V)⁻¹ ∈ K := by
  have e := u k (U ◇> p ◇> V.symm); rw [MulAut.conj_apply, eval_trans, eval_trans, eval_symm] at e
  convert e using 1; group

lemma adjusted_mapsInto : ((T.pull P.j').adjust (pieceGauge P D b T)).MapsInto K := by
  apply Transport.MapsInto.of_eval; intro x y p
  have e : D.pieceIndex y = D.pieceIndex x :=
    D.pieceIndex_eq y x (joined_iff_pathClass.mpr ⟨p.symm⟩)
  rw [(Gauge.adjust _ _).eval, pieceGauge_eq (x := y) (h := e)]; exact adjusted_eval_mem P D b T K u _ _ p

omit u in
lemma gauge_right (U : C) (h : j U ∉ range i) (V : X → G)
    (e : V = P.desc (centerGauge P b T) (pieceGauge P D b T)) : V (j U) = pieceGauge P D b T U := by
  rw [e, ClosedSpan.IsPushout.desc, dite_eq_right h]; apply congrArg (pieceGauge P D b T)
  exact P.closed_right.injective ((P.onto _).resolve_left h).choose_spec

lemma gauge_seam (l : ∀ k e, e ≠ D.baseIndex → edgeValue P D b T k e ∈ K) (k : ι) (e : δ) :
  pieceGauge P D b T (R.boundary (D.basepoint k e)) *
    (centerGauge P b T (L.boundary (D.basepoint k e)))⁻¹ ∈ K := by
  have v : edgeValue P D b T k e ∈ K := by
    by_cases h : e = D.baseIndex; rw [h, edgeValue_baseIndex]; exact K.one_mem
    exact l _ _ h
  have H : D.pieceIndex (R.boundary (D.basepoint k e))=k := by change D.pieceIndex (R.boundaryMap _) = k; rw [D.pieceIndex_attach,D.seamIndex_basepoint]
  let F := D.pathFromBase _ H
  rw [pieceGauge_eq (x := R.boundary (D.basepoint k e)) (h := H)]
  have h :=
    K.mul_mem (adjusted_eval_mem P D b T K u F (D.connector k e)
        (refl (R.boundary (D.basepoint k e)))) v
  rwa [eval_refl, mul_one, edgeValue, mul_assoc (baseGauge P D b T _ * _), inv_mul_cancel_left] at h

variable (g : (T.pull P.i').HolonomyLE b K)
include g
lemma seam_ratio_mem (l : ∀ k e, e ≠ D.baseIndex → edgeValue P D b T k e ∈ K) (z : A) :
    pieceGauge P D b T (R.boundary z) * (centerGauge P b T (L.boundary z))⁻¹ ∈ K := by
  let t := D.seamIndex z; let p := D.basepoint t.1 t.2
  let q : PathClass p z := Classical.choice (joined_iff_pathClass.mp (D.joined_seamBasepoint z))
  have H : (T.pull P.i').eval (q.map L.boundaryMap) = (T.pull P.j').eval (q.map R.boundaryMap) := by
    rw [←pull_eval, ←pull_eval, pull_seam_eq]
  let A := pieceGauge P D b T
  let B := centerGauge P b T
  have r :
      A (R.boundary z) * ((T.pull P.j').eval (q.map R.boundaryMap))⁻¹ * (A (R.boundary p))⁻¹ ∈
        K := by
    have h := (adjusted_mapsInto P D b T K u).eval (q.map R.boundaryMap).symm
    rw [(Gauge.adjust _ _).eval, eval_symm] at h; exact h
  have k :
      B (L.boundary p) * (T.pull P.i').eval (q.map L.boundaryMap) * (B (L.boundary z))⁻¹ ∈ K := by
    have h := (HolonomyLE.gauge_mapsInto (basedPaths b) g).eval (q.map L.boundaryMap)
    rw [(Gauge.adjust _ _).eval] at h; exact h
  have e : A (R.boundary p)*(B (L.boundary p))⁻¹ ∈ K := gauge_seam P D b T K u l ..
  rw [H] at k
  change A _ * (B _)⁻¹ ∈ K
  convert K.mul_mem (K.mul_mem r e) k using 1; group

lemma holonomyLE (l : ∀ k e, e ≠ D.baseIndex → edgeValue P D b T k e ∈ K) :
    T.HolonomyLE (i b) K := by
  let V := P.desc (centerGauge P b T) (pieceGauge P D b T)
  have h (x : C) : V (j x) * (pieceGauge P D b T x)⁻¹ ∈ K := by
    by_cases h : j x ∈ range i
    · obtain ⟨x, rfl⟩ := (P.flip.mem_right_iff _).1 h
      change V (j ((L.span R).b x)) * _ ∈ _
      rw [← P.commutes, show V (i ((L.span R).a x)) = centerGauge P b T
          ((L.span R).a x) from P.desc_left ..]
      have e := K.inv_mem (seam_ratio_mem P D b T K u g l x)
      rw [mul_inv_rev, inv_inv] at e; exact e
    rw [gauge_right P D b T x h V rfl, mul_inv_cancel]; exact K.one_mem
  let U := T.adjust V
  have right : (U.pull P.j').MapsInto K := by
    have D' :=
      ((Gauge.adjust T V).pull P.j').trans (Gauge.adjust (T.pull P.j') (pieceGauge P D b T)).symm
    exact (adjusted_mapsInto P D b T K u).gauge D' h
  have left : (U.pull P.i').MapsInto K := by
    have e : V ∘ P.i' = centerGauge P b T := funext fun x => P.desc_left x
    have r := ((Gauge.adjust T V).pull P.i').eq_adjust
    change ((T.adjust V).pull P.i').MapsInto K
    rw [r, e]; exact HolonomyLE.gauge_mapsInto (basedPaths b) g
  apply (mapsInto_of_pieces P U K left right).holonomyLE (i b) |>.gauge (Gauge.adjust T V).symm
  simp only [V, P.desc_left, centerGauge_start, inv_one]; exact K.one_mem

end AlgebraicTopology.GroupoidVanKampen.CollarGluing.Star
end

end OAI

/-! ## The free quotient of compact rows -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing

open OAI.Geometry.Manifold.Gluing Set Function Filter unitInterval TopologicalSpace _root_.Topology
open scoped PathOrder
open Path.Homotopic.Quotient Transport
noncomputable section
universe u
variable {A B C X : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
 [TopologicalSpace X]
 {G ι δ : Type*} [Group G]
variable {L : Collar A B} {R : Collar A C} {i : B → X} {j : C → X} (P : (L.span R).IsPushout i j)
namespace Star

variable (D : AttachmentComponents R.boundaryMap ι δ)

abbrev NonTreeEdge := ι × {e : δ // e ≠ D.baseIndex}

abbrev EdgeGroup := FreeGroup (NonTreeEdge D)

def letter (e : ι × δ) : EdgeGroup D := by
  classical exact if he : e.2 ≠ D.baseIndex then FreeGroup.of (e.1, ⟨e.2, he⟩) else 1

lemma letter_baseIndex (k : ι) : letter D (k, D.baseIndex) = 1 := by classical simp [letter]

lemma letter_nonTreeEdge (k : NonTreeEdge D) : letter D (k.1, k.2.1) = FreeGroup.of k := by
  classical simp [letter, k.2.property]

def edgeLabel (x : C) : EdgeGroup D := by
  classical exact if h : x ∈ range R.boundary then letter D (D.seamIndex h.choose) else 1

lemma edgeLabel_rim (x : A) : edgeLabel D (R.boundary x) = letter D (D.seamIndex x) := by
  rw [edgeLabel, dite_eq_left (mem_range_self x), R.isClosedEmbedding_boundary.injective
      (mem_range_self _).choose_spec]

lemma exists_edgeTransport :
    ∃ U : Transport X (EdgeGroup D), U.pull P.i' = trivialTransport B (EdgeGroup D) ∧ U.pull P.j' =
      coboundary (edgeLabel D) := by
  apply exists_glued P; apply Transport.ext_eval; intro x y p
  rw [pull_eval, pull_eval, trivialTransport_eval, eval_coboundary]
  change 1 = (edgeLabel D (R.boundary x))⁻¹ * edgeLabel D (R.boundary y)
  rw [edgeLabel_rim, edgeLabel_rim, D.seamIndex_eq x y (joined_iff_pathClass.mpr ⟨p⟩),
      inv_mul_cancel]

def edgeTransport : Transport X (EdgeGroup D) := (exists_edgeTransport P D).choose

lemma edgeTransport_center : (edgeTransport P D).pull P.i' = trivialTransport _ _ :=
  (exists_edgeTransport P D).choose_spec.1

lemma edgeTransport_outer : (edgeTransport P D).pull P.j' = coboundary (edgeLabel D) :=
  (exists_edgeTransport P D).choose_spec.2

variable [PathConnectedSpace B] (b : B)

lemma edgeTransport_value (k : ι) (m : δ) :
    edgeValue P D b (edgeTransport P D) k m = letter D (k, m) := by
  unfold edgeValue baseGauge centerGauge; rw [edgeTransport_center, edgeTransport_outer, trivialTransport_eval, trivialTransport_eval]
  rw [eval_coboundary]; change _ * ((edgeLabel D (R.boundary (D.basepoint k D.baseIndex)))⁻¹ * edgeLabel D (R.boundary (D.basepoint k m))) * _ = _
  rw [edgeLabel_rim, edgeLabel_rim]; simp [letter_baseIndex]

def generatorsMap : EdgeGroup D →* LoopGroup X (i b) :=
  FreeGroup.lift fun k => edgeLoop P D b k.1 k.2.1

lemma generatorsMap_of (k : NonTreeEdge D) :
    generatorsMap P D b (FreeGroup.of k) = edgeLoop P D b k.1 k.2.1 :=
  FreeGroup.lift_apply_of ..

abbrev wordMap : LoopGroup X (i b) →* EdgeGroup D := (edgeTransport P D).rep (i b)

lemma wordMap_edgeLoop (k : ι) (m : δ) : wordMap P D b (edgeLoop P D b k m) = letter D (k, m) :=
  (rep_edgeLoop ..).trans (edgeTransport_value ..)

@[simp] lemma wordMap_generatorsMap (x : EdgeGroup D) :
    wordMap P D b (generatorsMap P D b x) = x := by
  refine DFunLike.congr_fun (show (wordMap P D b).comp (generatorsMap P D b) =
      MonoidHom.id (EdgeGroup D) from ?_) x
  ext k; rw [MonoidHom.comp_apply, generatorsMap_of, wordMap_edgeLoop, letter_nonTreeEdge]; rfl

lemma generatorsMap_injective : Injective (generatorsMap P D b) :=
  LeftInverse.injective (wordMap_generatorsMap P D b)
-- Suffice check vertices with mirror representation.
lemma trivialHolonomy_on_pieces [PathConnectedSpace X] (e : loopsMap P.i' b = 1)
    (k : ∀ x : C, loopsMap P.j' x = 1) (T : Transport X G) :
    (T.pull P.i').TrivialHolonomy ∧ (T.pull P.j').TrivialHolonomy := by
  constructor
  · apply TrivialHolonomy.of_base (a := b); rw [T.rep_pull, e]; simp
  intro x; rw [T.rep_pull, k]; simp

variable (e : loopsMap P.i' b = 1) (k : ∀ x : C, loopsMap P.j' x = 1)
include P D e k
lemma generatorsMap_surjective : Surjective (generatorsMap P D b) := by
  let := pathConnected P D
  let T := universalTransport (basedPaths (i b)); obtain ⟨ℓ, m⟩ := trivialHolonomy_on_pieces P b e k T
  let K := (generatorsMap P D b).range
  have u : ContainsPieceHolonomy P D b T K := fun k p => by rw [m.eval p,map_one]; exact K.one_mem
  have h : (T.pull P.i').HolonomyLE b K :=
    fun x H => (show x ∈ (⊥:Subgroup _) from ℓ.bot _ H) |> fun h => bot_le (a := K) h
  have g : T.rep (i b) = MonoidHom.id _ := Transport.rep_refl_eq_id ..
  have J (k m) (r : m ≠ D.baseIndex) : edgeValue P D b T k m ∈ K := by
    rw [←rep_edgeLoop, g]; exact ⟨FreeGroup.of (k, (⟨m, r⟩ : {x : δ // x ≠ D.baseIndex})), generatorsMap_of P D b _⟩
  have E (x : LoopGroup X (i b)) : x ∈ K := holonomyLE P D b T K u h J ⟨x, by rw [g]; rfl⟩
  intro x; exact E x

lemma generatorsMap_bijective : Bijective (generatorsMap P D b) :=
  ⟨generatorsMap_injective .., generatorsMap_surjective P D b e k⟩

def loopGroupEquivFreeGroup : LoopGroup X (i b) ≃* EdgeGroup D :=
  (MulEquiv.ofBijective (generatorsMap P D b) (generatorsMap_bijective P D b e k)).symm

lemma loopGroupEquivFreeGroup_apply (x : LoopGroup X (i b)) :
    loopGroupEquivFreeGroup P D b e k x = wordMap P D b x := by
  obtain ⟨x, rfl⟩ := generatorsMap_surjective P D b e k x; rw [wordMap_generatorsMap]
  exact (loopGroupEquivFreeGroup P D b e k).apply_symm_apply _

end Star
end

end OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open OAI.Geometry.Manifold.Gluing Set Function Filter unitInterval TopologicalSpace _root_.Topology
open scoped PathOrder
open Path.Homotopic.Quotient Transport CollarGluing
noncomputable section
universe u v
variable {A B C X Y : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace X] [TopologicalSpace Y]
 {G : Type*} [Group G]

section Based
variable {f : C(A, B)} {a : A}
/-- Lifting condition only for loops. -/
def SurjectiveOnLoops (f : C(A, B)) (a : A) :=
  ∀ p : PathClass (f a) (f a), ∃ p' : PathClass a a, p'.map f = p

lemma SurjectiveOnLoops.surjective (h : SurjectiveOnLoops f a) : Surjective (loopsMap f a) := by
  intro x; obtain ⟨p', hp⟩ := h (LoopGroup.pathClass x); refine ⟨LoopGroup.mk p', ?_⟩; apply LoopGroup.ext; exact hp

lemma SurjectiveOnLoops.iff_surjective : SurjectiveOnLoops f a ↔ Surjective (loopsMap f a) := by
  refine ⟨SurjectiveOnLoops.surjective, fun h p => ?_⟩
  obtain ⟨p', hp⟩ := h (LoopGroup.mk p); exact ⟨LoopGroup.pathClass p', congrArg LoopGroup.pathClass hp⟩

lemma SurjectiveOnLoops.comp {g : C(B, C)} (h : SurjectiveOnLoops f a)
    (k : SurjectiveOnLoops g (f a)) :
    SurjectiveOnLoops (g.comp f) a := by
  intro p; obtain ⟨p₁, rfl⟩ := k p; obtain ⟨p₂, rfl⟩ := h p₁; exact ⟨_, map_comp⟩

lemma SurjectiveOnLoops.pull_holonomyLE_iff {T : Transport B G} {K : Subgroup G}
    (H : SurjectiveOnLoops f a) :
    (T.pull f).HolonomyLE a K ↔ T.HolonomyLE (f a) K := by
  constructor
  · intro h; apply HolonomyLE.iff_pathClass.2; intro p
    obtain ⟨p, rfl⟩ := H p; rw [← pull_eval]; exact h.mem _
  exact fun h => h.pull ..

lemma SurjectiveOnLoops.homeomorph (f : A ≃ₜ B) (a : A) : SurjectiveOnLoops (homeoMap f) a :=
  SurjectiveOnLoops.iff_surjective.2 (loopsMap_bijective_of_homeomorph f a).2

lemma loopsMap_trivial (f : C(X, Y)) (T : Transport Y G) (x : X) (h : Injective (T.rep (f x)))
    (e : (T.pull f).rep x = 1) :
    loopsMap f x = 1 := by
  apply MonoidHom.ext; intro g; apply h; change _ = T.rep (f x) 1
  rw [map_one]; exact (DFunLike.congr_fun (T.rep_pull f x) g).symm.trans (DFunLike.congr_fun e g)

lemma loopsMap_trivial_of_trivialHolonomy (f : C(X, Y)) [PathConnectedSpace Y]
    (h : ∀ (G : Type u) [Group G] (T : Transport Y G), (T.pull f).TrivialHolonomy) (x : X) :
      loopsMap f x = 1 := by
  apply loopsMap_trivial f (universalTransport (basedPaths (f x))) x
  · rw [Transport.rep_refl_eq_id]; exact fun _ _ e => e
  exact h _ _ _

lemma seam_loop_trivial {L : Collar A B} {R : Collar A C} {i : B → X} {j : C → X}
    (P : (L.span R).IsPushout i j)
    {a : A} {p : PathClass a a} (b : B) (z : PathClass b (L.boundary a))
    (H : p.map R.boundaryMap = .refl _) : loopsMap P.i' b (closePath z z (p.map L.boundaryMap)) =
      1 := by
  rw [loopsMap_closePath, pathClass_two_paths_eq (r := P.i') (s := P.j')
      (g := R.boundaryMap) P.commutes p]
  rw [H, pathClass_map_refl]
  have e {x y : X} (h : y = x) : ((Path.Homotopic.Quotient.refl x).cast h h) = refl y := by subst h; rfl
  exact (congrArg (closePath _ _) (e _)).trans (closePath_refl _)

end Based

namespace CollarGluing.Star
variable {ι δ : Type*} {L : Collar A B} {R : Collar A C} {i : B → X} {j : C → X}
  (P : (L.span R).IsPushout i j)
variable (D : AttachmentComponents R.boundaryMap ι δ) [PathConnectedSpace B] (b : B)
  (T : Transport X G) {K : Subgroup G}

lemma of_surjectiveOnLoops (h : (T.pull P.i').HolonomyLE b K)
    (H : ∀ k, SurjectiveOnLoops R.boundaryMap (D.seamBasepoint k)) :
    ContainsPieceHolonomy P D b T K := by
  intro k p; obtain ⟨p, rfl⟩ := H k p
  rw [← pull_eval, ← pull_seam_eq (P := P), pull_eval, MulAut.conj_apply]
  exact ((T.pull P.i').eval_symm _ ▸ ((T.pull P.i').eval_trans _ _ ▸
        ((T.pull P.i').eval_trans _ _ ▸ h.mem (pathToSeam (L := L) b _ ◇> p.map L.boundaryMap ◇>
          (pathToSeam (L := L) b _).symm))))

lemma of_trivialHolonomy (H : (T.pull P.j').TrivialHolonomy) : ContainsPieceHolonomy P D b T K := by
  intro k p; rw [H.eval p, map_one]; exact K.one_mem

variable [Subsingleton δ]

lemma holonomyLE_tree (u : ContainsPieceHolonomy P D b T K) (h : (T.pull P.i').HolonomyLE b K) :
    T.HolonomyLE (i b) K :=
  holonomyLE P D b T K u h fun _ e g => g (Subsingleton.elim e D.baseIndex) |>.elim
include P D b

lemma surjectiveOnLoops_tree (H : ∀ k, SurjectiveOnLoops R.boundaryMap (D.seamBasepoint k)) :
    SurjectiveOnLoops P.i' b := by
  let := pathConnected P D; let a := P.i' b; let T := universalTransport (basedPaths (P.i' b))
  let K := (loopsMap P.i' b).range
  have e : T.rep a = MonoidHom.id _ := Transport.rep_refl_eq_id ..
  have h : (T.pull P.i').HolonomyLE b K := by rw [HolonomyLE,T.rep_pull, show T.rep _ = MonoidHom.id _ from e]; simp [K]
  have u := holonomyLE_tree P D b T (of_surjectiveOnLoops P D b T h H) h
  apply SurjectiveOnLoops.iff_surjective.2; intro x; exact u ⟨x, DFunLike.congr_fun e x⟩

lemma simplyConnected_tree (e : loopsMap P.i' b = 1) (h : ∀ k, SurjectiveOnLoops R.boundaryMap
      (D.seamBasepoint k)) :
    SimplyConnectedSpace X := by
  let := pathConnected P D
  refine simplyConnected_of_trivial (i b) fun x => ?_
  obtain ⟨p, rfl⟩ := (surjectiveOnLoops_tree P D b h).surjective x
  rw [e]; rfl

end CollarGluing.Star
end

end OAI.AlgebraicTopology.GroupoidVanKampen

/-! ## Sum-components and path proof support for `AttachmentComponents` -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set Function Filter unitInterval TopologicalSpace _root_.Topology
open Sum (inl inr)
open scoped PathOrder
open Path.Homotopic.Quotient
noncomputable section
universe u
variable {A B C D E F X : Type u} [TopologicalSpace A] [TopologicalSpace B]
 [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace F]
   [TopologicalSpace X]
 {G ι δ π : Type*} [Group G]

lemma curve_mem_clopen {U : Set A} (h : IsClopen U) {c : Curve A} (H : c 0 ∈ U) : ∀ t, c t ∈ U := by
  have k := (h.preimage c.continuous).eq_univ ⟨0, H⟩
  intro t; change t ∈ c ⁻¹' U; rw [k]; trivial

lemma joined_mem_clopen {U : Set A} (h : IsClopen U) {x y : A} (hx : x ∈ U) (p : Joined x y) :
    y ∈ U := by
  obtain ⟨c⟩ := p; simpa using curve_mem_clopen (c := c.toContinuousMap) h (by simpa using hx) 1

lemma lift_path_of_clopen {f : A → B} (h : IsClosedEmbedding f) (k : IsOpen (range f)) {x y : A}
    (p : Path (f x) (f y)) :
    ∃ p' : Path x y, p = p'.map h.continuous := by
  let t : Path x y := by
    let s (t : I) := p t
    have H (t : I) : s t ∈ range f :=
      curve_mem_clopen (c := p.toContinuousMap) ⟨h.isClosed_range, k⟩ (by simp) t
    exact ⟨liftsInto h.isEmbedding p.toContinuousMap H, h.injective
        (by exact (of_liftsInto ..).trans p.source),
       h.injective (by exact (of_liftsInto ..).trans p.target)⟩
  exact ⟨t, DFunLike.ext _ _ fun _ => (of_liftsInto h.isEmbedding ..).symm⟩

lemma lift_pathClass_of_clopen {f : C(A, B)} (h : IsClosedEmbedding f) (k : IsOpen (range f))
    {x y : A} (p : PathClass (f x) (f y)) :
    ∃ q : PathClass x y, q.map f = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  obtain ⟨q, rfl⟩ := lift_path_of_clopen h k p; exact ⟨Path.Homotopic.Quotient.mk q, rfl⟩

lemma joined_iff_of_clopen {f : A → B} (h : IsClosedEmbedding f) (k : IsOpen (range f)) {x y : A} :
    Joined (f x) (f y) ↔ Joined x y :=
  ⟨fun ⟨p⟩ => (lift_path_of_clopen h k p).nonempty, fun p => p.map h.continuous⟩

abbrev sumInl : C(A, A⊕B) := ⟨inl, continuous_inl⟩

abbrev sumInr : C(B, A⊕B) := ⟨inr, continuous_inr⟩

abbrev sumMap (f : C(A, C)) (g : C(B, D)) : C(A⊕B, C⊕D) :=
  ⟨Sum.map f g, f.continuous.sumMap g.continuous⟩

lemma not_joined_inl_inr {x : A} {y : B} : ¬ Joined (inl x) (inr y) := by
  intro H; obtain ⟨y, e⟩ := joined_mem_clopen ⟨isClosed_range_inl, isOpen_range_inl⟩ (mem_range_self x) H; contradiction

lemma surjectiveOnLoops_sumMap (f : C(A, C)) (g : C(B, D)) (h : ∀ x, SurjectiveOnLoops f x)
    (k : ∀ x, SurjectiveOnLoops g x) :
    ∀ x, SurjectiveOnLoops (sumMap f g) x := by
  rintro (x|x) p
  · obtain ⟨p, E⟩ :=
      lift_pathClass_of_clopen (f := sumInl) .inl isOpen_range_inl (x := f x) (y := f x) p
    obtain ⟨q, rfl⟩ := h x p; refine ⟨q.map sumInl, ?_⟩
    rw [← E]; induction q using Path.Homotopic.Quotient.ind with | mk q => rfl
  obtain ⟨p, E⟩ :=
    lift_pathClass_of_clopen (f := sumInr) .inr isOpen_range_inr (x := g x) (y := g x) p
  obtain ⟨q, rfl⟩ := k x p; refine ⟨q.map sumInr, ?_⟩; rw [← E]
  induction q using Path.Homotopic.Quotient.ind with | mk q => rfl

lemma sumMap_eq {f : C(A, C)} {g : C(B, D)} {q : C(A⊕B, C⊕D)}
    (h : ∀ x, q (inl x) = inl (f x)) (k : ∀ x, q (inr x) = inr (g x)) : q = sumMap f g := by
  apply ContinuousMap.ext; rintro (x|x); exact h x; exact k x

lemma trivialHolonomy_sum {T : Transport (A⊕B) G} (h : (T.pull sumInl).TrivialHolonomy)
    (k : (T.pull sumInr).TrivialHolonomy) :
    T.TrivialHolonomy := by
  apply Transport.TrivialHolonomy.iff_pathClass.2; rintro (x|x) p
  · obtain ⟨q, e⟩ :=
      lift_pathClass_of_clopen (f := sumInl) .inl isOpen_range_inl (x := x) (y := x) p
    exact congrArg T.eval e ▸ (T.pull_eval sumInl q ▸ h.eval q)
  obtain ⟨q, e⟩ := lift_pathClass_of_clopen (f := sumInr) .inr isOpen_range_inr (x := x) (y := x) p; rw [← e, ←Transport.pull_eval]; exact k.eval _

namespace CollarGluing.AttachmentComponents
variable {f : C(A, C)} {g : C(B, D)} (U : AttachmentComponents f ι δ)
  (V : AttachmentComponents g π δ)

def reindex (h : π ≃ ι) : AttachmentComponents f π δ where
  baseIndex := U.baseIndex
  basepoint x y := U.basepoint (h x) y
  covers_seam x := let ⟨z, u⟩ := U.covers_seam x; ⟨(h.symm z.1, z.2), by simpa using u⟩
  index_injective := fun _ _ _ _ h' => let ⟨e, u⟩ := U.index_injective _ _ _ _ h'; ⟨h.injective e, u⟩
  covers_pieces x := let ⟨z, u⟩ := U.covers_pieces x; ⟨h.symm z, by simpa using u⟩
  joined_iff_same_piece k l m n := (U.joined_iff_same_piece (h k) (h l) _ _).trans h.apply_eq_iff_eq

lemma seamIndex_reindex (h : π ≃ ι) (x : A) :
    (reindex U h).seamIndex x = (h.symm (U.seamIndex x).1, (U.seamIndex x).2) := by
  have q : Joined ((reindex U h).basepoint (h.symm (U.seamIndex x).1) (U.seamIndex x).2) x := by
    change Joined (U.basepoint _ _) _; simp only [Equiv.apply_symm_apply]; exact U.joined_seamBasepoint _
  rw [← (reindex U h).seamIndex_eq _ _ q, seamIndex_basepoint]

abbrev single (f : C(A, C)) (b : A) [PathConnectedSpace A] [PathConnectedSpace C] :
    AttachmentComponents f Unit Unit :=
 { baseIndex := (), basepoint := fun _ _ => b
   covers_seam := fun _ => ⟨((), ()), PathConnectedSpace.joined _ _⟩
   index_injective := fun _ _ _ _ _ => ⟨Subsingleton.elim .., Subsingleton.elim ..⟩
   covers_pieces := fun _ => ⟨(), PathConnectedSpace.joined _ _⟩
   joined_iff_same_piece := fun _ _ _ _ => ⟨fun _ => Subsingleton.elim .., fun _ => PathConnectedSpace.joined ..⟩ }

abbrev dual (f : C(A ⊕ B, C)) (a : A) (b : B) [PathConnectedSpace A] [PathConnectedSpace B]
    [PathConnectedSpace C] :
    AttachmentComponents f Unit Bool where
  baseIndex := false
  basepoint _ | false => inl a | true => inr b
  covers_seam x := by
    rcases x with x|x
    · exact ⟨((), false), (PathConnectedSpace.joined a x).map continuous_inl⟩
    exact ⟨((), true), (PathConnectedSpace.joined b x).map continuous_inr⟩
  index_injective := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ h
    exact ⟨rfl, rfl⟩; exact (not_joined_inl_inr h).elim; exact (not_joined_inl_inr h.symm).elim; exact ⟨rfl, rfl⟩
  covers_pieces x := ⟨(), PathConnectedSpace.joined _ _⟩
  joined_iff_same_piece := fun _ _ _ _ => ⟨fun _ => Subsingleton.elim .., fun _ => PathConnectedSpace.joined ..⟩

variable {w : C(A⊕B, C⊕D)} (h : ∀ x : A, w (inl x) = inl (f x)) (k : ∀ x : B, w (inr x) = inr (g x))

abbrev sumComponents : AttachmentComponents w (ι⊕π) δ where
  baseIndex := U.baseIndex
  basepoint | inl x, m => inl (U.basepoint x m) | inr y,m => inr (V.basepoint y m)
  covers_seam x := by
    rcases x with x|x
    · exact ⟨(inl (U.seamIndex x).1, (U.seamIndex x).2), (U.joined_seamBasepoint x).map
          continuous_inl⟩
    exact ⟨(inr (V.seamIndex x).1, (V.seamIndex x).2), (V.joined_seamBasepoint x).map
        continuous_inr⟩
  index_injective := by
    rintro (x|x) m (y|y) n E
    · obtain ⟨r, s⟩ := U.index_injective x m y n ((joined_iff_of_clopen .inl isOpen_range_inl).1 E); exact ⟨congrArg _ r, s⟩
    · exact (not_joined_inl_inr E).elim
    · exact (not_joined_inl_inr E.symm).elim
    obtain ⟨r, s⟩ := V.index_injective x m y n ((joined_iff_of_clopen .inr isOpen_range_inr).1 E); exact ⟨congrArg _ r, s⟩
  covers_pieces x := by
    rcases x with x|x
    · refine ⟨inl (U.pieceIndex x), ?_⟩; change Joined (w (inl _)) _; rw [h]; exact (U.joined_pieceBasepoint x).map continuous_inl
    refine ⟨inr (V.pieceIndex x), ?_⟩; change Joined (w (inr _)) _; rw [k]; apply Joined.map _ continuous_inr
    exact ((V.joined_iff_same_piece (V.pieceIndex x) (V.pieceIndex x) _ V.baseIndex).2 rfl).trans
      (V.joined_pieceBasepoint x)
  joined_iff_same_piece := by
    rintro (x|x) (y|y) m n
    · change Joined (w (inl _)) (w (inl _)) ↔ _; rw [h, h, Sum.inl.injEq]; exact (joined_iff_of_clopen .inl isOpen_range_inl).trans (U.joined_iff_same_piece ..)
    · change Joined (w (inl _)) (w (inr _)) ↔ _; rw [h, k]; exact ⟨fun p => (not_joined_inl_inr p).elim, fun p => by contradiction⟩
    · change Joined (w (inr _)) (w (inl _)) ↔ _; rw [k, h]; exact ⟨fun p => (not_joined_inl_inr p.symm).elim, fun p => by contradiction⟩
    change Joined (w (inr _)) (w (inr _)) ↔ _; rw [k, k, Sum.inr.injEq]; exact (joined_iff_of_clopen .inr isOpen_range_inr).trans (V.joined_iff_same_piece ..)

lemma seamIndex_inl (x : A) :
    (sumComponents U V h k).seamIndex (inl x) = (inl (U.seamIndex x).1, (U.seamIndex x).2) := by
  rw [← seamIndex_eq (sumComponents U V h k) ((sumComponents U V h k).basepoint
        (inl (U.seamIndex x).1) (U.seamIndex x).2) _ ((U.joined_seamBasepoint x).map
        continuous_inl), seamIndex_basepoint]

lemma seamIndex_inr (x : B) :
    (sumComponents U V h k).seamIndex (inr x) = (inr (V.seamIndex x).1, (V.seamIndex x).2) := by
  rw [← seamIndex_eq (sumComponents U V h k) ((sumComponents U V h k).basepoint
        (inr (V.seamIndex x).1) (V.seamIndex x).2) _ ((V.joined_seamBasepoint x).map
        continuous_inr), seamIndex_basepoint]

@[simp] lemma dual_inl (f : C(A ⊕ B, C)) (a : A) (b : B) [PathConnectedSpace A]
    [PathConnectedSpace B]
 [PathConnectedSpace C] (x : A) : (dual f a b).seamIndex (inl x) = ((), false) :=
  (seamIndex_eq (dual f a b) _ ((dual f a b).basepoint () false)
      ((PathConnectedSpace.joined x a).map continuous_inl)).trans (seamIndex_basepoint ..)

@[simp] lemma dual_inr (f : C(A ⊕ B, C)) (a : A) (b : B) [PathConnectedSpace A]
    [PathConnectedSpace B]
 [PathConnectedSpace C] (x : B) : (dual f a b).seamIndex (inr x) = ((), true) :=
  (seamIndex_eq (dual f a b) _ ((dual f a b).basepoint () true)
      ((PathConnectedSpace.joined x b).map continuous_inr)).trans (seamIndex_basepoint ..)

end CollarGluing.AttachmentComponents
end

end OAI.AlgebraicTopology.GroupoidVanKampen

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set Function Filter unitInterval TopologicalSpace _root_.Topology
open scoped PathOrder
open Path.Homotopic.Quotient Transport
noncomputable section
universe u
variable {A B C D X : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
 [TopologicalSpace D] [TopologicalSpace X]
 {G : Type*} [Group G]

abbrev leftSlice (y : B) : C(A, A×B) := ⟨fun a => (a, y), by fun_prop⟩

abbrev rightSlice (x : A) : C(B, A×B) := ⟨fun y => (x, y), by fun_prop⟩

namespace ProductPaths
variable {x x' : A} {y y' : B}

def pairClass (p : PathClass x x') (q : PathClass y y') := Path.Homotopic.prod p q

abbrev fstClass {x x' : A × B} (p : PathClass x x') : PathClass x.1 x'.1 := p.map ContinuousMap.fst

abbrev sndClass {x x' : A × B} (p : PathClass x x') : PathClass x.2 x'.2 := p.map ContinuousMap.snd

@[simp] lemma fst_pairClass (p : PathClass x x') (q : PathClass y y') :
    fstClass (pairClass p q) = p :=
  Path.Homotopic.projLeft_prod p q

lemma pairClass_fst_snd {x x' : A × B} (p : PathClass x x') :
    pairClass (fstClass p) (sndClass p) = p :=
  Path.Homotopic.prod_projLeft_projRight p

lemma ext_projections {x x' : A × B} {p q : PathClass x x'} (h : fstClass p = fstClass q)
    (k : sndClass p = sndClass q) :
    p = q := by
  nth_rw 1 [←pairClass_fst_snd p]; rw [h, k, pairClass_fst_snd]

lemma pairClass_trans {z : A} {w : B} (p : PathClass x x') (q : PathClass y y')
    (p' : PathClass x' z) (q' : PathClass y' w) :
    pairClass p q ◇> pairClass p' q' = pairClass (p ◇> p') (q ◇> q') :=
      Path.Homotopic.comp_prod_eq_prod_comp p q p' q'

abbrev product (f : C(A, B)) (g : C(C, D)) : C(A×C, B×D) :=
  ⟨Prod.map f g, f.continuous.prodMap g.continuous⟩

lemma map_pairClass {p : PathClass x x'} {y y' : C} (q : PathClass y y') (f : C(A, B))
    (g : C(C, D)) :
    (pairClass p q).map (product f g) = pairClass (p.map f) (q.map g) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q => rfl

lemma pairClass_refl_right (p : PathClass x x') (y : B) :
    pairClass p (refl y) = p.map (leftSlice y) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => rfl

lemma pairClass_refl_left (q : PathClass y y') (x : A) :
    pairClass (refl x) q = q.map (rightSlice x) := by
  induction q using Path.Homotopic.Quotient.ind with | mk q => rfl

lemma left_then_right (p : PathClass x x') (q : PathClass y y') :
    pairClass p q = p.map (leftSlice y) ◇> q.map (rightSlice x') := by
  rw [←pairClass_refl_right, ← pairClass_refl_left, pairClass_trans]; simp

lemma right_then_left (p : PathClass x x') (q : PathClass y y') :
    pairClass p q = q.map (rightSlice x) ◇> p.map (leftSlice y') := by
  rw [←pairClass_refl_right, ←pairClass_refl_left, pairClass_trans]; simp

lemma holonomy_le_of_factors (T : Transport (A×B) G) (K : Subgroup G)
    (h : (T.pull (leftSlice y)).HolonomyLE x K) (k : (T.pull (rightSlice x)).HolonomyLE y K) :
      T.HolonomyLE (x, y) K := by
  apply HolonomyLE.iff_pathClass.2; intro p; rw [← pairClass_fst_snd p, left_then_right, eval_trans, ←pull_eval, ←pull_eval]; exact K.mul_mem (h.mem _) (k.mem _)

lemma eval_rectangle (T : Transport (A×B) G) (p : PathClass x x') (q : PathClass y y') :
    T.eval (p.map (leftSlice y))*T.eval (q.map (rightSlice x')) =
      T.eval (q.map (rightSlice x))*T.eval (p.map (leftSlice y')) := by
  rw [←T.eval_trans, ←T.eval_trans, ←left_then_right, ←right_then_left]

lemma conjugate_along_right (T : Transport (A×B) G) (p : PathClass x x) (q : PathClass y y') :
   (T.pull (leftSlice y)).eval p = MulAut.conj (T.eval (q.map (rightSlice x)))
     ((T.pull (leftSlice y')).eval p) := by
  rw [T.pull_eval, T.pull_eval, MulAut.conj_apply, eq_mul_inv_iff_mul_eq]; exact eval_rectangle ..

lemma fst_injective_iff [SimplyConnectedSpace B] {x x' : A × B} {p q : PathClass x x'} :
    p = q ↔ fstClass p = fstClass q :=
  ⟨fun e => congrArg fstClass e, fun e => ext_projections e (Subsingleton.elim ..)⟩

lemma surjectiveOnLoops_prod (f : C(A, B)) (g : C(C, D)) {y : C} (h : SurjectiveOnLoops f x)
    (k : SurjectiveOnLoops g y) :
    SurjectiveOnLoops (product f g) (x, y) := by
  intro p; obtain ⟨p₁, e⟩ := h (fstClass p); obtain ⟨p₂, e'⟩ := k (sndClass p)
  refine ⟨pairClass p₁ p₂, ?_⟩
  erw [map_pairClass p₂ f g, e, e']; exact pairClass_fst_snd p

lemma surjectiveOnLoops_leftSlice [SimplyConnectedSpace B] (x : A) (y : B) :
    SurjectiveOnLoops (leftSlice y) x :=
  fun p => ⟨fstClass p, by
  apply fst_injective_iff.mpr
  rw [← pairClass_refl_right, fst_pairClass]⟩

end ProductPaths

lemma SurjectiveOnLoops.id (x : A) : SurjectiveOnLoops (.id A) x := fun p => ⟨p, pathClass_map_id p⟩

lemma SurjectiveOnLoops.of_simplyConnected [SimplyConnectedSpace A] (f : C(B, A)) (b : B) :
    SurjectiveOnLoops f b :=
  fun _ => ⟨refl _, Subsingleton.elim ..⟩

end

end OAI.AlgebraicTopology.GroupoidVanKampen
