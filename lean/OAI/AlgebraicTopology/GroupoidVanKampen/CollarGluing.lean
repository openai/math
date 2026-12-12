import OAI.AlgebraicTopology.GroupoidVanKampen.Holonomy
import OAI.Geometry.Manifold.Gluing.ClosedSpan

/-!
Collars allow path transports that agree along a common boundary to descend to the space obtained by
gluing the two closed pieces.
-/

/-! ## Collar transport descent across zero -/

namespace OAI

open OAI.AlgebraicTopology.GroupoidVanKampen
open OAI.Geometry.Manifold.Gluing Set Function Filter unitInterval TopologicalSpace _root_.Topology
open scoped PathOrder
open Path.Homotopic.Quotient
noncomputable section
variable {A B C X Y Z : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
 [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 {G : Type*} [Group G]

namespace Geometry.Manifold.Gluing
namespace ClosedSpan.IsPushout

variable {R : ClosedSpan A B C} {i : B → X} {j : C → X}

abbrev i' (P : R.IsPushout i j) : C(B, X) := ⟨i, P.closed_left.continuous⟩

abbrev j' (P : R.IsPushout i j) : C(C, X) := ⟨j, P.closed_right.continuous⟩

end ClosedSpan.IsPushout
namespace Collar

abbrev boundaryMap (L : Collar A B) : C(A, B) :=
  ⟨L.boundary, L.isClosedEmbedding_boundary.continuous⟩

abbrev continuousMap (L : Collar A B) : C(A × Half, B) := ⟨L.map, L.emb.continuous⟩

def interiorSet (L : Collar A B) : Set B := (range L.boundary)ᶜ

abbrev includeInterior (L : Collar A B) : C(L.interiorSet, B) := inclusionMap _

lemma isOpenEmbedding_includeInterior (L : Collar A B) : IsOpenEmbedding L.includeInterior :=
  L.closed.isOpen_compl.isOpenEmbedding_subtypeVal

end Collar
end Geometry.Manifold.Gluing

namespace AlgebraicTopology.GroupoidVanKampen.CollarGluing

abbrev boundaryInclusion : C(A, A×Half) :=
  ⟨Geometry.Manifold.Gluing.zeroSection, isClosedEmbedding_zeroSection.continuous⟩

abbrev leftHalf : C(A×Half, A×Band) := bandPushout.i'

abbrev rightHalf : C(A×Half, A×Band) := bandPushout.j'

abbrev projectZero (Y Z : Type*) [TopologicalSpace Y] [TopologicalSpace Z] [Zero Z] :
    C(Y × Z, Y × Z) :=
  .prodMk .fst (.const _ 0)

abbrev zeroSection (Y Z : Type*) [TopologicalSpace Y] [TopologicalSpace Z] [Zero Z] : C(Y, Y × Z) :=
  .prodMk (.id Y) (.const _ 0)

def scaleHalf (t : I) (x : Half) : Half := ⟨t.1*x.1, mul_nonneg t.2.1 x.2.1,
 (mul_le_of_le_one_left x.2.1 t.2.2).trans_lt x.2.2⟩

def scaleBand (t : I) (x : Band) : Band := by
  refine ⟨t.1*x.1, ?_⟩
  rcases Band.pos_or_neg x with ⟨s,rfl⟩|⟨s,rfl⟩
  · exact (Band.pos (scaleHalf t s)).property
  rw [Band.neg_val, mul_neg]
  exact (Band.neg (scaleHalf t s)).property

def halfFlow (A : Type*) [TopologicalSpace A] : (projectZero A ↑Half).Homotopy (.id _) where
  toFun x := (x.2.1, scaleHalf x.1 x.2.2)
  continuous_toFun := by unfold scaleHalf; fun_prop
  map_zero_left p := Prod.ext rfl (Subtype.ext (zero_mul _))
  map_one_left p := Prod.ext rfl (Subtype.ext (one_mul _))

def bandFlow (A : Type*) [TopologicalSpace A] : (projectZero A ↑Band).Homotopy (.id _) where
  toFun x := (x.2.1, scaleBand x.1 x.2.2)
  continuous_toFun := by unfold scaleBand; fun_prop
  map_zero_left p := Prod.ext rfl (Subtype.ext (zero_mul _))
  map_one_left p := Prod.ext rfl (Subtype.ext (one_mul _))

lemma flow_zero_half (x : A) : Transport.flow (halfFlow A) (x, (0 : Half)) = .const _ (x, 0) :=
  ContinuousMap.ext fun _ => Prod.ext rfl (Subtype.ext (mul_zero _))

lemma flow_on_L (p : A × Half) : Transport.flow (bandFlow A) (leftHalf p) =
    leftHalf.comp (Transport.flow (halfFlow A) p) := ContinuousMap.ext fun _ =>
      Prod.ext rfl (Subtype.ext (mul_neg _ _))

lemma flow_on_R (p : A × Half) : Transport.flow (bandFlow A) (rightHalf p) =
    rightHalf.comp (Transport.flow (halfFlow A) p) := ContinuousMap.ext fun _ => rfl

variable (T T' : Transport (A×Band) G)

lemma adjust_of_retract {Z : Type*} [TopologicalSpace Z] [Zero Z] (T : Transport (A×Z) G)
    (F : (projectZero A Z).Homotopy (.id (A×Z))) : T =
      ((T.pull (CollarGluing.zeroSection A Z)).pull (ContinuousMap.fst : C(A×Z, A))).adjust
        (fun x => (T.read (Transport.flow F x))⁻¹) :=
  (Transport.Gauge.homotopy T F).symm.eq_adjust

lemma pull_zeroSection_eq (T0 : Transport (A×Half) G) (h : T.pull leftHalf = T0) :
    T.pull (CollarGluing.zeroSection A ↑Band) = T0.pull boundaryInclusion := by
  have e : (leftHalf (A := A)).comp boundaryInclusion = CollarGluing.zeroSection A ↑Band :=
    ContinuousMap.ext fun _ => Prod.ext rfl Band.neg_zero
  rw [← e, ←T.pull_comp, h]

lemma mapsInto_band (K : Subgroup G) (h : (T.pull leftHalf).MapsInto K)
    (k : (T.pull rightHalf).MapsInto K) :
    T.MapsInto K := by
  have f : (T.pull (CollarGluing.zeroSection A ↑Band)).MapsInto K := by rw [pull_zeroSection_eq T _ rfl]; exact h.pull _
  apply @Transport.MapsInto.gauge _ _ _ _ ((T.pull (CollarGluing.zeroSection A ↑Band)).pull .fst) _
    _
    (fun x => (T.read (Transport.flow (bandFlow A) x))⁻¹) (f.pull .fst) ((Transport.Gauge.homotopy T (bandFlow A)).symm)
  intro x; apply inv_mem; rcases bandPushout.onto x with ⟨y,rfl⟩|⟨y,rfl⟩
  · rw [show intoL y = leftHalf y from rfl, flow_on_L]; exact h _
  rw [show intoR y = rightHalf y from rfl, flow_on_R]; exact k _

lemma exists_band_transport (U V : Transport (A×Half) G) (h : U.pull boundaryInclusion =
      V.pull boundaryInclusion) :
    ∃ T : Transport (A×Band) G, T.pull leftHalf = U ∧ T.pull rightHalf = V := by
  let F (p : A × Half) := (U.read (Transport.flow (halfFlow A) p))⁻¹
  let K (p : A × Half) := (V.read (Transport.flow (halfFlow A) p))⁻¹
  have good (x : A) :
      F (Geometry.Manifold.Gluing.zeroSection x) = K (Geometry.Manifold.Gluing.zeroSection x) := by
    change (U.read (Transport.flow (halfFlow A) (x, 0)))⁻¹ = (V.read (Transport.flow (halfFlow A) (x, 0)))⁻¹; rw [flow_zero_half, U.const, V.const]
  let T0 := U.pull boundaryInclusion
  let T := T0.pull (ContinuousMap.fst : C(A×Band, A))
  refine ⟨T.adjust (bandPushout.desc F K), ?_, ?_⟩
  · apply Transport.ext; funext c
    change bandPushout.desc F K (intoL (c 0)) * T.read (leftHalf.comp c) *
      (bandPushout.desc F K (intoL (c 1)))⁻¹ = _
    rw [bandPushout.desc_left, bandPushout.desc_left]
    exact congrArg (fun T => T.read c) (adjust_of_retract U (halfFlow A)).symm
  · apply Transport.ext; funext c
    change bandPushout.desc F K (intoR (c 0)) * T.read (rightHalf.comp c) *
      (bandPushout.desc F K (intoR (c 1)))⁻¹ = _
    rw [bandPushout.desc_right good, bandPushout.desc_right good]
    change (((U.pull boundaryInclusion).pull ContinuousMap.fst).adjust K).read c = _
    rw [h]
    exact congrArg (fun T => T.read c) (adjust_of_retract V (halfFlow A)).symm

end AlgebraicTopology.GroupoidVanKampen.CollarGluing
end

end OAI

/-! Seam A (incl boundary if any) has actual product collars on both sides. -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing

open OAI.Geometry.Manifold.Gluing Set Function Filter unitInterval TopologicalSpace _root_.Topology
open scoped PathOrder
open Path.Homotopic.Quotient
noncomputable section
universe u
variable {A B C X : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace X]
 {G : Type*} [Group G]
variable {L : Collar A B} {R : Collar A C} {i : B → X} {j : C → X} (P : (L.span R).IsPushout i j)
variable (T T' : Transport X G)

abbrev bridge : C(A × Band, X) := ⟨L.collarBridge R, (L.tube_open R P).continuous⟩

lemma bridge_L (x : A × Half) : bridge P (leftHalf x) = i (L.map x) := L.collarBridge_neg R x

lemma bridge_R (x : A × Half) : bridge P (rightHalf x) = j (R.map x) := L.collarBridge_pos R P x

lemma bridge_mem_left (x : A × Band) : bridge P x ∈ range i ↔ x ∈ range intoL := by
  constructor
  · intro e; rcases bandPushout.onto x with k|⟨⟨y,t⟩,rfl⟩; exact k
    rw [show intoR (y, t) = rightHalf (y, t) from rfl, bridge_R] at e
    obtain rfl := R.mem_boundary_iff.1 ((P.flip.mem_right_iff _).1 e)
    exact ⟨(y, 0), Prod.ext rfl Band.neg_zero⟩
  rintro ⟨x, rfl⟩; exact ⟨_, (bridge_L P x).symm⟩

lemma bridge_mem_right (x : A × Band) : bridge P x ∈ range j ↔ x ∈ range intoR := by
  constructor
  · intro e; rcases bandPushout.onto x with ⟨⟨y,t⟩,rfl⟩|k
    · rw [show intoL (y, t) = leftHalf (y, t) from rfl, bridge_L] at e
      obtain rfl := L.mem_boundary_iff.1 ((P.mem_right_iff _).1 e); exact ⟨(y, 0), Prod.ext rfl Band.neg_zero.symm⟩
    exact k
  rintro ⟨x, rfl⟩; exact ⟨_, (bridge_R P x).symm⟩

abbrev leftInteriorMap : C(L.interiorSet, X) := P.i'.comp L.includeInterior

abbrev rightInteriorMap : C(R.interiorSet, X) := P.j'.comp R.includeInterior

def collarCover (L : Collar A B) : EmbeddedCover B Bool :=
  EmbeddedCover.binary _ _ L.includeInterior L.map L.isOpenEmbedding_includeInterior L.emb
    fun x => by
  by_cases h : x ∈ range L.boundary
  · obtain ⟨z, rfl⟩ := h; exact Or.inr ⟨(z, 0), rfl⟩
  exact Or.inl ⟨⟨x, h⟩, rfl⟩

lemma collar_ext (T S : Transport B G) (h : T.pull L.includeInterior = S.pull L.includeInterior)
    (k : T.pull L.continuousMap = S.pull L.continuousMap) :
    T = S := by
  apply (collarCover L).ext_pull_cover
  rintro ⟨⟩; exact k; exact h

def gluingCover : EmbeddedCover X (Option Bool) :=
  EmbeddedCover.ternary _ _ (leftInteriorMap P) (rightInteriorMap P) (bridge P)
  (P.isOpenEmbedding_off_seam L.isOpenEmbedding_includeInterior fun x => x.property)
  (P.flip.isOpenEmbedding_off_seam R.isOpenEmbedding_includeInterior fun x => x.property)
    (L.tube_open R P) (fun x => by
  rcases P.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  · rcases (collarCover L).coverage x with ⟨e, h⟩; cases e <;> rcases h with ⟨z, rfl⟩
    · exact Or.inr (Or.inr ⟨_, bridge_L P z⟩)
    exact Or.inl ⟨z, rfl⟩
  rcases (collarCover R).coverage x with ⟨e, h⟩; cases e <;> rcases h with ⟨z, rfl⟩
  · exact Or.inr (Or.inr ⟨_, bridge_R P z⟩)
  exact Or.inr (Or.inl ⟨z, rfl⟩))

lemma pull_bridge_left : (T.pull (bridge P)).pull leftHalf = (T.pull P.i').pull L.continuousMap :=
  T.pull_congr ((bridge P).comp leftHalf) (P.i'.comp L.continuousMap) (bridge_L P)

lemma pull_bridge_right : (T.pull (bridge P)).pull rightHalf = (T.pull P.j').pull R.continuousMap :=
  T.pull_congr ((bridge P).comp rightHalf) (P.j'.comp R.continuousMap) (bridge_R P)

/-- Similarly for containment in K on all paths. -/
lemma mapsInto_of_pieces (K : Subgroup G) (h : (T.pull P.i').MapsInto K)
    (k : (T.pull P.j').MapsInto K) :
    T.MapsInto K :=
  (gluingCover P).mapsInto_of_cover T K fun m => match m with
    | some true => h.pull L.includeInterior
    | some false => k.pull R.includeInterior
    | none => mapsInto_band _ K (by change ((T.pull (bridge P)).pull leftHalf).MapsInto K; rw [pull_bridge_left]; exact h.pull _)
                    (by change ((T.pull (bridge P)).pull rightHalf).MapsInto K; rw [pull_bridge_right]; exact k.pull _)

lemma pull_seam_eq : (T.pull P.i').pull L.boundaryMap = (T.pull P.j').pull R.boundaryMap :=
  T.pull_congr (P.i'.comp L.boundaryMap) (P.j'.comp R.boundaryMap) P.commutes

variable (U : Transport B G) (V : Transport C G)

lemma match_interiors :
    Matches (f := leftInteriorMap P) (g := rightInteriorMap P) (U.pull L.includeInterior)
      (V.pull R.includeInterior) := by
  intro a b h
  have e : i (a 0) ∈ range j := ⟨(b 0 : C), (h 0).symm⟩
  exact ((a 0).property ((P.mem_right_iff _).1 e)).elim

lemma match_bridge_left (T0 : Transport (A×Band) G) (h : T0.pull leftHalf =
      U.pull L.continuousMap) :
    Matches (f := bridge P) (g := leftInteriorMap P) T0 (U.pull L.includeInterior) := by
  intro c d k
  have lift (t : I) : c t ∈ range intoL := (bridge_mem_left P _).1 ⟨(d t : B), (k t).symm⟩
  let m := liftsInto bandPushout.closed_left.isEmbedding c lift
  have e : leftHalf.comp m = c :=
    ContinuousMap.ext fun t => of_liftsInto bandPushout.closed_left.isEmbedding c lift t
  have r : L.continuousMap.comp m = L.includeInterior.comp d := by
    apply ContinuousMap.ext; intro t; apply P.closed_left.injective
    change i (L.map (m t)) = _; rw [← bridge_L P, ← ContinuousMap.comp_apply leftHalf m, e]; exact k t
  calc
    _ = (T0.pull leftHalf).read m := (congrArg T0.read e).symm
    _ = _ := by rw [h]; exact congrArg U.read r

lemma match_bridge_right (T0 : Transport (A×Band) G) (h : T0.pull rightHalf =
      V.pull R.continuousMap) :
    Matches (f := bridge P) (g := rightInteriorMap P) T0 (V.pull R.includeInterior) := by
  intro c d k
  have lift (t : I) : c t ∈ range intoR := (bridge_mem_right P _).1 ⟨(d t : C), (k t).symm⟩
  let m := liftsInto bandPushout.closed_right.isEmbedding c lift
  have e : rightHalf.comp m = c :=
    ContinuousMap.ext fun t => of_liftsInto bandPushout.closed_right.isEmbedding c lift t
  have r : R.continuousMap.comp m = R.includeInterior.comp d := by
    apply ContinuousMap.ext; intro t; apply P.closed_right.injective
    change j (R.map (m t)) = _; rw [← bridge_R P, ← ContinuousMap.comp_apply rightHalf m, e]; exact k t
  calc
    _ = (T0.pull rightHalf).read m := (congrArg T0.read e).symm
    _ = _ := by rw [h]; exact congrArg V.read r

lemma exists_glued (h : U.pull L.boundaryMap = V.pull R.boundaryMap) :
    ∃ T : Transport X G, T.pull P.i' = U ∧ T.pull P.j' = V := by
  obtain ⟨T0, e, f⟩ :=
    CollarGluing.exists_band_transport (U.pull L.continuousMap) (V.pull R.continuousMap) h
  let F : ∀ k, Transport ((gluingCover P).Part k) G
     | none => T0
     | some true => U.pull L.includeInterior
     | some false => V.pull R.includeInterior
  have H (a b : Option Bool) :
      Matches (f := (gluingCover P).into a) (g := (gluingCover P).into b) (F a) (F b) := by
    rcases a with _|a <;> rcases b with _|b
    all_goals try cases a
    all_goals try cases b
    all_goals first
      | exact Matches.refl _ ((gluingCover P).isOpenEmbedding _).injective
      | exact match_interiors P U V
      | exact (match_interiors P U V).symm
      | exact match_bridge_left P U _ e
      | exact match_bridge_right P V _ f
      | exact (match_bridge_left P U _ e).symm
      | exact (match_bridge_right P V _ f).symm
  obtain ⟨T, H⟩ := (gluingCover P).glue_exists F H
  have held : T.pull (bridge P) = T0 := H none
  exact ⟨T, collar_ext _ _ (H (some true)) ((pull_bridge_left P T).symm.trans (by rw [held, e])),
       collar_ext _ _ (H (some false)) ((pull_bridge_right P T).symm.trans (by rw [held,f]))⟩

end

end OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
