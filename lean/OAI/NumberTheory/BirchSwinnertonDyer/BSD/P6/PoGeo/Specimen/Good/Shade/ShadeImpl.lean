module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Dome
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StagePath
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsFiniteCover.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Weak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Shade

open Plate Sing

section Cup
variable {X : Type} [TopologicalSpace X] {A : Type} [CommRing A]

private theorem dark {u : Set X} (hu : IsOpen u) (a : Betti X A) (ha : bRes u A a = 0) :
    ∃ c hc, a = (Co X A).cl c hc ∧ ∀ x ∈ u, zeroNear x c := by
  induction a using DG.H_induction with
  | _ c hc =>
    rw [bRes,DG.Hom.H_cl] at ha
    obtain ⟨s,hs⟩ := (DG.cl_eq_zero _).mp ha
    obtain ⟨r,rfl⟩ := res_surjective u A s
    refine ⟨c - _, hc.sub (DG.cycle_d _ r), ?_, ?_⟩
    · rw [DG.cl_sub hc (DG.cycle_d _ r),DG.cl_d,sub_zero]
    rw [← res_eq_zero hu,map_sub,← DG.Hom.d_apply₀]
    exact sub_eq_zero.mpr hs.symm

private theorem eclipse {u v : Set X} (hu : IsOpen u) (hv : IsOpen v)
    (cover : ∀ x : X, x ∈ u ∨ x ∈ v)
    (a b : Betti X A) (ha : bRes u A a = 0) (hb : bRes v A b = 0) :
    bCup X A a b = 0 := by
  obtain ⟨c,hc,rfl,h⟩ := dark hu a ha
  obtain ⟨d,hd,rfl,k⟩ := dark hv b hb
  rw [bCup,DG.Pair.H_cl,← DG.cl_zero]
  refine DG.cl_congr (forall_zeroNear.mp fun x => ?_)
  rcases cover x with l|r
  · exact (h x l).cup_left _
  · exact (k x r).cup_right _
end Cup

variable {d : ℕ} {p : Specimen d ℂ} (h : p.Good)
open scoped Common.Analytic

local notation "here" => RingHom.id ℂ
local notation "Y" => h.Y.pt here
local notation "σ" => TopCat.Hom.hom (h.deck.pt here)
local notation "V" => p.T.pt here

private theorem roof :
    ∃ u : Set Y, IsOpen u ∧ (∀ y, y ∈ u ∨ y ∈ h.dome) ∧
    ContinuousMap.Homotopic
      (⟨fun y => σ y.val,(ContinuousMap.continuous σ).comp continuous_subtype_val⟩ : C(u, Y))
      ⟨_,continuous_subtype_val⟩ := by
  let M : Stage Y := (h.Y.scene here).toStage
  obtain ⟨U,m,t⟩ := M.homotopic_proj
  let g (y) := (σ y,y)
  have c : Continuous g := (ContinuousMap.continuous σ).prodMk continuous_id
  let u := g ⁻¹' U
  let f : C(u,U) := ⟨fun y => ⟨_,y.property⟩,(c.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨u,U.isOpen.preimage c,?_,t.comp (.refl f)⟩
  intro y
  by_cases e : σ y = y
  · exact Or.inl (by change (σ y,y) ∈ U; rw [e]; exact m y)
  · exact Or.inr e

variable (A : Type) [Field A] [CharZero A]
local notation "δ" => bPull (ContinuousMap.continuous σ) A
local notation "π" => bPull (ContinuousMap.continuous (TopCat.Hom.hom (h.cover.pt here))) A
local notation "H" => Betti Y A

omit [CharZero A] in
private theorem twice (x : H) : δ (δ x) = x := by
  rw [bPull_bPull, bPull_congr _ continuous_id A ?_,bPull_id,DG.id_apply]
  intro y
  exact congrArg (fun f => (f.pt here) y) h.deck_squared

omit [CharZero A] in
private theorem minus (x : H) : δ (x - δ x) = -(x - δ x) := by
  rw [map_sub,twice,neg_sub]

/-- Input: PD detects all classes by left test. -/
private structure Beacon (tr : H →ₗ[A] A) : Prop where
  detects : ∀ y : H, (∀ x, tr (bCup Y A x y) = 0) → y = 0
  fixed : ∀ x, tr (δ x) = tr x
  top : ∀ x, tr ((H).part (2*d) x) = tr x


omit [CharZero A] in
private theorem beacon : ∃ tr, Beacon h A tr := by
  have := p.Y_proper
  have : CompactSpace Y := p.Y.compactSpace_pt_of_universallyClosed _
  let M : Scene Y := h.Y.scene here
  let o := M.orientation
  have := M.t2
  have dim (x : Y) : M.dim x = 2 * d :=
    (M.two_cdim x).symm.trans (congrArg _ (h.dim.cdim x))
  refine ⟨o.classicL A, ?_, ?_, ?_⟩
  · intro y hy
    apply (o.duality dim A).injective
    rw [map_zero]
    refine LinearMap.ext fun a => ?_
    change o.pd A a y = 0
    rw [← kFull_kι_H Filter.cocompact_eq_bot a, o.pd_compactFull]
    exact hy _
  · intro x
    have i : Function.Involutive (σ : Y → Y) :=
      fun y => congrArg (fun f => (f.pt here) y) h.deck_squared
    have hol : M.Hol M σ := h.deck.hol_pt here
    let e : Y ≃ₜ Y := ⟨⟨σ,σ,i,i⟩,hol.continuous,hol.continuous⟩
    have hf : Topology.IsOpenEmbedding (σ : Y → Y) := e.isOpenEmbedding
    have hs : o.Preserves o σ := by
      intro y
      have l : M.LocalIso M σ σ y :=
        ⟨⟨⟨.of_forall i,.of_forall i⟩,(hol _).smooth,(hol _).smooth⟩,hol _⟩
      exact l.preservesAt

    let a := (compactFull Y A).H x
    have step := congrArg (fun z => δ z) (bPull_bCompactPush hf a)
    have back : (kι _ A).H (bCompactPush hf A a) = δ x := by
      change δ (δ _) = δ ((kι _ A).H ((compactFull Y A).H x)) at step
      rwa [twice, kι_kFull_H] at step
    change o.classic A (δ x) = o.trace A a
    rw [← back, o.classic_kι]
    exact o.trace_push o dim hf hs a
  · intro x
    simpa [Stage.Orientation.classicL_apply] using o.classic_part dim x

private theorem sign_pair {tr} (t : Beacon h A tr)
    {x y} (hy : δ y = -y)
    (hz : tr (bCup Y A (x - δ x) y) = 0) :
    tr (bCup Y A x y) = 0 := by
  rw [map_sub,AddMonoidHom.sub_apply,map_sub,t.fixed _ |>.symm] at hz
  rw [bPull_bCup,hy,map_neg,map_neg,sub_eq_zero] at hz
  rw [← t.fixed,bPull_bCup,hy,map_neg,map_neg,neg_eq_self.mp hz,neg_zero]

private theorem arc_inj : Function.Injective (bPull h.arc.continuous A) := by
  have t : IsFiniteCover h.arc := by
    refine ⟨h.arc_covering.1, fun y => ?_⟩
    exact Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (by rw [h.arc_covering.2]; simp))
  exact t.bPull_injective h.arc_surj A

private theorem dome_zero (x : H) (hx : π x = 0) :
    bRes (h.dome : Set Y) A x = 0 := by
  apply arc_inj h A
  erw [map_zero,bRes,bPull_bPull]
  exact hx

omit [CharZero A] in
private theorem shadow :
    ∃ u : Set Y, IsOpen u ∧ (∀ y, y ∈ u ∨ y ∈ h.dome) ∧
    ∀ x, bRes u A (x - δ x) = 0 := by
  obtain ⟨u,o,c,e⟩ := roof h
  refine ⟨u,o,c,fun x => ?_⟩
  rw [map_sub,bRes,bPull_bPull]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (bPull_homotopic e A).symm x)

public theorem inj {x : Betti (h.Y.pt (.id ℂ)) A}
    (anti : bPull (h.deck.pt (.id ℂ)).hom.continuous A x = -x)
    (hx : bPull (h.cover.pt (.id ℂ)).hom.continuous A x = 0) : x = 0 := by
  obtain ⟨tr,t⟩ := beacon h A
  apply t.detects
  intro y
  apply sign_pair h A t anti
  obtain ⟨_,o,c,e⟩ := shadow h A
  rw [eclipse o h.dome.isOpen c _ _ (e y) (dome_zero h A x hx),map_zero]

private theorem cone : (Betti V A).LE d := p.T.affine_vanishing p.T_dim inferInstance here A

private theorem high {i : ℤ} (hi : d < i) {x : H}
    (hx : δ x = -x) (dx : (H).Deg i x) : x = 0 :=
  inj h A hx (cone A hi ((π).deg₀ dx))

private theorem van {i : ℤ} (hi : i ≠ d) {x : H}
    (hx : δ x = -x) (dx : (H).Deg i x) : x = 0 := by
  by_cases hi' : d < i
  · exact high h A hi' hx dx
  obtain ⟨tr,t⟩ := beacon h A
  apply t.detects
  intro y
  induction y using DG.induction with
  | deg j y dy =>
    apply sign_pair h A t hx
    have dz := dy.sub ((δ).deg₀ dy)
    by_cases hj : d < j
    · rw [high h A hj (minus h A y) dz,map_zero]
      simp
    · rw [← t.top, ((bCup Y A).deg dz dx).part,_root_.ite_eq_right (by omega),map_zero]
  | add => rw [map_add,AddMonoidHom.add_apply,map_add]; simp [*]

public theorem middle {x : Betti (h.Y.pt (.id ℂ)) A}
    (anti : bPull (h.deck.pt (.id ℂ)).hom.continuous A x = -x) :
    (Betti (h.Y.pt (.id ℂ)) A).Deg d x := by
  rw [DG.deg_iff]
  apply DG.part_ext
  intro i
  rw [DG.part_part]
  split
  · rfl
  · rename_i hi
    exact (van h A hi (by rw [← DG.Hom.part_apply₀,anti,map_neg]) (DG.deg_part ..)).symm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Shade
