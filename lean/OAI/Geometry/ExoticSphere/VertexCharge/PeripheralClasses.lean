import OAI.Geometry.ExoticSphere.VertexCharge.BundleCharts

/-!
The peripheral charge generators satisfy a single sum relation. Their coordinates describe the cable
and product vertices.
-/

/-! Compact-support cohomology of `VertexModel`. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

open Decomposition Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
  Manifold.TorusGluing
open Incidence
attribute [local instance] annulusBandLoc
open scoped CohomologyCharts

def rescaledBand (w : Band) : Band :=
  ⟨radius w / 16 - 1, by
    have h := radius_mem w
    constructor <;> linarith [h.1, h.2]⟩

lemma rescaledBand_orientedBandEmbedding : OrientedBandEmbedding rescaledBand cableTurn.det :=
  orientedBandEmbedding_pos (by unfold rescaledBand radius; fun_prop) fun x y e => by
    change radius x / 16 - 1 < radius y / 16 - 1
    unfold radius
    have : x.val < y.val := e
    linarith

def pantsCollar : TorusBand → pantsBundle.X :=
  pageCollar none ∘ Prod.map cableTurn.act rescaledBand

lemma pantsCollar_open : IsOpenEmbedding pantsCollar :=
  (pageCollar_open (n := 2) (by decide) none).comp
    ((turn_open cableTurn).prodMap rescaledBand_orientedBandEmbedding.emb)

lemma pantsCollar_phaseClass (z : Hc TorusBand 1) :
    pageBundlePhaseClass 2 (push pantsCollar_open 1 z) = (-torusBandPhaseClass z) • edge none := by
  refine (congrArg (pageBundlePhaseClass 2) (push_comp
        ((turn_open cableTurn).prodMap rescaledBand_orientedBandEmbedding.emb)
    (pageCollar_open (n:=2) (by decide) none) z)).trans
      ((pageCollar_phaseClass (n := 2) (by decide) none _).trans ?_)
  rw [torusBandPhaseClass_turn cableTurn rescaledBand_orientedBandEmbedding, show cableTurn.det =
      1 from rfl, one_mul]

lemma pantsCollar_chargeClass (z : Hc TorusBand 2) :
    pageBundleChargeClass 2 (push pantsCollar_open 2 z) =
      (-(torusBandChargeClass z).2, ((torusBandChargeClass z).1 + 2 * (torusBandChargeClass z).2) •
          edge none) := by
  refine (congrArg (pageBundleChargeClass 2) (push_comp
        ((turn_open cableTurn).prodMap rescaledBand_orientedBandEmbedding.emb)
    (pageCollar_open (n:=2) (by decide) none) z)).trans
      ((pageCollar_chargeClass (n := 2) (by decide) none _).trans ?_)
  rw [torusBandChargeClass_turn cableTurn rescaledBand_orientedBandEmbedding]
  simp [columns, cableTurn]

lemma pantsCollar_chargeClass_inj : Injective (push pantsCollar_open 2) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have e := pantsCollar_chargeClass z
  erw [hz, map_zero] at e
  replace e := e.symm
  have y : -(torusBandChargeClass z).2 = 0 := congrArg Prod.fst e
  replace y := neg_eq_zero.mp y
  have x := congrFun (congrArg Prod.snd e) 0
  simp [y, edge] at x
  exact (map_eq_zero_iff torusBandChargeClass torusBandChargeClass.injective).mp (Prod.ext x y)

namespace VertexModel
variable {Y : Manifold.Collars.OrientedManifold 3} {b : Bool} (T : VertexModel Y b)

lemma square (h : b = true) :
    T.base.f ∘ pantsCollar = (T.tube h).f ∘ diskCollar := by
  funext z
  rcases z with ⟨⟨a, m⟩, w⟩
  symm
  refine (T.overlap h a (polarInclusion (m, w)) m _ (radius_mem w).1 rfl).trans ?_
  have e : cableTurn.act (a, m) = (m⁻¹, a*m^2) := by
    norm_num [TorusMatrix.act, cableTurn]
  simp only [pantsCollar, comp_apply, Prod.map_apply, e, pageCollar, productChart, collarPoint,
      rescaledBand]
  rw [show 4 * (1 + (radius w / 16 - 1)) = radius w / 4 by ring]

lemma corePair (h : b = true) :
    OpenClosedPair T.base.f (fun a => (T.tube h).f (a, diskCenter)) := by
  refine ⟨T.base.embedding, ((T.tube h).embedding.continuous.comp
    (continuous_id.prodMk continuous_const)).isClosedEmbedding
      (fun _ _ e => congrArg Prod.fst ((T.tube h).inj e)), ?_⟩
  ext y
  constructor
  · rintro hy ⟨a, rfl⟩
    exact T.bypass h a hy
  · intro hy
    rcases T.cover y with k|⟨_,a,rfl⟩
    · exact k
    exact (hy ⟨a, rfl⟩).elim

lemma core_delta (h : b = true) {n} (hn : n < 2) (x : Hc Circle n) :
    (T.corePair h).delta hn x =
      push pantsCollar_open (n+1) (diskCollar_pair.delta hn x) := by
  have e := diskCollar_pair.push_delta (T.corePair h) hn pantsCollar_open
    (T.tube h).embedding .id (T.square h) rfl x
  rwa [eq_comm, push_id] at e

lemma core_delta_inj (h : b = true) :
    Injective ((T.corePair h).delta (by decide : 1 < 2)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [T.core_delta] at hx
  have hz := pantsCollar_chargeClass_inj (hx.trans (map_zero _).symm)
  obtain ⟨z, rfl⟩ := (diskCollar_pair.exact_delta (by decide : 1 < 2) x).mp hz
  erw [diskBundlePhaseClass.allEq z 0, map_zero]

def prodBase (h : b = false) : pantsBundle.X ≃ₜ Y.X :=
  (show IsHomeomorph T.base.f from
    ⟨T.base.embedding.continuous, T.base.embedding.isOpenMap, T.base.inj, T.prod_surj h⟩).homeomorph

lemma base_surj₁ : Surjective (push T.base.embedding 1) := by
  rcases (show b = false ∨ b = true by cases b <;> simp) with h|h
  · exact (homeomorphEquiv (T.prodBase h) 1).surjective
  · intro z
    apply ((T.corePair h).exact_pull 1 z).mp
    apply T.core_delta_inj h
    rw [map_zero]
    exact ((T.corePair h).exact_delta _ _).mpr ⟨z, rfl⟩

lemma base_surj₂ : Surjective (push T.base.embedding 2) := by
  rcases (show b = false ∨ b = true by cases b <;> simp) with h|h
  · exact (homeomorphEquiv (T.prodBase h) 2).surjective
  · exact (T.corePair h).push_surjective circle_vanish

def prodPhaseClass (h : b = false) : Hc Y.X 1 ≃+ Charges 2 :=
  (homeomorphEquiv (T.prodBase h) 1).symm.trans (pageBundlePhaseClass 2)

def prodChargeClass (h : b = false) : Hc Y.X 2 ≃+ (ℤ × Charges 2) :=
  (homeomorphEquiv (T.prodBase h) 2).symm.trans (pageBundleChargeClass 2)

lemma prodPhaseClass_base (h : b = false) (z : Hc pantsBundle.X 1) :
    T.prodPhaseClass h (push T.base.embedding 1 z) = pageBundlePhaseClass 2 z :=
  congrArg (pageBundlePhaseClass 2) ((homeomorphEquiv (T.prodBase h) 1).symm_apply_apply z)

lemma prodChargeClass_base (h : b = false) (z : Hc pantsBundle.X 2) :
    T.prodChargeClass h (push T.base.embedding 2 z) = pageBundleChargeClass 2 z :=
  congrArg (pageBundleChargeClass 2) ((homeomorphEquiv (T.prodBase h) 2).symm_apply_apply z)

lemma base_kernel (h : b = true) {n} (hn : n < 2) (z : Hc pantsBundle.X (n+1)) :
    push T.base.embedding (n+1) z = 0 ↔
      ∃ w : Hc TorusBand (n+1), push diskCollar_open (n+1) w = 0 ∧
        push pantsCollar_open (n+1) w = z := by
  constructor
  · intro e
    obtain ⟨x, rfl⟩ := ((T.corePair h).exact_push hn z).mp e
    exact ⟨diskCollar_pair.delta hn x, (diskCollar_pair.exact_push hn _).mpr ⟨x, rfl⟩,
      (T.core_delta h hn x).symm⟩
  · rintro ⟨w, e, rfl⟩
    rw [← push_comp, push_comp_eq diskCollar_open (T.tube h).embedding (T.square h), e, map_zero]

lemma base_kernel₁ (h : b = true) (z : Hc pantsBundle.X 1) :
    push T.base.embedding 1 z = 0 ↔ pageBundlePhaseClass 2 z 0 = pageBundlePhaseClass 2 z 1 := by
  rw [T.base_kernel h (by decide : 0 < 2)]
  constructor
  · rintro ⟨w, -, rfl⟩
    rw [pantsCollar_phaseClass]
    rfl
  · intro e
    refine ⟨torusBandPhaseClass.symm (pageBundlePhaseClass 2 z 0), diskBundlePhaseClass.allEq _ _,
        (pageBundlePhaseClass 2).injective ?_⟩
    rw [pantsCollar_phaseClass, torusBandPhaseClass.apply_symm_apply]
    funext i
    fin_cases i
    · simp [edge]
    · simpa [edge] using e

lemma base_kernel₂ (h : b = true) (z : Hc pantsBundle.X 2) :
    push T.base.embedding 2 z = 0 ↔
      (pageBundleChargeClass 2 z).2 + (2 * (pageBundleChargeClass 2 z).1) • edge none = 0 := by
  rw [T.base_kernel h (by decide : 1 < 2)]
  constructor
  · rintro ⟨w, e, rfl⟩
    have ex := (diskBundleChargeClass_diskCollar w).symm
    rw [e, map_zero] at ex
    rw [pantsCollar_chargeClass, ex]
    dsimp
    rw [zero_add, mul_neg, neg_smul, add_neg_cancel]
  · intro e
    refine ⟨torusBandChargeClass.symm (0, -(pageBundleChargeClass 2 z).1),
        diskBundleChargeClass.injective ?_,
      (pageBundleChargeClass 2).injective ?_⟩
    · rw [diskBundleChargeClass_diskCollar, map_zero, torusBandChargeClass.apply_symm_apply]
    · rw [pantsCollar_chargeClass, torusBandChargeClass.apply_symm_apply]
      dsimp
      rw [neg_neg, zero_add, mul_neg, neg_smul]
      exact Prod.ext rfl (eq_neg_of_add_eq_zero_left e).symm

private lemma identify {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : A →+ C} (sf : Surjective f) (sg : Surjective g)
    (k : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ e : B ≃+ C, ∀ x, e (f x) = g x := by
  have ker (x y : A) : f x = f y ↔ g x = g y := by
    rw [← sub_eq_zero, ← map_sub, k, map_sub, sub_eq_zero]
  choose p hp using sf
  choose q hq using sg
  have i (x) : g (p (f x)) = g x := (ker _ _).mp (hp _)
  exact ⟨{
    toFun := g ∘ p
    invFun := f ∘ q
    left_inv := fun x => ((ker _ _).mpr (hq _)).trans (hp x)
    right_inv := fun x => (i _).trans (hq x)
    map_add' := fun x y => by
      change g _ = g _ + g _
      rw [← map_add]
      exact (ker _ _).mp (by rw [map_add, hp, hp, hp])
  }, i⟩

private lemma coordinates₁ (h : b = true) :
    ∃ e : Hc Y.X 1 ≃+ ℤ, ∀ z, e (push T.base.embedding 1 z) = pageBundlePhaseClass 2 z 0 -
      pageBundlePhaseClass 2 z 1 := by
  let d : Charges 2 →+ ℤ :=
    Pi.evalAddMonoidHom (fun _ => ℤ) 0 - Pi.evalAddMonoidHom (fun _ => ℤ) 1
  have s : Surjective d := by
    intro k
    refine ⟨Pi.single 0 k, ?_⟩
    change Pi.single (M := fun _ => ℤ) 0 k (0 : Fin 2) - (Pi.single 0 k : Charges 2) 1 = k
    simp
  exact identify (g := d.comp (pageBundlePhaseClass 2).toAddMonoidHom) T.base_surj₁
    (s.comp (pageBundlePhaseClass 2).surjective)
    (fun x => (T.base_kernel₁ h x).trans sub_eq_zero.symm)

private lemma coordinates₂ (h : b = true) :
    ∃ e : Hc Y.X 2 ≃+ Charges 2, ∀ z, e (push T.base.embedding 2 z) =
      (pageBundleChargeClass 2 z).2 + (2 * (pageBundleChargeClass 2 z).1) • edge none := by
  let d : ℤ × Charges 2 →+ Charges 2 := {
    toFun := fun p => p.2 + (2 * p.1) • edge none
    map_zero' := by simp
    map_add' := fun p q => by
      simp only [Prod.snd_add, Prod.fst_add, mul_add, add_smul]
      abel
  }
  have s : Surjective d := by
    intro k
    refine ⟨(0, k), ?_⟩
    change k + (2 * (0 : ℤ)) • edge none = k
    simp
  exact identify (g := d.comp (pageBundleChargeClass 2).toAddMonoidHom) T.base_surj₂
    (s.comp (pageBundleChargeClass 2).surjective) (T.base_kernel₂ h)

def cablePhaseClass (h : b = true) : Hc Y.X 1 ≃+ ℤ := (T.coordinates₁ h).choose

def cableChargeClass (h : b = true) : Hc Y.X 2 ≃+ Charges 2 := (T.coordinates₂ h).choose

lemma cablePhaseClass_base (h : b = true) (z : Hc pantsBundle.X 1) :
    T.cablePhaseClass h (push T.base.embedding 1 z) = pageBundlePhaseClass 2 z 0 -
      pageBundlePhaseClass 2 z 1 :=
  (T.coordinates₁ h).choose_spec z

lemma cableChargeClass_base (h : b = true) (z : Hc pantsBundle.X 2) :
    T.cableChargeClass h (push T.base.embedding 2 z) =
      (pageBundleChargeClass 2 z).2 + (2 * (pageBundleChargeClass 2 z).1) • edge none :=
  (T.coordinates₂ h).choose_spec z

lemma cableChargeClass_tube (h : b = true) (z : Hc diskBundle.X 2) :
    T.cableChargeClass h (push (T.tube h).embedding 2 z) = diskBundleChargeClass z • edge none := by
  have s : Surjective (push diskCollar_open 2) := diskCollar_pair.push_surjective circle_vanish
  obtain ⟨z, rfl⟩ := s z
  rw [diskBundleChargeClass_diskCollar, ← push_comp,
      push_comp_eq pantsCollar_open T.base.embedding (T.square h).symm, cableChargeClass_base, pantsCollar_chargeClass]
  dsimp
  rw [← add_smul, mul_neg, add_neg_cancel_right]

end VertexModel

end VertexCharge

end

end OAI.Geometry.ExoticSphere

/-! Homology classes and presentations. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

open Decomposition Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
  Manifold.TorusGluing
open Incidence
attribute [local instance] annulusBandLoc
open scoped CohomologyCharts

section

variable {ι : Type} [Fintype ι] {A : Type} [AddCommGroup A]

def linearCombination (x : ι → A) : (ι → ℤ) →+ A where
  toFun c := ∑ i, c i • x i
  map_zero' := by simp
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]

lemma linearCombination_single (x : ι → A) [DecidableEq ι] (i : ι) (k : ℤ) :
    linearCombination x (Pi.single i k) = k • x i := by
  simp [linearCombination, Pi.single_apply]

/-- Presentation, single relation that all generators sum to zero. -/
structure PeripheralGenerators (x : ι → A) : Prop where
  onto : Surjective (linearCombination x)
  ker (c) : linearCombination x c = 0 ↔ ∀ i j, c i = c j

namespace PeripheralGenerators

variable {x : ι → A}

lemma reindex {κ : Type} [Fintype κ] (h : PeripheralGenerators x) (e : κ ≃ ι) :
    PeripheralGenerators (x ∘ e) := by
  have p (c : κ → ℤ) : linearCombination (x ∘ e) c = linearCombination x (c ∘ e.symm) :=
    Fintype.sum_equiv e _ _ fun i => by simp
  constructor
  · intro y
    obtain ⟨c, rfl⟩ := h.onto y
    refine ⟨c ∘ e, (p _).trans (congrArg _ ?_)⟩
    funext i; simp
  · intro c
    rw [p, h.ker]
    exact ⟨fun q i j => by simpa using q (e i) (e j), fun q _ _ => q _ _⟩

lemma omitOne [DecidableEq ι] (h : PeripheralGenerators x) (i : ι) :
    Bijective (linearCombination (fun j : {j // j ≠ i} => x j)) := by
  have aux (c : ι → ℤ) (hz : c i = 0) :
      linearCombination (fun j : {j // j ≠ i} => x j) (c ∘ Subtype.val) = linearCombination x c := by
    change (∑ j : {j // j ≠ i}, c j • x j) = ∑ j, c j • x j
    have eq := Fintype.sum_eq_add_sum_subtype_ne (fun j => c j • x j) i
    rwa [hz, zero_smul, zero_add, eq_comm] at eq
  constructor
  · rw [injective_iff_map_eq_zero]
    intro d hd
    let c := extend Subtype.val d 0
    have hz : c i = 0 := extend_apply' (f := Subtype.val) d (0 : ι → ℤ) i (by rintro ⟨j, he⟩; exact j.property he)
    have ce : c ∘ Subtype.val = d := funext (Subtype.val_injective.extend_apply _ _)
    rw [← ce, aux c hz, h.ker] at hd
    rw [← ce]
    exact funext fun j => (hd j i).trans hz
  · intro y
    obtain ⟨c, rfl⟩ := h.onto y
    let d := fun _ : ι => c i
    have hd : linearCombination x d = 0 := (h.ker d).mpr (fun _ _ => rfl)
    refine ⟨(c-d) ∘ Subtype.val, ?_⟩
    rw [aux _ (sub_self _), map_sub, hd, sub_zero]

lemma reflect {B : Type} [AddCommGroup B] {y : ι → B} (h : PeripheralGenerators x)
    (e : B ≃+ A) (eq : ∀ i, e (y i) = x i) : PeripheralGenerators y := by
  have p (c) : e (linearCombination y c) = linearCombination x c := by simp [linearCombination,eq]
  constructor
  · intro z
    obtain ⟨c, hc⟩ := h.onto (e z)
    exact ⟨c, e.injective ((p _).trans hc)⟩
  · intro c
    rw [← e.injective.eq_iff, map_zero, p, h.ker]

end PeripheralGenerators
end

lemma edge_peripheralGenerators (n : ℕ) : PeripheralGenerators (edge (n := n)) := by
  have p (c : BoundaryIndex n → ℤ) (i : Fin n) :
      linearCombination edge c i = c (some i) - c none := by
    simp [linearCombination, Fintype.sum_option, edge, Finset.sum_apply, Pi.single_apply]
    ring
  constructor
  · intro z
    refine ⟨fun i => i.elim 0 z, funext fun i => ?_⟩
    simp [p]
  · intro c
    rw [funext_iff]
    simp_rw [p, Pi.zero_apply, sub_eq_zero]
    constructor
    · rintro h (_ | i) (_ | j)
      · rfl
      · exact (h j).symm
      · exact h i
      · exact (h i).trans (h j).symm
    · exact fun h i => h _ _

private def alternatingSign (i : Fin 2) : ℤ := if i = 0 then 1 else -1

private lemma alternatingSign_peripheralGenerators : PeripheralGenerators alternatingSign := by
  have b0 : alternatingSign 0 = 1 := rfl
  have b1 : alternatingSign 1 = -1 := rfl
  constructor
  · intro k
    refine ⟨Pi.single 0 k, ?_⟩
    rw [linearCombination_single, b0, smul_eq_mul, mul_one]
  · intro c
    change ∑ i, c i • alternatingSign i = 0 ↔ _
    rw [Fin.sum_univ_two, b0, b1, smul_eq_mul, smul_eq_mul, mul_one, mul_neg_one, add_neg_eq_zero]
    exact ⟨fun h i j => by fin_cases i <;> fin_cases j ; exacts [rfl,h,h.symm,rfl],
      fun h => h _ _⟩

namespace VertexModel
variable {Y : Manifold.Collars.OrientedManifold 3} {b : Bool} (T : VertexModel Y b)

def peripheralPhase (i : Label) : Hc Y.X 1 :=
  push T.base.embedding 1 ((pageBundlePhaseClass 2).symm (edge i))

lemma prodPhaseClass_peripheral (h : b = false) (i) :
    T.prodPhaseClass h (T.peripheralPhase i) = edge i := by
  rw [peripheralPhase, prodPhaseClass_base, AddEquiv.apply_symm_apply]

lemma cablePhaseClass_peripheral (h : b = true) (i) :
    T.cablePhaseClass h (T.peripheralPhase i) = edge i 0 - edge i 1 := by
  rw [peripheralPhase, cablePhaseClass_base, AddEquiv.apply_symm_apply]

lemma peripheralPhase_generates :
    PeripheralGenerators (fun i : Free b => T.peripheralPhase i.val) := by
  rcases (show b = false ∨ b = true by cases b <;> simp) with h|h
  · let e : Free b ≃ Label :=
      ⟨Subtype.val, fun i => ⟨i, fun _ => h⟩, fun _ => rfl, fun _ => rfl⟩
    exact ((edge_peripheralGenerators 2).reindex e).reflect (T.prodPhaseClass h)
      (fun i => T.prodPhaseClass_peripheral h i.val)
  · have no (i : none = (none : Label) → b = false) : False := by
      simpa [h] using i rfl
    let e : Free b ≃ Fin 2 :=
      ⟨fun i => i.val.getD 0, fun j => ⟨some j, by simp⟩,
       by rintro ⟨_ | j,k⟩; exact (no k).elim; rfl,
       fun _ => rfl⟩
    refine (alternatingSign_peripheralGenerators.reindex e).reflect (T.cablePhaseClass h) ?_
    rintro ⟨_ | j,k⟩
    · exact (no k).elim
    change T.cablePhaseClass h (T.peripheralPhase (some j)) = alternatingSign j
    rw [cablePhaseClass_peripheral]
    fin_cases j <;> decide

def fiber : Hc Y.X 2 :=
  push T.base.embedding 2 ((pageBundleChargeClass 2).symm (1, 0))

def peripheral (i : Label) : Hc Y.X 2 :=
  push T.base.embedding 2 ((pageBundleChargeClass 2).symm (0, edge i))

lemma prodChargeClass_fiber (h : b = false) :
    T.prodChargeClass h T.fiber = (1,0) := by rw [fiber,prodChargeClass_base,AddEquiv.apply_symm_apply]

lemma prodChargeClass_peripheral (h : b = false) (i) :
    T.prodChargeClass h (T.peripheral i) = (0, edge i) := by
  rw [peripheral, prodChargeClass_base, AddEquiv.apply_symm_apply]

lemma cableChargeClass_fiber (h : b = true) :
    T.cableChargeClass h T.fiber = (2 : ℤ) • edge none := by
  rw [fiber, cableChargeClass_base, AddEquiv.apply_symm_apply]; simp

lemma cableChargeClass_peripheral (h : b = true) (i) :
    T.cableChargeClass h (T.peripheral i) = edge i := by
  rw [peripheral, cableChargeClass_base, AddEquiv.apply_symm_apply]; simp

lemma tube_chargeClass (h : b = true) (z : Hc diskBundle.X 2) :
    push (T.tube h).embedding 2 z = diskBundleChargeClass z • T.peripheral none :=
  (T.cableChargeClass h).injective
    (by rw [cableChargeClass_tube, map_zsmul, cableChargeClass_peripheral])

lemma fiber_eq (h : b = true) : T.fiber = (2 : ℤ) • T.peripheral none :=
  (T.cableChargeClass h).injective
    (by rw [cableChargeClass_fiber, map_zsmul, cableChargeClass_peripheral])

lemma pageCollar_into_phaseClass (i : Label) (z : Hc TorusBand 1) :
    push T.base.embedding 1 (push (pageCollar_open (by decide) i) 1 z) =
      -torusBandPhaseClass z • T.peripheralPhase i := by
  rw [peripheralPhase, ← map_zsmul]
  apply congrArg (push T.base.embedding 1)
  apply (pageBundlePhaseClass 2).injective
  rw [pageCollar_phaseClass (by decide), map_zsmul, AddEquiv.apply_symm_apply]

lemma pageCollar_into_chargeClass (i : Label) (z : Hc TorusBand 2) :
    push T.base.embedding 2 (push (pageCollar_open (by decide) i) 2 z) =
      (torusBandChargeClass z).1 • T.fiber + (torusBandChargeClass z).2 • T.peripheral i := by
  rw [fiber, peripheral, ← map_zsmul, ← map_zsmul (push T.base.embedding 2), ← map_add]
  apply congrArg (push T.base.embedding 2)
  apply (pageBundleChargeClass 2).injective
  rw [pageCollar_chargeClass (by decide), map_add, map_zsmul, map_zsmul,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact Prod.ext (by simp) (by simp)

end VertexModel
end VertexCharge

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge.SeamModel
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

open Decomposition Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
  Manifold.TorusGluing
open Incidence
attribute [local instance] annulusBandLoc
open scoped CohomologyCharts

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}

def leg (P : SeamDecomposition r) (j : IncidentSlots i) (d : Band → OpenUnit) (z : TorusBand) :
    (piece P i).inside.X :=
  (piece P i).body.innerCollar ((P.seamBoundary i).chart j z.1, d z.2)

def shallow (w : Band) : OpenUnit :=
  ⟨(1 - w.val)/4, by constructor <;> linarith [w.property.1, w.property.2]⟩

lemma shallow_anti : StrictAnti shallow := by
  intro x y h
  change x.val < y.val at h
  change (1 - y.val)/4 < (1 - x.val)/4
  linarith

lemma shallow_cts : Continuous shallow := by unfold SeamModel.shallow; fun_prop

private def torusMap (k : ℤ) : TorusMatrix := ⟨1, k, 0, -1, by simp⟩

private lemma torusMap_det (k : ℤ) : (torusMap k).det = -1 := by simp [TorusMatrix.det, torusMap]

private def depthToBand (d : Band → OpenUnit) (w : Band) : Band :=
  ⟨(d w).val / 4 - 1, by constructor <;> linarith [(d w).property.1, (d w).property.2]⟩

private lemma depthToBand_orientedBandEmbedding {d : Band → OpenUnit} (cd : Continuous d)
    (md : StrictAnti d) (k : ℤ) : OrientedBandEmbedding (depthToBand d) (torusMap k).det := by
  rw [torusMap_det]
  apply orientedBandEmbedding_neg (by unfold depthToBand; fun_prop)
  intro x y h
  have a : (d y).val < (d x).val := md h
  change (d y).val / 4 - 1 < (d x).val / 4 - 1
  linarith

variable (T : SeamModel P i)

private lemma leg_eq (j : IncidentSlots i) (d : Band → OpenUnit) :
    leg P j d = T.base.f ∘ (pageCollar (T.freeBoundaries j).val ∘
      Prod.map (torusMap (T.height j)).act (depthToBand d)) := by
  funext z
  rcases z with ⟨⟨x, y⟩, w⟩
  rw [leg, T.cuff]
  simp [torusMap, TorusMatrix.act, pageCollar, productChart, collarPoint, depthToBand]
  ring_nf

include T in
lemma leg_open (j : IncidentSlots i) {d : Band → OpenUnit} (cd : Continuous d)
    (md : StrictAnti d) : IsOpenEmbedding (leg P j d) := by
  rw [T.leg_eq]
  exact T.base.embedding.comp ((pageCollar_open (by decide) _).comp
    ((turn_open _).prodMap (depthToBand_orientedBandEmbedding cd md (T.height j)).emb))

lemma leg_phaseClass (j : IncidentSlots i) {d : Band → OpenUnit} (cd : Continuous d)
    (md : StrictAnti d) (z : Hc TorusBand 1) :
    push (T.leg_open j cd md) 1 z = torusBandPhaseClass z • T.peripheralPhase
      (T.freeBoundaries j).val := by
  have ep := depthToBand_orientedBandEmbedding cd md (T.height j)
  have e := (turn_open (torusMap (T.height j))).prodMap ep.emb
  rw [push_comp_eq ((pageCollar_open (by decide) (T.freeBoundaries j).val).comp e)
    T.base.embedding (T.leg_eq j d),
    push_comp e (pageCollar_open (by decide) (T.freeBoundaries j).val),
    T.toVertexModel.pageCollar_into_phaseClass,
    torusBandPhaseClass_turn _ ep, torusMap_det, neg_one_mul, neg_neg]

lemma leg_chargeClass (j : IncidentSlots i) {d : Band → OpenUnit} (cd : Continuous d)
    (md : StrictAnti d) (z : Hc TorusBand 2) :
    push (T.leg_open j cd md) 2 z =
      ((torusBandChargeClass z).1 + T.height j * (torusBandChargeClass z).2) • T.fiber -
        (torusBandChargeClass z).2 • T.peripheral (T.freeBoundaries j).val := by
  have ep := depthToBand_orientedBandEmbedding cd md (T.height j)
  have e := (turn_open (torusMap (T.height j))).prodMap ep.emb
  rw [push_comp_eq ((pageCollar_open (by decide) (T.freeBoundaries j).val).comp e)
    T.base.embedding (T.leg_eq j d),
    push_comp e (pageCollar_open (by decide) (T.freeBoundaries j).val),
    T.toVertexModel.pageCollar_into_chargeClass,
    torusBandChargeClass_turn _ ep]
  simp [columns, torusMap, sub_eq_add_neg]

lemma peripheralGenerators :
    PeripheralGenerators (fun j : IncidentSlots i => T.peripheralPhase (T.freeBoundaries j).val) :=
  T.toVertexModel.peripheralPhase_generates.reindex T.freeBoundaries

end VertexCharge.SeamModel

end

end OAI.Geometry.ExoticSphere
