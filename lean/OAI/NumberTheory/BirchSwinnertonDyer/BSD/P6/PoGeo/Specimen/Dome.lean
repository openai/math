module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.RingTheory.RootsOfUnity.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen

open Common Plate CategoryTheory AlgebraicGeometry MvPolynomial _root_.Topology Topology
open scoped Common.Analytic

variable {d : ℕ} {p : Specimen d ℂ} (h : p.Good)

local notation "idℂ" => RingHom.id ℂ

theorem canopy_conn (d : ℕ) : ConnectedSpace ((canopyPS d ℂ).pt idℂ) := by
  have := PS.integral (Fin (d+1)) ℂ
  exact Sch.connected_complex _

theorem proj_quot (p : Specimen d ℂ) : IsQuotientMap (p.proj.app idℂ) := by
  have := p.Y_proper
  have := p.Y.compactSpace_pt_of_universallyClosed idℂ
  have := (canopyPS d ℂ).t2Space_pt idℂ
  have c := p.proj.continuous_app idℂ
  refine c.isClosedMap.isQuotientMap c ?_
  intro a
  obtain ⟨i,hi⟩ := a.exists_inChart
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (eval hi.normed p.Q) (n := 2) (by decide)
  obtain ⟨z,hz⟩ := YPoint.exists_coords p _ _ hi.coords.span hw
  exact ⟨z,hz.base.unique hi.coords⟩

theorem lift_coords {z : p.YPoint} {x : Fin (d+1) → ℂ}
    (hx : z.base.Coords x) : ∃ w, z.Coords x w := ⟨_,hx.frame,hx.frame_coord,rfl⟩

theorem base_eq {z z' : p.YPoint} (he : z.base = z'.base) : z = z' ∨ z = z'.turn := by
  obtain ⟨x,w,c⟩ := z.has_coords
  obtain ⟨w',c'⟩ := lift_coords (z := z') (he ▸ c.base)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (c.sq.trans c'.sq.symm) with rfl | rfl
  · exact .inl (c.unique c')
  · exact .inr (c.unique c'.turn)

namespace Good

theorem nonempty_pt : Nonempty (h.Y.pt idℂ) := by
  have := canopy_conn d
  obtain ⟨x,_⟩ := p.proj_quot.surjective (Classical.ofNonempty)
  exact ⟨x⟩

theorem constant_of_deck {A : Type} {f : h.Y.pt idℂ → A} (hf : IsLocallyConstant f)
    (hd : ∀ x, f (h.deck.pt _ x) = f x) (x y) : f x = f y := by
  choose s hs using p.proj_quot.surjective
  let g := f ∘ s
  have eq : g ∘ p.proj.app idℂ = f := by
    funext z
    change f _ = _
    rcases base_eq (hs (p.proj.app idℂ z)) with e | e
    · rw [e]
    · rw [e]; exact hd z
  have lg : IsLocallyConstant g := by
    intro t
    rw [← p.proj_quot.isOpen_preimage,← Set.preimage_comp,eq]
    exact hf t
  have := canopy_conn d
  rw [← eq]
  exact lg.apply_eq_of_preconnectedSpace _ _

def dome : TopologicalSpace.Opens (h.Y.pt idℂ) where
  carrier := {z | h.deck.pt _ z ≠ z}
  is_open' := by
    have : T2Space (h.Y.pt idℂ) := h.Y.space.t2Space_pt _
    exact isOpen_ne_fun (h.deck.pt _).hom.continuous continuous_id

theorem mem_dome {z : h.Y.pt idℂ} {x} {w} (c : z.Coords x w) :
    z ∈ h.dome ↔ w ≠ 0 := by
  change z.turn ≠ z ↔ _
  rw [Ne, Ne, not_iff_not]
  constructor
  · intro e
    have t := c.turn
    rw [e] at t
    exact neg_eq_self.mp (t.w_unique c)
  · rintro rfl
    exact c.turn.unique (by simpa)

/-- Cone-point projection onto dome. -/
def arc : C(p.T.pt idℂ, h.dome) where
  toFun x := ⟨h.cover.pt _ x,(h.mem_dome (h.coords_cover x)).mpr one_ne_zero⟩
  continuous_toFun := (h.cover.pt _).hom.continuous.subtype_mk _

theorem arc_surj : Function.Surjective h.arc := by
  intro z
  obtain ⟨x,w,c⟩ := z.val.has_coords
  have nz := (h.mem_dome c).mp z.property
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq w⁻¹ (Nat.succ_pos d)
  have au : IsUnit a := by
    apply Ne.isUnit
    rintro rfl
    apply nz
    simpa using ha.symm
  have t := c.scale au.unit
  rw [IsUnit.unit_spec,ha,inv_mul_cancel₀ nz] at t
  let y : p.T.pt idℂ := ⟨a • x, t.sq.symm.trans (one_pow _)⟩
  exact ⟨y,Subtype.ext ((h.coords_cover y).unique t)⟩

theorem rigid (x : p.T.pt idℂ) {a b : ℂ} (e : a • x.val = b • x.val) : a = b := by
  have t := p.coords_shoot x
  obtain ⟨i,hi⟩ := (p.shoot x).exists_chart
  exact mul_right_cancel₀ (((t.inChart i).mp hi).ne_zero) (congrFun e i)

theorem fiber {S : Type} [CommRing S] {f : ℂ →+* S} {x y : p.T.space.pt f} :
    h.cover.hom.app f x = h.cover.hom.app f y ↔
      ∃ a : Sˣ, (a : S) • x.val = y.val ∧ (a : S)^(d+1) = 1 := by
  have c := h.coords_cover x
  constructor
  · intro e; rw [e] at c
    simpa using c.exists_scale (h.coords_cover y)
  · rintro ⟨a,e,k⟩
    exact (c.scale a).unique (by rw [e,k,mul_one]; exact h.coords_cover y)

private theorem reduced (r : TrivSqZeroExt ℂ ℂ) (hr : r^(d+1) = 1) (he : r.fst = 1) :
    r = 1 := by
  have s := congrArg TrivSqZeroExt.snd hr
  rw [TrivSqZeroExt.snd_pow,he,one_pow,one_smul,nsmul_eq_mul] at s
  exact TrivSqZeroExt.ext he ((mul_eq_zero.mp s).resolve_left (by exact_mod_cast Nat.succ_ne_zero d))

theorem etale : Etale h.cover.hom.scheme.left := by
  have := h.dim
  have := p.T_dim
  apply (h.cover.hom.etale_iff_injective_tangent_ac d).mpr
  intro x v w e
  obtain ⟨a,c,k⟩ := h.fiber.mp (show h.cover.hom.app _ v.val = _ from congrArg Sch.Split.val e)
  have he : (a : TrivSqZeroExt ℂ ℂ).fst = 1 := by
    apply rigid x; rw [one_smul]
    conv_lhs => rw [← v.reduce]
    conv_rhs => rw [← w.reduce]
    funext i
    exact congrArg TrivSqZeroExt.fst (congrFun c i)
  rw [reduced _ k he,one_smul] at c
  exact Sch.Split.ext (Subtype.ext c)

theorem arc_quot : IsQuotientMap h.arc := by
  have := h.etale
  have m : IsOpenMap (Subtype.val ∘ h.arc) :=
    (h.cover.hom.isLocalHomeomorph_app idℂ).isOpenMap
  have o : IsOpenMap h.arc := m.subtype_mk _
  exact o.isQuotientMap h.arc.continuous h.arc_surj

private theorem unity (a : rootsOfUnity (d+1) ℂ) : ((a : ℂˣ) : ℂ)^(d+1) = 1 :=
  congrArg Units.val ((mem_rootsOfUnity _ _).mp a.property)

private theorem unity_long (a : rootsOfUnity (d+1) ℂ) :
    ((a : ℂˣ) : ℂ) ^ branchDegree d = 1 := by
  rw [branchDegree,pow_add,unity,mul_one]

theorem arc_covering : IsCoveringMap h.arc ∧
    ∀ z : h.dome, Nat.card (h.arc ⁻¹' {z}) = d+1 := by
  let G := rootsOfUnity (d+1) ℂ
  let : MulAction G (p.T.pt idℂ) := {
    smul := fun a => (p.spin _ (unity_long a)).pt idℂ
    one_smul := fun x => Subtype.ext (one_smul ℂ x.val)
    mul_smul := fun a b x => Subtype.ext (mul_smul ((a : ℂˣ) : ℂ) ((b : ℂˣ) : ℂ) x.val) }
  have : ContinuousConstSMul G (p.T.pt idℂ) :=
    ⟨fun a => ((p.spin _ (unity_long a)).pt idℂ).hom.continuous⟩
  have : IsCancelSMul G (p.T.pt idℂ) :=
    ⟨fun _ _ x e => Subtype.ext (Units.ext (rigid x (congrArg Subtype.val e)))⟩
  have : T2Space (p.T.pt idℂ) := p.T.space.t2Space_pt idℂ
  have : LocallyCompactSpace (p.T.pt idℂ) := p.T.space.locallyCompact_pt idℂ
  have : ProperlyDiscontinuousSMul G (p.T.pt idℂ) := ⟨fun _ _ => Set.toFinite _⟩
  have q : IsQuotientCoveringMap h.arc G := by
    apply h.arc_quot.isQuotientCoveringMap_of_properlyDiscontinuousSMul
    intro x y
    constructor
    · intro e
      obtain ⟨a,c,k⟩ := h.fiber.mp (show h.cover.hom.app idℂ y = h.cover.hom.app idℂ x
        from congrArg (fun z : h.dome => z.val) e.symm)
      exact ⟨⟨a,(mem_rootsOfUnity _ _).mpr (Units.ext k)⟩,Subtype.ext c⟩
    · rintro ⟨a,rfl⟩
      symm
      exact Subtype.ext ((h.fiber (x := y) (y := a • y)).mpr ⟨a,rfl,unity a⟩)
  refine ⟨q.isCoveringMap,fun z => ?_⟩
  obtain ⟨x,hx⟩ := h.arc_surj z
  rw [Nat.card_congr (q.fiberEquivGroup ⟨x,hx⟩)]
  exact (Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero d)).card_rootsOfUnity

end Good
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen
