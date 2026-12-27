module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Coupon.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Equations

/-!
# Cut-step SES on a closed stratum of a crossings divisor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

namespace Coupon

variable {X : QP ℚ} {I : Type} (C : I → Cut X.space)

/-- Support on the indicated cuts. -/
def shroud (s : Set I) : Set X.space.All :=
  {x | ∀ i ∈ s, x ∈ veil (C i)}

variable {C} {s : Set I} {x : X.space.All}

theorem mem_shroud : x ∈ shroud C s ↔ ∀ i ∈ s, (C i).Zero x.pt := Iff.rfl

@[simp] theorem shroud_empty : shroud C ∅ = Set.univ := by ext; simp [shroud]

theorem shroud_insert (i : I) :
    shroud C (insert i s) = veil (C i) ∩ shroud C s := by ext; simp [shroud]

theorem closed_shroud (C : I → Cut X.space) (s : Set I) : IsClosed (shroud C s) := by
  have : shroud C s = ⋂ i ∈ s, veil (C i) := by ext; simp [shroud]
  rw [this]
  exact isClosed_biInter fun i _ => closed_veil (C i)

local instance : GoodBase ℚ := GoodBase.of_field (algebraMap ℚ ℂ)
open AlgebraicGeometry

private theorem dense_good (D : Boundary X) (x : X.space.All) :
    ∃ᶠ y in 𝓝 x, D.Good y.pt := by
  intro k
  obtain ⟨U,hx,h⟩ := All.nhds_support x k
  have := D.complement.dense
  obtain ⟨p,hp⟩ := D.ι.hom.scheme.left.denseRange.exists_mem_open U.isOpen ⟨_,hx⟩
  obtain ⟨y,rfl⟩ := All.surjective_support p
  rw [←NatHom.support_allApp] at hp
  exact h _ hp (D.complement.good y.pt)

private theorem stratum_range (D : Boundary X) (v : Set D.I) :
    Set.range (D.stratumι v).hom.allApp = shroud D.cut v := by
  ext
  rw [NatHom.mem_range_allApp, (D.sub v).cutBy.range]
  exact Subtype.forall

private theorem freq (D : Boundary X) (v : Set D.I) (hx : x ∈ shroud D.cut v)
    {i} (hi : i ∉ v) :
    ∃ᶠ y in 𝓝 x, y ∈ shroud D.cut v ∧ blade (D.cut i) y ≠ 0 := by
  rw [←stratum_range] at *
  obtain ⟨x,rfl⟩ := hx
  intro k
  obtain ⟨y,h,m⟩ := ((dense_good (D.onStratum v) x).and_eventually
    (((D.stratumι v).hom.continuous_allApp.tendsto x).eventually k)).exists
  have a : (D.stratumι v).hom.allApp y ∈ (veil (D.cut i))ᶜ :=
    (h ⟨i,hi⟩).not_zero
  exact m ⟨Set.mem_range_self _, by rw [blade, mask_in a]; exact one_ne_zero⟩

private theorem sears' (D : Boundary X) (v : Set D.I) (i) (hi : i ∉ v) :
    Tint.Sears (gauge (D.cut i)) (blade (D.cut i)) (shroud D.cut v) (shroud D.cut (insert i v)) where
  reg := reg_blade _
  sub := by rw [shroud_insert]; exact Set.inter_subset_right
  van := by rw [shroud_insert]; exact fun _ h => mask_out (Set.notMem_compl_iff.mpr h.1)
  freq _ hx := freq D v hx hi
  eqn := by
    classical
    intro x _
    obtain ⟨A,e,hx,-⟩ := CrossAt.frames D.cut (V := ⊤) (p := x.support) trivial
    have ha := (A.mem_region' _).mpr hx
    let z (j : D.I) := (D.cut j).equation (e j)
    refine ⟨face (D.cut i) (e i), A.value (z i),
      reg_face _ _ ha, face_ne _ _ _, (A.region_mem ha).mono (fun _ => blade_formula _ _), ?_⟩
    intro a h k
    let w := insert i v
    let j0 : w := ⟨i, Set.mem_insert _ _⟩
    let := Fintype.ofFinite w
    have q : A.CutEquations (D.stratumι w).hom (fun j : w => z j) := by
      intro R _ b t hb
      rw [(D.sub w).cutBy.range]
      refine forall_congr' fun j => ?_
      change w at j
      change (D.cut j).Zero _ ↔ t ((D.cut j).equation (e j)) = 0
      rw [(D.cut j).zero_coord (e j) (A.contains_map_pt t hb),
        A.coord_of_contains (A.contains_map_pt t hb), A.lift_map_pt]
    rw [←stratum_range] at k
    obtain ⟨g,hg,eg⟩ := AlgAt.ker_closed q ha h k
    refine ⟨g j0,hg j0,?_⟩
    filter_upwards [A.region_mem ha,eg] with y hy ey m
    rw [ey, Finset.sum_eq_single j0]
    · exact mul_comm _ _
    · intro j _ ne
      have hv : (j : D.I) ∈ v :=
        j.property.resolve_left fun h => ne (Subtype.ext h)
      have : A.value (z j) y = 0 := ((D.cut j).zero_coord (e j) hy).mp (m j hv)
      rw [this,mul_zero]
    · simp

/-- On any crossings stratum, a new cutting section
is a regular divisor with closed zero scheme the next stratum. -/
theorem sears [Finite I] (h : Cross C) {i} (hi : i ∉ s) :
    Tint.Sears (gauge (C i)) (blade (C i))
      (shroud C s) (shroud C (insert i s)) :=
  sears' { I := I, cut := C, cross := h } s i hi

end Coupon

namespace Coupon

/-! ### Moving gauges and divisors -/

variable {X Y Z : QP ℚ}

abbrev points (g : X ⟶ Y) := g.hom.allApp

variable {g : X ⟶ Y}

theorem points_id : points (𝟙 X) = id := rfl
theorem points_comp (g : X ⟶ Y) (h : Y ⟶ Z) :
    points (g ≫ h) = points h ∘ points g := rfl

theorem points_cont (g : X ⟶ Y) : Continuous (points g) := g.hom.continuous_allApp

theorem points_inv₁ [IsIso g] (x) : points (inv g) (points g x) = x :=
  congrFun (congrArg points (IsIso.hom_inv_id g)) x
theorem points_inv₂ [IsIso g] (x) : points g (points (inv g) x) = x :=
  congrFun (congrArg points (IsIso.inv_hom_id g)) x

/-- Raw scalar pullback. -/
def re (g : X ⟶ Y) : (Y.space.All → ℂ) →+* (X.space.All → ℂ) where
  toFun f := f ∘ points g
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Gauge pullback. -/
def slide (g : X ⟶ Y) : Scale Y →* Scale X where
  toFun := Scale.pull g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem re_val (g : X ⟶ Y) (f) (x) :
    re g f x = f (points g x) := rfl

theorem slide_val (g : X ⟶ Y) (s) (x y) :
    ((slide g s).frm x).val y = (s.frm (points g x)).val (points g y) := rfl

theorem re_mask (g : X ⟶ Y) (D) :
    re g (mask D) = mask (points g ⁻¹' D) := by
  funext x
  rw [re_val]
  by_cases hx : points g x ∈ D
  · rw [mask_in hx, mask_in (Set.mem_preimage.mpr hx)]
  · rw [mask_out hx, mask_out (mt Set.mem_preimage.mp hx)]

theorem reg_re {s : Scale Y} {f : Y.space.All → ℂ} {x : X.space.All}
    (h : s.Reg f (points g x)) :
    (slide g s).Reg (re g f) x :=
  AlgAt.comp g.hom h

variable {s : Scale Y} {f : Y.space.All → ℂ} {D E : Set Y.space.All}

/-- Divisor criterion transports through an isomorphism. -/
theorem sears_re (g : X ⟶ Y) [IsIso g] (h : Tint.Sears s f D E) :
    Tint.Sears (slide g s) (re g f) (points g ⁻¹' D) (points g ⁻¹' E) where
  reg _ := reg_re (h.reg _)
  sub := Set.preimage_mono h.sub
  van _ hx := h.van _ hx
  freq x hx := by
    have k := (points_cont (inv g)).tendsto (points g x)
    rw [points_inv₁] at k
    intro n
    obtain ⟨y,a,b⟩ := ((h.freq _ hx).and_eventually (k.eventually n)).exists
    apply b
    rwa [Set.mem_preimage,re_val,points_inv₂]
  eqn x hx := by
    obtain ⟨u,r,hu,hux,e,k⟩ := h.eqn _ hx
    refine ⟨re g u,re g r,reg_re hu,hux,
      ((points_cont g).tendsto x).eventually e,?_⟩
    intro a ha va
    have t := (points_cont (inv g)).tendsto (points g x)
    rw [points_inv₁] at t
    have ga : AlgAt (re (inv g) a) (points g x) :=
      AlgAt.comp (inv g).hom (show AlgAt a (points (inv g) (points g x)) from
        by rwa [points_inv₁])
    obtain ⟨b,hb,eb⟩ := k _ ga ((t.eventually va).mono fun y h' hy =>
      h' (Set.mem_preimage.mpr (by rwa [points_inv₂])))
    refine ⟨re g b, hb.comp g.hom,?_⟩
    filter_upwards [((points_cont g).tendsto x).eventually eb] with y hy m
    have := hy m
    rwa [re_val, points_inv₁] at this

end Coupon

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
