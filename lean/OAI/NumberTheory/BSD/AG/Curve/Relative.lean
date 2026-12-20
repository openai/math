module
public import OAI.NumberTheory.BSD.AG.Curve.InternalDegree
public import OAI.NumberTheory.BSD.AG.Curve.Acyclic
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.Curve.GeoInternal
import OAI.NumberTheory.BSD.AG.Rel.Closed
import OAI.NumberTheory.BSD.AG.Curve.Group
import OAI.NumberTheory.BSD.AG.Coh.CBC
import OAI.NumberTheory.BSD.AG.Coh.Field
import OAI.NumberTheory.BSD.AG.Pos.Generated
import OAI.NumberTheory.BSD.AG.Pos.Ample

/-!
# Positive-degree results over fields and rings

* We complete the geometry and detection results.
* We reduce the required degree and acyclicity results to
  algebraically closed fields and the CBC hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

variable {E : Geo}

namespace Model

theorem detectClosed (m : Model E) (K : Type) [Field K] [Smooth E K] [IsAlgClosed K] :
    DetectClosed (Set.range (m.totalPt (R := LR.of K))) := by
  have h : LFT K (m.over (Spec K)) := by
    intro p
    obtain ⟨r,hr⟩ := m.cover_chart p
    exact ⟨_,hr,m.affine_chart K r,m.finiteType_chart K r⟩
  refine (DetectClosed.of_lft h).mono ?_
  intro p hp
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_rational.mp hp
  change x = RingHom.id K at hx
  subst x
  exact ⟨y,rfl⟩

end Model

private theorem public_chart [CoordAPI] [ThetaAPI] (E : Geo) (S : Space) (r : Bool) :
    chart E S r = (publicModel E).chart S r := by cases r <;> rfl

theorem geometryAPI [CoordAPI] [ThetaAPI] : GeometryAPI where
  qcs {E} := (publicModel E).qcs
  qcs_spec E := (publicModel E).qcs_spec
  affine_chart _ {E} _ _ h r := by
    rw [public_chart]
    exact (publicModel E).affine_chart_of h r
  affine_chartXY _ {E} := (publicModel E).affine_chartXY
  finiteType_chart E A _ _ r := by
    rw [public_chart]
    exact (publicModel E).finiteType_chart A r
  free_chart E A _ _ r := by
    rw [public_chart]
    exact (publicModel E).free_chart A r
  detectZero {E} := (publicModel E).detectZero
  infinite E K _ _ _ := (publicModel E).infinite K
  detectClosed E K _ _ _ := (publicModel E).detectClosed K

/-! ## Algebraically closed test points -/

section

variable {S : Space} {L : Line S}

theorem cover_geometric (U : Open S)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : S (LR.of K)), (⟨_,x⟩ : Point S) ∈ U)
    (p : Point S) : p ∈ U := by
  let k := IsLocalRing.ResidueField p.R
  let K := AlgebraicClosure k
  let f : Spec p.R (LR.of K) := (algebraMap k K).comp (IsLocalRing.residue p.R)
  obtain ⟨s,hu,hs⟩ := isOpen_point_iff.mp U.2 (test p.x) ⟨_,f⟩ (h K _)
  have v : IsUnit s := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro e
    exact hu.ne_zero ((congrArg (algebraMap k K) e).trans (map_zero _))
  simpa [Hom.point] using hs ⟨p.R,RingHom.id _⟩ v

theorem unit_geometric {s : Val S} (hs : L.Section s)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : S (LR.of K)), s x ≠ 0) :
    IsUnit s := by
  have hu : ∀ p : Point S, IsUnit (s p.x) :=
    cover_geometric hs.basic (fun K _ _ x => show IsUnit (s x : K) from
      isUnit_iff_ne_zero.mpr (h _ _))
  exact (Line.Iso.mk' (L := 0) (M := L) s (by rwa [sub_zero]) hu).isUnit

theorem generated_geometric [QCS S]
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : S (LR.of K)),
      ∃ s, L.Section s ∧ s x ≠ 0) : L.Generated := by
  let U (s : L.Γ) : Set (Point S) := s.isSection.basic
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U (fun s => s.isSection.basic.2) (by
    intro p _
    refine cover_geometric ⟨_,isOpen_iUnion (fun s => s.isSection.basic.2)⟩ ?_ p
    intro K _ _ x
    obtain ⟨s,hs,hx⟩ := h K x
    exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,show IsUnit (s x : K) from isUnit_iff_ne_zero.mpr hx⟩)
  refine .of_sectionsΓ (fun i : t => i.1) ?_
  intro p
  obtain ⟨s,hst,hs⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  exact ⟨⟨s,hst⟩,hs⟩

end

namespace Model

theorem ample_theta (m : Model E) (A : Type) [CommRing A] [Smooth E A] :
    (m.thetaO (Spec A)).Ample := by
  let s : Bool → Val (m.over (Spec A)) := fun
    | false => m.zO _
    | true => m.xO _
  let d : Bool → ℕ := fun
    | false => 1
    | true => 2
  have hs (r : Bool) : (d r • m.thetaO _).Section (s r) := by
    cases r
    · simpa only [d, s, one_smul] using m.section_zO _
    · exact m.section_xO _
  have e (r : Bool) : (hs r).basic = m.chart _ r := by cases r <;> rfl
  refine ⟨_, inferInstance, d, s, hs, by rintro (_|_) <;> simp [d], ?_, ?_⟩
  · intro r; rw [e]; exact m.affine_chart A r
  · intro p; simp only [e]; exact m.cover_chart p

/-! ## Remaining geometric inputs -/

class CBCAPI : Prop where
  cbc {E : Geo} (m : Model E) (A : Type) [CommRing A] [Smooth E A] :
    CBC A (m.over (Spec A))

/-- Riemann-Roch results required in an algebraically closed fiber.
-/
structure ClosedRR (m : Model E) (K : Type) [Field K] : Prop where
  add (L M : Line (m.over (Spec K))) : deg (L+M) = deg L + deg M
  point {p : Hom (Spec K) m.C} {L : Line (m.over (Spec K))} {s}
      (hs : m.PointDiv p L s) : deg L = 1
  rank {L : Line (m.over (Spec K))} (hd : 0 < deg L) : h L = deg L
  nonneg {L : Line (m.over (Spec K))} {s} :
    L.Section s → s ≠ 0 → 0 ≤ deg L
  unit {L : Line (m.over (Spec K))} {s} :
    L.Section s → s ≠ 0 → deg L = 0 → ∀ p : m.C (LR.of K), s (m.atPt p) ≠ 0
  generate {L : Line (m.over (Spec K))} (hd : 2 ≤ deg L) (p : m.C (LR.of K)) :
    ∃ s, L.Section s ∧ s (m.atPt p) ≠ 0
  acyclic {L : Line (m.over (Spec K))} (hd : 0 < deg L) : L.Acyclic

class ClosedAPI : Prop where
  rr {E : Geo} (m : Model E) (K : Type) [Field K] [IsAlgClosed K] [Smooth E K] :
    ClosedRR m K

/-! ## Base change -/

variable {m : Model E} {R : LR} {A B K F : Type} [CommRing A] [CommRing B] [Field K] [Field F]

def ev (L : Line (m.over (Spec R))) (p : m.C R) : L.Γ →ₗ[R] R where
  toFun s := s.val (m.atPt p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem ev_apply (L : Line (m.over (Spec R))) (p : m.C R) (s : L.Γ) :
    ev L p s = s.val (m.atPt p) := rfl

/-- Base-change morphism of curves (abbreviation). -/
abbrev changeBase (m : Model E) (f : A →+* B) := m.bc (Spec.map f)

theorem cartOver (m : Model E) (f : A →+* B) : (m.changeBase f).CartOver f :=
  (m.cart_bc _).flip

/-- Base-change morphism on sections. -/
@[implicit_reducible] def changeΓ (L : Line (m.over (Spec A))) (f : A →+* B) :
    L.Γ →ₛₗ[f] (L.pull (m.changeBase f)).Γ :=
  L.ΓpullBase (m.cartOver f).overMap

@[simp] theorem changeΓ_val (L : Line (m.over (Spec A))) (f : A →+* B) (s : L.Γ) :
    (changeΓ L f s).val = (m.changeBase f).val s.val := rfl

theorem bc_clean {L : Line (m.over (Spec A))} (h : L.Clean A) (f : A →+* B) :
    BC (changeΓ L f) :=
  h.bc (m.cartOver f)

section

variable [Smooth E K] (L : Line (m.over (Spec K)))

theorem bc_field (f : K →+* B) : BC (changeΓ L f) :=
  haveI := m.qcs_spec K
  L.bc_Γ_field (m.cartOver f)

theorem bc_ne [Nontrivial B] (f : K →+* B) {s} (hs : L.Section s) (hne : s ≠ 0) :
    (m.changeBase f).val s ≠ 0 := by
  intro e
  have : (⟨s,hs⟩ : L.Γ) = 0 :=
    (bc_field L f).injective_field (by rw [map_zero]; exact Subtype.ext e)
  exact hne (congrArg Subtype.val this)

@[simp] theorem h_change (f : K →+* F) : h (L.pull (m.changeBase f)) = h L :=
  congrArg Int.ofNat (bc_field L f).finrank_field

@[simp] theorem deg_change (f : K →+* F) : deg (L.pull (m.changeBase f)) = deg L := by
  rw [deg, deg, ← Line.neg_pull, h_change, h_change]

theorem deg_bc (g : Hom (Spec F) (Spec K)) : deg (L.pull (m.bc g)) = deg L := by
  rw [← Spec.map_ring g]
  exact deg_change L _

theorem has_deg : Has L (deg L) := fun _ _ _ _ => deg_bc L

end

theorem cbc [CBCAPI] (m : Model E) (A : Type) [CommRing A] [Smooth E A] :
    CBC A (m.over (Spec A)) :=
  CBCAPI.cbc m A

theorem finite [CBCAPI] [Smooth E K] (L : Line (m.over (Spec K))) :
    Module.Finite K L.Γ :=
  haveI := m.qcs_spec K
  (m.cbc K).finite_Γ_line L

variable [CBCAPI] [ClosedAPI] {d : ℤ}

section

variable [Smooth E A] {L : Line (m.over (Spec A))}

theorem Has.clean (h : Has L d) (hd : 0 < d) : L.Clean A := by
  have := m.qcs_spec A
  refine (m.cbc A).clean_line_of_exists ?_
  intro K _ _ f
  have := Smooth.map E f
  exact ⟨_,inferInstance,_,m.cartOver f,
    (ClosedAPI.rr m K).acyclic (lt_of_lt_of_eq hd (h _).symm)⟩

theorem Has.generated (h : Has L d) (hd : 2 ≤ d) : L.Generated := by
  have := m.qcs_spec A
  refine generated_geometric ?_
  rintro K _ _ ⟨f,p⟩
  have := Smooth.map E f
  let N := L.pull (m.changeBase f)
  have hd' : 2 ≤ deg N := le_of_le_of_eq hd (h _).symm
  obtain ⟨s,hs,hp⟩ := (ClosedAPI.rr m K).generate hd' p
  by_contra! hz
  have e : ev N p = 0 := (bc_clean (h.clean (by omega)) f).hom_ext
    (fun t => hz t.val t.isSection)
  exact hp (LinearMap.congr_fun e ⟨s,hs⟩)

end

theorem fieldData (m : Model E) (K : Type) [Field K] [Smooth E K] :
    FieldData m K := by
  let K' := AlgebraicClosure K
  let f := algebraMap K K'
  have := Smooth.map E f
  have rr := ClosedAPI.rr m K'
  /-
    Everything reduces to an algebraic closure (or all such
    extensions for testing units).
  -/
  refine ⟨fun L => deg_bc L, ?_, ?_, finite, ?_, ?_, ?_, ?_, ?_⟩
  · intro L M
    rw [← deg_change (L+M) f, Line.add_pull, rr.add, deg_change, deg_change]
  · intro p L s hs
    rw [← deg_change L f]
    exact rr.point (hs.bc _)
  · intro L hd
    rw [← deg_change L f] at hd ⊢
    rw [← h_change L f]
    exact rr.rank hd
  · intro L s hs hne
    rw [← deg_change L f]
    exact rr.nonneg (hs.pull _) (bc_ne L f hs hne)
  · intro L s hs hne hd
    refine unit_geometric hs ?_
    rintro F _ _ ⟨g,p⟩
    have := Smooth.map E g
    exact (ClosedAPI.rr m F).unit (hs.pull _) (bc_ne L g hs hne)
      ((deg_change L g).trans hd) p
  · intro L hd R p
    obtain ⟨n,s,hs,h⟩ := ((has_deg L).generated hd).sections
    obtain ⟨i,hi⟩ := h ⟨_,p⟩
    exact ⟨_,hs i,hi⟩
  · intro L M s t hs ht hs' ht' e
    exact m.mul_ne_closed (hs.pull _) (ht.pull _) (bc_ne L f hs hs') (bc_ne M f ht ht')
      (by rw [← map_mul, e, map_zero])

theorem fieldAPI : FieldAPI := ⟨fieldData⟩

variable [Smooth E A] {L : Line (m.over (Spec A))}

theorem Has.ample (h : Has L d) (hd : 0 < d) : L.Ample := by
  have := fieldAPI
  refine Line.Ample.of_nsmul (by decide : 0 < 3) ?_
  apply (m.ample_theta A).of_generated_sub
  have h' : Has ((3 : ℕ) • L - m.thetaO (Spec A)) (3*d - 1) := by
    intro K _ _ _ g
    simp [h g]
  exact h'.generated (by omega)

theorem Has.flf (h : Has L d) (hd : 0 < d) : FLF A L.Γ d.toNat := by
  have := fieldAPI
  have hc := h.clean hd
  have := hc.finite
  have := hc.proj
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  let k := p.asIdeal.ResidueField
  let f := algebraMap A k
  let M := L.pull (m.changeBase f)
  have := Smooth.map E f
  have e : deg M = d := h.eval _
  have rk : (Module.finrank k M.Γ : ℤ) = d :=
    ((m.field k).rank (show 0 < deg M by rw [e]; exact hd)).trans e
  rw [Module.rankAtStalk_eq]
  exact (bc_clean hc (algebraMap A k)).isoTensor.finrank_eq.trans
    (show Module.finrank k M.Γ = d.toNat by omega)

end Model

variable [CoordAPI] [ThetaAPI]

theorem HasDegree.has {S : Space} {L : Line (Curve.over E S)} {d : ℤ} (h : HasDegree L d) :
    Model.Has (m := publicModel E) L d := by
  intro K _ _ _ g
  have := h g
  rw [deg_eq] at this
  exact this

theorem acyclicAPI [Model.CBCAPI] [Model.ClosedAPI] : AcyclicAPI where
  cbc E := (publicModel E).cbc
  ample h := h.has.ample
  clean h := h.has.clean
  generated h := h.has.generated
  flf h := h.has.flf

end OAI.NumberTheory.BSD.AG.Curve
