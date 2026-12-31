module

public import OAI.NumberTheory.Langlands.HeightActionAPI
public import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic

/-!
# Intertwining height inclusions via partial markings

A dense marking identifies a representation with the intrinsic height
by the inner product formula and specifies the action on a dense set.
Under an inclusion the target representation also gets a marking by
the source families, inducing an equivariant height embedding. Whether
it is surjective then amounts to density.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ED ArithmeticIntersections
open scoped InnerProductSpace

variable [Division] {R S : Arith} {G : Type} [Group G] [TopologicalSpace G]
  {H J : HilbRep (TimeGroup G)}

structure Marks (R : Arith) (H : HilbRep (TimeGroup G)) where
  vec {d : Type} [Fintype d] : Diagram d R.B → (d → ℂ) →ₗ[ℂ] H

namespace Marks

structure Good (m : Marks R H) (s : Scalar R) (τ : TimeGroup G → AF R.B R.B) : Prop where
  inner {d e : Type} [Fintype d] [Fintype e]
    {A : Diagram d R.B} {B : Diagram e R.B} :
    s.Horizontal A → s.Horizontal B →
    ∀ x y, ⟪m.vec B y, m.vec A x⟫_ℂ = s.pair A B x y
  iso {d : Type} [Fintype d] {A B : Diagram d R.B} :
    s.Horizontal A → s.Horizontal B → A.IsoOn B Set.univ → m.vec A = m.vec B
  horizontal {d : Type} [Fintype d] {A : Diagram d R.B} :
    s.Horizontal A → ∀ z, s.Horizontal (A.post (τ z))
  action {d : Type} [Fintype d] {A : Diagram d R.B} :
    s.Horizontal A → ∀ z x,
      m.vec (A.post (τ z)) x =
      (Real.sqrt (TimeGroup.scale z) : ℂ) • H.ρ z⁻¹ (m.vec A x)

def Total (m : Marks R H) (s : Scalar R) : Prop :=
  Dense {v | ∃ A : Diagram Unit R.B, s.Horizontal A ∧ v = m.vec A 1}

structure Relates (m : Marks R H) (s : Scalar R) (n : Marks R J)
    (i : H →ₗᵢ[ℂ] J) : Prop where
  equiv (z x) : i (H.ρ z x) = J.ρ z (i x)
  vec {d : Type} [Fintype d] {A : Diagram d R.B} :
    s.Horizontal A → ∀ x, i (m.vec A x) = n.vec A x

variable {m : Marks R H} {n : Marks R J} {s : Scalar R} {τ : TimeGroup G → AF R.B R.B}

theorem Good.isHeight (h : m.Good s τ) (d : m.Total s) :
    s.IsHeight { H := H, vec := fun A => m.vec A } :=
  ⟨h.inner,d⟩

theorem exists_relates (hm : m.Good s τ) (hn : n.Good s τ) (d : m.Total s) :
    ∃ i, m.Relates s n i := by
  obtain ⟨i,hi⟩ := isometry_from_inner (fun v w =>
    ∃ (d : Type) (_ : Fintype d) (A : Diagram d R.B), s.Horizontal A ∧
      ∃ x, v = m.vec A x ∧ w = n.vec A x)
    (d.mono (by rintro _ ⟨A,h,rfl⟩; exact ⟨_,Unit,_,A,h,1,rfl,rfl⟩))
    (by
      rintro _ _ _ _ ⟨_,_,_,ha,_,rfl,rfl⟩ ⟨_,_,_,hb,_,rfl,rfl⟩
      rw [hn.inner hb ha, hm.inner hb ha])
  have hi' {d : Type} [Fintype d] {A : Diagram d R.B} (ha : s.Horizontal A) (x) :
      i (m.vec A x) = n.vec A x :=
    hi ⟨_,_,_,ha,x,rfl,rfl⟩
  refine ⟨i,?_,hi'⟩
  intro z
  obtain ⟨z,rfl⟩ := inv_surjective z
  have cl : IsClosed {x | i (H.ρ z⁻¹ x) = J.ρ z⁻¹ (i x)} :=
    isClosed_eq (i.continuous.comp (H.ρ _).continuous)
      ((J.ρ _).continuous.comp i.continuous)
  refine fun x => closure_minimal ?_ cl (d x)
  · rintro _ ⟨A,h,rfl⟩
    have pos := TimeGroup.scale_pos z
    have eq := hi' (hm.horizontal h z) 1
    rw [hm.action h, hn.action h, map_smul] at eq
    rw [Set.mem_ofPred, hi' h]
    have nz : (Real.sqrt (TimeGroup.scale z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 pos).ne'
    exact smul_right_injective _ nz eq

theorem Relates.surjective {i : H →ₗᵢ[ℂ] J} (h : m.Relates s n i)
    (d : n.Total s) : Function.Surjective i := by
  intro x
  refine closure_minimal ?_ i.isometry.isClosedEmbedding.isClosed_range (d x)
  rintro _ ⟨_,ha,rfl⟩
  exact ⟨_, h.vec ha 1⟩

theorem Relates.total {i : H →ₗᵢ[ℂ] J} (h : m.Relates s n i)
    (d : m.Total s) (hi : Function.Surjective i) : n.Total s := by
  apply (hi.denseRange.dense_image i.continuous d).mono
  rintro _ ⟨_,⟨A,ha,rfl⟩,rfl⟩
  exact ⟨A,ha,h.vec ha 1⟩

def pull (n : Marks S J) (F : AF R.B S.B) : Marks R J where
  vec A := n.vec (A.post F)

variable {n : Marks S J} {t : Scalar S}

theorem total_of_pull {F : TFun R.B S.B} (sim : s.Similarity t F 1)
    (d : (n.pull F).Total s) : n.Total t := by
  apply d.mono
  rintro _ ⟨_,ha,rfl⟩
  exact ⟨_,sim.horiz ha,rfl⟩

theorem Good.pull [Division.Laws] [PencilExtension.{0}]
    {θ : TimeGroup G → AF S.B S.B} {F : TFun R.B S.B}
    (hn : n.Good t θ) (sim : s.Similarity t F 1)
    (hor : ∀ {d : Type} [Fintype d] {A : Diagram d R.B},
      s.Horizontal A → ∀ z, s.Horizontal (A.post (τ z)))
    (comm : ∀ {d : Type} [Fintype d] (A : Diagram d R.B) (z),
      ((A.post (τ z)).post F).IsoOn ((A.post F).post (θ z)) Set.univ) :
    (n.pull F).Good s τ where
  inner ha hb x y := by
    rw [Marks.pull]
    dsimp
    rw [hn.inner (sim.horiz ha) (sim.horiz hb), sim.pair_post ha hb]
    simp
  iso ha hb i := hn.iso (sim.horiz ha) (sim.horiz hb) (i.post _)
  horizontal := hor
  action {d} _ {A} ha z x := by
    have h := sim.horiz ha
    exact (congrArg (· x) (hn.iso (sim.horiz (hor ha z))
      (hn.horizontal h z) (comm A z))).trans (hn.action h z x)

end Marks

variable [R.NeutralTensor]

def actual (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R) (c : Bool) :
    Marks (D.sub.horiz c).R (D.heightRep s c) where
  vec A := D.sub.hvec s c A

variable {D : R.wires.SubRightAct (TimeGroup G)} {s : Scalar R} {c : Bool}
  [Division.Laws] [PencilExtension.{0}]

theorem actual_good [HeightAPI] (h : D.HeightSetup s c) :
    (actual D s c).Good (D.sub.scalar s c) (fun z => (D.translate c z).bundleAF) := by
  have := h.coherent
  exact
    { inner := D.sub.inner_hvec h.scalar
      iso := fun ha hb i => LinearMap.ext (D.sub.hvec_iso h.scalar c ha hb i)
      horizontal := h.horizontal
      action := fun ha z x => h.action ha x z }

theorem actual_total (h : D.HeightSetup s c) :
    (actual D s c).Total (D.sub.scalar s c) := by
  have := h.coherent
  exact D.sub.dense_hvec h.scalar c

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension
