module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Halo
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightHeightSlot
public import OAI.NumberTheory.Langlands.Similarity
public import OAI.NumberTheory.Langlands.Dilates
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.Profile.Mass

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Corona

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace

variable [Division]

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {R : Arith} {H : HilbRep (TimeGroup G)}

/-- fc:ht:average law. -/
structure Heat (s : Scalar R) (H : HilbRep (TimeGroup G)) (v : Ray R H)
    (J : AddMap R R) (f : Profile G) : Prop where
  horizontal {d : Type} [Fintype d] {A : Diagram d R.B} :
    s.Horizontal A → 0 < f.mass → s.Horizontal (A.post J.bundleAF)
  weight {d : Type} [Fintype d] {A : Diagram d R.B} :
    s.Horizontal A → ∀ x,
      (f.mass : ℂ) • v (A.post J.bundleAF) x = f.mean H (v A x)

namespace Heat

section

variable {S : Arith} {s : Scalar R} {t : Scalar S}
variable {K : HilbRep (TimeGroup G)} {v : Ray R H} {w : Ray S K}
variable {J : AddMap R R} {L : AddMap S S} {f : Profile G}

omit [Division] in
lemma send (i : H →ₗᵢ[ℂ] K) (eqv : ∀ z x, i (H.ρ z x) = K.ρ z (i x)) (x) :
    i (f.mean H x) = f.mean K (i x) := by
  rw [f.mean_apply,f.mean_apply,← i.integral_comp_comm]
  simp_rw [← Complex.coe_smul,map_smul,eqv]

lemma back (k : Heat t K w L f)
    (iso : ∀ {d : Type} [Fintype d] {A B : Diagram d S.B},
      t.Horizontal A → t.Horizontal B → A.IsoOn B Set.univ → ∀ x, w A x = w B x)
    (q : Map R S) (g : s.Similarity t q.bundleT 1)
    (i : H →ₗᵢ[ℂ] K) (eqv : ∀ z x, i (H.ρ z x) = K.ρ z (i x))
    (mark : ∀ {d : Type} [Fintype d] {A : Diagram d R.B},
      s.Horizontal A → ∀ x, i (v A x) = w (A.post q.bundleT.toAF) x)
    (e : AI (J.c.seq q.c) (q.c.seq L.c))
    {m a b : ℝ} (mp : 0 < m) (dy : s.Dilates s J (m * f.mass) a b) :
    Heat s H v J f where
  horizontal h pos := dy.horizontal g.src h (mul_pos mp pos)
  weight {d} _ {A} h x := by
    apply i.injective
    rw [map_smul,send i eqv,mark h,← k.weight (g.horiz h)]
    rcases f.mass_nonneg.eq_or_lt with h0|pos
    · simp [← h0]
    congr 1
    have c := dy.horizontal g.src h (mul_pos mp pos)
    rw [mark c]
    refine iso (g.horiz c) (k.horizontal (g.horiz h) pos) ?_ x
    exact .mk (fun W _ => Arith.isoObj (e.app (R.obj (A W))))
      (fun _ _ _ _ u => e.natural (R.obj.map (A.map u)))

end

section

variable [R.NeutralTensor] {D : R.wires.SubRightAct (TimeGroup G)}
variable {s : Scalar R} {c : Bool}

lemma actual {J : AddMap (D.sub.horiz c).R (D.sub.horiz c).R} {a b : ℝ} {f : Profile G}
    (k : SlotTransform D D.sub c c s J a b f) :
    Heat (D.sub.scalar s c) (D.heightRep s c) (fun A => D.sub.hvec s c A) J f where
  horizontal := k.horizontal
  weight h x := Subtype.ext (k.hvec h x)

end
end Heat
end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
