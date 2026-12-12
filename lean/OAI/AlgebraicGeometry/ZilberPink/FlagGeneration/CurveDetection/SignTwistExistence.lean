module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistGeometry
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistPunctureChoice
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation

/-!
# Constructing the family of moving punctures
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

private abbrev R (E : IntermediateField ℚ ℂ) (ι : Type) := MvPolynomial (BedIx ι) E

private def den (s : P.Strip) (z : R E ι) : R E ι :=
  aeval (splice (X ∘ i₀) z) s.total.poly

private lemma den_iff (s : P.Strip) (v : BedIx ι → ℂ) (x)
    (e : P.coord x = v ∘ i₀) (z) :
    aeval v (den s z) ≠ 0 ↔ s.Good x (aeval v z) := by
  have h : (fun i => aeval v (splice (X ∘ i₀) z i)) =
      splice (P.coord x) (aeval v z) := by
    rw [e]; funext i; cases i
    · rfl
    · exact aeval_X ..
  rw [den,comp_aeval_apply,h]
  change _ ∈ s.total.good ↔ _
  rw [s.total_good]
  constructor
  · rintro ⟨t,h,k⟩
    obtain rfl := P.injective_coord (show P.coord t = P.coord x from h)
    exact k
  · exact fun h => ⟨x,rfl,h⟩

variable {D : MobiusBoundary P}

private lemma denominator (m : Pattern D) :
    ∃ g : R E ι, ∀ v x, P.coord x = v ∘ i₀ →
      (aeval v g ≠ 0 ↔ m.Allowed x v) := by
  let a : R E ι := X (some u)
  let r := a * X none
  let y : R E ι := X (some t)
  let p := algebraMap ℚ (R E ι) m.p
  let q := algebraMap ℚ (R E ι) m.q
  let b := den D.out p * (den D.out q * (den D.full r * ((r-p)*(r-q))))
  let c := den D.out y * ((y-p)*((y-q)*(y-r)))
  refine ⟨a * (b*c), fun v x e => ?_⟩
  simp only [b,c,map_mul,mul_ne_zero_iff,den_iff _ _ _ e,map_sub,sub_ne_zero,p,q,r,a,y,
    cast_q,aeval_X]
  rfl

-- Zero-slice nonvanishing (cf. BoundaryPair.eval_face).
omit [FiniteDimensional ℚ E] in
private lemma bed {κ : Type} (g : MvPolynomial (Option κ) E) (x : κ → ℂ)
    (h : aeval (splice x 0) g ≠ 0) :
    ∃ B : BoundaryPair E κ, B.poly = g := by
  refine ⟨⟨⟨g,fun e => h (by rw [e,map_zero])⟩,?_⟩,rfl⟩
  have eq : splice x 0 = fun i => aeval (R := E) x (splice X 0 i) := by
    funext i; cases i <;> simp [splice]
  rw [eq,← comp_aeval_apply] at h
  change aeval _ g ≠ 0
  exact fun e => h (by rw [e,map_zero])

lemma twistGeometry_exists (mon : D.full.poly.Monic) (sep : D.out.poly.Separable) :
    ∃ B, Nonempty (TwistGeometry D B) := by
  obtain ⟨m,x,v,one,e,c,f⟩ := pattern D mon sep
  obtain ⟨g,h⟩ := denominator m
  let G := rename i₀ P.poly * g
  have raw (w : BedIx ι → ℂ) :
      aeval w G ≠ 0 ↔ w ∘ i₀ ∈ P.good ∧ aeval w g ≠ 0 := by
    unfold G; rw [map_mul,aeval_rename,mul_ne_zero_iff]; rfl
  have ok w y (hy : P.coord y = w ∘ i₀) :
      aeval w G ≠ 0 ↔ m.Allowed y w := by rw [raw,h w y hy,← hy,and_iff_right (P.good_coord y)]
  have fst := (ok (splice (parts (P.coord x) m.c 1) 0) x rfl).mpr f
  obtain ⟨B,eq⟩ := bed _ _ fst
  have good w : w ∈ B.good ↔ aeval w G ≠ 0 := by rw [← eq]; rfl
  have d : P.Defined B.H le_rfl (B.X ∘ i₀) :=
    (P.defined_iff ..).mpr fun s => (raw _ |>.mp ((good _).mp (B.good_coord s))).1
  refine ⟨B, ⟨⟨m,P.liftHom B.H _ _ d, fun s => funext fun i => P.liftHom_coord d s i,
    fun w y hy => (good w).trans (ok w y hy), ⟨v,?_,one⟩,
    ⟨_, (B.good_face _).mpr ((good _).mpr fst)⟩⟩⟩⟩
  exact (B.good_open _).mpr ⟨(good _).mpr ((ok _ x e).mpr c),by simp [one]⟩
