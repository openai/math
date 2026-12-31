module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance.Descent
public import OAI.NumberTheory.Langlands.GameDance
public import OAI.NumberTheory.Langlands.Harmonic.QuotientDuality
public import OAI.NumberTheory.Langlands.QuotientProduct

/-!
# Exterior product and duality for quotient cohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

variable {Γ Δ : Type} [Group Γ] [Group Δ]

/-- Pack a right action. -/
abbrev RAct.coefficient {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (a : RAct Γ E) : Twist Γ where
  space := E
  act := a
  one := ContinuousLinearMap.ext a.start
  mul g h := ContinuousLinearMap.ext (a.step g h)

namespace Twist

open PTensor

variable (E : Twist Γ) (F : Twist Δ)

def action : RAct Γ E where
  run := E.act
  start _ := by rw [E.one]; rfl
  step _ _ _ := by rw [E.mul]; rfl

/-- Restriction along a group hom. -/
abbrev restrict (i : Δ →* Γ) : Twist Δ := (E.action.res i).coefficient

/-- External product. -/
abbrev external : Twist (Γ × Δ) := (E.action.external F.action).coefficient

lemma external_product : Product (E.restrict (MonoidHom.fst Γ Δ))
    (F.restrict (MonoidHom.snd Γ Δ)) (E.external F) (tmul ℂ) :=
  fun _ _ _ => map_tmul ..

end Twist
end OAI.NumberTheory.Langlands.HeckeLFunctions

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported
variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}
variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)

variable (N : Cutoff) (E : Twist Γ)


/-- Power action. -/
def routine : Routine G.K Γ P.n where
  sub := r.sub
  one := by rw [Dance.sub,map_one]; rfl
  mul _ _ := by rw [Dance.sub,map_mul]; rfl

/-- Total graded model. Finite direct sum of `Out` by `H.invar_decomposition`. -/
abbrev Suite := H.invar r.sub E.act

def assemble {i} (x : r.Out E i) : r.Suite E := ⟨x.val,x.prop.2⟩

abbrev inverseOrientation : Twist Γ := r.routine.inverseLine.coefficient
abbrev complementary : Twist Γ := (r.routine.complementary E.action).coefficient

lemma evaluation :
    Twist.Product E (r.complementary E) r.inverseOrientation (ContinuousLinearMap.apply ℂ ℂ) :=
  r.routine.evaluation E.action

/-- Integration of evaluation cup product gives a nondegenerate pairing on
complementary degrees, in the model and hence after realization
(`Descent.cup`). -/
theorem duality (h : H.TightForms) (he : E.action.Semisimple) (i : ℤ) :
    (∀ x : r.Out E i, x ≠ 0 →
      ∃ y : r.Out (r.complementary E) (2*P.n-i),
        H.scalarIntegral P.n (r.prod (r.evaluation E) x y).val ≠ 0) ∧
    (∀ y : r.Out (r.complementary E) i, y ≠ 0 →
      ∃ x : r.Out E (2*P.n-i),
        H.scalarIntegral P.n (r.prod (r.evaluation E) x y).val ≠ 0) := by
  obtain ⟨a,b⟩ := H.quotient_duality r.routine h E.action he i
  constructor
  · intro x hx
    obtain ⟨y,hy,p⟩ := a x.val x.prop (fun e => hx (Subtype.ext e))
    exact ⟨⟨y,hy⟩,p⟩
  · intro y hy
    obtain ⟨x,hx,p⟩ := b y.val y.prop (fun e => hy (Subtype.ext e))
    exact ⟨⟨x,hx⟩,p⟩

namespace Step

variable {r s} (b : r.Step s) (F : Twist Δ)

lemma restricting :
    b.Allow (F := F) (E := F.restrict b.i) (.id _ _) :=
  fun _ => rfl

/-- Model pullback with restricted coefficients. -/
def alongOut (i) := Step.out (b.restricting F) i

lemma alongOut_val {i} (x) :
    (b.alongOut F i x).val = H.pullRE b.f.sub (.id _ _) x.val := rfl

variable [G.DivPull] [HaveOmega k]

/-- Hypercohomology pullback with restricted coefficients. -/
def alongTotal : s.Total N F →ₗ[ℂ] r.Total N (F.restrict b.i) :=
  (A.band N).transport (b.restricting F)

lemma along_swing (p : A.Plays d₀ d) (i x) :
    b.alongTotal N F (s.swing N F p i x) =
      r.swing N _ p i (b.alongOut F i x) :=
  transport_swing ..

end Step

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

open CategoryTheory Sites Forms HeckeLFunctions Lift
open Harmonic PTensor Context CompactlySupported
open Album.Dance Hyper

variable {k : Type} [Field k] [Points k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {g : Game G k} {A : Arena G} {s : Scores A g.R} {o : G.Retained}
  {H : Harmonic G.K} {y : (g.cSetup true s o).Leaf (Legs 1 H)}
  {w : (P : Permission G.Z) → (g.powerSetup true s o P).Leaf (Legs P.n H)}
  (l : g.CurveLeaves s o H y w)
variable {Γ Δ : Type} [Group Γ] [Group Δ]
  {P Q : Permission G.Z} (φ : Γ →* End P) (ψ : Δ →* End Q)

variable (P Q) in
/-- Concatenate, with full permissions. -/
abbrev joinPerm := Permission.loud G.Z (P.n+Q.n) (Nat.add_pos_left P.pos _)

/-- External quotient on the concatenated power. -/
def festival : l.album.Dance (joinPerm P Q) (Γ × Δ) :=
  let t := (l.dance φ).routine.external (l.dance ψ).routine
  l.dance (Permission.loudAction _ ⟨⟨t.sub,t.one⟩,t.mul⟩)

/-- West projection. -/
def western : (l.festival φ ψ).Step (l.dance φ) :=
  l.step _ _ (MonoidHom.fst Γ Δ)
    ⟨west _ _,Permission.respect_loud (by exact Fin.castAdd_injective ..)⟩
    ((l.dance φ).routine.external_west (l.dance ψ).routine)

/-- East projection. -/
def eastern : (l.festival φ ψ).Step (l.dance ψ) :=
  l.step _ _ (MonoidHom.snd Γ Δ)
    ⟨east _ _,Permission.respect_loud (by exact Fin.natAdd_injective ..)⟩
    ((l.dance φ).routine.external_east (l.dance ψ).routine)

variable (E : Twist Γ) (F : Twist Δ)

/-- Model exterior product as pullback and cup. -/
def feast {i j} (x : (l.dance φ).Out E i) (y : (l.dance ψ).Out F j) :
    (l.festival φ ψ).Out (E.external F) (i+j) :=
  (l.festival φ ψ).prod (E.external_product F)
    ((l.western φ ψ).alongOut E i x)
    ((l.eastern φ ψ).alongOut F j y)

lemma feast_val {i j} (x : (l.dance φ).Out E i) (y : (l.dance ψ).Out F j) :
    (l.feast φ ψ E F x y).val = H.exteriorRE _ _ (x.val ⊗πₜ[ℂ] y.val) :=
  (H.exteriorRE_tmul x.val y.val).symm

/-- Thus exterior product identifies total graded spaces on quotients. -/
theorem festival_product (h : H.TightForms) :
    ∃ e : (l.dance φ).Suite E ⊗π[ℂ] (l.dance ψ).Suite F ≃L[ℂ]
        (l.festival φ ψ).Suite (E.external F),
      ∀ {i j} (x : (l.dance φ).Out E i) (y : (l.dance ψ).Out F j),
        e ((l.dance φ).assemble E x ⊗πₜ[ℂ] (l.dance ψ).assemble F y) =
          (l.festival φ ψ).assemble (E.external F) (l.feast φ ψ E F x y) := by
  obtain ⟨e,he⟩ := H.quotient_product (l.dance φ).routine (l.dance ψ).routine
    E.action F.action h
  refine ⟨e,fun x y => Subtype.ext ?_⟩
  exact (he ((l.dance φ).assemble E x) ((l.dance ψ).assemble F y)).trans
    (l.feast_val φ ψ E F x y).symm

variable [G.DivPull] [HaveOmega k]
  {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}

/-- Identification with the geometric exterior product. -/
theorem swing_feast (N : Cutoff) (p : l.album.Plays d₀ d)
    {i j} (x : (l.dance φ).Out E i) (y : (l.dance ψ).Out F j) :
    (l.festival φ ψ).swing N (E.external F) p _ (l.feast φ ψ E F x y) =
      (l.festival φ ψ).cup N (E.external_product F)
        ((l.western φ ψ).alongTotal N E ((l.dance φ).swing N E p i x))
        ((l.eastern φ ψ).alongTotal N F ((l.dance ψ).swing N F p j y)) := by
  rw [Step.along_swing,Step.along_swing]
  exact swing_prod ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves
