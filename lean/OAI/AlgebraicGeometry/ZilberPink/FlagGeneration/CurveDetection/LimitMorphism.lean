module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Composition of boundary morphisms and limit quotients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Groups OAI.NumberTheory.Transcendence.MumfordTate.Spec Tangent Coefficients Filter _root_.Topology

variable [Current] {S D U : Hall} {e : Edge D.A U.A} {j : Hom S D}
  {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k]

local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

structure MetricVelocity (e : Edge D.A U.A) (j : Hom S D) (N : Coeff U n) (L : Coeff U m) where
  dR : Matrix m n S.A
  filt : ShiftGE L.grade N.grade 0 dR
  β (s : S.Mark) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) : Matrix m n ℚ
  onto (s a) : Function.Surjective (β s a).mulVec
  ar (s t) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom)
      (b : MarkedRay U e (j.pt (S.loc t)).toRingHom) (r) :
    (L.tr (a.lift 1) (b.lift 1) (a.up b (j.send rfl rfl r))).val * (β s a).map ρ =
    (β t b).map ρ * (N.tr (a.lift 1) (b.lift 1) (a.up b (j.send rfl rfl r))).val
  cmp (s) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) :
    Tendsto (fun i =>
      ((L.P (a.lift i))⁻¹).val * (β s a).map η * (N.P (a.lift i)).val)
      (𝓝[>] 0) (𝓝 (dR.map (S.eval s)))
  turn (s) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) :
    (L.tr (a.lift 1) (a.lift 1) a.inertia).val * (β s a).map ρ =
    (β s a).map ρ * (N.tr (a.lift 1) (a.lift 1) a.inertia).val

omit [Current] [DecidableEq n] in
private lemma reduce_inertia (B : Matrix m n ℚ) (T : Matrix n n ℚ) (P : Matrix m m ℚ_[2])
    (h : Function.Surjective B.mulVec) (e : P * B.map ρ = B.map ρ * T.map ρ) :
    ∃ Q, P = Q.map ρ ∧ Q * B = B * T := by
  obtain ⟨W,g⟩ := mulVec_surjective_iff_exists_right_inverse.mp h
  have t : P = (B*T*W).map ρ := by
    rw [Matrix.map_mul, Matrix.map_mul,← e,Matrix.mul_assoc,← Matrix.map_mul,g,
      Matrix.map_one,mul_one] <;> simp
  refine ⟨_,t,Matrix.map_injective (ρ).injective ?_⟩
  dsimp only
  rw [Matrix.map_mul,← t,e,Matrix.map_mul]

omit [Current] in
lemma ker_maps (B : Matrix m n ℂ) (Q : Matrix m m ℂ) (T : Matrix n n ℂ)
    (e : Q * B = B * T) (i : ℕ) :
    (LinearMap.ker ((T - 1)^i).mulVecLin).map B.mulVecLin ≤
      LinearMap.ker ((Q - 1)^i).mulVecLin := by
  have t : (Q-1)^i * B = B * (T-1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ,Matrix.mul_assoc,Matrix.sub_mul,e,Matrix.one_mul,
        show B*T - B = B*(T-1) by rw [Matrix.mul_sub,Matrix.mul_one],
        ← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  rintro _ ⟨v,h,rfl⟩
  change ((T-1)^i) *ᵥ v = 0 at h
  change ((Q-1)^i) *ᵥ B *ᵥ v = 0
  rw [mulVec_mulVec,t,← mulVec_mulVec,h,mulVec_zero]

omit [Current] [DecidableEq n] [DecidableEq m] [DecidableEq k] [Fintype n] [Fintype k] in
lemma converges_mul {X : Type} {l : Filter X} {f : X → Matrix k m ℂ} {g : X → Matrix m n ℂ}
    {A B} (h : Tendsto f l (𝓝 A)) (s : Tendsto g l (𝓝 B)) :
    Tendsto (fun x => f x * g x) l (𝓝 (A * B)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (A,B)).comp (h.prodMk_nhds s)

def Link.pre {N : Coeff U n} {L : Coeff U m} {V : Panel 2 S k}
    (f : Link e L j V) (g : MetricVelocity e j N L) :
    Link e N j V where
  dR := f.dR * g.dR
  filt s p := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, mulVecLin_mul, Submodule.map_comp]
    refine le_trans (Submodule.map_mono ?_) (f.filt s p)
    rintro _ ⟨x,h,rfl⟩
    exact FlagInterpolation.maps_std.mpr (g.filt.map' _ (map_zero (S.eval s))) h
  β s a := f.β s a * g.β s a
  onto s a := by exact msurj_mul (f.onto s a) (g.onto s a)
  ar s t a b r := by
    rw [Matrix.map_mul,Matrix.map_mul,← Matrix.mul_assoc, f.ar _ _ _ b, Matrix.mul_assoc,
      g.ar, ← Matrix.mul_assoc]
  cmp s a := by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc]
    refine (converges_mul (f.cmp s a) (g.cmp s a)).congr fun i => ?_
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (L.P _).val,
      ← Matrix.mul_assoc (L.P _).val, Units.mul_inv, Matrix.one_mul]
  turn s a T h := by
    obtain ⟨Q,hQ,eQ⟩ := reduce_inertia _ T _ (g.onto s a) (h ▸ g.turn s a)
    obtain ⟨inv,w⟩ := f.turn s a Q hQ
    refine ⟨by rw [Matrix.mul_assoc,← eQ,← Matrix.mul_assoc,inv], ?_⟩
    intro i
    rw [Matrix.map_mul,mulVecLin_mul,Submodule.map_comp]
    exact le_trans (Submodule.map_mono (ker_maps _ _ _ (by
      rw [← Matrix.map_mul,← Matrix.map_mul,eQ]) _)) (w i)
