module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.IntegralAction

/-!
# Block coordinates for an inclusion with a complement
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix

local notation "qt" => algebraMap ℚ ℚ_[2]
local notation "qc" => algebraMap ℚ ℂ

section

variable {N n R : Type} [Ring R]
  [DecidableEq N] [Fintype N] [DecidableEq n] [Fintype n]

structure BlockCoordinates (c : Matrix N n R) (k : Type) [DecidableEq k] [Fintype k] where
  r : Matrix N k R
  l : Matrix n N R
  q : Matrix k N R
  left : fromRows l q * fromCols c r = 1
  right : fromCols c r * fromRows l q = 1

namespace BlockCoordinates

variable {c : Matrix N n R} {k : Type} [DecidableEq k] [Fintype k] (F : BlockCoordinates c k)

abbrev pack := fromRows F.l F.q
abbrev unpack := fromCols c F.r

lemma id : c * F.l + F.r * F.q = 1 :=
  (fromCols_mul_fromRows ..).symm.trans F.right
lemma blocks : fromBlocks (F.l * c) (F.l * F.r) (F.q * c) (F.q * F.r) =
    fromBlocks 1 0 0 1 :=
  (fromRows_mul_fromCols ..).symm.trans (F.left.trans fromBlocks_one.symm)

lemma lc : F.l * c = 1 := congrArg Matrix.toBlocks₁₁ F.blocks
lemma annih : F.q * c = 0 := congrArg Matrix.toBlocks₂₁ F.blocks
lemma qr : F.q * F.r = 1 := congrArg Matrix.toBlocks₂₂ F.blocks

lemma map_rows {B : Type} (g : R → B) :
    F.pack.map g = fromRows (F.l.map g) (F.q.map g) := by
  ext (i|i) j <;> rfl

lemma map_cols {B : Type} (g : R → B) :
    F.unpack.map g = fromCols (c.map g) (F.r.map g) := by
  ext i (j|j) <;> rfl

def push {B : Type} [Ring B] (g : R →+* B) : BlockCoordinates (c.map g) k where
  l := F.l.map g
  r := F.r.map g
  q := F.q.map g
  left := by rw [← F.map_rows, ← F.map_cols, ← sky_mul, F.left,sky_one]
  right := by rw [← F.map_rows, ← F.map_cols, ← sky_mul, F.right,sky_one]

variable {G H : Type*} [Group G] [Group H]
  (σ : G →* Matrix N N R)

def wrapped : G →* Matrix (n ⊕ k) (n ⊕ k) R where
  toFun g := F.pack * σ g * F.unpack
  map_one' := by rw [map_one, Matrix.mul_one,F.left]
  map_mul' g h := by
    rw [map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.unpack F.pack,F.right,Matrix.one_mul]

variable (ρ : G →* Matrix n n R) (h : ∀ g, σ g * c = c * ρ g)

include h in
lemma block (g) :
    F.wrapped σ g = fromBlocks (ρ g) (F.l * σ g * F.r) 0 (F.q * σ g * F.r) := by
  change fromRows F.l F.q * σ g * fromCols c F.r = _
  rw [fromRows_mul,fromRows_mul_fromCols,Matrix.mul_assoc F.l _ c,Matrix.mul_assoc F.q _ c,h,
    ← Matrix.mul_assoc F.l c, ← Matrix.mul_assoc F.q c,F.lc,F.annih, Matrix.one_mul,
    Matrix.zero_mul]

include h in
lemma descend (p : G →* H) (s : Function.Surjective p)
    (killed : ∀ g : p.ker, ∃ z : Matrix n N R, σ g = 1 + c * z) :
    ∃ τ : H →* Matrix k k R, ∀ g, τ (p g) = F.q * σ g * F.r := by
  let μ : G →* Matrix k k R := {
    toFun := fun g => F.q * σ g * F.r
    map_one' := by rw [map_one,Matrix.mul_one,F.qr]
    map_mul' := fun a b => by
      have e := map_mul (F.wrapped σ) a b
      simp only [F.block σ ρ h,fromBlocks_multiply,Matrix.zero_mul, Matrix.mul_zero,
        zero_add] at e
      exact congrArg Matrix.toBlocks₂₂ e }
  have kill (g) (hg : p g = 1) : μ g = 1 := by
    obtain ⟨z,ez⟩ := killed ⟨g,hg⟩
    change σ g = _ at ez
    change F.q * σ g * F.r = _
    rw [ez, Matrix.mul_add, ← Matrix.mul_assoc F.q c, F.annih, Matrix.zero_mul, add_zero,
      Matrix.mul_one,F.qr]
  choose u hu using fun x => s x
  have eq (g) : μ (u (p g)) = μ g := by
    let w := u (p g)
    calc
      _ = μ ((w * g⁻¹) * g) := by rw [inv_mul_cancel_right]
      _ = μ g := by rw [map_mul, kill _ (by simp [w,hu]),one_mul]
  exact ⟨{
    toFun := fun x => μ (u x)
    map_one' := kill _ (hu _)
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := s x
      obtain ⟨b,rfl⟩ := s y
      rw [← map_mul,eq,eq,eq,map_mul]
  }, eq⟩

end BlockCoordinates
end

variable {T H : Hall} {n A : Type}
  [DecidableEq n] [Fintype n] [DecidableEq A] [Fintype A]
  {f : Pass T H} {x : T.Mark}
  (e : Kb f x ≃* FreeGroup A) (V : Pair x n)

variable {k : Type} [DecidableEq k] [Fintype k]

lemma deliver (S : Sound f x A) (B : IntegralActions e V) (r : NoFixedVector f V)
    (F : BlockCoordinates (cob (gen e) V.b) k) (hq : IntegralMatrix ℤ F.q) (hr : IntegralMatrix ℤ F.r) :
    ∃ X : Pair (f.lift x) k, ∃ L : Pair x (n ⊕ k),
      BlockExtension f V X L ∧
      (∀ j, X.b (pb f x j) = F.q * B.d.rep j * F.r) ∧
      ∀ j, L.b j = F.pack * B.d.rep j * F.unpack := by
  let G := F.push qt
  have h (w) : B.g.rep w * (cob (gen e) V.b).map qt =
      (cob (gen e) V.b).map qt * V.a w := by
    rw [sky_cob]
    exact B.g.mul_cob w
  let L : Pair x (n ⊕ k) := {
    b := F.wrapped B.d.rep
    a := G.wrapped B.g.rep
    cont := (continuous_const.matrix_mul B.cont).matrix_mul continuous_const
    together := fun j => by
      change (F.pack * B.d.rep j * F.unpack).map qt = _
      rw [sky_mul,sky_mul,B.same,F.map_rows,F.map_cols]
      rfl }
  obtain ⟨β,b⟩ := F.descend B.d.rep V.b B.d.mul_cob (pb f x) S.ontoB
    (fun z => ⟨_,B.d.rep_ker z⟩)
  obtain ⟨α,a⟩ := G.descend B.g.rep V.a h (pa f x).toMonoidHom S.ontoA
    (fun z => ⟨B.g.z z, by rw [sky_cob]; exact B.g.rep_ker z⟩)
  change ∀ w, α (pa f x w) = _ at a
  have same (j) : (β j).map qt = α (compareLoops _ j) := by
    obtain ⟨g,rfl⟩ := S.ontoB j
    rw [b,sky_mul,sky_mul,B.same, ← pa_sea,a]
    rfl
  have c : Continuous α := by
    have q : IsQuotientMap (pa f x) :=
      (pa f x).continuous.isClosedMap.isQuotientMap (pa f x).continuous S.ontoA
    rw [q.continuous_iff,
      show (α ∘ pa f x) = _ from funext a]
    exact (continuous_const.matrix_mul B.cont).matrix_mul continuous_const
  let X : Pair (f.lift x) k := ⟨β,α,c,same⟩
  refine ⟨X,L,⟨⟨?_,?_⟩,fun w => ?_,fun v fixed => ?_⟩,b, fun _ => rfl⟩
  · intro j
    obtain ⟨g,rfl⟩ := S.ontoB j
    change IntegralMatrix _ (β _)
    rw [b]; exact (hq.mul (B.bWhole g)).mul hr
  · intro w
    obtain ⟨g,rfl⟩ := S.ontoA w
    change IntegralMatrix _ (α _)
    rw [a]; exact (hq.dyad.mul (B.aWhole g)).mul hr.dyad
  · refine ⟨G.l * B.g.rep w * G.r, ?_⟩
    change _ = fromBlocks _ _ _ (α _)
    rw [a]
    exact G.block B.g.rep V.a h w
  · have z : F.unpack.map qc *ᵥ v = 0 := by
      apply der_rough e V r B.d
      intro j
      rw [mulVec_mulVec, ← sky_mul, show B.d.rep j * F.unpack = F.unpack * L.b j from by
        change _ = F.unpack * (F.pack * B.d.rep j * F.unpack)
        rw [← Matrix.mul_assoc F.unpack, ← Matrix.mul_assoc F.unpack,F.right, Matrix.one_mul]]
      rw [sky_mul, ← mulVec_mulVec,fixed]
    rw [← one_mulVec v, ← sky_one qc, ← F.left,sky_mul, ← mulVec_mulVec]
    exact (congrArg _ z).trans (mulVec_zero _)
