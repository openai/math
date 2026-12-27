module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Music

/-!
# The based finite model, functoriality and specialization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]
variable {c : Coord V} {w : R} [NormOneClass R]
variable {hc : c.Integral} (s : Seed hc) (hw : ‖w‖ < 1)
local notation "E" => c.et w hw
local notation "A" => CRep.liveTrio (c.et w hw)
local notation "M" => res hc


@[reducible] def Seed.tracks : Tracks where
  I0 := c.ι
  I1 := s.S
  I2 := s.J

lemma Seed.tracks_charge : s.tracks.charge = (Fintype.card c.ι : ℤ) := by
  change (Fintype.card s.S : ℤ) - Fintype.card c.ι - Fintype.card s.J = _
  have := s.charge
  omega

namespace Model
variable {s hw} (b : Model s hw)

@[reducible] def music : Music R s.tracks where
  C := b.score.trio
  b0 := Module.Basis.ofEquivFun (E).to0.symm
  b1 := Pi.basisFun _ _
  b2 := Pi.basisFun _ _

def play : Trio.Hom b.music.C A := b.score.play

lemma quasi : b.play.Quasi := b.score.quasi

lemma repr0 (x i) : b.music.b0.repr x i = x Fin.elim0 i := rfl

lemma repr1 (x i) : b.music.b1.repr x i = x i := rfl

lemma repr2 (x i) : b.music.b2.repr x i = x i := rfl

lemma basis0 (i g j) : b.music.b0 i g j = if i = j then 1 else 0 := by
  rw [Subsingleton.elim g Fin.elim0]
  exact b.music.b0.repr_self_apply i j

variable {Q : Type} [NormedCommRing Q] [NormedAlgebra ℚ_[p] Q] [NormOneClass Q]
  [IsUltrametricDist Q] [CompleteSpace Q]
variable {u : Q} {hu : ‖u‖ < 1}

def Align (b' : Model s hu) (σ : R →A[ℚ_[p]] Q) (hs : σ w = u) : Prop :=
  ∀ j, (c.etMap σ.toAlgHom σ.cont hw hu hs).f2 (b.y j) = b'.y j

variable {b} {b' : Model s hu} {σ : R →A[ℚ_[p]] Q} {hs : σ w = u}
namespace Align
variable (h : b.Align b' σ hs)
include h

omit [NormOneClass R] [NormOneClass Q] in
lemma Y (t) :
    (c.etMap σ.toAlgHom σ.cont hw hu hs).f2 (b.Y t) = b'.Y (coeff σ.toAlgHom.toRingHom t) := by
  rw [Model.Y, columns_apply, map_sum, Model.Y, columns_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.map_smulₛₗ, h j, coeff_app]

lemma scores :
    b.score.Matches b'.score (c.etMap σ.toAlgHom σ.cont hw hu hs) where
  e _ := rfl
  Y := h.Y

def map : Music.Map σ.toAlgHom.toRingHom b.music b'.music where
  m := h.scores.map
  b0 i := by
    refine ContinuousMap.ext fun g => funext fun j => ?_
    change σ (b.music.b0 i g j) = _
    rw [b.basis0, b'.basis0]
    split <;> simp
  b1 i := by
    classical
    refine funext fun j => ?_
    change σ (b.music.b1.repr (b.music.b1 i) j) = b'.music.b1.repr (b'.music.b1 i) j
    rw [b.music.b1.repr_self_apply, b'.music.b1.repr_self_apply]
    split <;> simp
  b2 i := by
    classical
    refine funext fun j => ?_
    change σ (b.music.b2.repr (b.music.b2 i) j) = b'.music.b2.repr (b'.music.b2 i) j
    rw [b.music.b2.repr_self_apply, b'.music.b2.repr_self_apply]
    split <;> simp

lemma comm : b'.play.comp h.map.m = (c.etMap σ.toAlgHom σ.cont hw hu hs).comp b.play :=
  h.scores.comm

end Align

/-! ## Specialization -/

variable (σ hs)

omit [NormOneClass R] [NormOneClass Q] in
lemma exists_align (small : ∀ x, ‖σ x‖ ≤ ‖x‖) (b : Model s hw) (hu : ‖u‖ < 1) :
    ∃ b' : Model s hu, b.Align b' σ hs := by
  let f := c.etMap σ.toAlgHom σ.cont hw hu hs
  have near (j) : ‖(f.f2 (b.y j)).val - digit Q (s.y j).val‖ ≤ b.θ :=
    boundC b.nonneg (fun g i => by
      change ‖σ ((b.y j).val g i) - ((s.y j).val g i).val‖ ≤ _
      rw [← map_natCast σ, ← map_sub]
      exact (small _).trans ((coeC ((b.y j).val - digit R (s.y j).val) g i).trans (b.near j)))
  have he : ‖u‖ ≤ b.θ := hs ▸ (small w).trans b.w_le
  exact ⟨⟨b.θ, b.lo, he, b.lt, fun j => f.f2 (b.y j), near⟩, fun _ => rfl⟩


variable (l : Q → R) (lc : Continuous l) (li : ∀ x, σ (l x) = x)
  (ls : ∀ x, ‖l x‖ ≤ ‖x‖)
include lc li ls

variable {σ hs}

lemma lift_cycle (h : b.Align b' σ hs) (z : (c.et u hu).liveTrio.X2) :
    ∃ y : (A).X2, (c.etMap σ.toAlgHom σ.cont hw hu hs).f2 y = z ∧ ‖y‖ ≤ ‖z‖ := by
  let f := c.etMap σ.toAlgHom σ.cont hw hu hs
  obtain ⟨x,t,e,hx,ht⟩ := b'.decompose z
  let x₀ : (A).X1 :=
    ⟨fun g i => l (x g i), continuous_pi fun i => lc.comp ((continuous_apply i).comp x.continuous)⟩
  let t₀ := fun j => l (t j)
  have hx₀ : ‖x₀‖ ≤ ‖z‖ := boundC (norm_nonneg _) (fun g i => (ls _).trans ((coeC x g i).trans hx))
  have ht₀ : ‖t₀‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => (ls _).trans ((norm_le_pi_norm t j).trans ht))
  have ex : f.f1 x₀ = x := ContinuousMap.ext fun g => funext fun i => li _
  have et : coeff σ.toAlgHom.toRingHom t₀ = t := funext fun _ => li _
  refine ⟨(A).d1 x₀ + b.Y t₀, ?_,
    add_le ((et_d_le hc hw x₀).trans hx₀) ((b.Y_le t₀).trans ht₀)⟩
  rw [map_add, h.Y, et, ← f.comm1, ex, e]

variable (σ hs)

lemma lift_align (small : ∀ x, ‖σ x‖ ≤ ‖x‖) (a : Model s hu) (hw : ‖w‖ < 1) :
    ∃ b : Model s hw, b.Align a σ hs := by
  obtain ⟨b⟩ := model_exists s hw
  obtain ⟨b',h⟩ := exists_align σ hs small b hu
  choose z ez hz using fun j => lift_cycle l lc li ls h (a.y j - b'.y j)
  let θ := max b.θ (max a.θ b'.θ)
  have near (j) : ‖(b.y j + z j).val - digit R (s.y j).val‖ ≤ θ := by
    have hdiff : ‖(a.y j).val - (b'.y j).val‖ ≤ max a.θ b'.θ := by
      simpa using sub_le ((a.near j).trans (le_max_left ..)) ((b'.near j).trans (le_max_right ..))
    have hzj : ‖(z j).val‖ ≤ θ := (hz j).trans (hdiff.trans (le_max_right ..))
    rw [Submodule.coe_add, add_sub_right_comm]
    exact add_le ((b.near j).trans (le_max_left ..)) hzj
  refine ⟨⟨θ,b.lo.trans (le_max_left ..),b.w_le.trans (le_max_left ..),
    max_lt b.lt (max_lt a.lt b'.lt), fun j => b.y j + z j, near⟩, fun j => ?_⟩
  change (c.etMap σ.toAlgHom σ.cont hw hu hs).f2 (b.y j + z j) = _
  rw [map_add, h, ez, add_sub_cancel]

end Model

omit [IsUltrametricDist R] [CompleteSpace R] in
lemma spec_le {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] (σ : R →A[ℚ_[p]] K)
    (x) : ‖σ x‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra! h
  have hp := norm_pos_iff.mpr hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖σ.toContinuousLinearMap‖ ((one_lt_div hp).mpr h)
  rw [div_pow, lt_div_iff₀ (pow_pos hp _), ← norm_pow (σ x), ← map_pow] at hn
  exact hn.not_ge ((σ.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_pow_le x n) (norm_nonneg _)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
