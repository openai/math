module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Order.Binary
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Shift

/-!
# Binary cases
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Availability Matrix
variable [M : World] [Arith M]

variable {k β : ★ ℝ} [Giant k]
variable {L n : ℕ} {i : ℤ} {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Band margin budget. -/
def budget (L n : ℕ) := n + 2*L

def zoom (k : ★ ℝ) [Giant k] (i : ℤ) : (★ ℝ)ˣ :=
  Units.mk0 (k^(2*(i : ★ ℝ))) (RealAPI.rpow_pos_of_pos Giant.huge.pos _).ne'

lemma lg_zoom : lg k (zoom k i).val = 2*i := by
  rw [zoom, Units.val_mk0, lg_rpow_self Giant.huge,
    ← show ((2*i : ℤ) : ★ ℝ) = 2 * (i : ★ ℝ) from by push_cast; rfl, Grid.trim_intCast]

def tint (k : ★ ℝ) [Giant k] (L n : ℕ) (i : ℤ) (S : Spot I) : Case I :=
  ⟨binary L n S,ModuleFlag.jump i,dilate (zoom k i) 1⟩

omit [Giant k] in
theorem Profile.costs {X : Case I} (h : Profile k L n X) :
    X.Costs k (budget L n) :=
  ⟨h.active.fits.mono (by unfold budget; omega),h.asleep.mono (by unfold budget; omega),
    h.cost.relax (.cost (by exact_mod_cast show L ≤ budget L n from by unfold budget; omega))⟩

variable {S : Spot I} {T : Spot J}

theorem tint_costs (hi : |i| ≤ L) :
    (tint k L n i S).Costs k (budget L n) := by
  refine ⟨(fp L n S).fits.mono (by unfold budget; omega),
    (jump_fits hi).mono (by unfold budget; omega), ?_⟩
  have h : Both (Cost k (n : ℝ)) (1 : GL I (★ ℝ)) := Both.one
  rw [budget, add_comm, Nat.cast_add]
  apply h.dilate
  rw [lg_zoom,map_natCast]
  exact_mod_cast show |2*i| ≤ (↑(2*L) : ℤ) from by rw [abs_le] at *; omega

theorem tint_score (η : ★ ℝ) :
    (tint k L n i S).score k η =
      (2*i + η*L + (1-η)*i) * Fintype.card I + η*n*Module.finrank (★ ℂ) S := by
  simp only [Case.score,tint,bulkLog_dilate,lg_zoom,bulkLog_one,ht_binary,Case.ht_jump]
  push_cast
  ring

theorem tint_gaze {f : Matrix J I (★ ℝ)} (c : MaxEntry (Subpower k) f) :
    ComparisonGauge (Subpower k) (tint k L n i S).D (tint k L n i T).D f :=
  ComparisonGauge.iff.mpr ⟨f,c,by simp [tint,dilate_val]⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma map_z (f : Matrix J I (★ ℤ)) : (f.map zReal).map cxMap = f.map zComplex := by
  ext
  exact (IsScalarTower.algebraMap_apply (★ ℤ) (★ ℝ) (★ ℂ) _).symm

variable {f : Matrix J I (★ ℤ)}

theorem tint_carries (c : MaxEntry (Subpower k) (f.map zReal))
    (h : ∀ x ∈ S, f.map zComplex *ᵥ x ∈ T) :
    (tint k L n i S).Carries k (tint k L n i T) (f.map zReal) :=
  ⟨by rw [map_z]; exact binary_maps h, jump_maps, tint_gaze c⟩

theorem tint_lower {Y : Case J} (g : Profile k L n Y)
    (c : MaxEntry (Cost k L) (f.map zReal))
    (h : ∀ x ∈ S, f.map zComplex *ᵥ x ∈ Y.F (L+n)) :
    (tint k L n (-L) S).Carries k Y (f.map zReal) := by
  refine ⟨by rw [map_z]; exact binary_out g.active h, jump_out g.asleep, ?_⟩
  have z : Holds (Cost k (-((L : ℝ)+L))) (zoom k (-L)).val := by
    apply (lg_cost Giant.huge (Units.ne_zero _) _).mpr
    rw [lg_zoom]
    push_cast
    rw [map_neg,_root_.map_add,map_natCast]
    exact le_of_eq (by ring)
  have p := (g.cost.back.mul c).smul z
  rw [neg_add_cancel] at p
  simpa [ComparisonGauge,tint,dilate_val] using! p

theorem tint_upper {X : Case I} (g : Profile k L n X)
    (c : MaxEntry (Cost k L) (f.map zReal))
    (h : ∀ x ∈ X.F (L+1), f.map zComplex *ᵥ x ∈ T) :
    X.Carries k (tint k L n L T) (f.map zReal) := by
  refine ⟨by rw [map_z]; exact binary_in g.active h, jump_in g.asleep, ?_⟩
  have z : Holds (Cost k (-((L : ℝ)+L))) (zoom k L)⁻¹.val := by
    apply (lg_cost Giant.huge (Units.ne_zero _) _).mpr
    rw [Units.val_inv_eq_inv_val,lg_inv,lg_zoom]
    push_cast
    rw [map_neg,_root_.map_add,map_natCast]
    exact le_of_eq (by ring)
  have p := (c.mul g.cost.val).smul z
  rw [neg_add_cancel] at p
  unfold ComparisonGauge
  rw [show (tint k L n L T).D = dilate (zoom k L) 1 from rfl,
    dilate_inv,dilate_val,inv_one,Units.val_one,Matrix.smul_mul,
    Matrix.one_mul,Matrix.smul_mul]
  exact p

theorem tint_into {r : Matrix I (I ⊕ J) (★ ℂ)} (e : r * matInl I J (★ ℂ) = 1)
    (shr : MaxEntry (Poly (swell k β)) r) :
    (tint k L n i S).Into k β (tint k L n i (S.comap r.mulVecLin))
      ((matInl I J (★ ℤ)).map zReal) := by
  rw [map_matInl]
  refine ⟨max_inl, ?_, ?_, tint_gaze max_inl, matFst _ _ _, ?_, tint_gaze max_fst⟩
  · rw [map_matInl]
    refine ⟨r, ⟨e, binary_maps (fun x h => ?_), binary_maps (fun _ h => h)⟩, shr⟩
    rwa [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec,e,one_mulVec]
  · rw [map_matInl]
    exact ⟨matFst _ _ _, ⟨by rw [mul_matInl]; rfl,jump_maps,jump_maps⟩, max_fst⟩
  · rw [mul_matInl]; rfl

theorem tint_onto {b : Matrix (I ⊕ J) I (★ ℂ)} (e : matFst I J (★ ℂ) * b = 1)
    (shb : MaxEntry (Poly (swell k β)) b) :
    (tint k L n i b.mulVecLin.range).Onto k β (tint k L n i ⊤)
      ((matFst I J (★ ℤ)).map zReal) := by
  rw [map_matFst]
  refine ⟨max_fst, ?_, ?_, tint_gaze max_fst, matInl _ _ _, ?_, tint_gaze max_inl⟩
  · rw [map_matFst]
    exact ⟨b, ⟨e,binary_maps (fun x _ => ⟨x,rfl⟩),binary_maps (fun _ _ => trivial)⟩,shb⟩
  · rw [map_matFst]
    exact ⟨matInl _ _ _, ⟨by rw [mul_matInl]; rfl, jump_maps,jump_maps⟩, max_inl⟩
  · rw [mul_matInl]; rfl

end OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound
