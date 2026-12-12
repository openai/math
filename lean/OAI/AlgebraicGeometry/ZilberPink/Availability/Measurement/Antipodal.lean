module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Theorem

/-! Identifying doubled-flag measurement on antipodal samples. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ}

namespace OrientationData
variable (e : OrientationData k β a c)
variable {I J : Type} [DecidableEq I] [Fintype I] [FrameIx I]
  [DecidableEq J] [Fintype J] [FrameIx J]
variable {P Q : ℕ} {F G : ModuleFlag (★ℂ) I} {F' G' : ModuleFlag (★ℂ) J}
variable {X : Case I} {Y : Case J}

abbrev mirror := (GeneralLinearGroup.map (n := I) (starRingEnd (★ℂ)))

omit [BandRules M] [FrameIx I] in
lemma rack_real (X : Case I) : mirror X.rack = X.rack :=
  Units.ext (real_matrix X.D.val)

omit [BandRules M] [FrameIx I] in
lemma mirror_mirror (g : GL I (★ℂ)) : mirror (mirror g) = g :=
  Units.ext (Matrix.ext fun _ _ => star_star _)

omit [BandRules M] [FrameIx I] in
lemma mirror_light {g : GL I (★ℂ)} (h : Both (Subpower k) g) :
    Both (Subpower k) (mirror g) := by
  have t {g : GL I (★ℂ)} (h : MaxEntry (Subpower k) g.val) :
      MaxEntry (Subpower k) (mirror g).val := by
    intro i j
    change Subpower k (cnorm (star _))
    rw [ComplexAPI.cnorm_star]
    exact h _ _
  exact ⟨t h.val,by rw [← map_inv]; exact t h.back⟩

lemma mirror_act (g : GL I (★ℂ)) (x : e.Orb I) :
    conj (act g x) = act (mirror g) (conj x) :=
  conj_play g.det_ne_zero _

lemma conjugate (X : Case I) (x : e.Orb I) :
    conj (act X.rack x) = act X.rack (conj x) := by
  rw [mirror_act,rack_real]

variable {g : GL I (★ℂ)} {d : I → ℤ}

lemma row_cast (X : Case I) (h : Fits P F) (s : Shows F d g.val)
    (b : GaugeClose (Subpower k) X.rack g) :
    act X.rack (e.row P (X.bare F)) =
      act g (stack fun i => e.node (d i,-P)) := by
  rw [e.row_eq P (good_of_fits (X.fits_bare h)) _ b.both,
    ← act_mul,mul_inv_cancel_left]
  exact s.push (Units.isUnit _)

lemma weigh_cast (a : X.Good k) (v : X.G = X.F)
    (s : Shows X.F d g.val) (r : Shows X.F (-d) (mirror g).val)
    (b : GaugeClose (Subpower k) X.rack g) :
    e.weigh X = act g (stack fun i => e.node (d i,-d i)) := by
  obtain ⟨P,a⟩ := a
  have n := mirror_light b.both
  rw [map_mul,map_inv,rack_real] at n
  rw [e.weigh_eq a,base,v,blend,e.branch_self a.lit,map_sup,
    ← e.conjugate]
  conv => lhs; rhs; rw [e.row_cast X a.active r n]
  rw [e.row_cast X a.active s b,mirror_act,mirror_mirror,conj_stack,
    ← map_sup, ← stack_sup]
  congr 2
  funext i
  rw [e.conj_node,← e.node_sup]
  have t := s.fits_iff.mp a.active i
  congr 1
  ext <;> simp <;> omega

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
