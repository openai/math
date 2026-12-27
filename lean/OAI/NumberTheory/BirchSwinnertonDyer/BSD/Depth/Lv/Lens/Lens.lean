module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.JetWeight

/-! # Precision-dependent action on concentric jets

We use cofinal jets, so we can work directly with the jump commutator
of the jet matrices (rather than choosing a larger output degree). If
the chart is small enough for the series, in unit coordinates we have
damping test of slope zero (actually better). This test also holds for
the universal input polynomial. Thus by composition the truncated
action is controlled. In the commutator only the coefficients **above**
the source jet survive, with the gain from the transition, hence tiny.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv

open CategoryTheory Limits BSD.Bound BSD.P3 Vol Germ Precision

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S} {w : ℕ → ℝ}

namespace Lens

/-- Jet coefficient test on a concentric chart. -/
abbrev Clear (P : Idx) (w : ℕ → ℝ) (f : ℕ → Series X Y) : Prop :=
  (Damping.linear 0).Test size w (fun N => scale (P.disk.r:ℂ) (f N))

variable {P Q : Idx} {f : ℕ → Series X Y}

theorem clear (P : Idx) (h : LWeight P.disk.r size w f) : Clear P w f := by
  have hp := P.pos
  obtain ⟨_,hb,h⟩ := (lWeight_scale_iff P.cast_ne_zero).mpr
    (show LWeight _ size w f by simpa [abs_of_pos hp])
  exact h.lower (Real.one_lt_exp_iff.mp hb).le

/-- Jet convolution. -/
def on (P : Idx) (f : ℕ → Series X Y) (N : ℕ) :
    JetObj (P.n N) X ⟶ JetObj (P.n N) Y :=
  (Jensen.jet _).map (scale (P.disk.r:ℂ) (f N))

/-- Full response before truncating. -/
def full (P : Idx) (f : ℕ → Series X Y) (N : ℕ) : Series (JetObj (P.n N) X) Y :=
  basePoly _ _ ≫ scale (P.disk.r:ℂ) (f N)

omit [S.Saturated] in
theorem proj (N) (i : Fin (P.n N)) :
    on P f N ≫ Ban.π _ i = full P f N i := by
  rw [on,jet_eq,jCut_π]; rfl

private theorem coeff (h : Clear P w f) (Q : Idx) :
    Weight (fun x : Σ N, Fin (Q.n N) => size x.1) (fun x => w x.1)
      (fun x => full P f x.1 x.2) := by
  have b : (Damping.linear 0).Test size (fun _ => 0) (fun N => basePoly (P.n N) X) := by
    apply Damping.Test.iff.mpr
    apply ScaledWeight.of_ocost_zero
    rintro ⟨N,k⟩
    simp only [Damping.linear_d, zero_mul, sub_zero, basePoly]
    split
    · exact Ban.ocost_π ..
    · simp
  have h' : (Damping.linear 0).Test size w (full P f) :=
    (b.comp h).of_le fun _ => (zero_add _).le
  have hw := h'.weight.reindex (fun x : Σ N, Fin (Q.n N) => (x.1,x.2))
  simp only [Damping.linear_d,zero_mul,sub_zero] at hw
  refine hw.mono ((Poly.refl _).abs.add (Moderate.ell ?_))
  exact ((moderate_n Q).comp Sigma.fst).of_le' fun x => by
    rw [Nat.abs_cast]; exact_mod_cast x.2.isLt.le

theorem rate (h : Clear P w f) : Weight size w (on P f) :=
  Weight.of_pi (by simpa using moderate_n P) (by simpa only [proj] using coeff h P)

/-- On a concentric transition, difference supported above source length. -/
theorem proj_gap (hc : P.disk.c = Q.disk.c) (N : ℕ) (i : Fin (Q.n N)) :
    ((jump P Q _ _ _ ≫ on Q f N) -
      (on P f N ≫ jump P Q _ _ _)) ≫ Ban.π _ i =
    (if P.n N ≤ i.val then (P.relR Q : ℂ) ^ i.val else 0) • full P f N i := by
  have e : jump P Q (P.n N) _ _ ≫ on Q f N =
      jCut (Q.n N) (scale (P.relR Q : ℂ) (full P f N)) := by
    rw [jump, on, ← jCut_comp, full, scale_comp, scale_scale, mul_comm, P.radius_rel']
    have eq : recenter P Q (basePoly (P.n N) X) =
        scale (P.relR Q : ℂ) (basePoly (P.n N) X) := by
      ext k : 1
      rw [scale_apply,recenter_concentric hc, ← Complex.ofReal_pow]
      rfl
    rw [eq]
  rw [Preadditive.sub_comp,e,jCut_π,scale_apply,Category.assoc,jump,jCut_π,
    recenter_concentric hc]
  split
  · rename_i hi
    rw [basePoly_ge _ hi,smul_zero,comp_zero,sub_zero]
  · rename_i hi
    let j : Fin (P.n N) := ⟨i,not_le.mp hi⟩
    change _ - (on P f N ≫ ((P.relR Q)^i.val • basePoly (P.n N) Y j)) = _
    rw [basePoly_fin, Linear.comp_smul, proj, ← Complex.ofReal_pow, zero_smul]
    exact sub_self _

private theorem tiny_of {A B : ℕ → Ban ℂ S} {g : ∀ N, A N ⟶ B N}
    (h : Weight size (fun N => -(N:ℝ)) g) : IsTiny g :=
  rate_of_weight h (fun t ht => Filter.Eventually.of_forall fun N => by
    simpa using mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α := ℝ) N))

theorem good (h : Clear P (fun _ => 0) f) : IsGood (on P f) :=
  good_of_weight (rate h)

theorem tiny (h : Clear P (fun N => -(N:ℝ)) f) : IsTiny (on P f) :=
  tiny_of (rate h)

theorem tiny_gap (h : Clear P (fun _ => 0) f)
    (hc : P.disk.c = Q.disk.c) (he : P.Over Q.disk) :
    IsTiny (fun N => (jump P Q _ _ _ ≫ on Q f N) - (on P f N ≫ jump P Q _ _ _)) := by
  refine tiny_of (Weight.of_pi (by simpa using moderate_n Q) ?_)
  simp only [proj_gap hc]
  have e (N j : ℕ) :
      ‖if P.n N ≤ j then (P.relR Q : ℂ)^j else 0‖ ≤ Real.exp (-(N:ℝ)) := by
    split
    · rw [norm_pow]
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (P.rad_cast Q).le) j) ?_
      refine (pow_le_pow_of_le_one (P.rad_pos Q).le (Idx.rad_lt_one he.inside).le
        ‹P.n N ≤ j›).trans (he.rad_pow N)
    · rw [norm_zero]; positivity
  exact ((coeff h Q).smul fun x => e x.1 x.2).of_le fun _ => by simp

end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv
