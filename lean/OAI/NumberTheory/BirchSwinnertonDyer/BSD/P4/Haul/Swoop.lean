module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Zoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Repay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open Real P2 SharedCat

structure Swoop where
  p : Nat.Primes
  c : ℝ
  d : ℝ
  H : ℝ
  a : Cut ℝ
  small : a.val / log p ≤ exp (min c d) / 2

namespace Swoop

private structure Small (φ : Seam) : Prop where
  lid : Lid φ 0 (1/16)
  low : ∀ z, 0 < φ z → -1/10 ≤ z.t
  mass_pos : 0 < mass (rev φ)

private lemma exists_small : ∃ φ, Small φ := by
  let ψ := Seam.bump (-1/20) (1/20)
  have ab (z) (hz : 0 < ψ z) : -1/10 ≤ z.t ∧ z.t ≤ 0 := by
    obtain ⟨l,u⟩ := Seam.bump_support hz.ne'
    constructor <;> linarith
  have hψ : 0 < ψ := by
    refine lt_of_le_of_ne (Seam.bump_nonneg _ _) (Ne.symm ?_)
    have h : ψ.mu = 1 := Seam.bump_mu _ (by norm_num)
    intro eqn
    simp [eqn] at h
  obtain ⟨C,k⟩ := Lid.layer hψ.le (fun z hz => (ab z hz).2)
  let r := 1/16 / (C+1)
  have := k.pos
  have hr : 0 < r := by unfold r; positivity
  have le : r*C ≤ 1/16 := calc
    _ ≤ r * (C+1) := by gcongr; linarith
    _ = _ := div_mul_cancel₀ _ (by positivity)
  refine ⟨r • ψ,(k.smul hr.le).mono le,fun z hz => ?_,?_⟩
  · exact (ab z (pos_of_mul_pos_right hz hr.le)).1
  · rw [Seam.mass_rev]
    exact Seam.nu_pos (lt_of_le_of_ne (smul_nonneg hr.le hψ.le)
      (Ne.symm (smul_ne_zero hr.ne' hψ.ne')))

/-- The outbound edge profile. -/
def phi := exists_small.choose

/-- The inbound edge profile. -/
def psi := Seam.plateau (-1/5) (-1/10) 0 (1/10)

private lemma phi_small : Small phi := exists_small.choose_spec

lemma phi_nonneg : 0 ≤ phi := phi_small.lid.nonneg
lemma psi_nonneg : 0 ≤ psi := Seam.plateau_nonneg _ _ _ _

lemma mass_phi : 0 < mass (rev phi) := phi_small.mass_pos

lemma compact_phi : phi.Compact := by
  refine ⟨1/10,fun z hz => ?_⟩
  have hp := lt_of_le_of_ne (phi_nonneg z) hz.symm
  exact abs_le.mpr ⟨by simpa only [neg_div] using phi_small.low z hp,
    (phi_small.lid.top z hp).trans (by norm_num)⟩

lemma compact_psi : psi.Compact := Seam.plateau_compact ..

private lemma half {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ log x :=
  (show (1:ℝ)/2 ≤ 1-2⁻¹ by norm_num).trans
    ((one_sub_inv_le_log_of_pos (by norm_num)).trans
      (log_le_log (by norm_num) hx))

lemma half_p (p : Nat.Primes) : 1/2 ≤ log p := half (by exact_mod_cast p.property.two_le)

private lemma pay (E : Seam) (s : HasSpan E (1/2))
    (b : ℝ) (h : ∀ t, E t ≤ exp b) :
    Pays .tate E true (exp b • Pole.H) :=
  ⟨_,_,smul_nonneg (exp_pos _).le Pole.H_nonneg,Pole.isPin_H.smul _,
    by norm_num, (exp_pos _).le,s,h,.inr <| smul_le_smul_of_nonneg_right
      (mul_le_of_le_one_right (exp_pos _).le (by norm_num)) Pole.H_nonneg,
    fun p => .inl ⟨Coeff.GoodAt.tate _,s.singleWinding (half_p p)⟩⟩

variable (f : Swoop)

@[expose] def n := dilate f.p f.c f.d
@[expose] def delay : ℝ := f.n * log f.p

lemma lag : log 4 + (f.d - f.c) ≤ f.delay :=
  (add_le_add le_rfl (le_abs_self _)).trans (le_dilate ..)

@[expose] def T := f.H - f.d

/-- Second seam's scale at y. -/
@[expose] def K := f.c + f.T + f.delay

lemma H_le : f.H + log 4 ≤ f.K := by
  unfold K T
  linarith [f.lag]

lemma H_le_K : f.H ≤ f.K :=
  (le_add_of_nonneg_right (log_pos (by norm_num)).le).trans f.H_le

@[expose] def E : Cut Seam :=
  ⟨zoom f.d f.H phi,map_nonneg _ phi_nonneg⟩

@[expose] def G : Cut Seam :=
  ⟨zoom f.c f.K psi,map_nonneg _ psi_nonneg⟩

lemma mass_E : mass (rev f.E.val) = exp f.H * mass (rev phi) := by
  change mass (rev (zoom _ _ _)) = _
  rw [← zoom_rev,mass_zoom]

lemma time_E (z) (h : 0 < f.E.val z) : z.t ∈ Set.Icc (f.T - 1/10) f.T :=
  have h := zoom_pos.mp h
  have l : -1/10 ≤ z.t - f.T := phi_small.low _ h
  ⟨by linarith,sub_nonpos.mp (phi_small.lid.top _ h)⟩

lemma height_E (z) : f.E.val z ≤ exp f.d := by
  change zoom _ _ phi z ≤ _
  rw [zoom_apply]
  exact mul_le_of_le_one_right (exp_pos _).le ((phi_small.lid.height _).trans (by norm_num))

lemma forward_E : Forward (rev f.E.val) f.H f.d := by
  intro z hz
  have eqn : rev f.E.val z = (exp z.t)⁻¹ * f.E.val z⁻¹ := Profile.transpose_apply ..
  rw [eqn] at hz ⊢
  have hz := pos_of_mul_pos_right hz (inv_nonneg.mpr (exp_pos _).le)
  have w : -z.t ≤ f.H - f.d := (f.time_E _ hz).2
  refine ⟨?_,by linarith⟩
  rw [← exp_neg]
  exact (mul_le_mul_of_nonneg_left (f.height_E _) (exp_pos _).le).trans
    (by rw [← exp_add]; exact exp_le_exp.mpr (by linarith))

lemma pays_E : Pays .tate (rev f.E.val) false (exp f.d • Pole.H) :=
  (pay _ ((HasSpan.of_Icc f.time_E).mono (by linarith)) _ f.height_E).transpose

lemma compact_E : f.E.val.Compact :=
  (HasSpan.of_Icc f.time_E).compact f.E.property

lemma time_G (z) (h : 0 < f.G.val z) :
    z.t ∈ Set.Icc (f.T+f.delay-1/5) (f.T+f.delay+1/10) := by
  have e := Seam.plateau_support (zoom_pos.mp h).ne'
  change z.t - ((f.c + f.T + f.delay) - f.c) ∈ _ at e
  constructor <;> linarith [e.1,e.2]

lemma plateau (z : TimeAxis) (h : z.t ∈ Set.Icc (f.T+f.delay-1/10) (f.T+f.delay)) :
    f.G.val z = exp f.c := by
  change zoom _ _ psi z = _
  rw [zoom_apply,psi,Seam.plateau_one (by norm_num) (by norm_num),mul_one]
  unfold K
  constructor <;> dsimp <;> linarith [h.1,h.2]

lemma height_G (z) : f.G.val z ≤ exp f.c := by
  change zoom _ _ psi z ≤ _
  rw [zoom_apply]
  exact mul_le_of_le_one_right (exp_pos _).le (Seam.plateau_le_one ..)

lemma forward_G : Forward f.G.val f.c f.H := by
  intro z hz
  refine ⟨f.height_G _,?_⟩
  have := (f.time_G _ hz).1
  unfold T at this
  linarith [f.lag,half (x := 4) (by norm_num)]

lemma pays_G : Pays .tate f.G.val true (exp f.c • Pole.H) :=
  pay _ ((HasSpan.of_Icc f.time_G).mono (by linarith)) _ f.height_G

lemma compact_G : f.G.val.Compact := f.pays_G.compact f.G.property

lemma thick (x y : TimeAxis) (hx : 0 < f.E.val x)
    (t : y.t = x.t + ((f.n : ℤ) : ℝ) * log f.p) :
    f.a.val / log f.p + (f.p : ℝ)^(-(f.n:ℤ)) * (f.E.val x + f.a.val / log f.p)
      ≤ f.G.val y := by
  have time : y.t = x.t + f.delay := by simpa only [Int.cast_natCast,delay] using t
  rw [f.plateau y (by obtain ⟨l,r⟩ := f.time_E x hx; constructor <;> linarith)]

  have hp : 0 < (f.p : ℝ) := by exact_mod_cast f.p.property.pos
  have tiny {s : ℝ} (hs : min f.c f.d ≤ s) : f.a.val / log f.p ≤ exp s / 2 :=
    f.small.trans (by gcongr)
  have room : (f.p : ℝ)^(-(f.n:ℤ)) * exp f.d ≤ exp f.c / 4 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp,log_exp,log_zpow,Int.cast_neg,Int.cast_natCast,
      neg_mul]
    change -f.delay + _ ≤ _
    linarith [f.lag]

  refine (add_le_add (tiny (min_le_left ..)) (mul_le_mul_of_nonneg_left
    (add_le_add (f.height_E x) (tiny (min_le_right ..))) (by positivity))).trans ?_
  linarith [exp_pos f.c]

lemma incidence : Incidence.Bounds f.p ⊤ f.E f.G f.a := by
  intro v _
  have na : ¬v.1.IsArch := by rw [AbsPlace.IsArch,v.property]; exact nofun
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  obtain ⟨w,e⟩ := AbsPlace.finite_of_not_isArch na F
  refine ⟨F,w,e,Incidence.full_coset f.n ?_⟩
  intro _ _ x y hx t _
  exact f.thick x y hx t

end Swoop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
