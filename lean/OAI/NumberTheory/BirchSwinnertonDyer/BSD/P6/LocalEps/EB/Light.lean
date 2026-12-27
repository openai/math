module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Cut

/-!
# Metric bounds for the model at a field point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]


open Module
variable {c : Coord V} {hc : c.Integral} {s : Seed hc}
variable {ι κ : Type}

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]
variable {w : K} {hw : ‖w‖ < 1}
local notation "E" => c.et w hw
local notation "A" => CRep.liveTrio (c.et w hw)


/-- The purity and cochain lifting estimates at a good point. -/
structure TrimPoint (c : Coord V) (hw : ‖w‖ < 1) (t : ℝ) : Prop where
  one : 1 ≤ t
  pure : (c.et w hw).liveTrio.Pure
  lower (x) : ‖x‖ ≤ t * ‖(c.et w hw).liveTrio.d0 x‖
  lift (y) : ∃ x, (c.et w hw).liveTrio.d1 x = y ∧ ‖x‖ ≤ t * ‖y‖

variable (c hw) in
def Light (r : ℝ) (b : Basis ι K (A).H1) : Prop :=
  ∀ i, ∃ z, (A).q1 z = b i ∧ ‖z.val‖ ≤ r

namespace Model
variable (b : Model s hw) {r : ℝ}

lemma small0 (hr : 0 ≤ r) (x) : Small b.music.b0 r x ↔ ‖x‖ ≤ r := by
  refine ⟨fun h => boundC hr (fun g i => ?_),
    fun h i => (coeC ..).trans h⟩
  rw [Subsingleton.elim g Fin.elim0]
  exact h i

lemma small1 (hr : 0 ≤ r) (x) : Small b.music.b1 r x ↔ ‖x‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).symm

lemma small2 (hr : 0 ≤ r) (x) : Small b.music.b2 r x ↔ ‖x‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).symm

lemma play_norm (x) : ‖b.play.f1 x‖ = ‖x‖ := b.U_norm x

lemma d0_norm (x) : ‖b.music.C.d0 x‖ = ‖(A).d0 x‖ := by
  rw [← b.play_norm, ← b.play.comm0]
  rfl

lemma trim {t : ℝ} (h : TrimPoint c hw t) : Trim b.music t := by
  have ht := zero_le_one.trans h.one
  refine ⟨h.one,b.pure_iff.mpr h.pure, fun i => ?_, fun i => ?_, fun i => ?_, fun x hx => ?_⟩
  · rw [b.small1 zero_le_one, b.d0_norm]
    exact (et_d_le hc hw _).trans ((b.small0 zero_le_one _).mp (Small.basis _ i))
  · rw [b.small2 zero_le_one]
    exact (b.U_D_le _).2.trans ((b.small1 zero_le_one _).mp (Small.basis _ i))
  · obtain ⟨x,e,hx⟩ := h.lift (b.score.Y (b.music.b2 i))
    refine ⟨_, (b.score.solve e).2, (b.small1 ht _).mpr ((s.e_le hw x).trans (hx.trans ?_))⟩
    exact mul_le_of_le_one_right ht ((b.Y_le _).trans ((b.small2 zero_le_one _).mp (Small.basis _ i)))
  · rw [b.small1 ht, b.d0_norm] at hx
    rw [b.small0 (mul_nonneg ht ht)]
    exact (h.lower _).trans (mul_le_mul_of_nonneg_left hx ht)

lemma light_iff (hr : 0 ≤ r) (x : Basis ι K (A).H1) :
    Light c hw r x ↔ Peaked b.music r (b.frame x) := by
  constructor
  · intro h i
    obtain ⟨z,e,hz⟩ := h i
    let u : b.music.C.Z := ⟨_, (b.score.cycle z.2).2⟩
    have hu : b.play.z u = z := Subtype.ext (b.score.cycle z.2).1
    refine ⟨u, b.eqv.injective ?_, (b.small1 hr _).mpr ((s.e_le hw _).trans hz)⟩
    rw [b.eqv_q, hu, b.eqv_frame, e]
  · intro h i
    obtain ⟨z,e,hz⟩ := h i
    refine ⟨b.play.z z, ?_, (b.play_norm z).trans_le ((b.small1 hr _).mp hz)⟩
    rw [← b.eqv_q, e, b.eqv_frame]

variable [Fintype ι] {t : ℝ}

lemma cheap (h : TrimPoint c hw t) (x : Basis ι K (A).H1) :
    ∃ y : Basis ι K (A).H1, Light c hw t y ∧
      b.bill y ≤ Fintype.card s.S * lg p (t*t) := by
  obtain ⟨y,hy,py⟩ := (b.trim h).cheap p (b.frame x)
  have ey : b.frame (y.map b.eqv) = y := by ext; simp [frame]
  refine ⟨y.map b.eqv, ?_, ?_⟩
  · rw [b.light_iff (zero_le_one.trans h.one), ey]; exact hy
  · rw [bill, ey]; exact py


lemma bill_low (h : TrimPoint c hw t) (hr : 0 < r) {x : Basis ι K (A).H1}
    (hx : Light c hw r x) :
    -(Fintype.card ι * lg p r + Fintype.card s.J * lg p t) ≤ b.bill x :=
  (b.trim h).price_lower p hr ((b.light_iff hr.le x).mp hx)

end Model

variable {V' : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V']
variable {c' : Coord V'} {hc' : c'.Integral} {s' : Seed hc'}
local notation "A'" => CRep.liveTrio (c'.et w hw)

def loss (s : Seed hc) (s' : Seed hc') : ℝ :=
  7 * Fintype.card c.ι + 4 * Fintype.card s.S + 2 * Fintype.card s'.J

lemma bill_bound [Fintype ι] {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (h : TrimPoint c hw (η^2)) (h' : TrimPoint c' hw (η^2))
    (e : (A).H1 ≃ₗ[K] (A').H1)
    (he : ∀ z : (A).Z, ‖z.val‖ ≤ η^2 →
      ∃ z' : (A').Z, (A').q1 z' = e ((A).q1 z) ∧ ‖z'.val‖ ≤ ρ * η^7)
    (b : Model s hw) (b' : Model s' hw)
    (x : Basis ι K (A).H1) (x' : Basis ι K (A').H1) (hx : ∀ i, e (x i) = x' i) :
    b.bill x - b'.bill x' - Fintype.card c.ι * lg p ρ ≤ loss s s' * lg p η := by
  obtain ⟨y,hy,py⟩ := b.cheap h x
  have hy' : Light c' hw (ρ * η^7) (y.map e) := by
    intro i
    obtain ⟨z,ez,hz⟩ := hy i
    obtain ⟨z',ez',hz'⟩ := he z hz
    exact ⟨z', by rw [ez', ez, Basis.map_apply], hz'⟩
  have py' := b'.bill_low h' (mul_pos hρ (pow_pos hη _)) hy'
  rw [lg_mul p hρ (pow_pos hη _), lg_pow, lg_pow, b.card h.pure x] at py'
  rw [lg_mul p (pow_pos hη _) (pow_pos hη _), lg_pow] at py
  have ex : x.map e = x' := by ext; simp [hx]
  rw [← b.bill_change h.pure y, ← ex, ← b'.bill_change h'.pure (y.map e), weigh_map, loss]
  push_cast at py py'
  linarith only [py,py']

variable (p) in
lemma loss_small (d d' ε : ℝ) (hε : 0 < ε) :
    ∃ η, 1 < η ∧ d * lg p η ≤ ε ∧ d' * lg p η ≤ ε := by
  have step (d : ℝ) : ∀ᶠ η in nhdsWithin 1 (Set.Ioi 1), d * lg p η ≤ ε := by
    have h : ContinuousAt (fun η => d * lg p η) 1 :=
      continuousAt_const.mul ((continuousAt_id.log one_ne_zero).div_const _)
    exact h.continuousWithinAt.eventually (ge_mem_nhds (by simp [lg_one]; exact hε))
  exact (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.and ((step d).and (step d'))).exists

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
