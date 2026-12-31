module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Concert


open OAI.Analysis.AsymptoticField
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

namespace Veer
variable {𝕜 : Type} [RCLike 𝕜]
variable {f g : 𝓡 → Col 𝕜} {A B : ℝ}

lemma congr (hf : Veer f A) (he : EqOn g f MovingDomain.slit) : Veer g A :=
  LineExtensionBound.congr hf (fun _ ht => by rw [he ht, he MovingDomain.zero_mem_slit])

lemma add_back (hf : Veer f A) (hd : Fare (fun t => g t - f t) B) :
    Veer g (max B A) :=
  ((Veer.ofFare hd).add hf).congr fun _ _ => (sub_add_cancel ..).symm

lemma left (hf : Veer f A) (w : Col 𝕜) :
    Veer (fun t => w * f t) (‖w‖ * A) :=
  ((Veer.const w).mul hf).mono (by trop [hf.nonneg])

end Veer

namespace Concert

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {x : X} {t : 𝓡}

variable {X₀ : ℕ → Type} [Model X X₀]
variable (c : Concert X)

open Pane
section
variable (i : 𝓡)

/-- Fast route of poles. -/
def Z (x : X) (z : 𝓒) :=
  soar c.v c.elapsed x z +
  c.K i x * ((sign i : 𝓒) * soar c.v c.d x z + cI * soar c.v c.r x z)

/-- Poles themselves. -/
def pole (x : X) (t : 𝓡) :=
  (c.pool t x).pole (sign i) (c.K i x)

lemma height_pos (hx : x ∈ c.k.land.dom) (ht : t ∈ c.D) :
    0 < (c.pool t x).ht (c.K i x) :=
  mul_pos (c.K_pos i hx) ((c.history hx).r_pos ht)

lemma sky_pole (hx : x ∈ c.k.land.dom) (ht : t ∈ c.D) :
    c.pole i x t ∈ sky c.margin := by
  simp only [pole, Pool.pole, sky, mem_ofPred_eq, MovingDomain.cim_zz]
  exact (neg_neg_of_pos c.margin_pos).trans (c.height_pos i hx ht)

lemma fixed (w : 𝓒) : c.p.Note c.k.land (fun _ _ => w) ‖w‖ :=
  Note.const c.pane _ w

variable [ModelVectorSpace X X₀] {z : 𝓒}

lemma pole_real (hx : x ∈ c.k.land.dom) (ht : t ∈ c.k.time.dom) :
    c.Z i x t = c.pole i x t := by
  rw [Z, c.mast.real c.elapsed_fee hx ht, c.mast.real c.d_fee hx ht,
    c.mast.real c.r_fee hx ht]
  unfold pole Pool.pole Pool.ht Pool.center MovingDomain.zz
  change _ = (↑(c.elapsed (t, x) + sign i * c.K i x * c.d (t, x)) : 𝓒) +
    cI * (↑(c.K i x * c.r (t, x)) : 𝓒)
  simp only [map_add, map_mul]
  ring

lemma wind (hx : x ∈ c.k.land.dom) (hz : z ∈ c.p.dom) :
    MovingDomain.cz (c.Z i x) z =
      MovingDomain.cz (soar c.v c.elapsed x) z +
      c.K i x * (sign i * MovingDomain.cz (soar c.v c.d x) z +
        cI * MovingDomain.cz (soar c.v c.r x) z) := by
  have e := (c.mast.hol c.elapsed_fee hx).regAt c.pane.opens hz
  have d := (c.mast.hol c.d_fee hx).regAt c.pane.opens hz
  have r := (c.mast.hol c.r_fee hx).regAt c.pane.opens hz
  unfold MovingDomain.cz Z
  chain_cd [e, d, r]
  ring

lemma wind_real (hx : x ∈ c.k.land.dom) (ht : t ∈ c.k.time.dom) :
    MovingDomain.cz (soar c.v c.elapsed x) t = c.Q (t, x) :=
  cz_real (c.mast.hol c.elapsed_fee hx) c.pane.opens (c.pane.real ht)
    (c.air.clock_deriv (p := (t, x)) ⟨ht, hx⟩)
    (Filter.eventually_of_mem (c.pane.time.mem_nhds ht)
      (fun _ => c.mast.real c.elapsed_fee hx))

variable [FiniteDimensional 𝓡 X]

lemma path : c.p.Note c.k.land (c.Z i) (c.H ^ 4) :=
  ((c.mast.note c.elapsed_fee).add
    ((Note.land c.pane (loanReal (c.K_fee i))).mul
      (((c.fixed _).mul (c.mast.note c.d_fee)).add
        ((c.fixed _).mul (c.mast.note c.r_fee))))).mono
    (by trop [c.one, c.tiny, sign_norm i])

lemma direction : c.p.Note c.k.land (fun x => MovingDomain.cz (c.Z i x)) (c.H ^ 4) := by
  have e := (c.mast.slope c.elapsed_fee).add
    ((Note.land c.pane (loanReal (c.K_fee i))).mul
      (((c.fixed (sign i)).mul (c.mast.slope c.d_fee)).add
        ((c.fixed cI).mul (c.mast.slope c.r_fee))))
  exact (e.congr (fun _ hx _ hz => c.wind i hx hz)).mono
    (by trop [c.one, c.tiny, c.nv, sign_norm i])

lemma east (hx : x ∈ c.k.land.dom) (hz : z ∈ c.p.dom) : 0 < cre (MovingDomain.cz (c.Z i x) z) := by
  have hp : (cre z, x) ∈ c.k.sheet.dom := ⟨hz.1, hx⟩
  have gap : ‖MovingDomain.cz (c.Z i x) z - c.Q (cre z, x)‖ < c.H⁻¹ := by
    have a := c.mast.wind_delta c.elapsed_fee hx hz
    rw [c.wind_real hx hz.1] at a
    rw [c.wind i hx hz, add_sub_right_comm]
    trop [a, c.mast.wind_bound c.d_fee hx hz, c.mast.wind_bound c.r_fee hx hz,
      c.Km i hx, c.nv, c.one, c.heights hz.2, c.high, c.tiny, sign_norm i]
  exact col_pos (c.Q_pos hp).le
    (by simpa using (norm_cre_le _).trans_lt (gap.trans_le (c.Q_lower hp)))

/-- The entire route is close to its lag. -/
lemma dock (hx : x ∈ c.k.land.dom) (hz : z ∈ c.p.dom) :
    ‖c.Z i x z - c.elapsed (cre z, x)‖ ≤ ‖c.h‖ * c.H ^ 2 := by
  rw [Z, add_sub_right_comm]
  trop [(c.mast.delta c.elapsed_fee hz).bound hx, (c.mast.fee c.d_fee hz).bound hx,
    (c.mast.fee c.r_fee hz).bound hx, c.Km i hx, c.fast, c.high,
    c.one, c.heights hz.2, c.nv, sign_norm i]

lemma foot_delta {f : 𝓡 × X → 𝓡} {A} (hf : MovingDomain.LineExtensionBound c.k.sheet f A)
    (ht : t ∈ c.k.time.dom) :
    MovingDomain.LineExtensionBound c.k.land
      (fun x => soar c.v f x (MovingDomain.zz t c.p.bot) - f (t, x)) (‖c.w‖ * c.H * A) := by
  have h := c.mast.delta hf (mem_dom ht c.pane.bottom)
  rw [MovingDomain.cre_zz, MovingDomain.cim_zz, show c.p.bot =
    -c.depth from rfl, norm_neg, c.nd, c.nv, div_inv_eq_mul] at h
  exact h

/-- First-order accuracy, even through label pricing. -/
lemma foot_elapsed (ht : t ∈ c.k.time.dom) :
    MovingDomain.LineExtensionBound c.k.land (fun x =>
      soar c.v c.elapsed x (MovingDomain.zz t c.p.bot) - c.elapsed (t, x) -
      cI * c.p.bot * c.Q (t, x))
      ((‖c.w‖ * c.H) ^ 2 * c.H) := by
  have h := c.mast.delta2 c.elapsed_fee (mem_dom ht c.pane.bottom)
  rw [MovingDomain.cre_zz, MovingDomain.cim_zz, show c.p.bot =
    -c.depth from rfl, norm_neg, c.nd, c.nv, div_inv_eq_mul] at h
  exact h.congr fun _ hx => by dsimp only; rw [c.wind_real hx ht]; rfl

lemma low (hx : x ∈ c.k.land.dom) (ht : t ∈ Icc c.a c.b) :
    c.Z i x (MovingDomain.zz t c.p.bot) ∉ sky c.margin := by
  let point := MovingDomain.zz t c.p.bot
  let center := (c.elapsed (t, x) : 𝓒) + cI * c.p.bot * c.Q (t, x) +
    c.K i x * ((sign i : 𝓒) * c.d (t, x) + cI * c.r (t, x))
  have e : ‖c.Z i x point - center‖ < ‖c.margin‖ := by
    have u := c.base ht
    simp only [Z, center, point]
    rw [add_sub_add_comm, ← mul_sub, add_sub_add_comm, ← mul_sub, ← mul_sub, ← sub_sub]
    trop [(c.foot_elapsed u).bound hx, (c.foot_delta c.d_fee u).bound hx,
      (c.foot_delta c.r_fee u).bound hx, c.Km i hx, c.one, c.nm, c.wp, c.tiny, sign_norm i]
  have hi : cim center ≤ -(2 * c.margin) := by
    simp [center, cim_mul, show c.p.bot = -c.depth from rfl]
    linear_combination c.room_below i hx ht
  have b := col_lt c.margin_pos.le ((norm_cim_le _).trans_lt e)
  rw [map_sub] at b
  apply not_lt.mpr
  linear_combination hi + b

lemma route (hx : x ∈ c.k.land.dom) : c.p.Route c.margin (c.Z i x) :=
  ⟨c.pane, (c.path i).hol x hx, fun _ => c.east i hx, fun _ => c.low i hx⟩

end

/-! ## Shadow -/

section

def horizon (x) := c.elapsed (c.b, x)

/-- A shadow box in the address plane. Still separated from the
ends of the licensed range [0,horizon]. -/
def range (x : X) : Set 𝓒 :=
  {z | (∀ y ∉ Ioo 0 (c.horizon x), c.H⁻¹ ^ 2 ≤ ‖cre z - y‖) ∧
    ‖cim z‖ ≤ ‖c.h‖ * c.H ^ 2}

lemma closed_range (x) : IsClosed (c.range x) := by
  simp only [range, ofPred_and]
  refine IsClosed.inter ?_ (isClosed_le cim.continuous.norm continuous_const)
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (cre.continuous.sub continuous_const).norm

lemma licensed {z} (hz : z ∈ c.range x) : cre z ∈ Icc 0 (c.horizon x) :=
  Ioo_subset_Icc_self (by
    by_contra he
    have f := hz.1 _ he
    rw [sub_self] at f
    trop [f, c.pos])

lemma anchor (x) : c.elapsed (c.a, x) = 0 := sub_self _

variable (hx : x ∈ c.k.land.dom)
include hx

lemma horizon_nonneg : 0 ≤ c.horizon x := by
  rw [← c.anchor x]; exact c.air.order hx c.green.start c.green.last c.ab.le

lemma clearance (ht : t ∈ c.k.time.dom) (h : t ∈ Icc c.e c.g)
    {y} (hy : y ∉ Ioo 0 (c.horizon x)) :
    c.H⁻¹ ^ 2 ≤ ‖c.elapsed (t, x) - y‖ := by
  rcases not_and_or.mp hy with g | g
  · refine le_trans ?_ (norm_mono
      (sub_nonneg.mpr (c.air.order hx c.green.start ht (c.left.le.trans h.1)))
      (sub_le_sub_left ((not_lt.mp g).trans_eq (c.anchor x).symm) _))
    trop [c.air.lower hx ht c.green.start, c.room_left, c.pos,
      norm_mono (sub_nonneg.mpr c.left.le) (sub_le_sub_right h.1 c.a)]
  · rw [norm_sub_rev]
    refine le_trans ?_ (norm_mono
      (sub_nonneg.mpr (c.air.order hx ht c.green.last (h.2.trans c.right.le)))
      (sub_le_sub_right (not_lt.mp g) _))
    have width := c.room_right
    rw [norm_sub_rev] at width
    trop [c.air.lower hx c.green.last ht, width, c.pos,
      norm_mono (sub_nonneg.mpr c.right.le) (sub_le_sub_left h.2 c.b)]

variable {i : 𝓡}

/-- A pole outside open time interval never reaches the shadow. -/
lemma far (hi : i ∈ irange 0 2) (ht : t ∈ c.D)
    (out : t ∉ Ioo c.a c.b) : c.pole i x t ∉ c.range x := by
  intro hz
  let mid := (c.pool t x).center (sign i) (c.K i x)
  have cre_eq : cre (c.pole i x t) = mid := MovingDomain.cre_zz ..
  have gap := hz.1 (c.elapsed (t, x)) (fun e => by
    rw [← c.anchor x] at e
    rcases not_and_or.mp out with a | b
    · exact e.1.not_ge (c.air.mono hx ht (c.stamp hx).a (not_lt.mp a))
    · exact e.2.not_ge (c.air.mono hx (c.stamp hx).b ht (not_lt.mp b)))
  rw [cre_eq] at gap
  change _ ≤ ‖c.elapsed (t, x) + sign i * c.K i x * c.d (t, x) - c.elapsed (t, x)‖ at gap
  rw [add_sub_cancel_left] at gap
  by_cases inside : t ∈ Icc c.a c.b
  · trop [gap, c.d_fee.bound (x := (t, x)) ⟨c.base inside, hx⟩,
      c.Km i hx, c.tiny, c.one, sign_norm i]
  rcases (c.stamp hx).separated t ht inside with e | e | e
  · change ‖c.d (t, x)‖ < ‖c.l x‖ * c.H⁻¹ ^ 10 at e
    trop [e, gap, c.K_norm i x, c.one, sign_norm i]
  · change ‖c.l x‖ * (‖c.h‖ * c.H ^ 5) < ‖c.r (t, x)‖ at e
    have high := hz.2
    rw [pole, Pool.pole, MovingDomain.cim_zz] at high
    change ‖c.K i x * c.r (t, x)‖ ≤ _ at high
    trop [high, e, c.K_norm i x, norm_pos_iff.mpr (c.lpos hx).ne', c.one]
  · have in_range : mid ∈ Icc 0 (c.horizon x) := cre_eq ▸ c.licensed hz
    have far := e i hi
    change ‖c.l x‖ * ‖c.horizon x‖ <
      ‖(c.s x).peak (c.L i x) t - (c.s x).peak (c.L i x) c.a‖ at far
    rw [Seat.peak_shift (c.absLK i hx) (c.LK i hx), norm_mul, c.L_norm] at far
    exact far.not_ge (mul_le_mul_of_nonneg_left (norm_mono in_range.1 in_range.2) (norm_nonneg _))

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

lemma covers (i) (z) (hz : z ∈ c.p.dom) (ht : cre z ∈ Icc c.e c.g) :
    c.Z i x z ∈ c.range x := by
  have h := c.dock i hx hz
  constructor
  · intro y hy
    apply (c.clearance hx hz.1 ht hy).trans
    refine (um_eq_of_near ?_).symm.le
    rw [sub_sub_sub_cancel_right]
    have a := (norm_cre_le _).trans h
    rw [map_sub, cre_ofReal] at a
    trop [a, c.clearance hx hz.1 ht hy, c.high, c.one]
  · simpa using (norm_cim_le _).trans h

lemma shadow (i) {F} (hf : c.p.Flash F) {z}
    (he : z ∉ c.range x) :
    c.p.chart (c.Z i x) F z = 0 ∧ MovingDomain.cz (c.p.chart (c.Z i x) F) z = 0 :=
  (c.route i hx).shadow hf (c.closed_range x) (c.covers hx i) he

end

/-! ## Variation of poles -/

def address (i) (x) (p) := (c.s x).Address c.a (c.L i x) p

lemma address_ni {i} (hi : i ∈ irange 0 2) :
    NearlyInternalOn (fun q => c.address i q.1 q.2) (c.k.land.dom ×ˢ univ) :=
  (NearlyInternalOn.id.snd.sub ((c.green.here i hi).position.ni.comp NearlyInternalOn.id.fst
    (fun _ h => h.1))).div ((c.L_ni i).comp NearlyInternalOn.id.fst (fun _ h => h.1))
      (fun _ h => c.L_ne i h.1)

variable {v : X} (hr : MovingDomain.Ray c.k.land x v) (ht : t ∈ c.k.time.dom)
include hr ht

lemma q_veer : Veer (fun z => c.Q (t, x + z • v)) (‖c.w‖ / c.H ^ 100) :=
  (c.green.lapse _ ht).veer hr

lemma d_veer : Veer (fun z => c.d (t, x + z • v)) (c.H⁻¹ ^ 100) :=
  (c.green.strain _ ht).veer hr

lemma r_veer : Veer (fun z => c.r (t, x + z • v)) (c.H⁻¹ ^ 90) := by
  have h : Veer (fun z => c.det (t, x + z • v)) (c.H⁻¹ ^ 100) :=
    (c.green.post _ ht).veer hr
  have hp : (t, x) ∈ c.k.sheet.dom := ⟨ht, hr.mem⟩
  have inv := h.inv (by simp only [zero_smul, add_zero]; trop [c.one, c.D_lower hp])
  simp only [c.r_eq, div_eq_mul_inv]
  exact ((c.q_veer hr ht).mul inv).mono (by
    simp only [zero_smul, add_zero]
    trop [c.one, c.D_lower hp, c.Q_fee.bound hp, c.tiny])

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

omit [FiniteDimensional 𝓡 X] in
lemma lag_veer : Veer (fun z => c.elapsed (t, x + z • v)) (‖c.w‖ / c.H ^ 100) :=
  (c.air.clock_shift c.green.lapse ht).veer hr

lemma d_bottom :
    Veer (fun z => soar c.v c.d (x + z • v) (MovingDomain.zz t c.p.bot)) (c.H⁻¹ ^ 90) :=
  ((c.d_veer hr ht).cast.add_back ((c.foot_delta c.d_fee ht).fare hr)).mono
    (by trop [c.one, c.tiny])

lemma r_bottom :
    Veer (fun z => soar c.v c.r (x + z • v) (MovingDomain.zz t c.p.bot)) (c.H⁻¹ ^ 90) :=
  ((c.r_veer hr ht).cast.add_back ((c.foot_delta c.r_fee ht).fare hr)).mono
    (by trop [c.one, c.tiny])

lemma lag_bottom :
    Veer (fun z => soar c.v c.elapsed (x + z • v) (MovingDomain.zz t c.p.bot))
      (‖c.w‖ / c.H ^ 90) := by
  have e := (c.foot_elapsed ht).fare hr
  simp only [sub_sub] at e
  refine (((c.lag_veer hr ht).cast.add ((c.q_veer hr ht).cast.left _)).add_back e).mono ?_
  have nd : ‖c.p.bot‖ = ‖c.w‖ := (norm_neg c.depth).trans c.nd
  trop [nd, c.one, c.tiny]

/-- In physical slope coordinates. Here the clock rate cancels K. -/
lemma z_veer (i : 𝓡) :
    Veer (fun z => (c.L i (x + z • v) : 𝓒) * c.Z i (x + z • v) (MovingDomain.zz t c.p.bot))
      (c.H⁻¹ ^ 80) := by
  have b := ((c.L_veer i hr).cast.mul (c.lag_bottom hr ht)).add
    ((((c.d_bottom hr ht).left (sign i)).add
        ((c.r_bottom hr ht).left cI)).left (sign i))
  refine Veer.mono (b.congr ?_) ?_
  · intro z hz
    dsimp only
    rw [Z, mul_add, ← mul_assoc _ ((c.K _ _ : 𝓡) : 𝓒), ← map_mul, c.LK i (hr.stays z hz)]
  · have l := (c.mast.fee c.elapsed_fee (mem_dom ht c.pane.bottom)).bound hr.mem
    simp only [zero_smul, add_zero]
    trop [l, c.one, sign_norm i, c.l_bounds hr.mem, c.L_norm i x, c.tiny]

/-- Small variation of the bottom pole minus the address, in slope coordinates. -/
lemma motion {i} (hi : i ∈ irange 0 2) (p : 𝓡) :
    Veer (fun z => (c.L i (x + z • v) : 𝓒) *
      (c.Z i (x + z • v) (MovingDomain.zz t c.p.bot) - (c.address i (x + z • v) p : 𝓒)))
        (c.H⁻¹ ^ 80) := by
  have f : Shift c.k.land (fun x => (c.s x).peak (c.L i x) c.a) (c.H⁻¹ ^ 100) :=
    (c.green.here i hi).shift
  have a := (c.z_veer hr ht i).sub ((Veer.const p).sub (f.veer hr)).cast
  refine (a.mono (by trop [c.one])).congr (fun z hz => ?_)
  rw [mul_sub, ← map_mul, address, Seat.Address, mul_div_cancel₀ _ (c.L_ne i (hr.stays z hz))]

end Concert
end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
