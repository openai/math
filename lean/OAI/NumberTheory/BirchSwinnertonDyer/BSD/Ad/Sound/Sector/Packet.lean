module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Sector.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Radial

/-!
# Tape packets and collar samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

namespace Sector
open Cloud H2

variable {e : Env} {A P : Slot}
variable (L M K : Run e) (n : ℕ) (θ : ℝ)

/-- Sector packet mixer. -/
def packet : Op (L+M+K).slot (L.slot + M.slot) :=
  build fun i => extract (K i) n θ

lemma play_packet (i) (v) :
    play (packet L M K n θ) i v = extract (K i) n θ v := by
  rw [packet, play_build]; rfl

lemma packet_cost : e.Cost (packet L M K n θ) 0 := by
  refine cost_entries (.const 1) (.of_forall (fun i a b => ?_))
  rw [← play_key (f:=packet L M K n θ), play_packet]
  exact extract_key _ _ (L.pos i) b a

/-- Small cost of recovering from all sectors simultaneously. -/
def penalty (K : Run e) (n : ℕ) :=
  K.w * Real.log ((height (n+1))⁻¹)

lemma penalty_lim : Tendsto (penalty K) atTop (𝓝 0) := by
  have h := (height_lim.comp (tendsto_add_atTop_nat 1)).inv₀ one_ne_zero
  have r := (h.log (by simp)).const_mul K.w
  rw [inv_one, Real.log_one, mul_zero] at r
  exact r


variable {L M n}

lemma packet_recover [Live A] [Live P] [Span e P]
    {f : Op (L.slot + M.slot) P} (hn : 0 < n) (hf : e.Tame f)
    (X : Cell e A P) (y : Cloud e A) :
    bill X (air f) (batch _ (shift (penalty K n) y)) ≤
      ∑ j, bill X (air (packet L M K n (θ + offset n j) ◆ f)) (batch _ y) := by
  let g j := packet L M K n (θ + offset n j) ◆ f
  have tg (j) : e.Tame (g j) := (packet_cost _ _ _ _ _).tame.mm hf
  let d i := (((L+M+K) i) : ℝ) * ((2*(n:ℝ)) * (height (n+1))⁻¹ ^ (K i))
  have h : e.Pays d (penalty K n) :=
    ((pays_pow (by exact inv_pos.mpr (height_pos hn)) K.limit).pref (by positivity)).mul0'
      (L+M+K).pays (fun _ => by positivity)
  obtain ⟨r,hr,he⟩ := recovery (g:=f) (f:=stack g) h (by
    filter_upwards [K.tendsto.eventually (eventually_focus hn)] with i hi v
    refine recover hn (L.pos i) hi _ θ (fun j k => ?_)
    have t := norm_le_pi_norm (play (stack g) i v) (j,k)
    rw [play_stack, show g _ = _ from rfl,play_mm,play_packet] at t
    exact t)
  rw [← bill_alike hf he]
  refine (bill_after (tame_stack tg) (Send.batchCost hr y)).trans ?_
  rw [← pack_const]
  exact bill_stack tg


def ray (s θ : ℝ) : ℂ := circleMap 0 (Real.exp s) θ

@[simp] lemma norm_ray (s θ) : ‖ray s θ‖ = Real.exp s :=
  (norm_circleMap_zero ..).trans (abs_of_pos (Real.exp_pos _))

def slope (L M K : Run e) : ℝ :=
  -(2*L.w + M.w) / K.w

/-- Cutoff away from the peak. -/
def Muted (L M K : Run e) (η s : ℝ) : Prop :=
  ∀ (θ : ℝ) (u : ℂ), ‖u‖ = 1 → η ≤ dist 1 u →
    ‖base θ (ray s θ * u)‖ ≤ Real.exp (slope L M K * s)

lemma muted (L M K : Run e) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝 (0:ℝ), Muted L M K η s :=
  cutoff hη _

variable [Live A] [Live P]

/-- Collar data and outer reading bound. -/
structure Wave (K : Run e) (η s : ℝ) (X : Cell e A P)
    (f : Op (L.slot + M.slot) P)
    (x : Cloud e A) (u : ℝ → Cloud e A) : Prop where
  ηpos : 0 < η
  pos : 0 < s
  mute : Muted L M K η s
  ok : e.Tame f
  send : Send X f (batch _ x)
  edge (θ : ℝ) : shift (-(s*L.w)) x ≤ u θ

  near (θ : ℝ) {Q : Slot} [Live Q] [Span e Q] (σ : ∀ i, Q i → ℂ) :
    (∀ i j, ‖σ i j‖ = 1 ∧ dist 1 (σ i j) ≤ η) →
    Send X (listen L M (fun i j => ray s θ * σ i j) ◆ f)
      (batch Q (shift (K.w*s) (u θ)))

variable {K} {η s : ℝ} {X : Cell e A P} {f : Op (L.slot + M.slot) P}
variable {x : Cloud e A} {u : ℝ → Cloud e A}

variable {Q : Slot}

omit [Live A] [Live P] in
lemma cost_diag_pow {d : ∀ i, Q i → ℂ} {b : ℝ}
    (hd : ∀ i j, ‖d i j‖ ≤ Real.exp b ^ K i) :
    e.Cost (diagOp d) (b*K.w) := by
  refine .diag (fun t ht => ?_)
  filter_upwards [K.pays_growth b t ht] with i hi j
  refine (hd i j).trans ?_
  rw [← Real.exp_nat_mul, mul_comm]
  exact hi

lemma Wave.weighted [Live Q] [Span e Q]
    (h : Wave K η s X f x u) (σ : ∀ i, Q i → ℂ) (hh : ∀ i j, ‖σ i j‖ = 1) :
    let z i j := ray s θ * σ i j
    Send X (diagOp (fun i j => base θ (z i j) ^ K i) ◆ (listen L M z ◆ f))
      (batch Q (shift (2*K.w*s) (u θ))) := by
  intro z
  have sp := h.pos
  have kp := K.wp
  have norm (i j) : ‖z i j‖ = Real.exp s := by simp [z, hh]
  let d i j := base θ (z i j) ^ K i

  let a i j := if dist 1 (σ i j) ≤ η then d i j else 0
  let b i j := if dist 1 (σ i j) ≤ η then 0 else d i j
  let σ' i j := if dist 1 (σ i j) ≤ η then σ i j else 1
  have ca : e.Cost (diagOp a) (s*K.w) := by
    refine cost_diag_pow (fun i j => ?_)
    unfold a d
    split
    · rw [norm_pow, ← norm i j]
      exact pow_le_pow_left₀ (norm_nonneg _) (base_radius θ
        (by rw [norm]; exact Real.one_le_exp sp.le)) _
    · rw [norm_zero]; positivity
  have cb : e.Cost (diagOp b) (slope L M K * s * K.w) := by
    refine cost_diag_pow (fun i j => ?_)
    unfold b d
    split
    · rw [norm_zero]; positivity
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.mute θ _ (hh i j) (by order)) _

  have n := (h.near θ σ' (by
    intro i j; unfold σ'; split
    · exact ⟨hh i j, by assumption⟩
    · simpa using h.ηpos.le)).mixShift ca (t:=2*K.w*s) (le_of_eq (by ring))
  have q : Send X (listen L M z ◆ f) (batch Q (shift (s*(L.w+M.w)) x)) :=
    h.send.mix (cost_listen sp.le (.of_forall (fun i j =>
      ⟨by rw [norm]; exact Real.exp_le_exp.mpr (by linarith), (norm i j).le⟩)))

  refine (n.add ((q.mixShift cb (t:=-(s*L.w)) (le_of_eq ?_)).weaken
    (batch_mono ((h.edge θ).trans (le_shift_self (by positivity) _))))).congr
      (.of_forall (fun i => ?_))
  · unfold slope; field_simp; ring
  · simp only [← mm_assoc, ← add_mm]
    rw [mm_apply, mm_apply _ f]
    congr 1
    ext j l : 2
    simp only [Mat.add_apply, Matrix.add_apply, mm_apply, diagOp_apply,
      Matrix.diagonal_mul, listen_entry,a,b,σ',d,z]
    split <;> simp


def start (L : Run e) (s : ℝ) : ℕ → ℝ := fun i => -(s * L i)

omit [Live A] [Live P] in
lemma start_lim :
    Tendsto (fun i => e.lam i * start L s i) e.u (𝓝 (-(s * L.w))) :=
  ((L.limit.const_mul s).neg).congr (fun _ => by unfold start; ring)

lemma Wave.outer (h : Wave K η s X f x u) (n : ℕ) :
    Send X (radial (L+M+K) (- start L s) (-(s*n)) ◆ (packet L M K n θ ◆ f))
      (batch _ (shift (2*K.w*s) (u θ))) := by
  let D := L+M+K
  let σ (i) (j : D.slot.atIdx i) := rotation (D i) j
  let z i j := ray s θ * σ i j
  let g := diagOp (fun i j => base θ (z i j) ^ K i) ◆ (listen L M z ◆ f)
  have hg : Send X g (batch _ (shift (2*K.w*s) (u θ))) :=
    h.weighted θ σ (fun _ _ => norm_rotation ..)

  rw [← shift_zero (shift _ _)]
  refine hg.recover (.const 1) (.of_forall (fun i v => ?_))
  rw [one_mul, play_mm, play_mm, play_packet]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => ?_)
  rw [radial, play_diag, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Pi.neg_apply, neg_mul, ← neg_add, neg_neg]
  refine extract_outer _ _ θ (L.pos i) (norm_ray s θ) (fun k => ?_) j
  have lo := norm_le_pi_norm (play g i v) k
  conv_lhs at lo => unfold g; rw [play_mm, play_mm, play_diag, play_sum_entries]
  exact lo


variable [Span e P]

/-- Sector bill from two-circle readings. -/
lemma Wave.packet_bill (h : Wave K η s X f x u) (n : ℕ) {y} (hy : y ≤ x) :
    n * bill X (air (packet L M K n θ ◆ f)) (batch _ y) ≤
      (dist y (u θ)^2 - dist x (u θ)^2)/(2*s) +
        (L.w + 2*K.w) * (vol x - vol y) := by
  let D := L+M+K
  let g := radial D (start L s) (s*n)
  let w := packet L M K n θ ◆ f
  let t := radial D (-start L s) (-(s*n)) ◆ w
  let a := shift (2*K.w*s) (u θ)
  have eq : air (A:=A) w = air g ◆ air t := by
    rw [← air_mm]
    unfold g t
    rw [← mm_assoc]
    have r := radial_inv_mm D (z:=-start L s) (d:=-(s*n))
    rw [neg_neg, neg_neg] at r
    rw [r,one_mm]

  have sp := h.pos
  have kp := K.wp
  have hd := mul_nonneg sp.le (Nat.cast_nonneg n)
  have hw : Send X w (batch _ x) := h.send.mixFree (packet_cost _ _ _ _ _)
  have ht : Send X t (batch _ a) := h.outer θ n
  have hg : e.Tame g := (cost_radial D start_lim hd).tame
  have lo := bill_extra_mm (admits hg) (batch_mono hy) ht.carry (by
    rw [← eq]; exact hw.carry)
  rw [← eq] at lo

  have r := (mul_le_mul_of_nonneg_left lo hd).trans
    (bill_radial_delta a x D start_lim hd hy
      ((h.edge θ).trans (le_shift_self (by positivity) _)))

  rw [dist_comm a y, dist_comm a x] at r
  unfold a w at r
  rw [dist_sq_shift_right,dist_sq_shift_right] at r
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linear_combination 2*r

end Sector
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
