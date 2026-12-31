module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Session
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Track
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Dyad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Body
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.FirstMatEntry

/-!
# Canonical minimum-cost lift

We need to commute with differencing: make the lift canonical linear in its
source. Minimize a Hilbert sum: penalize the metric
and the remainder at the two relevant Sobolev orders. Compactness and
lower semicontinuity give existence; uniqueness
(and so symmetry on symmetric sources, since transposition preserves
cost) follows by strict convexity. This also allows variation of the
base parameter. The minimization sees no traces, but to promote
its solution to a valid lift we need trace control: only for a *difference*,
by comparison to any clearing split.

Definitions in `Session`.
Results: `lift_cont` for disk continuity argument, `lift_bound`, `lift_error` for update.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

noncomputable section

attribute [local instance] Run.curr

open Set

/-! ## Quadratic comparison -/

section
variable [Trial] {s t j r : ℝ}

theorem bd_post {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {f : X 4 → E} (h : Gear.Bd per s f r) (p : E →L[ℝ] G)
    (hp : ∀ x, ‖p x‖ ≤ ‖x‖) :
    Gear.Bd per s (fun x => p (f x)) r := by
  obtain ⟨e, b⟩ := Gear.field_bd.mp h
  refine Gear.field_bd.mpr ⟨by rw [e, map_zero], (b.clm p).mono (mul_le_of_le_one_left h.nonneg
    (p.opNorm_le_bound zero_le_one ?_))⟩
  simpa using hp

def piece (f : Met) (i : Fin 4 × Fin 4) (x) := f x i.1 i.2

variable {f g : Met}

theorem bd_piece (h : Gear.Bd per s f r) (i) : Gear.Bd per s (piece f i) r :=
  bd_post h (Mat.getCLM i)
    fun x => (norm_le_pi_norm (x i.1) i.2).trans (norm_le_pi_norm x i.1)

theorem has_piece (h : Gear.Has per s f) (i) : Gear.Has per s (piece f i) :=
  (bd_piece h.bd i).has

theorem square_eq : square s f = ∑ i, Gear.norm per s (piece f i) ^ 2 := rfl

theorem square_nonneg : 0 ≤ square s f := by unfold square; positivity

theorem square_le (h : Gear.Bd per s f r) : square s f ≤ 16*r^2 := by
  rw [square_eq]
  apply le_trans (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (Gear.norm_nonneg ..) (bd_piece h i).le 2)
  norm_num

theorem of_square (hf : Gear.Has per s f) (hr : 0 ≤ r) (h : square s f ≤ r^2) :
    Gear.Bd per s f (16*r) := by
  have hv i : Gear.Bd per s (piece f i) r := by
    rw [square_eq] at h
    refine (has_piece hf i).bd.mono (le_of_sq_le_sq (le_trans ?_ h) hr)
    exact Finset.single_le_sum (f := fun i => Gear.norm per s (piece f i) ^ 2)
      (by intros; positivity) (Finset.mem_univ i)
  have e : ∑ i, (fun x => Mat.putCLM i (piece f i x)) = f := by
    funext x
    rw [Finset.sum_apply]
    exact Mat.sum_put_get (f x)
  rw [← e, show 16*r = ∑ _ : Fin 4 × Fin 4, r by norm_num]
  exact Gear.bd_sum (S := Finset.univ) (fun i _ =>
    bd_post (hv i) (Mat.putCLM i) (by simp [Mat.putCLM, Pi.norm_single]))

theorem square_smul (hf : Gear.Has per s f) (c : ℝ) :
    square s (c • f) = c^2 * square s f := by
  simp only [square_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl fun i _ => ?_
  change Gear.norm per s (c • piece f i) ^ 2 = _
  rw [(has_piece hf i).norm_smul, mul_pow, sq_abs]

theorem square_pair (hf : Gear.Has per s f) (hg : Gear.Has per s g) :
    square s (f+g) + square s (f-g) = 2 * (square s f + square s g) := by
  simp only [square_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl fun i _ => ?_
  exact DSS.Has.parallelogram (has_piece hf i).2 (has_piece hg i).2

theorem energy_nonneg : 0 ≤ energy j t f :=
  add_nonneg square_nonneg (div_nonneg square_nonneg (sq_nonneg _))

theorem energy_le (h : FBall j t f r) : energy j t f ≤ 32*r^2 := by
  rw [show 32*r^2 = 16*r^2 + 16*r^2 by ring]
  apply add_le_add (square_le h.lo)
  rw [div_le_iff₀ (pow_pos (powN_pos _) 2), mul_assoc, ← mul_pow]
  exact square_le h.hi

theorem of_energy (hj : 0.505 ≤ j)
    (hf : Gear.Has per (j+t) f) (hr : 0 ≤ r) (h : energy j t f ≤ r^2) :
    FBall j t f (16*r) := by
  refine ⟨of_square (hf.lower (by gcongr)) hr (le_trans ?_ h), ?_⟩
  · exact le_add_of_nonneg_right (div_nonneg square_nonneg (sq_nonneg _))
  rw [mul_assoc]
  apply of_square hf (mul_nonneg hr (powN_pos _).le)
  rw [mul_pow, ← div_le_iff₀ (pow_pos (powN_pos _) 2)]
  exact le_trans (le_add_of_nonneg_left square_nonneg) h

theorem energy_smul (hj : 0.505 ≤ j) (hf : Gear.Has per (j+t) f) (c : ℝ) :
    energy j t (c • f) = c^2 * energy j t f := by
  unfold energy
  rw [square_smul hf, square_smul (hf.lower (by gcongr))]
  ring

theorem energy_pair (hj : 0.505 ≤ j) (hf : Gear.Has per (j+t) f) (hg : Gear.Has per (j+t) g) :
    energy j t (f+g) + energy j t (f-g) = 2 * (energy j t f + energy j t g) := by
  unfold energy
  rw [add_add_add_comm, ← add_div, square_pair hf hg,
      square_pair (hf.lower (by gcongr)) (hg.lower (by gcongr))]
  ring

end

/-! ## Algebra of minimization -/

section
variable [Cut] [Trial]

abbrev Eligible := Gear.Has (F := Met) per (m+2)
abbrev Input := Gear.Has (F := Met) per m

/-- Both properties propagated through divided differences. -/
structure Match (u : X 4) (f b : Met) : Prop where
  src : Input f
  best : Best u f b

variable {f g b c : Met} {u : X 4}

theorem Eligible.reg (h : Eligible b) : Reg b :=
  h.lower roomy

theorem Eligible.high (h : Eligible b) : Gear.Has per (m+1+1) b :=
  h.lower priced

theorem Eligible.rest (h : Eligible b) (D : Desk) (hu : u ∈ cube) (hf : Input f) :
    Gear.Has per (m+0) (f - L u b) := by
  rw [add_zero]
  exact hf.sub ((D.L_band continuousOn_id (mapsTo_id cube) roomy roomy
    (Band.const h)).has _ hu)

theorem Reg.sub_L (h : Reg b) (k : Reg c) (u : X 4) :
    L u (b-c) = L u b - L u c := by
  rw [eq_sub_iff_add_eq, ← Reg.L_add (h.sub k) k, sub_add_cancel]

theorem Match.eligible (h : Match u f b) : Eligible b := h.best.1

section
variable (D : Desk) (hu : u ∈ cube)
include D hu

theorem loss_smul (hf : Input f) (h : Eligible b) (r : ℝ) :
    loss u (r • f) (r • b) = r^2 * loss u f b := by
  unfold loss
  rw [show L u (r • b) = r • L u b from h.reg.L_smul .., ← smul_sub,
    energy_smul roomy h.high, energy_smul roomy (h.rest D hu hf), mul_add]

theorem loss_pair (hf : Input f) (hg : Input g) (h : Eligible b) (k : Eligible c) :
    loss u (f+g) (b+c) + loss u (f-g) (b-c) = 2 * (loss u f b + loss u g c) := by
  unfold loss
  rw [show L u (b+c) = L u b + L u c from h.reg.L_add k.reg .., h.reg.sub_L k.reg,
    add_sub_add_comm, sub_sub_sub_comm, add_add_add_comm, energy_pair roomy h.high k.high,
    energy_pair roomy (h.rest D hu hf) (k.rest D hu hg)]
  ring

/-- Subtract minimizers using the parallelogram identity: given a competitor `e` for the
source difference, trade it for two competitors for the original sources. -/
theorem Match.sub (h : Match u f b) (k : Match u g c) : Match u (f-g) (b-c) := by
  refine ⟨h.src.sub k.src, h.eligible.sub k.eligible, fun e he => ?_⟩
  have vb := h.eligible.add k.eligible
  have v₁ := (vb.add he).smul (1/2)
  have v₂ := (vb.sub he).smul (1/2)
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (h.best.2 _ v₁) (k.best.2 _ v₂)) (show (0:ℝ) ≤ 2 by norm_num)
  rw [← loss_pair D hu h.src k.src h.eligible k.eligible, ← loss_pair D hu h.src k.src v₁ v₂,
    show (1/2:ℝ) • (b+c+e) + (1/2:ℝ) • (b+c-e) = b+c by module,
    show (1/2:ℝ) • (b+c+e) - (1/2:ℝ) • (b+c-e) = e by module] at hsum
  exact le_of_add_le_add_left hsum

theorem Match.smul (h : Match u f b) {r : ℝ} (hr : r ≠ 0) :
    Match u (r • f) (r • b) := by
  refine ⟨h.src.smul r, h.eligible.smul r, fun e he => ?_⟩
  have v := he.smul r⁻¹
  have hsum := mul_le_mul_of_nonneg_left (h.best.2 _ v) (sq_nonneg r)
  rw [← loss_smul D hu h.src h.eligible, ← loss_smul D hu h.src v,
    smul_inv_smul₀ hr] at hsum
  exact hsum

theorem Eligible.split (hb : Eligible b) (hf : Input f)
    {r : ℝ} (hr : 0 ≤ r) (h : loss u f b ≤ r^2) :
    FBall (m+1) 1 b (16*r) ∧ FBall m 0 (f - L u b) (16*r) :=
  ⟨of_energy roomy hb.high hr
      (le_trans (le_add_of_nonneg_right energy_nonneg) h),
    of_energy roomy (hb.rest D hu hf) hr
      (le_trans (le_add_of_nonneg_left energy_nonneg) h)⟩

theorem Match.unique (h : Match u f b) (k : Match u f c) : b = c := by
  have v := h.sub D hu k
  rw [sub_self] at v
  have le : loss u 0 (b-c) ≤ (0:ℝ)^2 := by
    apply (v.best.2 _ Gear.has_zero).trans
    simpa using (loss_smul D hu h.src h.eligible 0).le
  have bd := (v.eligible.split D hu v.src le_rfl le).1.lo
  rw [mul_zero] at bd
  exact sub_eq_zero.mp (bd.eq_zero per_pos)

end
end

/-! ## Symmetry -/

section
variable [Trial] {b : Met}

def transposed (b : Met) : Met := fun x => (b x).tp

omit [Trial] in
theorem transposed_eq (b : Met) :
    transposed b = (2:ℝ) • (fun x => Tay.sym (b x)) - b := by
  funext x i j
  change b x j i = 2 * ((b x i j + b x j i) / 2) - b x i j
  ring

theorem energy_transposed (j t : ℝ) (b : Met) : energy j t (transposed b) = energy j t b := by
  have h (s) : square s (transposed b) = square s b := by
    rw [square_eq, square_eq]
    exact (Equiv.prodComm _ _).sum_comp (fun i => Gear.norm per s (piece b i) ^ 2)
  simp only [energy, h]

variable [Cut] {u : X 4}

/-- Reflection across the symmetric part = transpose. Commutes with L
since the projection does; therefore preserves loss (for symmetric source). -/
theorem Match.symm (D : Desk) (hu : u ∈ cube) {f : Met}
    (h : Match u f b) (hf : f.Symm) : b.Symm := by
  have k : Eligible (fun x => Tay.sym (b x)) :=
    ⟨(congrArg Tay.sym h.eligible.1).trans Tay.sym_linear.map_zero,
      h.eligible.2.clm ((Tay.sym_linear (R := ℝ)).mk' _).toContinuousLinearMap⟩
  have eq : b = transposed b := by
    refine h.unique D hu ⟨h.src, ?_, fun c hc => le_trans ?_ (h.best.2 _ hc)⟩
    · rw [transposed_eq]
      exact (k.smul _).sub h.eligible
    have ec : L u (transposed b) = transposed (L u b) := by
      rw [transposed_eq, transposed_eq, Reg.sub_L (k.reg.smul _) h.eligible.reg,
        ← symmetrize_L u (h.eligible.lower roomy)]
      exact congrArg (· - L u b) (k.reg.L_smul ..)
    have ef : f - transposed (L u b) = transposed (f - L u b) :=
      congrArg (· - transposed (L u b)) (show f = transposed f from funext fun x => funext fun i =>
        funext fun j => hf x i j)
    unfold loss
    rw [ec, ef, energy_transposed, energy_transposed]
  exact fun x i j => congrArg (fun y : Met => y x i j) eq

end

/-! ## Compact minimization -/

/-- A continuous argmin via compactness, lower semicontinuity,
continuity in the parameter alone and uniqueness. -/
theorem select_min {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    [CompactSpace Y] [Nonempty Y] {f : T × Y → ℝ}
    (hf : LowerSemicontinuous f) (hc : ∀ y, Continuous (fun t => f (t, y)))
    (hu : ∀ t y z, (∀ w, f (t, y) ≤ f (t, w)) → (∀ w, f (t, z) ≤ f (t, w)) → y = z) :
    ∃ g : T → Y, Continuous g ∧ ∀ t y, f (t, g t) ≤ f (t, y) := by
  have h (t) : ∃ y, ∀ w, f (t, y) ≤ f (t, w) := by
    have h : LowerSemicontinuous (fun y => f (t, y)) :=
      hf.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y, -, hy⟩ := (h.lowerSemicontinuousOn _).exists_isMinOn univ_nonempty isCompact_univ
    exact ⟨y, fun w => hy (mem_univ w)⟩
  choose g hg using h
  let A := {p | ∀ w, f p ≤ f (p.1, w)}
  have hA : IsClosed A := by
    unfold A
    rw [ofPred_forall]
    exact isClosed_iInter fun w => hf.isClosed_epigraph.preimage
      (continuous_id.prodMk ((hc w).comp continuous_fst))
  refine ⟨g, continuousOn_univ.mp (cont_via_graph A (fun s hs =>
    isClosedMap_fst_of_compactSpace _ (hA.inter (hs.preimage continuous_snd))) ?_), hg⟩
  exact fun t _ y => ⟨by rintro rfl; exact hg t, fun h => hu t y _ h (hg t)⟩

section
variable [Trial]
variable {T : Type} [TopologicalSpace T] {v : T → Met} {j s : ℝ}

theorem Band.cont_square (h : Band s v univ) : Continuous (fun t => square s (v t)) := by
  simp only [square_eq]
  exact continuous_finsetSum _ fun i _ =>
    (continuousOn_univ.mp (h.entry i.1 i.2).norm).pow 2

omit [Trial] in
theorem lsc_sq {f : T → ℝ} (h : LowerSemicontinuous f) (h₀ : ∀ t, 0 ≤ f t) :
    LowerSemicontinuous (fun t => f t ^ 2) := by
  have c : Continuous (fun x : ℝ => max 0 x ^ 2) := by fun_prop
  simpa only [Function.comp_def, max_eq_right (h₀ _)] using c.comp_lowerSemicontinuous h
    fun x y h => pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _

theorem lsc_square (h : Continuous v) (hs : 3 ≤ s) (hv : ∀ t, Gear.Has per s (v t)) :
    LowerSemicontinuous (fun t => square s (v t)) := by
  simp only [square_eq]
  refine lowerSemicontinuous_sum fun i _ =>
    lsc_sq (lowerSemicontinuous_iff_isClosed_preimage.mpr fun r => ?_)
      (fun t => Gear.norm_nonneg ..)
  have hc : Continuous (fun t => piece (v t) i) := by
    unfold piece
    fun_prop
  convert (Gear.isCompact_bd per_pos (by push_cast; linarith : (↑(4:ℕ):ℝ)/2 < s) r).isClosed.preimage hc using 1
  ext t
  exact ⟨fun ht => (has_piece (hv t) i).bd.mono ht, fun ht => Gear.Bd.le ht⟩

theorem Band.lsc_energy (h : Band 10 v univ)
    (hs : 0.505+s ≤ 10) (hj : 3 ≤ j+s) (hv : ∀ t, Gear.Has per (j+s) (v t)) :
    LowerSemicontinuous (fun t => energy j s (v t)) := by
  apply (h.lower hs).cont_square.lowerSemicontinuous.add
  exact (continuous_id.div_const _).comp_lowerSemicontinuous
    (lsc_square (continuousOn_univ.mp (h.cont priced)) hj hv)
    (fun x y h => div_le_div_of_nonneg_right h (sq_nonneg _))

variable [Cut] {u : T → X 4}

theorem Desk.cont_loss (D : Desk) (hu : Continuous u) (mu : MapsTo u univ cube)
    (h : Band m v univ) {b} (hb : Eligible b) :
    Continuous (fun t => loss (u t) (v t) b) := by
  have he := h.sub (D.L_band hu.continuousOn mu roomy roomy
    (Band.const hb))
  unfold loss energy
  rw [add_zero, add_zero]
  exact continuous_const.add
    ((he.lower roomy).cont_square.add (he.cont_square.div_const _))

theorem Desk.lsc_loss (D : Desk) (hu : Continuous u) (mu : MapsTo u univ cube)
    (h : Band m v univ) {b : T → Met} (hb : Chart (m+2) b univ) :
    LowerSemicontinuous (fun t => loss (u t) (v t) (b t)) := by
  have he (t) : Eligible (b t) := hb.box.has t (mem_univ t)
  have h' : Band (10+2) b univ := hb.band roomy roomy
  have r : Band 10 (fun t => v t - L (u t) (b t)) univ :=
    (h.lower roomy).sub
      (D.L_band hu.continuousOn mu priced roomy h')
  unfold loss
  exact ((h'.lower priced).lsc_energy priced roomy
    (fun t => (he t).high)).add
    (r.lsc_energy priced roomy (fun t =>
      (he t).rest D (mu (mem_univ t)) (h.has t (mem_univ t))))

def pool (r : ℝ) := {b : Met | Gear.Bd per (m+2) b r}

/-- Can take the minimization domain compact and independent of parameter. -/
theorem Desk.coercive [CompactSpace T] (D : Desk) (hu : Continuous u)
    (mu : MapsTo u univ cube) (h : Band m v univ) :
    ∃ r, 0 ∈ pool r ∧ ∀ (t : T) b, Eligible b →
      loss (u t) (v t) b ≤ loss (u t) (v t) 0 → b ∈ pool r := by
  obtain ⟨p, hp⟩ := (isCompact_range (D.cont_loss hu mu h Gear.has_zero)).bddAbove
  refine ⟨16 * Real.sqrt p * powN (m+1-0.505),
    Gear.bd_zero.mono (mul_nonneg (by positivity) (powN_pos _).le), fun t b hb le => ?_⟩
  have pl : p ≤ Real.sqrt p ^ 2 :=
    (le_total p 0).elim (fun h => h.trans (sq_nonneg _)) (fun h => (Real.sq_sqrt h).ge)
  have hi := (hb.split D (mu (mem_univ t)) (h.has _ (mem_univ t)) (Real.sqrt_nonneg p)
    ((le.trans (hp (mem_range_self t))).trans pl)).1.hi
  rw [add_assoc, show (1:ℝ)+1 = 2 by norm_num] at hi
  exact hi

/-- Existence and continuity on any compact parameter space with Band sources. -/
theorem Desk.canonical [CompactSpace T] (D : Desk) (hu : Continuous u)
    (mu : MapsTo u univ cube) (h : Band m v univ) :
    Continuous (fun t => canon (u t) (v t)) ∧ ∀ t, Match (u t) (v t) (canon (u t) (v t)) := by
  obtain ⟨r, h₀, bound⟩ := D.coercive hu mu h
  have : Nonempty (pool r) := ⟨⟨_, h₀⟩⟩
  have : CompactSpace (pool r) := isCompact_iff_compactSpace.mp (Gear.isCompact_bd per_pos roomy r)
  let f (p : T × pool r) := loss (u p.1) (v p.1) p.2
  have hf : LowerSemicontinuous f := D.lsc_loss (hu.comp continuous_fst)
    (fun p _ => mu (mem_univ p.1))
    (h.comp continuous_fst.continuousOn (mapsTo_univ ..))
    ⟨(continuous_subtype_val.comp continuous_snd).continuousOn, r, fun p _ => p.2.property⟩
  have pick {t} {b : pool r} (hb : ∀ c, f (t, b) ≤ f (t, c)) : Match (u t) (v t) b := by
    refine ⟨h.has t (mem_univ _), b.property.1, fun c he => ?_⟩
    rcases le_total (loss (u t) (v t) c) (loss (u t) (v t) 0) with le | le
    · exact hb ⟨_, bound t c he le⟩
    · exact (hb ⟨_, h₀⟩).trans le
  have fc (b) : Continuous (fun t => f (t, b)) := by
    dsimp [f]
    exact D.cont_loss hu mu h b.property.1
  obtain ⟨g, hc, hg⟩ := select_min hf fc (fun t _ _ hb hc =>
    Subtype.ext ((pick hb).unique D (mu (mem_univ t)) (pick hc)))
  have match_g t := pick (hg t)
  have match_c t : Match (u t) (v t) (canon (u t) (v t)) :=
    ⟨(match_g t).src, Classical.epsilon_spec ⟨_, (match_g t).best⟩⟩
  refine ⟨(continuous_subtype_val.comp hc).congr (fun t =>
    (match_g t).unique D (mu (mem_univ t)) (match_c t)), match_c⟩

theorem Desk.lift_match (D : Desk) {s : Book}
    (hs : Chart (m+2) (fun p => flaw s p.1 p.2) Broad) :
    ContinuousOn (fun p => lift s p.1 p.2) Broad ∧
    ∀ u ∈ cube, ∀ x ∈ broad u, Match u (flaw s u x) (lift s u x) := by
  have : CompactSpace Broad := isCompact_iff_compactSpace.mp D.broad_small.compact
  have h : Band m (fun p : Broad => flaw s p.val.1 p.val.2) univ :=
    (hs.band roomy roomy).comp
      continuous_subtype_val.continuousOn fun p _ => p.property
  obtain ⟨hc, hm⟩ := D.canonical continuous_subtype_val.fst
    (fun p _ => p.property.1) h
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr hc,
    fun u hu x hx => hm ⟨(u, x), hu, hx⟩⟩

end

/-! ## Comparing with an arbitrary clearing -/

section
variable [Trial] [Cut] {u : X 4}

/-- Compare to any clearing; this doesn't yet estimate traces. -/
theorem Match.bound (D : Desk) (hu : u ∈ cube)
    {f b : Met} (h : Match u f b) {r} (hc : Clears (bg u) f r) :
    FBall (m+1) 1 b (128*r) ∧ FBall m 0 (f - L u b) (128*r) := by
  obtain ⟨v, hx, he⟩ := hc
  have bv : FBall (m+1) 1 v r := hx.metric
  have el : Eligible v := bv.hi.has.lower priced
  rw [show 128*r = 16*(8*r) by ring]
  apply h.eligible.split D hu h.src (mul_nonneg (by norm_num) he.lo.nonneg)
  apply (h.best.2 _ el).trans
  calc loss u f v
      ≤ 32*r^2 + 32*r^2 := add_le_add (energy_le bv) (energy_le he)
    _ = _ := by ring

theorem run_match (D : Desk) (hu : u ∈ cube) {d : ℝ} (hd : 0 < d)
    {f b : Bool → Met} (h : ∀ k, Match u (f k) (b k))
    (i : Probe) :
    Match u (run d i f) (run d i b) ∧
      run d i f - L u (run d i b) = run d i (fun k => f k - L u (b k)) := by
  cases i
  · exact ⟨h false, rfl⟩
  · exact ⟨h true, rfl⟩
  · have hm := (h true).sub D hu (h false)
    refine ⟨hm.smul D hu (inv_ne_zero hd.ne'), ?_⟩
    rw [run_sub]
    congr 1
    change L u (d⁻¹ • (b true - b false)) = d⁻¹ • (L u (b true) - L u (b false))
    rw [← (h true).eligible.reg.sub_L (h false).eligible.reg]
    exact hm.eligible.reg.L_smul ..

end

/-! ## Promotion and divided differences -/

variable [Cut] [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)}

/-- Recover full `HX` including traces. Upgrade (`Here.upgrade`) only applies
to the *difference* `b-v` with the lift from Clears; we don't have `F m 0` control
at lift cost for `f` itself. -/
theorem promotion (hu : Here u) {f b : ℋ Met} {e : ℝ}
    (h : Ev (Match u f b))
    (hc : OnBudget (Clears (bg u)) f (powN e)) :
    HX (bg u) (m+1) b (powN e) ∧ F m 0 (f - L u b) (powN e) := by
  obtain ⟨r, hr, hc⟩ := hc
  obtain ⟨hb, he⟩ : Ev (FBall (m+1) 1 b (128*r)) ∧ Ev (FBall m 0 (f-L u b) (128*r)) := by
    apply Ev.and_iff.mp
    evt [desk, hu, h, hc] with D hu h hc
    exact h.bound D hu hc
  have hr' : N.g.Dom (128*r) (powN e) := hr.const_mul 128
  have fb := F.of_bd hb hr'
  have fe := F.of_bd he hr'
  refine ⟨?_, fe⟩
  unfold Clears at hc
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp hc
  obtain ⟨hx, ha⟩ := Ev.and_iff.mp hv
  have hv : HX (bg u) (m+1) v (powN e) := ⟨_, hr, hx⟩
  have fa : F m 0 (f-L u v) (powN e) := F.of_bd ha hr
  have hd : HX (bg u) (m+1) (b-v) (powN e) := by
    apply hu.upgrade roomy (fb.sub hv.metric)
    rw [add_sub_cancel_right]
    apply (fa.sub fe).congr
    evt [h, hx]
    have rv : Reg v := hx.reg (roomy : 10 ≤ m+1)
    rw [h.eligible.reg.sub_L rv]
    abel
  exact (hd.add hv roomy).congr (Ev.all (sub_add_cancel _ _))

theorem Tune.lift_match (h : Tune η s u j x) :
    Ev (Match u (flaw s u x) (lift s u x)) := by
  evt [desk, h.flaw_chart, h.here, h.broad] with D hs hu hx
  exact (D.lift_match hs).2 u hu x hx

theorem Duet.promote (h : Duet η s u j d z) (i : Probe) :
    HX (bg u) (m+1) (run d i (fun k => lift s u (z k))) (strict η) ∧
    F m 0 (run d i (fun k => flaw s u (z k) - L u (lift s u (z k)))) (strict η) := by
  let f : ℋ (Bool → Met) := fun k => flaw s u (z k)
  let b : ℋ (Bool → Met) := fun k => lift s u (z k)
  have hm : Ev (Match u (run d i f) (run d i b) ∧
      run d i f - L u (run d i b) = run d i (fun k => f k - L u (b k))) := by
    evt [desk, h.here, h.gap, (h.tune false).lift_match, (h.tune true).lift_match]
      with D hu hd h₀ h₁
    exact run_match D hu hd.1 (Bool.forall_bool.mpr ⟨h₀, h₁⟩) i
  obtain ⟨hm', he⟩ := Ev.and_iff.mp hm
  obtain ⟨hx, hf⟩ := promotion h.here hm' (h.clears i)
  exact ⟨hx, hf.congr he⟩

public theorem Tune.lift_symm (h : Tune η s u j x) :
    Ev ((lift s u x).Symm) := by
  evt [desk, h.here, h.lift_match, h.flaw_symm h.here h.broad] with D hu m he
  exact m.symm D hu he

public theorem Duet.lift_bound (h : Duet η s u j d z) (i : Probe) :
    HX (bg u) (m+1) (run d i (fun k => lift s u (z k))) (strict η) := (h.promote i).1

public theorem Duet.lift_error (h : Duet η s u j d z) (i : Probe) :
    F m 0 (run d i (fun k => flaw s u (z k) - L u (lift s u (z k)))) (strict η) := (h.promote i).2

public theorem Ready.lift_cont (hs : Ready η s) :
    Ev (ContinuousOn (fun v => lift s v.1 v.2) Broad) := by
  evt [desk, hs.flaw_chart] with D h
  exact (D.lift_match h).1

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
