module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Beta
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI
import OAI.NumberTheory.HeckeWeil.AR.Shift

/-!
# Length of β in usable widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent OAI.NumberTheory.RankCircuits Filter Topology
open Witt hiding len shift


private lemma by_small {P : ℝ → Prop}
    (addP : ∀ s t, 0 ≤ s → 0 ≤ t → P s → P t → P (s+t))
    (start : ∀ᶠ t in 𝓝 0, 0 ≤ t → P t) {t : ℝ} (ht : 0 ≤ t) : P t := by
  have hd : Tendsto (fun n : ℕ => t / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (hd.eventually start)).exists
  have claim (m : ℕ) : P (m * (t / n)) := by
    induction m with
    | zero => simpa using start.self_of_nhds le_rfl
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact addP _ _ (by positivity) (by positivity) ih (h (by positivity))
  simpa [mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn.ne')] using claim n


/-- Close a finite family in model positive lattice preserving bounding condition. -/
private lemma common_upper {L : Type*} [PosLat L] [PosLat.Laws L] {P : L → Prop}
    (hbot : P ⊥) (hsup : ∀ x y, P x → P y → P (x ⊔ y))
    {ι : Type} [Finite ι] (f : ι → L) (hf : ∀ i, P (f i)) :
    ∃ x, P x ∧ ∀ i, f i ≤ x := by
  classical
  have key (s : Finset ι) : ∃ x, P x ∧ ∀ i ∈ s, f i ≤ x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, hbot, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x, hx, hb⟩ := ih
      refine ⟨f i ⊔ x, hsup _ _ (hf _) hx, fun j hj => ?_⟩
      have h := (PosLat.Laws.sup_le_iff (f i) x _).mp le_rfl
      rcases Finset.mem_insert.mp hj with rfl | h'
      · exact h.1
      · exact (hb j h').trans h.2
  let := Fintype.ofFinite ι
  simpa using key .univ


namespace Model

variable {p : Nat.Primes} {M : WeightPlan} [MapAPI]
variable {G : Geo M.scale} [GroupLaw G] [EA G] (m : Model p G)
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
variable (d : Dim M) (N : Modulus) [BoxAPI]

/-- Lower bound on length of a joint observation, at one duration. -/
private def Lower {ι : Type} (σ : ι → FinEmb F p) (I : ι → Band)
    (h r t : ℝ) : Prop :=
  ∀ z, 0 ≤ z → (∀ i, m.beta (σ i) d N ((I i).box h) t ≤ z) → t * (r * h) ≤ len z

variable {m d N}

private lemma lower_add {ι : Type} {σ : ι → FinEmb F p} {I : ι → Band}
    {h r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : m.Lower d N σ I h r s) (ht' : m.Lower d N σ I h r t) :
    m.Lower d N σ I h r (s+t) := by
  intro z hz hb
  have h₀ : (0 : Em G (label F d N)) ≤ anchor s := by
    rw [← anchor_zero]
    exact shift_le_shift le_rfl hs
  have h₁ := hs' (z ⊓ anchor s) (le_inf hz h₀) (fun i => le_inf
    ((m.beta_mono _ _ _ le_rfl hs (le_add_of_nonneg_right ht)).trans (hb i))
    (m.beta_le _ _ _ _ hs))
  have shift_back (x y : Em G (label F d N)) (hy : AR.shift x s ≤ y) :
      x ≤ AR.shift y (-s) := by simpa using shift_mono (-s) hy
  have h₂ : t * (r * h) ≤ len (AR.shift (z ⊔ anchor s) (-s)) := by
    refine ht' _ (shift_back _ _ le_sup_right) (fun i => shift_back _ _ ?_)
    rw [← m.beta_suffix _ _ _ _ hs ht]
    exact sup_le_sup_right (hb i) _
  rw [len_shift] at h₂
  have h₃ := len_val z (anchor s)
  rw [len_anchor] at h₃
  linarith


variable [DigitAPI] (m d N)

private lemma lower_wide {ι : Type} [Finite ι] (σ : ι → FinEmb F p) (I : ι → Band)
    {h r : ℝ} (hh : 0 ≤ h) (hw : h * lg p < N.width)
    (hmodel : ∀ (b t : ℝ), 0 ≤ t → (∀ i, Precise p b ((I i).box h) t) →
      ∀ x, (∀ i, box (σ i) d b ((I i).box h) t ≤ x) → t * (r * h) ≤ PosLat.len x)
    (t : ℝ) (ht : 0 ≤ t) : m.Lower d N σ I h r t := by
  refine by_small (fun _ _ => lower_add) ?_ ht
  have small : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i, Precise p N.width ((I i).box h) u := by
    refine eventually_all.mpr fun i => ?_
    unfold Precise
    rw [(I i).h_box_of_nonneg hh]
    exact ((continuousAt_const.add (continuousAt_id.div_const _)).eventually
      (gt_mem_nhds (by simpa using hw)))
  filter_upwards [small] with u hp
  intro hu z hz hb
  have onto : Onto (digit F d N p N.width) :=
    onto_eval_id (width_radix p N.width_nonneg).le
  let D := tapeDigit p F d N.width
  let g (x : D.Pos) := Ent.pull 0 (digit F d N p N.width) (m.send x)
  have g_bot : g ⊥ ≤ z := by
    unfold g; rw [m.bot D, ← anchor_zero, onto.quasi.pull_anchor, anchor_zero]
    exact hz
  have g_sup (x y : D.Pos) (hx : g x ≤ z) (hy : g y ≤ z) : g (x ⊔ y) ≤ z := by
    unfold g; rw [m.sup, onto.quasi.pull_sup]
    exact sup_le hx hy
  have hgen i : g (box (σ i) d N.width ((I i).box h) u) ≤ z :=
    (m.beta_eq _ _ _ hu (hp i)).ge.trans (hb i)
  obtain ⟨x,hx,hxi⟩ := common_upper (P := fun x => g x ≤ z) g_bot g_sup _ hgen
  refine (hmodel _ u hu hp x hxi).trans (le_trans ?_ (len_mono hx))
  exact ((onto.len_inflate_zero (m.nonneg x)).trans (m.len_send x)).ge


private lemma lower {ι : Type} [Finite ι] (σ : ι → FinEmb F p) (I : ι → Band)
    (r : ℝ)
    (hmodel : ∀ (h : ℝ), 0 ≤ h → ∀ (b t : ℝ), 0 ≤ t →
      (∀ i, Precise p b ((I i).box h) t) →
      ∀ x, (∀ i, box (σ i) d b ((I i).box h) t ≤ x) → t * (r * h) ≤ PosLat.len x)
    {h : ℝ} (hh : 0 ≤ h) (hw : h * lg p ≤ N.width)
    {t : ℝ} (ht : 0 ≤ t) : m.Lower d N σ I h r t := by
  intro z hz hb
  rcases hh.eq_or_lt with rfl | hh'
  · simpa using len_mono hz
  have hc : Tendsto (fun x => t * (r*x)) (𝓝[<] h) (𝓝 (t * (r*h))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul r |>.const_mul t
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT hh'] with y hy
  have hw' : y * lg p < N.width :=
    (mul_lt_mul_of_pos_right hy.2 (lg_pos p)).trans_le hw
  refine m.lower_wide d N σ I hy.1.le hw' (hmodel y hy.1.le) t ht z hz ?_
  intro i
  have hle : (I i).box y ≤ (I i).box h :=
    ⟨le_refl (I i), max_le_max_right _ hy.2.le⟩
  exact (m.beta_mono _ _ _ hle ht le_rfl).trans (hb i)


variable {d N}

/-- Full expected length of one box when width ≥ h log p. -/
lemma len_beta (σ : FinEmb F p) (d : Dim M) {B : Box} (hw : B.h * lg p ≤ N.width)
    {t : ℝ} (ht : 0 ≤ t) :
    len (m.beta σ d N B t) = t * (d.ratio * B.mass) := by
  refine le_antisymm (m.len_beta_le σ d N B ht) ?_
  rw [Box.mass, mul_comm B.h, ← mul_assoc d.ratio]
  refine m.lower d N (fun _ : Unit => σ) (fun _ => B.band) (d.ratio * B.ell)
    ?_ B.h_nonneg hw ht _ (m.beta_nonneg ..) (by simp)
  intro h hh b u hu hp x hx
  refine le_trans ?_ (PosLat.len_mono (hx ()))
  rw [BoxAPI.len_box σ d hu (hp ()), Box.mass, Band.h_box_of_nonneg _ hh, Band.band_box]
  exact le_of_eq (by ring)


/-- Joint length lower bound for period partitions. -/
lemma len_beta_period (hu : Unram F p) (v : FinEmb F p)
    {a h : ℝ} (hh : 0 ≤ h) (hw : h * lg p ≤ N.width)
    {ι : Type} [Finite ι] {f : ι → Band} (hf : Band.Partition a (a + lg p) f)
    {t : ℝ} (ht : 0 ≤ t)
    {z : Em G (label F d N)} (hz : 0 ≤ z)
    (hb : ∀ (g : Gal(F/ℚ)) i, m.beta (v.comp g.toAlgHom.toRingHom) d N ((f i).box h) t ≤ z) :
    t * (d.ratio * Module.finrank ℚ F * (h * lg p)) ≤ len z := by
  rw [mul_comm h, ← mul_assoc (d.ratio * _)]
  refine m.lower d N (fun i : Gal(F/ℚ) × ι => v.comp i.1.toAlgHom.toRingHom)
    (fun i => f i.2) _ ?_ hh hw ht z hz (fun i => hb i.1 i.2)
  intro h' hh' b u hu' hp x hx
  rw [mul_assoc (d.ratio * _), mul_comm (lg p)]
  exact BoxAPI.len_period hu v hh' hf hu' (fun i => hp (1,i)) (fun g i => hx (g,i))

end Model
end OAI.NumberTheory.BSD.RADCOM.Tape
