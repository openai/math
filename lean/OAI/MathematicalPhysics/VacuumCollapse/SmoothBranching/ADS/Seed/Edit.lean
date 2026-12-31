module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIEdit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Overlay.Solve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Edit argument

First part: perturbative step; second: editing up to peel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Edit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

/-!
# Perturbative edit step

The first part implements a common insertion. Starting with an exact solution
(`Base`), add a small, possibly high-frequency perturbation; then
**repair** so that the result solves inside the gate. The new solution
tracks the old one quantitatively. This factors out the cost, regularity
and continuity aspects of editing; to instantiate each time we will
prepare the perturbation, verify geometry, and check matching at
the gate and on a portion of the bottom.
-/

section
open SmoothBranching.Extensions
open scoped PolyFamily

open _root_.Set _root_.Filter Ultra CEFE Overlay
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
section Scales

variable [Request] [Design]

section
variable [Moment]

lemma pow_pos (p : ℝ) : 0 < h ^ p := Real.rpow_pos_of_pos h_pos p
lemma h_lt : h < 1 := h_lt_d.trans d_lt_one
lemma nick_pos : 0 < nick := pow_pos _
lemma nick_lt : nick < 1 :=
  Real.rpow_lt_one h_pos.le h_lt (by unfold peelPower; norm_num)
lemma freq_ge : 1 ≤ nick⁻¹ := by rw [one_le_inv₀ nick_pos]; exact nick_lt.le

end

variable [Scene]

lemma inv_huge : Huge 0 h⁻¹ := by
  have hh : h ≺ 1 := (Bound.of_le (.of_forall h_pos.le)
    (.of_forall h_lt_d.le)).trans_strict d_small
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  have hp : 0 < max a 1 := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [ha, hh.lt_mul (inv_pos.mpr hp)] with _ e g
  rw [abs_one, abs_of_pos h_pos, mul_one] at g
  rw [e]
  exact (le_max_left ..).trans_lt ((lt_inv_comm₀ hp h_pos).mpr g)

variable {p q : ℝ}

lemma win (hl : p < q) : h ^ q ≺[loss] h ^ p := by
  have g := (inv_huge.rpow_lt_rpow (.const (-q)) (.const (-p))).mpr
    (.of_forall (neg_lt_neg hl))
  have e [UIdx] (t : ℝ) : h⁻¹ ^ (-t) = h ^ t := by
    rw [Real.inv_rpow h_pos.le, Real.rpow_neg h_pos.le, inv_inv]
  simpa only [e] using g

lemma win_zero (hp : 0 < p) : h ^ p ≺[loss] 1 :=
  by simpa only [Real.rpow_zero] using win hp

lemma freq_bound : 1 ≲ nick⁻¹ :=
  .of_le (.of_forall zero_le_one) (.of_forall freq_ge)
lemma budget_eq (hp : 0 < p) : Budget.subpow 0 (h ^ p)⁻¹ = loss := by
  have e [UIdx] := Real.inv_rpow h_pos.le p
  simpa only [e] using (inv_huge.scale_eq_rpow (.const p) (.of_forall hp)).2.2

lemma win_jet {n : ℕ} (hl : p < q - peelPower * n) :
    h ^ q * nick⁻¹ ^ n ≺[loss] h ^ p := by
  have e [UIdx] : h ^ (q - peelPower * n) = h ^ q * nick⁻¹ ^ n := by
    rw [Real.rpow_sub h_pos, Real.rpow_mul h_pos.le, Real.rpow_natCast,
      inv_pow, div_eq_mul_inv, nick]
  simpa only [e] using win hl

end Scales

section Small

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : Hy (E → F)} {x : Hy E} {n : ℕ}

def SmallJet (n : ℕ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  ∃ s : Hy ℝ, s ≺ 1 ∧ JetAt .base n s f x

lemma SmallJet.norm (hf : SmallJet n f x) : jnorm n f x ≺ 1 := by
  obtain ⟨_, hs, j⟩ := hf
  exact (Budget.bound_base.mp j.bound).trans_strict hs

lemma SmallJet.add (hf : SmallJet n f x) (hg : SmallJet n g x) :
    SmallJet n (f + g) x := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨t, ht, hg⟩ := hg
  rcases bound_total s t with h | h
  · exact ⟨t, ht, (hf.mono (Budget.bound_base.mpr h)).add hg⟩
  · exact ⟨s, hs, hf.add (hg.mono (Budget.bound_base.mpr h))⟩

lemma SmallJet.congr (hf : SmallJet n f x) (he : Ev (g =ᶠ[𝓝 x] f)) :
    SmallJet n g x := by
  obtain ⟨s, hs, hf⟩ := hf
  exact ⟨s, hs, hf.congr he⟩

end Small

section Rates

variable [Request] [Design] [Scene] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Cost (p : ℝ) (f : Hy (V 4 → F)) (x : Hy (V 4)) : Prop :=
  TiltAt loss (h ^ p) (fun _ => nick⁻¹) f x

variable {f g : Hy (V 4 → F)} {x : Hy (V 4)} {p q : ℝ}

lemma Cost.down (hf : Cost q f x) (hl : p < q) : Cost p f x :=
  TiltAt.mono hf (win hl).bound

lemma Cost.add (hf : Cost p f x) (hg : Cost p g x) : Cost p (f + g) x :=
  TiltAt.add hf hg

lemma Cost.congr (hf : Cost p f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Cost p g x :=
  TiltAt.congr hf he

lemma Cost.jet (hf : Cost q f x) {n : ℕ} (hl : p < q - peelPower * n) :
    JetAt .base n (h ^ p) f x := by
  have j := TiltAt.jet hf (fun _ => .refl _) (loss.of_bound freq_bound) n
  have sm : jnorm n f x ≺[loss] h ^ p := fun g => win_jet hl (g.trans j.bound)
  exact ⟨j.cd, Budget.bound_base.mpr sm.strict.bound⟩

lemma Cost.low (hf : Cost q f x) (hq : 0.06 ≤ q) :
    SteadyAt 5001 nick⁻¹ f x ∧ SmallJet 100 f x := by
  have e : (h ^ q * nick⁻¹ ^ 5001) ≺[loss] 1 := by
    simpa only [Real.rpow_zero] using win_jet (n := 5001)
      (show 0 < q - peelPower * (5001 : ℕ) by unfold peelPower; linarith only [hq])
  exact ⟨.of_small hf e freq_bound, _,
    (win_zero (by norm_num : (0 : ℝ) < 0.01)).strict,
    hf.jet (by unfold peelPower; linarith only [hq])⟩

end Rates

section Residual

abbrev Field := V 4 → Raw

abbrev Bundle := Raw × Frm Tcr × Frm (Frm TAlg) × Frm (Two LorAlg)

def pack (u : Field) (x : V 4) : Bundle :=
  (u x, parts (Raw.I ∘ u) x, parts (Raw.A ∘ u) x, parts (Raw.r ∘ u) x)

def observe (z : Bundle) : ℝ × Res :=
  (z.1.I.dot z.1.I, unsplit z.1 z.2.1 (d₁ z.2.2.1) (d₂ z.2.2.2) 0)

lemma cd_observe : ContDiff ℝ ∞ observe := by poly_fam

section

variable {x : V 4}

lemma parts_sub {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : V 4 → G} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    parts f x - parts g x = parts (f - g) x :=
  funext fun _ => (pd_sub hf hg).symm

lemma pack_sub {f g : Field} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pack f x - pack g x = pack (f - g) x :=
  Prod.ext rfl (Prod.ext (parts_sub hf.fst hg.fst)
    (Prod.ext (parts_sub hf.snd.fst hg.snd.fst) (parts_sub hf.snd.snd hg.snd.snd)))

end

variable {x : Hy (V 4)} {f g : Hy Field} {s : Hy ℝ} {n : ℕ}

lemma jet_parts {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Hy (V 4 → G)}
    (hg : JetAt .base (n + 1) s f x) : JetAt .base n s (parts f) x :=
  .pi fun i => hg.pd i

lemma jet_pack (hg : JetAt .base (n + 1) s g x) : JetAt .base n s (pack g) x :=
  (hg.of_le (.of_forall (Nat.le_succ _))).prodMk
    ((jet_parts hg.fst).prodMk ((jet_parts hg.snd.fst).prodMk (jet_parts hg.snd.snd)))

lemma jet_compare {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f g : Hy (V 4 → E)} {W : E → G}
    (hw : ContDiff ℝ ∞ W) (hs : s ≺ 1)
    (hg : JetAt .base n 1 g x) (he : JetAt .base n s (f - g) x) :
    JetAt .base n s (W ∘ f - W ∘ g) x := by
  obtain ⟨_, hc⟩ := bound_one_iff.mp (Budget.bound_base.mp hg.val)
  obtain ⟨_, h⟩ := exists_near_of_norm_le (hc.mono fun h => (abs_le.mp h).2)
  exact Setup.compare hs he hg h hw.contDiffAt
lemma residual (hs : s ≺ 1) {κ : Hy ℝ} (hk : κ ≲ s)
    (hg : JetAt .base (n + 1) 1 g x) (he : JetAt .base (n + 1) s (f - g) x)
    (ht : Ev (∀ᶠ y in 𝓝 x, TrueAt 0 g y)) :
    JetAt .base n s (mismatch κ f) x := by
  have pk : JetAt .base n s (pack f - pack g) x := by
    apply (jet_pack he).congr
    filter_upwards [(Setup.lift_jet hs he hg).cd, hg.cd] with _ a b
    filter_upwards [a.eventually (by simp), b.eventually (by simp)] with _ a b
    exact pack_sub (a.differentiableAt (by simp)) (b.differentiableAt (by simp))
  have j := jet_compare cd_observe hs (jet_pack hg) pk
  have k : JetAt .base n s (fun _ => κ) x :=
    .const (Budget.bound_base.mpr hk.abs)
  refine (((j.fst.sub k).prodMk j.snd)).congr ?_
  filter_upwards [ht] with _ t
  filter_upwards [t] with y hy
  exact Prod.ext
    (show _ = _ - (g y).I.dot (g y).I - _ by rw [hy.exact.normEq, sub_zero]; rfl)
    (show _ = _ - unsplitAt g y 0 by rw [hy.exact.eqn, sub_zero]; rfl)

end Residual

def spaceMap : Raw →L[ℝ] RawSp :=
  (IsLinearMap.mk' Raw.spatial (by poly_fam)).toContinuousLinearMap

lemma slice_cd : ContDiff ℝ ∞ (tx 0 : V 3 → V 4) :=
  contDiff_const.tx contDiff_id

lemma small_cut [SlabAPI] {f g : Hy Field} {y : Hy (V 3)} {n : ℕ}
    (hx : Ev (tx 0 y ∈ slab)) (hf : SmallJet n (f - g) (tx 0 y)) :
    SmallJet n (cutSp f 0 - cutSp g 0) y := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨x, -, h⟩ := SlabAPI.compact_slab.exists_near hx
  have ny : Near (𝓝 (sp x)) y := by
    simpa only [sp_tx] using h.map_nhds
      (show ContDiff ℝ ∞ (sp : V 4 → _) from contDiff_sp).continuous.continuousAt
  have j := ((AllJetAt.of_near slice_cd.contDiffAt ny) n).comp_left hf (.const _)
  exact ⟨s, hs, (j.map spaceMap).congr
    (.of_forall (.of_forall (fun _ => (map_sub spaceMap ..).symm)))⟩

lemma robust [SlabAPI] {f : Hy Field} {x : Hy (V 4)} {n : ℕ} {W : Field} (hw : Bolt W)
    (hx : Ev (x ∈ slab)) (hf : SmallJet n (f - W) x) :
    ∃ m, Thread m 0 ∧ Near (𝓝 m) (f x).cof := by
  obtain ⟨y, hy, h⟩ := SlabAPI.compact_slab.exists_near hx
  obtain ⟨s, hs, hf⟩ := hf
  have ht := hw.solves.self_of_nhdsSet _ hy
  have cd : ContDiff ℝ ∞ Raw.cof := by poly_fam
  exact ⟨_, ht.thread,
    (Setup.lift_near (x := f x) hs hf.val (h.map_nhds ht.cd.continuousAt)).map_nhds
      cd.continuous.continuousAt⟩

section Step

variable {P : Type} [TopologicalSpace P]

def Solves (κ : ℝ) (f : P → Field) (s : Set (V 4)) : Prop :=
  ∀ᶠ x in 𝓝ˢ s, ∀ p, TrueAt κ (f p) x

def guide (f : P → Field) (δ : Field) (p : P) : Field := f p + δ

/-- Exact conditions at the gate and bottom. -/
structure Match (D : Deck) (B : Basin) (r κ : ℝ) (z : P → Field) : Prop where
  adm : B.Admissible
  gate : Solves κ z (B.gate D)
  spacelike : ∀ x ∈ B.gate D, ∀ p, D.Spacelike B.k x (z p x).metric
  disk : ∀ y : V 3, rad y ≤ r → B.level < D.gate B.k (tx 0 y)
  bottom : ∀ y : V 3, tx 0 y ∈ B.inside D → r < rad y →
    ∀ p, ExactSp (cutSp (z p) 0) κ y 0

/-- Exact output. -/
structure Repaired (D : Deck) (B : Basin) (r κ : ℝ) (z u : P → Field) : Prop where
  runs : Runs u B.cyl
  solves : Solves κ u (B.inside D)
  agrees : ∀ᶠ x in 𝓝ˢ (B.outside D), ∀ p, u p x = z p x
  bottom : ∀ᶠ y in 𝓝ˢ foot, r ≤ rad y → ∀ p, cutSp (u p) 0 y = cutSp (z p) 0 y

variable {D : Deck} {r : ℝ}

/-- In particular, solve anywhere where on the exterior
the guide already solves. -/
lemma Repaired.through {B : Basin} {κ : ℝ} {z u : P → Field} {s : Set (V 4)}
    (h : Repaired D B r κ z u) (hs : s ⊆ B.cyl)
    (ht : Solves κ z (B.outside D ∩ s)) :
    Solves κ u s := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases le_total B.level (D.gate B.k x) with k | k
  · exact Eventually.filter_mono (nhds_le_nhdsSet (show x ∈ B.inside D from ⟨hs hx, k⟩)) h.solves
  · have hx' : x ∈ B.outside D := ⟨hs hx, k⟩
    filter_upwards [
      h.agrees.eventually_nhdsSet.filter_mono (nhds_le_nhdsSet hx'),
      Eventually.filter_mono
        (nhds_le_nhdsSet (show x ∈ B.outside D ∩ s from ⟨hx', hx⟩)) ht] with _ e t
    exact fun p => (t p).congr (e.mono fun _ e => e p)

variable [Request] [Design] [Scene]

/-- Loop invariant after global edits. -/
structure Base (W : Field) (f : Hy (P → Field)) : Prop where
  runs : Ev (Runs f slab)
  solves : Ev (Solves 0 f slab)
  steady (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ slab) →
    SteadyAt 5001 nick⁻¹ (f p) x
  close (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ slab) →
    SmallJet 100 (f p - W) x

structure Change (B : Hy Basin) (a : ℝ) (δ : Hy Field) : Prop where
  cd : Ev (∀ᶠ x in 𝓝ˢ B.cyl, ContDiffAt ℝ ∞ δ x)
  cost (x : Hy (V 4)) : Ev (x ∈ B.cyl) → Cost a δ x

/-- Output of an edit. The repair and change together are small. -/
structure Update (D : Deck) (B : Hy Basin) (r : ℝ) (κ : Hy ℝ) (δ : Hy Field)
    (b : ℝ) (f u : Hy (P → Field)) : Prop where
  repaired : Ev (Repaired D B r κ (guide f δ) u)
  rate (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ B.cyl) →
    Cost b (u p - f p) x

variable {W : Field} {f u : Hy (P → Field)} {δ : Hy Field}
  {B : Hy Basin} {a b : ℝ}

lemma of_scout [SlabAPI] {pat : Pattern} (hw : Bolt pat.W)
    (hf : Scout D pat f) : Base pat.W f := by
  have std (x : Hy (V 4)) (hx : Ev (x ∈ slab)) : AllJetAt .base 1 pat.W x :=
    .of_compact SlabAPI.compact_slab (fun _ hy => (hw.solves.self_of_nhdsSet _ hy).cd) hx
  have sm (p : Hy P) (x : Hy (V 4)) (hx : Ev (x ∈ slab)) (n : ℕ) :
      SmallJet n (f p - pat.W) x := by
    refine ⟨_, hf.close p x n hx, ?_, .refl _⟩
    filter_upwards [hx, hf.solves] with _ h e
    exact ((e.self_of_nhdsSet _ h p).cd.sub (hw.solves.self_of_nhdsSet _ h).cd).of_le
      (by exact WithTop.coe_le_coe.mpr le_top)

  refine ⟨hf.runs, hf.solves, ?_, fun p x hx => sm p x hx _⟩
  intro p x hx
  refine .of_all (fun n => ?_) freq_bound
  obtain ⟨_, hm, hj⟩ := sm p x hx n
  exact Setup.lift_jet hm hj (std x hx n)

lemma Update.base (hg : Update D B r 0 δ b f u) (hf : Base W f) (hb : 0.06 ≤ b)
    (full : Ev (slab ⊆ B.cyl))
    (ext : Ev (Solves 0 (guide f δ) (B.outside D))) : Base W u where
  runs := by filter_upwards [hg.repaired, full] with _ g t using g.runs.mono t
  solves := by
    filter_upwards [hg.repaired, full, ext] with _ g t e
    exact g.through t (Eventually.filter_mono (nhdsSet_mono inter_subset_left) e)
  steady p x hx := by
    have hx' : Ev (x ∈ B.cyl) := by filter_upwards [hx, full] with _ h t using t h
    refine (((hg.rate p x hx').low hb).1.add (hf.steady p x hx)).congr ?_
    exact .of_forall (.of_forall fun _ => (sub_add_cancel ..).symm)
  close p x hx := by
    have hx' : Ev (x ∈ B.cyl) := by filter_upwards [hx, full] with _ h t using t h
    refine (((hg.rate p x hx').low hb).2.add (hf.close p x hx)).congr ?_
    exact .of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm)
variable [CompactSpace P] [FirstCountableTopology P] [Nonempty P]
  [SlabAPI] [OverlayAPI] [FillAPI]

theorem insert {κ : Hy ℝ}
    (hd : D.Good) (hw : Bolt W) (hf : Base W f)
    (hc : Change B a δ)
    (hr : r ∈ Icc 0.1 0.2)
    (hm : Ev (Match D B r κ (guide f δ)))
    (hb : 0.06 ≤ b) (hl : b < a - peelPower * (5001 : ℕ)) (hk : κ ≲ h ^ b) :
    ∃ u, Update D B r κ δ b f u := by
  have bp : 0 < b := (by norm_num : (0 : ℝ) < 0.06).trans_le hb
  have ba : b < a :=
    hl.trans_le (sub_le_self _ (by unfold peelPower; positivity))
  have small : h ^ b ≺ 1 := (win_zero bp).strict
  have close (p : Hy P) (x : Hy (V 4)) (hx : Ev (x ∈ B.cyl)) :
      SmallJet 100 (guide f δ p - W) x := by
    refine (((hc.cost x hx).low (hb.trans ba.le)).2.add
      (hf.close p x (hx.mono fun v => v.1))).congr ?_
    exact .of_forall (.of_forall fun _ => (add_sub_right_comm ..).trans (add_comm ..))
  have ink : Ink D B (h ^ b) nick⁻¹ κ (guide f δ) := by
    refine ⟨hd, .of_forall (pow_pos _), small, .of_forall freq_ge, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hf.runs, hc.cd, hm] with _ g t v
      exact ⟨v.adm, (g.mono fun _ h => h.1).add (runs_const t), v.gate, v.spacelike⟩
    · exact fun p x hx => robust hw (hx.mono fun v => v.1) (close p x hx)
    · exact fun p x hx => ((hf.steady p x (hx.mono fun v => v.1)).add
        ((hc.cost x hx).low (hb.trans ba.le)).1).of_le (by decide)
    · intro p x hx
      have hx' := hx.mono fun v => v.1.1
      refine residual small hk (hf.steady p x hx').low ?_ ?_
      · refine ((hc.cost x (hx.mono fun v => v.1)).jet hl).congr ?_
        exact .of_forall (.of_forall fun _ => add_sub_cancel_left ..)
      · filter_upwards [hx', hf.solves] with _ h e
        exact (Eventually.filter_mono (nhds_le_nhdsSet h) e).mono fun _ hy => hy p
  have plug : Patchable D B (h ^ b) κ (guide f δ) r W := by
    refine ⟨hk, hr, hm.mono fun v => v.disk, hm.mono fun v => v.bottom, ?_⟩
    intro p y hy
    have hx : Ev (tx 0 y ∈ B.cyl) := by
      filter_upwards [hy, hm] with _ h v
      simp only [Basin.cyl, slab, R, tx_zero, sp_tx, mem_ofPred_eq]
      exact ⟨⟨by norm_num, h⟩, le_trans (by norm_num) v.adm.top.1⟩
    exact (small_cut (hx.mono fun v => v.1) (close p _ hx)).norm
  obtain ⟨v, hv, e⟩ := FillAPI.patch hw ink plug
  obtain ⟨u, hu⟩ := OverlayAPI.solve ink hv
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [hu.result, e] with _ g k
    refine ⟨g.runs, g.solves, g.agrees, ?_⟩
    filter_upwards [g.bottom, k] with _ i j
    exact fun h p => (i p).trans (j h p)
  · intro p x hx
    have c := hu.close p x hx
    rw [budget_eq bp] at c
    refine Cost.congr (Cost.add c ((hc.cost x hx).down ba)) ?_
    exact .of_forall (.of_forall fun _ => by
      simp only [Pi.sub_apply, guide, Pi.add_apply, ← sub_sub, sub_add_cancel])

end Step

/-! ## Perturbation from a cutoff -/

def stripe (D : Deck) (l : ℝ) (χ : ℝ → ℝ) (g : Field) (x : V 4) : Raw :=
  χ (D.phase x / l) • g x

variable {D : Deck}

lemma stripe_zero {l χ g x} (h : ∀ᶠ y in 𝓝 x, χ (D.phase y / l) = 0) :
    stripe D l χ g =ᶠ[𝓝 x] 0 :=
  h.mono fun _ he => by rw [stripe, he, zero_smul]; rfl

lemma region_early [SlabAPI] (hg : D.Geometry) : IsCompact D.early :=
  SlabAPI.compact_slab.inter_right (isClosed_le hg.continuous_phase continuous_const)

lemma positive (hg : D.Geometry) {x} (hx : x ∈ D.early) : 0 < R x :=
  lt_trans (by norm_num) (hg.early hx).radius

lemma cont_R : Continuous R :=
  continuous_rad.comp (contDiff_sp (m := (∞))).continuous

lemma stripe_cd {l χ g x} (hg : D.Geometry) (hc : ContDiff ℝ ∞ χ) (hx : 0 < R x)
    (h : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (stripe D l χ g) x :=
  (hc.contDiffAt.comp x ((hg.cd_phase hx).div_const l)).smul h
section

variable [Request] [Design] [Scene]

lemma freq_nz : Ev (∀ _ : Fin 4, nick⁻¹ ≠ 0) :=
  .of_forall (fun _ => inv_ne_zero nick_pos.ne')

lemma stripe_tilt [SlabAPI] {l : Hy ℝ} {x : Hy (V 4)} {χ : ℝ → ℝ}
    (hg : D.Geometry) (hc : ContDiff ℝ ∞ χ) (hl : l⁻¹ ≲ nick⁻¹)
    (hx : Ev (x ∈ D.early)) (hp : D.phase x / l ≲ 1) :
    TiltAt loss 1 (fun _ => nick⁻¹) (fun y => χ (D.phase y / l)) x := by
  have j : AllJetAt loss 1 D.phase x :=
    .of_compact (region_early hg) (fun _ h => hg.cd_phase (positive hg h)) hx
  have t : AllJetAt loss nick⁻¹ (fun y => D.phase y / l) x := by
    simpa only [mul_one, smul_eq_mul, ← div_eq_inv_mul] using j.const_smul (loss.of_bound hl)
  obtain ⟨_, k⟩ := bound_one_iff.mp hp
  simp only [← Real.norm_eq_abs] at k
  obtain ⟨_, n⟩ := exists_near_of_norm_le k
  refine TiltAt.post_smooth ?_ hc.contDiffAt n
  refine .of_pd freq_nz (fun k => (t k).cd) (loss.of_bound hp.abs) ?_
  exact fun i => by
    simp only [one_mul]
    exact .of_all (t.pd i) (fun _ => loss.of_bound freq_bound)
lemma change_stripe [SlabAPI] {B : Hy Basin} {a : ℝ} {l : Hy ℝ} {χ : ℝ → ℝ}
    {s : Hy (Set (V 4))} {g : Hy Field}
    (hg : D.Geometry) (hc : ContDiff ℝ ∞ χ) (hl : l⁻¹ ≲ nick⁻¹)
    (early : Ev (s ⊆ D.early)) (hp : ∀ x : Hy (V 4), Ev (x ∈ s) → D.phase x / l ≲ 1)
    (van : Ev (∀ x ∈ B.cyl, x ∉ s → ∀ᶠ y in 𝓝 x, χ (D.phase y / l) = 0))
    (cd : Ev (∀ᶠ x in 𝓝ˢ s, ContDiffAt ℝ ∞ g x))
    (cost : ∀ x : Hy (V 4), Ev (x ∈ s) → Cost a g x) :
    Change B a (stripe D l χ g) where
  cd := by
    filter_upwards [early, van, cd] with _ h v c
    refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    by_cases k : x ∈ s
    · filter_upwards [c.filter_mono (nhds_le_nhdsSet k),
        cont_R.continuousAt.eventually (lt_mem_nhds (positive hg (h k)))] with _ c k
      exact stripe_cd hg hc k c
    · filter_upwards [(stripe_zero (g := g) (v x hx k)).eventuallyEq_nhds] with _ e
      exact contDiffAt_const.congr_of_eventuallyEq e
  cost x hx := by
    by_cases k : Ev (x ∈ s)
    · have e : Ev (x ∈ D.early) := by filter_upwards [k, early] with _ k h using h k
      have t := (stripe_tilt hg hc hl e (hp x k)).smul (cost x k)
      simp only [one_mul] at t
      exact t
    · apply TiltAt.congr (.zero freq_nz)
      filter_upwards [ev_not.mpr k, hx, van] with _ k h v
      exact stripe_zero (v _ h k)

end

/-! ## Transferring spacelikeness -/

lemma cd_metric : ContDiff ℝ ∞ Raw.metric := by
  have c : ContDiff ℝ ∞ Raw.cof := by poly_fam
  exact contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_const.pull c.contDiffAt

def reading (D : Deck) (z : (ℝ × V 4) × Raw) : ℝ :=
  D.factor z.1.2 ^ 2 * bil z.2.metric⁻¹ (D.dgate z.1.1 z.1.2) (D.dgate z.1.1 z.1.2)

lemma cd_dgate (hg : D.Geometry) {z : ℝ × V 4} (hx : 0 < R z.2) :
    ContDiffAt ℝ ∞ (fun a : ℝ × V 4 => D.dgate a.1 a.2) z := by
  have hp := hg.cd_phase hx
  have hr : ContDiffAt ℝ ∞ R z.2 := by
    rw [show R = fun y => D.T y - D.phase y + 0.5 by funext y; unfold Deck.phase; rarith]
    exact (hg.cd_T.contDiffAt.sub hp).add contDiffAt_const
  have c : ContDiffAt ℝ ∞ (fun a : ℝ × V 4 => fderiv ℝ (D.gate a.1) a.2) z := by
    refine ContDiffAt.fderiv (n := ∞) ?_ contDiffAt_snd (by simp)
    exact (hp.comp (z, z.2) contDiffAt_snd).add
      (contDiffAt_fst.fst.mul (hr.comp (z, z.2) contDiffAt_snd))
  exact contDiffAt_pi.mpr fun _ => c.clm_apply contDiffAt_const
lemma cd_reading (hg : D.Geometry) {z : (ℝ × V 4) × Raw}
    (hx : 0 < R z.1.2) (ht : Thread z.2.cof 0) :
    ContDiffAt ℝ ∞ (reading D) z := by
  have c := (cd_dgate hg (z := z.1) hx).comp z contDiffAt_fst
  exact ((hg.cd_factor.contDiffAt.comp z contDiffAt_fst.snd).pow 2).mul
    (((cd_metric.contDiffAt.comp z contDiffAt_snd).matrix_inv (Raw.det_metric ht.det)).bil c c)

lemma spacelike_iff (hg : D.Geometry) {k x} {m : Raw} :
    D.Spacelike k x m.metric ↔ reading D ((k, x), m) < 0 := by
  rw [Deck.Spacelike, ← mul_lt_mul_iff_right₀ (sq_pos_of_pos (hg.factor_pos x)), mul_zero]
  rfl
section

variable {S : Set (V 4)} {W : Field} {u : Hy Field}

lemma fixed_space {k : ℝ} (hg : D.Geometry) (cp : IsCompact S)
    (sub : S ⊆ D.early) (ok : ∀ x ∈ S, FineAt W x)
    (sp : ∀ x ∈ S, D.Spacelike k x (W x).metric)
    (cl : ∀ x : Hy (V 4), Ev (x ∈ S) → ‖u x - W x‖ ≺ 1) :
    Ev (∀ x ∈ S, D.Spacelike k x (u x).metric) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨y, hy, n⟩ := cp.exists_near hx
  have t := ok y hy
  have m : Near (𝓝 (W y)) (u x) :=
    (n.map_nhds t.cd.continuousAt).trans_dist (by
      simp only [dist_eq_norm', near_zero_iff]; exact cl x hx)
  simp_rw [spacelike_iff hg]
  have b := ((((Near.const k).prodMk n).prodMk m).map_nhds
    (cd_reading hg (positive hg (sub hy)) t.thread).continuousAt)
  exact b.ev_lt (.const 0) ((spacelike_iff hg).mp (sp y hy))

lemma drifting_space {k : Hy ℝ} {s : Hy (Set (V 4))}
    (hk : k ≺ 1) (kp : Ev (k ∈ Icc 0 0.01))
    (hg : D.Geometry) (cp : IsCompact S) (sub : S ⊆ D.early)
    (ok : ∀ x ∈ S, FineAt W x ∧ (W x).metric = D.vaidya 1 x)
    (se : Ev (s ⊆ S))
    (cl : ∀ x : Hy (V 4), Ev (x ∈ s) → ‖u x - W x‖ ≺ k) :
    Ev (∀ x ∈ s, D.Spacelike k x (u x).metric) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have h : Ev (x ∈ S) := by filter_upwards [se, hx] with _ a b using a b
  obtain ⟨y, hy, n⟩ := cp.exists_near h
  have t := (ok y hy).1
  obtain ⟨K, _, hr, lip⟩ := ((cd_reading hg (z := ((0, y), W y))
    (positive hg (sub hy)) t.thread).of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  have e := cl x hx
  have b := (near_zero_iff.mpr hk).prodMk n
  have m := n.map_nhds t.cd.continuousAt
  have m' : Near (𝓝 (W y)) (u x) := m.trans_dist (by
    simp only [dist_eq_norm', near_zero_iff]; exact e.trans hk)
  have ek : (K : ℝ) * ‖u x - W x‖ ≺ k :=
    ((Bound.refl _).const_mul _).trans_strict e
  filter_upwards [h, kp, (b.prodMk m).mem hr, (b.prodMk m').mem hr, ek.lt] with _ g v i j e
  have le : reading D ((k, x), W x) ≤ -k := by
    rw [reading, (ok x g).2]
    exact (hg.model.gate (sub g) (by constructor <;> norm_num) v).2
  have bnd := lip.dist_le_mul _ j _ i
  rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at bnd
  rw [abs_of_nonneg v.1] at e
  rw [spacelike_iff hg]
  rarith [le, (abs_lt.mp (bnd.trans_lt (abs_lt.mp e).2)).2]

end

/-! ## The full-slab case with agreement up to an early time -/

variable {P : Type}

def Takes (z : P → Field) (s : Set (V 4)) (A : Field) : Prop :=
  ∀ᶠ x in 𝓝ˢ s, ∀ p, z p x = A x

section Takes

variable {z : P → Field} {s : Set (V 4)} {A : Field}

lemma Takes.mono {t} (h : Takes z s A) (e : t ⊆ s) : Takes z t A :=
  Eventually.filter_mono (nhdsSet_mono e) h

lemma Takes.solves {κ} (h : Takes z s A) (e : ∀ᶠ x in 𝓝ˢ s, TrueAt κ A x) : Solves κ z s := by
  filter_upwards [Eventually.eventually_nhdsSet h, e] with x eq v
  exact fun p => v.congr (eq.mono fun _ he => he p)

lemma Takes.guide {l χ A'} (h : Takes z s A)
    (e : ∀ᶠ x in 𝓝ˢ s, χ (D.phase x / l) = (1 : ℝ)) :
    Takes (guide z (stripe D l χ (A' - A))) s A' := by
  filter_upwards [h, e] with x eq v
  intro p
  rw [Edit.guide, Pi.add_apply, eq p, stripe, v, one_smul, Pi.sub_apply, add_sub_cancel]

lemma Repaired.takes [TopologicalSpace P] {κ B r f}
    (h : Repaired D B r κ z f) (hs : s ⊆ B.outside D)
    (he : Takes z s A) : Takes f s A := by
  filter_upwards [h.agrees.filter_mono (nhdsSet_mono hs), he] with x eq v
  exact fun p => (eq p).trans (v p)

end Takes
def before (D : Deck) (u : ℝ) : Set (V 4) :=
  {x ∈ slab | D.phase x < label u}

/-- Template to reuse twice: edit the full slab, basin exterior is
contained in `before D u`, and the guide solves by agreeing with
the comparison throughout that set. -/
structure Plan (D : Deck) (B : Basin) (u : ℝ) (A : Field) (z : P → Field) : Prop where
  adm : B.Admissible
  top : B.top = 0.25
  level : B.level < label u
  exact : ∀ᶠ x in 𝓝ˢ (before D u), TrueAt 0 A x
  spacelike : ∀ x ∈ before D u, D.Spacelike B.k x (A x).metric
  takes : Takes z (before D u) A

section

variable {B : Basin} {u : ℝ} {A : Field} {z : P → Field}

lemma gate_sub : B.gate D ⊆ B.outside D := fun _ hx => ⟨hx.1, hx.2.le⟩

lemma phase_le (hb : B.Admissible) (D : Deck) (x) : D.phase x ≤ D.gate B.k x :=
  le_add_of_nonneg_right (mul_nonneg hb.k.1 (rad_nonneg _))

lemma disk (hg : D.Geometry) (hb : B.Admissible)
    (hu : u ∈ Icc (-0.1) 0.1) (hl : B.level < label u) (y)
    (hy : rad y ≤ D.capRad u) :
    B.level < D.gate B.k (tx 0 y) :=
  lt_of_lt_of_le (hl.trans_le (not_lt.mp
    (mt (hg.ground.phase_lt hu y).mp (not_lt.mpr hy)))) (phase_le hb D _)

lemma Match.make {s : Set (V 4)} {κ : ℝ}
    (hg : D.Geometry) (hb : B.Admissible)
    (hu : u ∈ Icc (-0.1) 0.1) (hl : B.level < label u)
    (gate : B.gate D ⊆ s)
    (takes : Takes z s A)
    (exact : ∀ᶠ x in 𝓝ˢ s, TrueAt κ A x)
    (space : ∀ x ∈ s, D.Spacelike B.k x (A x).metric)
    (bottom : ∀ y, tx 0 y ∈ B.inside D → D.phase (tx 0 y) < label u →
      ∀ p, ExactSp (cutSp (z p) 0) κ y 0) :
    Match D B (D.capRad u) κ z where
  adm := hb
  gate := Eventually.filter_mono (nhdsSet_mono gate) (takes.solves exact)
  spacelike x hx p := by
    rw [Eventually.self_of_nhdsSet takes _ (gate hx) p]
    exact space x (gate hx)
  disk := Edit.disk hg hb hu hl
  bottom y hy h := bottom y hy ((hg.ground.phase_lt hu y).mpr h)

lemma Plan.full (h : Plan D B u A z) : slab ⊆ B.cyl := fun _ hx =>
  ⟨hx, h.top.symm ▸ hx.1.2⟩

lemma Plan.exterior (h : Plan D B u A z) : B.outside D ⊆ before D u :=
  fun x hx => ⟨hx.1.1, (phase_le h.adm D x).trans_lt (hx.2.trans_lt h.level)⟩

lemma Plan.solves (h : Plan D B u A z) : Solves 0 z (B.outside D) :=
  Eventually.filter_mono (nhdsSet_mono h.exterior) (h.takes.solves h.exact)
lemma True_cut {y κ} (h : TrueAt κ A (tx 0 y)) :
    ExactSp (cutSp A 0) κ y 0 :=
  h.exact.cut (h.cd.differentiableAt (by decide))

lemma Plan.matching (h : Plan D B u A z) (hg : D.Geometry) (hu : u ∈ Icc (-0.1) 0.1) :
    Match D B (D.capRad u) 0 z := by
  refine .make hg h.adm hu h.level (gate_sub.trans h.exterior) h.takes h.exact h.spacelike ?_
  exact fun _ hy hp p => True_cut (Eventually.self_of_nhdsSet (h.takes.solves h.exact)
    _ ⟨hy.1.1, hp⟩ p)

/-- Although the repaired solution need no longer agree everywhere
before u, its spatial data still agrees at bottom before u. -/
lemma Plan.ground [TopologicalSpace P] {f : P → Field}
    (h : Plan D B u A z) (hg : D.Geometry) (hu : u ∈ Icc (-0.1) 0.1)
    (hf : Repaired D B (D.capRad u) 0 z f) {y} (hy : tx 0 y ∈ before D u) (p : P) :
    cutSp (f p) 0 =ᶠ[𝓝 y] cutSp A 0 := by
  have e : y ∈ foot := by simpa [foot, R] using hy.1.2
  filter_upwards [hf.bottom.filter_mono (nhds_le_nhdsSet e),
    continuous_rad.continuousAt.eventually (lt_mem_nhds ((hg.ground.phase_lt hu y).mp hy.2)),
    slice_cd.continuous.continuousAt.eventually
      (Eventually.filter_mono (nhds_le_nhdsSet hy) h.takes)] with _ c k a
  exact (c k.le p).trans (congrArg Raw.spatial (a p))

end

variable [Request] [Design] [Scene]
  [TopologicalSpace P]

structure Spun (W : Field) (D : Deck) (B : Hy Basin) (u : ℝ) (A : Hy Field)
    (b : ℝ) (f g : Hy (P → Field)) : Prop where
  base : Base W g
  rate (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ slab) →
    Cost b (g p - f p) x
  agrees : Ev (Takes g (B.outside D) A)
  bottom : Ev (∀ y, tx 0 y ∈ before D u → ∀ p, cutSp (g p) 0 =ᶠ[𝓝 y] cutSp A 0)

theorem spin [CompactSpace P] [FirstCountableTopology P] [Nonempty P]
    [SlabAPI] [OverlayAPI] [FillAPI]
    {W : Field} {B : Hy Basin} {u a b : ℝ} {A δ : Hy Field} {f : Hy (P → Field)}
    (hd : D.Good) (hw : Bolt W) (hf : Base W f)
    (hc : Change B a δ) (hu : u ∈ Icc (-0.1) 0.1)
    (hp : Ev (Plan D B u A (guide f δ)))
    (hb : 0.06 ≤ b) (hl : b < a - peelPower * (5001 : ℕ)) :
    ∃ g, Spun W D B u A b f g := by
  obtain ⟨g, hg⟩ := insert hd hw hf hc
    (Ioo_subset_Icc_self (hd.geometry.ground.capRad hu))
    (hp.mono fun h => h.matching hd.geometry hu) hb hl .zero
  refine ⟨g, hg.base hf hb (hp.mono fun h => h.full) (hp.mono fun h => h.solves),
    ?_, ?_, ?_⟩
  · exact fun p x hx => hg.rate p x (by filter_upwards [hp, hx] with _ h hx using h.full hx)
  · filter_upwards [hp, hg.repaired] with _ h v
    exact v.takes .rfl (h.takes.mono h.exterior)
  · filter_upwards [hp, hg.repaired] with _ h v
    exact fun _ => h.ground hd.geometry hu v

end

/-!
# Editing up to peel

The three insertions in `EditAPI`.
The first two are edits of solutions with Λ = 0 on the whole compact slab;
the second produces the K comparison solution for the hard-wave stage.
The last shortens the slab, changes Λ, and matches the actual exterior
along a splice. In all cases the transition uses a gate strictly spacelike
for the comparison being inserted, so the repair does not change
the solution in the exterior.
-/

section

open Set Filter Ultra CEFE Overlay
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {D : Deck} {b : Pattern}

/-! ## Geometry and macroscopic cutoff -/

lemma label_zero : label 0 = 0 := by norm_num [label]

def boostB (b : Pattern) : Basin := ⟨0.25, b.U / 100, b.U / 5⟩
def reach (b : Pattern) : ℝ := 5 * b.U / 3
def target (D : Deck) (b : Pattern) := D.sector (1.5 * b.U)

def cutoff (b : Pattern) (t : ℝ) : ℝ :=
  let l := label (1.8 * b.U)
  Real.smoothTransition ((l - t) / (l - label (reach b)))

lemma cd_cutoff : ContDiff ℝ ∞ (cutoff b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

structure Frame (D : Deck) (b : Pattern) : Prop where
  deck : D.Good
  basic : Pattern.Basic D b
  bolt : Bolt b.W

lemma Frame.up (fr : Frame D b) : 0 < b.U := fr.basic.span.1

lemma Frame.us (fr : Frame D b) : b.U < 1 / 1000 := by
  linarith only [fr.basic.span.2, fr.deck.delta.2]

lemma Frame.range (fr : Frame D b) : reach b ∈ Icc (-0.1) 0.1 := by
  unfold reach
  constructor
  · linarith only [fr.up]
  · linarith only [fr.us]

lemma Frame.level (fr : Frame D b) : (boostB b).level < label (reach b) := by
  have p := fr.up
  change b.U / 5 < 0.5 - 2 / (4 + 5 * b.U / 3)
  rw [lt_sub_comm, div_lt_iff₀ (by positivity)]
  linarith only [p, mul_lt_mul_of_pos_left fr.us p]

lemma Frame.out (fr : Frame D b) : target D b ⊆ (boostB b).outside D := by
  rintro x ⟨h, hx⟩
  have p := fr.up
  have l : label (1.5 * b.U) ≤ 3 * b.U / 16 := by
    rw [label, sub_le_comm, le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg b.U]
  refine ⟨⟨h, h.1.2⟩, ?_⟩
  have rh : R x ≤ 1 := h.2.trans (by norm_num)
  change D.phase x + b.U / 100 * R x ≤ b.U / 5
  rarith [hx, l, p, p * rh]

lemma Frame.adm (fr : Frame D b) : (boostB b).Admissible := by
  unfold boostB
  refine ⟨⟨?_, le_rfl⟩, ⟨?_, ?_⟩, ?_⟩ <;> dsimp only
  · norm_num
  · rarith [fr.up]
  · linarith only [fr.us]
  · rw [abs_of_nonneg (by rarith [fr.up])]
    linarith only [fr.us]

section

variable [SlabAPI]

lemma label_lt {r s : ℝ} (p : 0 ≤ r) (h : r < s) : label r < label s :=
  SlabAPI.mono_label (show -4 < r by rarith [p]) (show -4 < s by rarith [p, h]) h

namespace Frame

variable (fr : Frame D b)
include fr

lemma label_pair {r s : ℝ} (p : 0 ≤ r) (h : r < s) :
    label (r * b.U) < label (s * b.U) :=
  label_lt (mul_nonneg p fr.up.le) ((mul_lt_mul_iff_left₀ fr.up).mpr h)

lemma label_fore : 0 < label (1.8 * b.U) :=
  label_zero ▸ label_lt le_rfl (mul_pos (by norm_num) fr.up)

lemma label_reach : label 0 ≤ label (reach b) :=
  label_lt le_rfl (show 0 < reach b by unfold reach; rarith [fr.up]) |>.le

lemma gap : label (reach b) < label (1.8 * b.U) := by
  rw [reach, mul_div_right_comm]
  exact fr.label_pair (by norm_num) (by norm_num)

lemma early : D.fore b ⊆ D.early := fun _ hx =>
  ⟨hx.1, hx.2.trans (label_lt (mul_nonneg (by norm_num) fr.up.le)
    (by linarith only [fr.up, fr.basic.span.2])).le⟩

lemma target_fore : target D b ⊆ D.fore b := fun _ hx =>
  ⟨hx.1, hx.2.trans (fr.label_pair (by norm_num) (by norm_num)).le⟩

lemma prior : before D 0 ⊆ target D b := fun _ hx =>
  ⟨hx.1, (hx.2.trans (label_lt le_rfl (mul_pos (by norm_num) fr.up))).le⟩

lemma compact : IsCompact (D.fore b) :=
  SlabAPI.compact_slab.inter_right
    (isClosed_le fr.deck.geometry.continuous_phase continuous_const)

lemma fore {u} (h : label u ≤ label (reach b)) :
    before D u ⊆ D.fore b := fun _ hx =>
  ⟨hx.1, hx.2.le.trans (h.trans fr.gap.le)⟩

lemma cutoff_one {u} (h : label u ≤ label (reach b)) :
    ∀ᶠ y in 𝓝ˢ (before D u), cutoff b (D.phase y / 1) = 1 := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  filter_upwards [fr.deck.geometry.continuous_phase.continuousAt.eventually
    (gt_mem_nhds hx.2)] with y hy
  rw [div_one]
  exact Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr fr.gap)).mpr (sub_le_sub_left (hy.le.trans h) _))

lemma cutoff_zero (x) (hx : x ∈ slab) (hn : x ∉ D.fore b) :
    ∀ᶠ y in 𝓝 x, cutoff b (D.phase y / 1) = 0 := by
  have e : label (1.8 * b.U) < D.phase x := lt_of_not_ge fun h => hn ⟨hx, h⟩
  filter_upwards [fr.deck.geometry.continuous_phase.continuousAt.eventually
    (lt_mem_nhds e)] with y hy
  rw [div_one]
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (sub_pos.mpr fr.gap).le)

end Frame
end

variable [Request] [Design] {P : Type} [TopologicalSpace P]

section

variable [Scene]

lemma spin_cutoff [CompactSpace P] [FirstCountableTopology P] [Nonempty P]
    [SlabAPI] [OverlayAPI] [FillAPI]
    (fr : Frame D b) {f : Hy (P → Field)} (hf : Base b.W f)
    {B : Hy Basin} {u a p : ℝ} (hu : u ∈ Icc (-0.1) 0.1) (ul : label u ≤ label (reach b))
    (basin : Ev (B.Admissible ∧ B.top = 0.25 ∧ B.level < label u))
    {T : Field} {A : Hy Field}
    (hT : ∀ᶠ x in 𝓝ˢ (D.fore b), ContDiffAt ℝ ∞ T x)
    (hA : Ev (∀ᶠ x in 𝓝ˢ (D.fore b), TrueAt 0 A x))
    (takes : Ev (Takes f (before D u) T))
    (sp : Ev (∀ x ∈ D.fore b, D.Spacelike B.k x (A x).metric))
    (cost : ∀ x : Hy (V 4), Ev (x ∈ D.fore b) → Cost a (A - T) x)
    (hp : 0.06 ≤ p) (hl : p < a - peelPower * (5001 : ℕ)) :
    ∃ g, Spun b.W D B u A p f g := by
  refine spin fr.deck fr.bolt hf
    (change_stripe (l := 1) fr.deck.geometry cd_cutoff ?_ (.of_forall (fun h => fr.early h))
      ?_ (.of_forall (fun x hx => fr.cutoff_zero x hx.1)) ?_ cost) hu ?_ hp hl
  · simpa only [inv_one] using freq_bound
  · intro x hx
    obtain ⟨_, -, n⟩ := fr.compact.exists_near hx
    obtain ⟨_, -, hc⟩ := (n.map_nhds fr.deck.geometry.continuous_phase.continuousAt).bounded
    simp only [div_one]
    exact bound_one_iff.mpr ⟨_, hc.mono fun h => h.le⟩
  · filter_upwards [hA] with _ h
    filter_upwards [h, hT] with _ v t using v.cd.sub t
  · filter_upwards [basin, hA, takes, sp] with _ bh v t s
    exact ⟨bh.1, bh.2.1, bh.2.2, v.filter_mono (nhdsSet_mono (fr.fore ul)),
      fun _ hx => s _ (fr.fore ul hx), t.guide (fr.cutoff_one ul)⟩

end

/-! ## Gates at scale nib -/

section

variable [Moment]

lemma nib_pos : 0 < nib :=
  mul_pos (by norm_num) nick_pos

lemma nib_tiny : nib < 0.00001 := by
  unfold nib
  linarith only [nick_lt]

lemma nib_ok : nib ∈ Icc 0 0.01 := ⟨nib_pos.le, nib_tiny.le.trans (by norm_num)⟩

def stockB : Basin := ⟨0.25, nib, -nib⟩
def lastB (D : Deck) : Basin := ⟨D.star - nick / 2, nib, -2 * nib⟩

def earlier (D : Deck) : Set (V 4) := {x ∈ slab | D.phase x ≤ -2 * nib}

lemma stock_adm : stockB.Admissible := by
  unfold stockB
  refine ⟨by norm_num, nib_ok, ?_⟩
  simp only [abs_neg, abs_of_pos nib_pos]
  exact nib_ok.2.trans (by norm_num)

lemma width {x} (hx : x ∈ slab) : D.gate nib x ≤ D.phase x + nib / 3 := by
  have k : R x ≤ 1 / 3 := hx.2.trans (by norm_num)
  rw [Deck.gate]
  rarith [nib_pos * k]

lemma stock_out : earlier D ⊆ stockB.outside D := by
  rintro x ⟨hx, h⟩
  refine ⟨⟨hx, hx.1.2⟩, ?_⟩
  change D.gate nib x ≤ -nib
  rarith [width (D := D) hx, nib_pos, h]

lemma Frame.earlier_fore [SlabAPI] (fr : Frame D b) : earlier D ⊆ D.fore b := by
  rintro x ⟨hx, h⟩
  exact ⟨hx, h.trans (by rarith [fr.label_fore, nib_pos])⟩

end

section

variable [Scene]

lemma nick_small : nick ≺ 1 :=
  (win_zero (p := peelPower) (by norm_num [peelPower])).strict

lemma nib_small : nib ≺ 1 :=
  ((Bound.refl nick).const_mul _).trans_strict nick_small

lemma nib_bound : nick ≲ nib := by
  refine (Bound.of_ev_eq (.of_forall ?_)).trans ((Bound.refl nib).const_mul 100000)
  intro
  unfold nib
  ring

lemma Cost.below {a} {f : Hy Field} {x : Hy (V 4)} (h : Cost a f x) (p : peelPower < a) :
    ‖f x‖ ≺ nib := by
  have b := TiltAt.val h
  have j : ‖f x‖ ≺[loss] nick := fun g => win p (g.trans b)
  exact j.strict.trans_bound nib_bound

variable {k : Hy Chamber.KCore} {K : Hy Field}

lemma kCost (st : Stock D b k K) {x : Hy (V 4)} (hx : Ev (x ∈ D.fore b)) :
    Cost 1 (K - D.sch) x := by
  unfold Cost; simp only [Real.rpow_one]
  exact .of_all (st.close x hx) (fun _ => loss.of_bound freq_bound)

lemma stock_below (st : Stock D b k K) {x : Hy (V 4)} (hx : Ev (x ∈ D.fore b)) :
    ‖K x - D.sch x‖ ≺ nib :=
  (kCost st hx).below (by norm_num [peelPower])

lemma Frame.drift [SlabAPI] (fr : Frame D b) (st : Stock D b k K)
    {s : Hy (Set (V 4))} {u : Hy Field}
    (hs : Ev (s ⊆ D.fore b))
    (h : ∀ x : Hy (V 4), Ev (x ∈ s) → ‖u x - D.sch x‖ ≺ nib) :
    Ev (∀ x ∈ s, D.Spacelike nib x (u x).metric) :=
  drifting_space nib_small (.of_forall nib_ok) fr.deck.geometry fr.compact fr.early
    (fun _ hx =>
      let t := st.schwarzschild.self_of_nhdsSet _ hx
      ⟨t.1.toFineAt, t.2⟩)
    hs h

end

/-! ## Boosted edit, then K edit -/

section Broad

variable [Scene] {c : Hy Chamber.Field} {k : Hy Chamber.KCore}
  {K : Hy Field} {q g f : Hy (P → Field)}

abbrev Warmed (D : Deck) (b : Pattern) (c : Hy Chamber.Field)
    (q g : Hy (P → Field)) :=
  Spun b.W D (boostB b) (reach b) (D.rectRaw c) 0.06 q g

abbrev Reinforced (D : Deck) (b : Pattern) (K : Hy Field)
    (g f : Hy (P → Field)) :=
  Spun b.W D stockB 0 K 0.999999999 g f

variable [SlabAPI]

omit [SlabAPI] in
lemma warmed_agrees (fr : Frame D b) (hg : Warmed D b c q g) :
    Ev (Takes g (target D b) (D.rectRaw c)) :=
  hg.agrees.mono fun h => h.mono fr.out

section

variable [CompactSpace P] [FirstCountableTopology P] [Nonempty P] [OverlayAPI] [FillAPI]

theorem warm (fr : Frame D b) (hq : Scout D b q) (w : Warm D b c) :
    ∃ g, Warmed D b c q g := by
  refine spin_cutoff fr (of_scout fr.bolt hq) fr.range le_rfl
    (.of_forall ⟨fr.adm, rfl, fr.level⟩) (T := b.W) ?_ w.trueAt ?_ ?_ w.tilt
    le_rfl (by norm_num [peelPower])
  · exact (fr.bolt.solves.mono fun _ h => h.cd).filter_mono
      (nhdsSet_mono fun _ hx => hx.1)
  · exact hq.before.mono fun h => Takes.mono h ((fr.fore le_rfl).trans fun _ hx =>
      ⟨hx.1, hx.2.trans (fr.label_pair (by norm_num) (by norm_num)).le⟩)
  · refine fixed_space fr.deck.geometry fr.compact fr.early
      (fun _ hx => (fr.bolt.solves.self_of_nhdsSet _ hx.1).toFineAt)
      (fun _ hx => fr.basic.spacelike _ ⟨hx.1, hx.2.trans
        (fr.label_pair (by norm_num) (by norm_num)).le⟩) ?_
    exact fun x hx =>
      (Cost.below (w.tilt x hx) (by norm_num [peelPower])).trans nib_small

theorem reinforce (fr : Frame D b) (w : Warm D b c) (st : Stock D b k K)
    (hg : Warmed D b c q g) : ∃ f, Reinforced D b K g f := by
  refine spin_cutoff fr hg.base (by constructor <;> norm_num) fr.label_reach ?_
    (st.schwarzschild.mono fun _ e => e.1.cd) st.trueAt ?_
    (fr.drift st (.of_forall fun h => h) (fun _ => stock_below st))
    (fun _ => kCost st) (by norm_num) (by norm_num [peelPower])
  · refine .of_forall ⟨stock_adm, rfl, ?_⟩
    rw [label_zero]; exact neg_neg_of_pos nib_pos
  · filter_upwards [warmed_agrees fr hg, w.minus] with _ h e
    refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    filter_upwards [Eventually.filter_mono (nhds_le_nhdsSet (fr.prior hx)) h,
      e x hx.1 (label_zero ▸ hx.2)] with _ a m
    exact fun p => (a p).trans m

end

omit [SlabAPI] in
lemma minus (hf : Reinforced D b K g f) :
    Ev (Takes f (earlier D) K) :=
  hf.agrees.mono fun h => h.mono stock_out

lemma raft (fr : Frame D b) (w : Warm D b c) (st : Stock D b k K)
    (hg : Warmed D b c q g) (hf : Reinforced D b K g f) :
    Raft D b k c f where
  runs := hf.base.runs
  solves := hf.base.solves
  close p x hx := (hf.base.close p x hx).norm
  steady p x hx := (hf.base.steady p x hx).of_le (by decide)
  boosted p x hx := by
    have s := hx.mono fun h => h.1
    have hp : (0 : ℝ) < 0.99999999 := by norm_num
    have n := jet_compare (n := 10) cd_metric (win_zero hp).strict
      ((hg.base.steady p x s).low.of_le (.of_forall (by intro; decide)))
      ((hf.rate p x s).jet (by norm_num [peelPower]))
    refine (n.mono_budget (Budget.base_le _)).congr ?_
    filter_upwards [hx, warmed_agrees fr hg, w.metric] with _ hx h e
    filter_upwards [Eventually.filter_mono (nhds_le_nhdsSet hx) h,
      e.filter_mono (nhds_le_nhdsSet (fr.target_fore hx))] with y a m
    change _ - D.fromEnd c y = _ - (g p y).metric
    rw [a p, m]; rfl
  agrees := by
    filter_upwards [minus hf, st.native] with _ h v
    intro x hx hp e
    have earl : x ∈ earlier D :=
      ⟨hx, hp.trans (by unfold nib; exact le_of_eq (by ring))⟩
    filter_upwards [Eventually.filter_mono (nhds_le_nhdsSet earl) h,
      v x (fr.earlier_fore earl) e] with y a m
    exact fun p => (congrArg Raw.metric (a p)).trans m

end Broad

/-! ## The actual edit, on a shorter slab -/

def hem (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 4) * Real.smoothTransition (1 - 2 * t)

omit [Request] [Design] in
lemma cd_hem : ContDiff ℝ ∞ hem :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

section

variable [Moment]

def lap (D : Deck) : Set (V 4) :=
  {x ∈ D.short | D.phase x ∈ Ioo (-3 * nib) 0}

def touch (D : Deck) := lap D ∩ earlier D

lemma lap_zone : lap D ⊆ D.zone := by
  rintro x ⟨hx, l, r⟩
  exact ⟨hx, by rarith [l, nib_pos], by rarith [r, nib_pos]⟩

lemma hem_one (hg : D.Geometry) :
    ∀ᶠ y in 𝓝ˢ (lap D), hem (D.phase y / nib) = 1 := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  filter_upwards [hg.continuous_phase.continuousAt.eventually (isOpen_Ioo.mem_nhds hx.2)]
    with y hy
  have l := (lt_div_iff₀ nib_pos).mpr hy.1
  have r := div_neg_of_neg_of_pos hy.2 nib_pos
  rw [hem, Real.smoothTransition.one_of_one_le (by rarith [l]),
      Real.smoothTransition.one_of_one_le (by rarith [r]), mul_one]

lemma hem_zero (hg : D.Geometry) (x) (hx : x ∈ D.short) (hn : x ∉ D.zone) :
    ∀ᶠ y in 𝓝 x, hem (D.phase y / nib) = 0 := by
  have he : D.phase x ∈ (Icc (-4 * nib) (nib / 2))ᶜ := fun h => hn ⟨hx, h⟩
  filter_upwards [hg.continuous_phase.continuousAt.eventually
    (isClosed_Icc.isOpen_compl.mem_nhds he)] with y hy
  rcases le_or_gt (-4 * nib) (D.phase y) with l|l
  · have g : 1 / 2 < D.phase y / nib :=
      (lt_div_iff₀ nib_pos).mpr (lt_of_not_ge fun h => hy ⟨l, by rarith [h]⟩)
    have z := Real.smoothTransition.zero_of_nonpos
      (show 1 - 2 * (D.phase y / nib) ≤ 0 by rarith [g])
    rw [hem, z, mul_zero]
  · have g := (div_lt_iff₀ nib_pos).mpr l
    rw [hem, Real.smoothTransition.zero_of_nonpos (by rarith [g]), zero_mul]

lemma out_earlier : (lastB D).outside D ⊆ earlier D := by
  rintro x ⟨hx, h⟩
  have k : D.phase x ≤ D.gate nib x := phase_le stock_adm D x
  exact ⟨hx.1, k.trans h⟩

lemma lap_of_in {x} (hx : x ∈ (lastB D).inside D)
    (h : D.phase x < 0) : x ∈ lap D := by
  have k : -2 * nib ≤ D.phase x + nib / 3 := hx.2.trans (width hx.1.1)
  exact ⟨hx.1, by rarith [k, nib_pos], h⟩

lemma gate_touch : (lastB D).gate D ⊆ touch D := by
  intro x hx
  have h := out_earlier (gate_sub hx)
  exact ⟨lap_of_in ⟨hx.1, hx.2.ge⟩ (h.2.trans_lt (by rarith [nib_pos])), h⟩

def plus (D : Deck) := {x ∈ D.short | -2.7 * nib ≤ D.phase x}

lemma plus_touch : (lastB D).outside D ∩ plus D ⊆ touch D := by
  rintro x ⟨hx, h⟩
  have k := out_earlier hx
  exact ⟨⟨h.1, by linarith only [h.2, nib_pos], k.2.trans_lt (by rarith [nib_pos])⟩, k⟩

lemma splice_outside : D.splice ⊆ (lastB D).outside D ∩ plus D := by
  rintro x ⟨hx, l, r⟩
  refine ⟨⟨hx, (width hx.1).trans ?_⟩, hx, l⟩
  change D.phase x + nib / 3 ≤ -2 * nib
  linarith only [r, nib_pos]

def patch (D : Deck) (K A : Field) : Field := stripe D nib hem (A - K)

omit [TopologicalSpace P]
lemma take_patch {f : P → Field} {K A : Field} (hg : D.Geometry)
    (hf : Takes f (earlier D) K) :
    Takes (guide f (patch D K A)) (touch D) A :=
  (hf.mono inter_subset_right).guide
    ((hem_one hg).filter_mono (nhdsSet_mono inter_subset_left))
lemma patch_match (hg : D.Geometry) (hb : (lastB D).Admissible)
    {f : P → Field} {K A : Field}
    (ht : Takes (guide f (patch D K A)) (touch D) A)
    (bottom : ∀ y, tx 0 y ∈ before D 0 → ∀ p, cutSp (f p) 0 =ᶠ[𝓝 y] cutSp K 0)
    (hA : ∀ᶠ x in 𝓝ˢ D.zone, TrueAt (m ^ 2) A x)
    (sp : ∀ x ∈ D.zone, D.Spacelike nib x (A x).metric) :
    Match D (lastB D) (D.capRad 0) (m ^ 2) (guide f (patch D K A)) := by
  refine .make hg hb (by norm_num) ?_ gate_touch ht
    (hA.filter_mono (nhdsSet_mono fun _ hx => lap_zone hx.1))
    (fun _ hx => sp _ (lap_zone hx.1)) ?_
  · rw [label_zero]; change -2 * nib < 0; rarith [nib_pos]
  · intro y hy hp p
    have hl := lap_of_in hy (hp.trans_eq label_zero)
    apply (True_cut (hA.self_of_nhdsSet _ (lap_zone hl))).congr
    filter_upwards [slice_cd.continuous.continuousAt.eventually
      ((hem_one hg).filter_mono (nhds_le_nhdsSet hl)), bottom y ⟨hy.1.1, hp⟩ p] with z h k
    change spaceMap _ = spaceMap (f p (tx 0 z) + patch D K A (tx 0 z))
    change spaceMap _ = spaceMap (K (tx 0 z)) at k
    rw [patch, stripe, h, one_smul, Pi.sub_apply, map_add, k, map_sub, add_sub_cancel]

end

variable [Scene]

omit [Request] [Design] [Scene] in
lemma small_lt {x : Hy ℝ} {t : ℝ} (hx : x ≺ 1) (ht : 0 < t) : Ev (x < t) :=
  (near_zero_iff.mpr hx).ev_lt (.const t) ht

lemma last_adm (hg : D.Geometry) : Ev (lastB D).Admissible := by
  filter_upwards [small_lt nick_small (by norm_num : (0 : ℝ) < 0.01)] with _ e
  unfold lastB
  refine ⟨⟨?_, ?_⟩, nib_ok, ?_⟩ <;> dsimp only
  · linarith only [e, hg.peel.star.1]
  · linarith only [nick_pos, hg.peel.star.2]
  · rw [abs_of_nonpos (by rarith [nib_pos])]
    linarith only [nib_tiny]

lemma zone_width (x : Hy (V 4)) (hx : Ev (x ∈ D.zone)) :
    D.phase x / nib ≲ 1 := by
  refine bound_one_iff.mpr ⟨4, ?_⟩
  filter_upwards [hx] with _ h
  rw [abs_le, le_div_iff₀ nib_pos, div_le_iff₀ nib_pos]
  exact ⟨h.2.1, h.2.2.trans (by rarith [nib_pos])⟩

lemma cosmo : m ^ 2 ≲ h ^ (1.998 : ℝ) := by
  refine .of_le (.of_forall (sq_nonneg _)) (.of_forall ?_)
  intro
  calc
    _ ≤ h ^ 2 := pow_le_pow_left₀ m_pos.le (m_lt_M.trans M_lt_h).le _
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_lt_rpow_of_exponent_gt h_pos h_lt (by norm_num)).le

variable [SlabAPI]

lemma zone_fore (fr : Frame D b) : Ev (D.zone ⊆ D.fore b) := by
  filter_upwards [small_lt nib_small fr.label_fore] with _ h
  exact fun _ hx => ⟨hx.1.1, hx.2.2.trans (by rarith [h, nib_pos])⟩

variable {c : Hy Chamber.Field} {k : Hy Chamber.KCore} {K A : Hy Field}
  {q g f : Hy (P → Field)}

lemma patch_change (fr : Frame D b) (st : Stock D b k K)
    (ha : Purlin D K A) :
    Change (lastB D) 1.999 (patch D K A) := by
  refine change_stripe fr.deck.geometry cd_hem (nib_bound.inv_rev ?_)
    ?_ zone_width (.of_forall (hem_zero fr.deck.geometry)) ?_ ha.tilt
  · exact .of_forall nick_pos.ne'
  · filter_upwards [zone_fore fr] with _ h using h.trans fr.early
  · filter_upwards [zone_fore fr, st.trueAt, ha.trueAt] with _ h uk ua
    filter_upwards [ua, uk.filter_mono (nhdsSet_mono h)] with _ a c
    exact a.cd.sub c.cd

lemma patch_spacelike (fr : Frame D b) (st : Stock D b k K)
    (ha : Purlin D K A) :
    Ev (∀ x ∈ D.zone, D.Spacelike nib x (A x).metric) := by
  refine fr.drift st (zone_fore fr) (fun x hx => ?_)
  have hk : Ev (x ∈ D.fore b) := by filter_upwards [zone_fore fr, hx] with _ h k using h k
  have a : ‖A x - K x‖ ≺ nib :=
    Cost.below (f := A - K) (ha.tilt x hx) (by norm_num [peelPower])
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub
    (A x) (K x) (D.sch x)))).trans_strict (a.add (stock_below st hk))

variable [CompactSpace P] [FirstCountableTopology P] [Nonempty P] [OverlayAPI] [FillAPI]

theorem finish (fr : Frame D b) (w : Warm D b c) (st : Stock D b k K)
    (ha : Purlin D K A) (hg : Warmed D b c q g)
    (hf : Reinforced D b K g f) :
    ∃ u, Sortie D b k c K A q f u := by
  have takes : Ev (Takes (guide f (patch D K A)) (touch D) A) :=
    (minus hf).mono fun h => take_patch fr.deck.geometry h
  have matching : Ev (Match D (lastB D) (D.capRad 0) (m ^ 2) (guide f (patch D K A))) := by
    filter_upwards [last_adm fr.deck.geometry, takes, hf.bottom, ha.trueAt,
      patch_spacelike fr st ha] with _ v t k a s
    exact patch_match fr.deck.geometry v t k a s
  obtain ⟨u, hu⟩ := insert fr.deck fr.bolt hf.base (patch_change fr st ha)
    (Ioo_subset_Icc_self (fr.deck.geometry.ground.capRad (u := 0) (by norm_num))) matching
    (by norm_num : (0.06 : ℝ) ≤ 1.998) (by norm_num [peelPower]) cosmo
  refine ⟨u, raft fr w st hg hf, minus hf, ?_, ?_, hu.repaired.mono (fun h => h.runs), ?_,
    fun p x => hu.rate p x⟩
  · filter_upwards [hu.repaired, takes, ha.trueAt] with _ v t a
    have e := t.solves (a.filter_mono (nhdsSet_mono fun _ h => lap_zone h.1))
    exact v.through (s := plus D) (fun _ h => h.1)
      (Eventually.filter_mono (nhdsSet_mono plus_touch) e)
  · filter_upwards [hu.repaired, takes] with _ v t
    exact v.takes (fun _ h => (splice_outside h).1)
      (t.mono (splice_outside.trans plus_touch))
  · intro p x hx
    refine Cost.congr (((hf.rate p x hx).down ?_).add (hg.rate p x hx)) ?_
    · norm_num
    · exact .of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm)

theorem editAPI : EditAPI := by
  constructor
  intro P _ _ _ _ D b k c K A q hd hp hw w st ha hq
  have fr : Frame D b := ⟨hd, hp, hw⟩
  obtain ⟨g, hg⟩ := warm fr hq w
  obtain ⟨f, hf⟩ := reinforce fr w st hg
  exact ⟨f, finish fr w st ha hg hf⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Edit.editAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Edit
