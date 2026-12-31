module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Berth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Nano

/-!
# Reading widths for the finite-rank criterion
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Analysis.Langlands

open Studio Scale Filter Topology

private theorem limit_bdd {f : ℕ → ℝ} (h : Limited (uf.cls f)) :
    ∃ c, Tendsto f uf.f (𝓝 c) := by
  obtain ⟨n, hn⟩ := limited_iff.mp h
  ultra at hn
  have he : (uf.ultra.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (-n : ℝ) n) :=
    le_principal_iff.mpr (hn.mono fun _ h => abs_le.mp h)
  obtain ⟨c, _, hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ he
  exact ⟨_, hc⟩

private theorem limit_inf {f : ℕ → ℝ} (h : Infinitesimal (uf.cls f)) :
    Tendsto f uf.f (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have : |uf.cls f| < uf.std ε := by growth [h, hε]
  ultra at this
  simpa [Real.dist_eq] using this

variable {E : Point} {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- First row of a width. -/
def probe (I : Batch) (p : HB I) : HR :=
  uf.cls fun n => reps p n (I.first n)

theorem probe_draw {p : HB I} {f} (h : Draw p f) :
    probe I p = uf.cls (fun n => f n (I.first n)) := by
  unfold probe
  ultra
  exact h.eventually.mono fun _ e => e _

theorem probe_mul (p q : HB I) :
    probe I (p*q) = probe I p * probe I q := by
  rw [probe_draw ((draw p).mul (draw q))]
  unfold probe
  ultra; simp

variable (O : Packets K) (b : ℕ → ℝ) (d : HD I K)
local notation "t" => O.hbed I b

theorem tray_product (hb : ∀ i, 0 < b i) (hw : ∀ i, 0 ≤ (t).w d i)
    (s : Finset ℕ) (hs : ((t).shift d).support ⊆ s) :
    uf.cls (fun n => tray O b (reps d n (I.first n))) =
      (∏ i ∈ s, probe I ((t).w d i)) /
      uf.std (∏ i ∈ s, b i) := by
  let v n i := max ((O.bed b).w (reps d n (I.first n)) i) 0
  have hi (i) : uf.cls (fun n => v n i) = probe I ((t).w d i) := by
    have h := (draw d).w O b i
    rw [probe_draw h]
    ultra
    exact ((draw_zero.le h).mp (hw i)).mono fun _ hi => max_eq_left (hi _)
  have hp (s : Finset ℕ) : uf.cls (fun n => ∏ i ∈ s, v n i) = ∏ i ∈ s, probe I ((t).w d i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; ultra; simp
    | insert i s hi' ih =>
      rw [Finset.prod_insert hi', ← hi, ← ih]
      ultra; simp [hi']
  rw [← hp s]
  ultra
  filter_upwards [((draw d).shift O b).support] with n he
  rw [← Finset.prod_div_distrib]
  refine finprod_eq_prod_of_mulSupport_subset (fun i => v n i / b i) ?_
  intro i hi
  by_contra hn
  have eq : ((O.bed b).shift (reps d n (I.first n))) i = 0 :=
    Finsupp.notMem_support_iff.mp fun h => hn (hs (he _ h))
  apply hi
  dsimp [v]
  rw [Bed.w, eq, add_zero]
  change max (b i) 0 / _ = 1
  rw [max_eq_left (hb i).le, div_self (hb i).ne']

private theorem limit_prod {s : Finset ℕ} {f : ℕ → HR}
    (hf : ∀ i ∈ s, Limited (f i)) : Limited (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).mul (ih fun _ h => hf _ (Finset.mem_insert_of_mem h))

private theorem pol_prod (s : Finset ℕ) (f : ℕ → HR)
    (hf : ∀ i, POL (f i)) : POL (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]; exact Moderate.mul (hf _) ih

private theorem inv_limited (c : ℝ) : Limited (uf.std c)⁻¹ := by
  rw [show (uf.std c)⁻¹ = uf.std (c⁻¹) by ultra; simp]
  growth

variable {O b d} {P X : Hull E I K}

theorem Sticker.tie (hp : Sticker O b P) (hx : Sticker O b X)
    (hb : ∀ i, 0 < b i) (hd : d.2 = 0) (hw : ∀ i, 0 ≤ (t).w d i)
    (hl : ∀ i, Limited (probe I ((t).w d i))) :
    Tie E (P.dot ∅ d 0) (X.dot ∅ d 0) := by
  have : Limited (uf.cls (fun n => tray O b (reps d n (I.first n)))) := by
    rw [tray_product O b d hb hw _ (Finset.Subset.refl _), div_eq_mul_inv]
    exact (limit_prod fun i _ => hl i).mul (inv_limited _)
  obtain ⟨c, hc⟩ := limit_bdd this
  obtain ⟨hp, lp⟩ := hp _ hd hw _ (draw d) c hc
  obtain ⟨hx, lx⟩ := hx _ hd hw _ (draw d) c hc
  exact ⟨hp, hx, by rw [lp]; exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top, lp.trans lx.symm⟩

theorem Sticker.trivial (h : Sticker O b X)
    (hb : ∀ i, 0 < b i) (hd : d.2 = 0) (hw : ∀ i, 0 ≤ (t).w d i)
    (s : Finset ℕ) (hs : ((t).shift d).support ⊆ s)
    (hl : Infinitesimal (∏ i ∈ s, probe I ((t).w d i))) :
    X.dot ∅ d 0 = ⊥ := by
  have : Infinitesimal (uf.cls (fun n => tray O b (reps d n (I.first n)))) := by
    rw [tray_product O b d hb hw s hs, div_eq_mul_inv]
    exact hl.mul_limited (inv_limited _)
  obtain ⟨hx, lx⟩ := h _ hd hw _ (draw d) _ (limit_inf this)
  have := hx.subsingleton_of_length_eq_zero (by simp [lx])
  exact bot_unique fun v hv =>
    congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : X.dot ∅ d 0) 0)

theorem Sticker.trivial_two (h : Sticker O b X)
    (hb : ∀ i, 0 < b i) (hd : d.2 = 0) (hw : ∀ i, 0 ≤ (t).w d i)
    {x y : ℕ} (ne : x ≠ y)
    (hs : Infinitesimal (probe I ((t).w d x * (t).w d y)))
    (hl : ∀ i, i ≠ x → i ≠ y → Limited (probe I ((t).w d i))) :
    X.dot ∅ d 0 = ⊥ := by
  let s := insert x (insert y ((t).shift d).support)
  apply h.trivial hb hd hw s
    (fun _ hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))
  rw [probe_mul] at hs
  rw [← Finset.mul_prod_erase _ _ (show x ∈ s by simp [s]),
      ← Finset.mul_prod_erase _ _ (show y ∈ s.erase x by simp [s, ne.symm]), ← mul_assoc]
  exact hs.mul_limited (limit_prod fun _ hi =>
    hl _ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1)

theorem Sticker.trivial_poly (h : Sticker O b X)
    (hb : ∀ i, 0 < b i) (hd : d.2 = 0) (hw : ∀ i, 0 ≤ (t).w d i)
    (x : ℕ) (hs : Negligible N (probe I ((t).w d x)))
    (hl : ∀ i, POL (probe I ((t).w d i))) :
    X.dot ∅ d 0 = ⊥ := by
  apply h.trivial hb hd hw (insert x _) (Finset.subset_insert _ _)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_insert_self ..)]
  exact (hs.mul_moderate (pol_prod _ _ hl)).infinitesimal


theorem probe_mono : Monotone (probe I) := by
  intro x y h
  unfold probe; ultra
  exact (((draw x).le (draw y)).mp h).mono fun _ he => he _

def probeHom (I : Batch) : HB I →+* HR where
  toFun := probe I
  map_mul' := probe_mul
  map_one' := by rw [probe_draw HB.draw_one]; ultra; simp
  map_zero' := by rw [probe_draw draw_zero]; ultra; simp
  map_add' x y := by rw [probe_draw ((draw x).add (draw y))]; unfold probe; ultra; simp

theorem limited_probe {x : HB I} (hx : 0 ≤ x) (hl : x ≪ₙ 1) : Limited (probe I x) := by
  have : 0 ≤ probeHom I x := (map_zero (probeHom I)).symm.trans_le (probe_mono hx)
  obtain ⟨n, hn⟩ := hl.bound
  change Limited (probeHom I x)
  rw [limited_iff, abs_of_nonneg this]
  refine ⟨n, le_trans (show _ ≤ probeHom I _ from probe_mono hn) ?_⟩
  simp

theorem inf_probe {x : HB I} (hx : 0 ≤ x) (hl : x ≪ₚ 1) : Infinitesimal (probe I x) := by
  have : 0 ≤ probeHom I x := (map_zero (probeHom I)).symm.trans_le (probe_mono hx)
  change Infinitesimal (probeHom I x)
  rw [infinitesimal_iff, abs_of_nonneg this]
  intro n
  have h : probeHom I ((2*n) • x) ≤ probeHom I 1 := probe_mono (hl.bound _)
  simp [mul_assoc, map_ofNat] at h
  linarith


theorem Sticker.small (h : Sticker O b X)
    (hb : ∀ i, 0 < b i) (hd : d.2 = 0) (hw : ∀ i, 0 ≤ (t).w d i)
    {x y : ℕ} (ne : x ≠ y)
    (hs : (t).w d x * (t).w d y ≪ₚ 1)
    (hl : ∀ i, i ≠ x → i ≠ y → (t).w d i ≪ₙ 1) :
    X.dot ∅ d 0 = ⊥ :=
  h.trivial_two hb hd hw ne (inf_probe (mul_nonneg (hw _) (hw _)) hs)
    (fun i x y => limited_probe (hw _) (hl i x y))

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
