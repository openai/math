module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Integer


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology

open scoped FastPack

variable [Scale]

namespace Deck

/-! ## Character extraction -/

/-- Character independence, retaining the norm. -/
private theorem orthogonal {ι G : Type} [Add G] (S : Set G) (hn : S.Nonempty)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (e : ι → G → 𝓒) (unit : ∀ i x, ‖e i x‖ = 1)
    (add : ∀ i x y, e i (x + y) = e i x * e i y)
    (sep : ∀ i j, i ≠ j → ∃ y ∈ S, ‖e i y - e j y‖ = 1)
    {r : ℝ} (c : ι → 𝓒) {s : Finset ι} {i : ι} (hi : i ∈ s)
    (h : ∀ x ∈ S, ‖∑ j ∈ s, e j x * c j‖ ≤ r) : ‖c i‖ ≤ r := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases k : ∃ j ∈ s, i ≠ j
    · obtain ⟨j, hj, hne⟩ := k
      obtain ⟨y, hy, hsep⟩ := sep i j hne
      rw [← one_mul ‖c i‖, ← hsep, ← norm_mul]
      apply ih (s.erase j) (Finset.erase_ssubset hj) (fun a => (e a y - e j y) * c a)
        (Finset.mem_erase.mpr ⟨hne, hi⟩)
      intro x hx
      rw [Finset.sum_erase_eq_sub hj, sub_self, zero_mul, mul_zero, sub_zero]
      have hd a : e a x * ((e a y - e j y) * c a) =
          e a (x + y) * c a - e j y * (e a x * c a) := by rw [add]; ring
      simp_rw [hd, Finset.sum_sub_distrib, ← Finset.mul_sum]
      refine um_sub (h _ (hs x hx y hy)) ?_
      simpa [unit] using h x hx
    · push Not at k
      have : s = {i} := Finset.ext fun j =>
        by rw [Finset.mem_singleton]; exact ⟨fun hj => (k j hj).symm, fun he => he.symm ▸ hi⟩
      obtain ⟨x, hx⟩ := hn
      simpa [this, unit] using h x hx

private abbrev δ := ‖kd‖⁻¹

private theorem δ_lt : δ < 1 := by tfast
private theorem δ_pos : 0 < δ := by tfast

/-- Short translations in time, arbitrary in the two angles. -/
private def transSet : Set (𝓡 × 𝓡 × 𝓡) := {v | ‖v.1‖ ≤ δ}

private def arg (v : 𝓡 × 𝓡 × 𝓡) : Label →+ 𝓡 :=
  Label.angles v.2.1 v.2.2 - v.1 • Label.ω

@[local simp]
private theorem arg_apply (v) (i) :
    arg v i = Label.m i * v.2.1 + i.2 * v.2.2 - Label.ω i * v.1 := by
  rw [mul_comm (Label.ω i)]
  rfl

private theorem arg_hit {i : Label} (hi : i ≠ 0) {p : 𝓡} (hp : ‖p‖ ≤ 1) :
    ∃ v ∈ transSet, arg v i = p := by
  by_cases hl : Label.low i
  · by_cases hm : Label.m i = 0
    · have hr : i.2 ≠ 0 := fun h => hi (Prod.ext (Prod.ext hl hm) h)
      refine ⟨(0, 0, p / i.2), norm_zero.trans_le δ_pos.le, ?_⟩
      simp [mul_div_cancel₀, hr]
    · refine ⟨(0, p / Label.m i, 0), norm_zero.trans_le δ_pos.le, ?_⟩
      simp [mul_div_cancel₀, hm]
  · refine ⟨(-(p / Label.ω i), 0, 0), ?_, ?_⟩
    · change ‖-(p / Label.ω i)‖ ≤ δ
      rw [norm_neg, norm_div]
      have big : ‖kd‖ ≤ ‖Label.ω i‖ := by
        rw [Label.norm_ω_eq_norm_k hl]
        exact Width.narrow.nonlow_norm_κ hl
      exact (div_le_div₀ zero_le_one hp (by tfast) big).trans (one_div _).le
    · simp [mul_div_cancel₀, hl]

/-- It suffices to test sectors given by short translations. -/
private theorem detected {f : Pack Label 𝓒} {r : ℝ}
    (h : ∀ v ∈ transSet, ‖Pack.sector (arg v) f‖ ≤ r) : ‖f‖ ≤ r := by
  have hz : 0 ∈ transSet := norm_zero.trans_le δ_pos.le
  refine Pack.norm_le fun i => le_of_forall_gt_imp_ge_of_dense ?_
  intro R hR
  -- Truncate the packet.
  have hpos : 0 < R := ((norm_nonneg _).trans (h 0 hz)).trans_lt hR
  obtain ⟨s, hs, hcut⟩ := ((eventually_ge_atTop {i}).and
    ((Metric.tendsto_nhds.mp f.hasSum) R hpos)).exists
  refine orthogonal transSet ⟨0, hz⟩ (fun _ hx _ hy => um_add hx hy)
    (fun j v => wave (arg v j)) (fun _ _ => norm_wave _) ?_ ?_
    f (hs (Finset.mem_singleton_self i)) ?_
  · intro j v w
    rw [← wave_add]
    congr 1; simp; ring
  · -- Distinguish each pair by a short translation.
    intro j k hjk
    obtain ⟨v, hv, e⟩ := arg_hit (sub_ne_zero.mpr hjk) norm_cpi.le
    refine ⟨v, hv, ?_⟩
    rw [map_sub, sub_eq_iff_eq_add] at e
    rw [e, wave_add, wave_cpi, ← sub_one_mul, show (-1 : 𝓒) - 1 = -2 by ring]
    simp
  · intro v hv
    let g := ∑ j ∈ s, Pack.single j (f j)
    have : ‖Pack.sector (arg v) g‖ ≤ R := by
      refine um_stay ((h _ hv).trans hR.le) ?_
      rw [← map_sub]
      exact (Pack.norm_sector_le ..).trans ((dist_eq_norm ..).symm.trans_le hcut.le)
    simpa only [g, map_sum, Pack.sector_single, smul_eq_mul] using this

end Deck

namespace Pack

theorem norm_le_sector {f : Pack Label 𝓒} {r : ℝ}
    (h : ∀ χ, ‖sector χ f‖ ≤ r) : ‖f‖ ≤ r :=
  Deck.detected (fun _ _ => h _)

theorem ext_sector {f g : Pack Label 𝓒} (h : ∀ χ, sector χ f = sector χ g) : f = g :=
  sub_eq_zero.mp (norm_le_zero_iff.mp (norm_le_sector (by simp [h])))

end Pack

namespace Packet
open Pack

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

theorem norm_le_sector {f : Packet b} {r : ℝ}
    (h : ∀ χ, ‖sector χ f‖ ≤ r) : ‖f‖ ≤ r := by
  refine norm_le_ev fun x hx => Pack.norm_le_sector fun χ => ?_
  rw [← sector_apply]
  exact (TrigonometricField.norm_apply_le ..).trans (h χ)

theorem ext_sector {f g : Packet b} (h : ∀ χ, sector χ f = sector χ g) : f = g :=
  sub_eq_zero.mp (norm_le_zero_iff.mp (norm_le_sector (by simp [h])))

end Packet

namespace Deck

open HarmonicTransfer.Frame

/-! ## Two-angle play -/

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {p : Tile X} {b : Tile Y}

/-- Freedom of the angular coordinates. -/
class Full (d : Deck p b) : Prop where
  full : ∀ y ∈ b.dom, ∀ a r, ∃ x ∈ p.dom, d.base x = y ∧ d.θ x = a ∧ d.ψ x = r

instance full_deckS : Full deckS :=
  ⟨fun y hy a r => ⟨((y, a), r), physS_mem.mpr hy, rfl, rfl, rfl⟩⟩

instance {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    (d : Deck p b) [d.Full] (c : Tile Z) : (d.prod c).Full where
  full y hy a r := by
    obtain ⟨x, hx, he, hθ, hψ⟩ := Full.full (d := d) _ hy.1 a r
    exact ⟨(x, y.2), ⟨hx, hy.2⟩, Prod.ext he rfl, hθ, hψ⟩

variable [Frame Y] [Panel b]

private theorem step {y : Y} (hy : y ∈ b.dom) {s : 𝓡} (hs : ‖s‖ < 1) :
    y + s • et ∈ b.dom := by
  have h : ‖t y + s - t y‖ ≤ Time.radius := by
    rw [add_sub_cancel_left]
    exact hs.le.trans (Real.one_le_exp (by norm_num))
  exact Panel.step_et_mem hy (Time.shift (Panel.t_dom hy) h)

variable {w : Width} {m : ℝ}

/-- Freeze the envelope for a short translation. -/
private theorem freeze {f : TrigonometricField b} {i : Label}
    (hf : TrigonometricField.TSlow w i f) {y : Y} (hy : y ∈ b.dom)
    (h : ∀ s : 𝓡, ‖s‖ < 1 → ‖f (y + s • et)‖ ≤ m) {s : 𝓡} (hs : ‖s‖ ≤ δ) :
    ‖f (y + s • et) - wave (-(Label.ω i * s)) * f y‖ ≤ δ * m := by
  let g := TrigonometricField.tenv i f
  have eq : g (y + s • et) - g y =
      wave (Label.ω i * (t y + s)) * (f (y + s • et) - wave (-(Label.ω i * s)) * f y) := by
    unfold g
    rw [TrigonometricField.tenv_apply _ _ hy,
      TrigonometricField.tenv_apply _ _ (step hy (hs.trans_lt δ_lt)), mul_sub,
      ← mul_assoc, ← wave_add]
    simp [mul_add]
  suffices ‖g (y + s • et) - g y‖ ≤ δ * m by simpa [eq] using this
  have rate : TrigonometricField.Rate et (fun _ => 1) g :=
    hf.rate.mono (fun _ _ => w.tRate_pos.le) (fun _ _ => w.tRate_lt_one.le)
  -- On this line the envelope is analytic on the unit disc.
  have := b.model
  obtain ⟨M, r⟩ := rate
  have disc := BDisc.of_cjet_line b.isOpen g.reg
    (fun _ hx => (TrigonometricField.rateAt_one_iff_cjet hx).mp (r _ hx))
    (mem_singleton _) (fun _ => step hy)
  have small : BDisc (fun t : 𝓡 => g (y + t • et)) m :=
    ⟨disc.tate, fun {t} ht => (TrigonometricField.norm_tenv_apply ..).trans_le (h t ht)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs small.nonneg)
  simpa using small.norm_sub_le (hs.trans_lt δ_lt) (y := 0) (by simp)

variable (d : Deck p b) [d.Full] {f g : Packet b} {y : Y} {r : ℝ}

private theorem improve (hf : Packet.TSlow w f) (hy : y ∈ b.dom)
    (hm : ∀ s : 𝓡, ‖s‖ < 1 → ∀ i, ‖f i (y + s • et)‖ ≤ m)
    (h : ∀ s : 𝓡, ‖s‖ < 1 → ∀ x ∈ p.dom, d.base x = y + s • et → ‖d.play f x‖ ≤ r)
    (i : Label) : ‖f i y‖ ≤ max r (δ * m) := by
  change ‖Packet.ev y f i‖ ≤ _
  refine le_trans (Pack.norm_apply_le ..) (detected ?_)
  intro v hv
  -- With the corresponding angles at a nearby time,
  -- we can play the sector within a freezing error.
  change ‖v.1‖ ≤ δ at hv
  obtain ⟨x, hx, he, hθ, hψ⟩ := Full.full (d := d) _ (step hy (hv.trans_lt δ_lt)) v.2.1 v.2.2
  have near : ‖d.play f x - Pack.sector (arg v) (Packet.ev y f)‖ ≤ δ * m := by
    rw [← ((d.hasSum_play_apply f hx).sub (Pack.hasSum_sector ..)).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun j => ?_
    rw [Packet.ev_apply, he, hθ, hψ, arg_apply, sub_eq_add_neg _ (Label.ω j * _),
      wave_add _ (-_), smul_eq_mul, mul_assoc, ← mul_sub, norm_mul, norm_wave, one_mul]
    exact freeze (hf j) hy (fun _ ht => hm _ ht j) hv
  exact um_stay ((h _ (hv.trans_lt δ_lt) x hx he).trans (le_max_left ..))
    ((um_symm near).trans (le_max_right ..))

/-- Local packet recovery: a bound on the physical field on a short
time interval for all angles bounds every coefficient. -/
theorem norm_apply_le_of_norm_play (hf : Packet.TSlow w f) (hy : y ∈ b.dom)
    (h : ∀ s : 𝓡, ‖s‖ < 1 → ∀ x ∈ p.dom, d.base x = y + s • et → ‖d.play f x‖ ≤ r)
    (i : Label) : ‖f i y‖ ≤ r := by
  let S := {b | ∃ s : 𝓡, ‖s‖ < 1 ∧ ∃ j, ‖f j (y + s • et)‖ = b}
  have hb : BddAbove S := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact Packet.norm_at_le ..
  have hi : ‖f i y‖ ∈ S := ⟨0, by simp, i, by simp⟩
  have hr : 0 ≤ r := by
    obtain ⟨x, hx, he, _⟩ := Full.full (d := d) y hy 0 0
    exact (norm_nonneg _).trans (h 0 (by simp) x hx (by simpa using he))
  -- Bootstrap using the supremum of all the tested coefficient values.
  have hh : sSup S ≤ max r (δ * sSup S) := by
    apply csSup_le (Set.nonempty_of_mem hi)
    rintro _ ⟨s, hs, j, rfl⟩
    refine d.improve hf (step hy hs) ?_ ?_ j
    · intro t ht k
      rw [add_assoc, ← add_smul]
      exact le_csSup hb ⟨_, um_add_lt hs ht, k, rfl⟩
    · intro t ht x hx he
      rw [add_assoc, ← add_smul] at he
      exact h _ (um_add_lt hs ht) x hx he
  refine (le_csSup hb hi).trans ?_
  by_contra! hlt
  exact hh.not_gt (max_lt hlt
    (mul_lt_of_lt_one_left (hr.trans_lt hlt) δ_lt))

theorem apply_zero (hf : Packet.TSlow w f) (hy : y ∈ b.dom)
    (h : ∀ s : 𝓡, ‖s‖ < 1 → ∀ x ∈ p.dom, d.base x = y + s • et → d.play f x = 0)
    (i : Label) : f i y = 0 :=
  norm_le_zero_iff.mp (d.norm_apply_le_of_norm_play hf hy
    (fun _ hs x hx he => norm_le_zero_iff.mpr (h _ hs x hx he)) i)

theorem apply_congr (hf : Packet.TSlow w f) (hg : Packet.TSlow w g) (hy : y ∈ b.dom)
    (h : ∀ s : 𝓡, ‖s‖ < 1 → ∀ x ∈ p.dom, d.base x = y + s • et → d.play f x = d.play g x)
    (i : Label) : f i y = g i y :=
  sub_eq_zero.mp (d.apply_zero (hf.sub hg) hy
    (fun _ hs x hx he => by simp [h _ hs x hx he]) i)

theorem norm_play (hf : Packet.TSlow w f) : ‖d.play f‖ = ‖f‖ := by
  refine le_antisymm (d.norm_play_le f) (Packet.norm_le ?_)
  intro i _ hy
  exact d.norm_apply_le_of_norm_play hf hy (fun _ _ _ _ _ => TrigonometricField.norm_apply_le ..) i

theorem dist_play (hf : Packet.TSlow w f) (hg : Packet.TSlow w g) :
    dist (d.play f) (d.play g) = dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, d.norm_play (hf.sub hg)]

theorem play_inj (hf : Packet.TSlow w f) (hg : Packet.TSlow w g) :
    d.play f = d.play g ↔ f = g := by
  rw [← dist_eq_zero, d.dist_play hf hg, dist_eq_zero]

theorem isClosed_image {s : Set (Packet b)} (hs : IsClosed s) (h : ∀ f ∈ s, Packet.TSlow w f) :
    IsClosed (d.play '' s) := by
  have := hs.completeSpace_coe
  have hi : Isometry (fun f : s => d.play f) :=
    Isometry.of_dist_eq (fun f g => d.dist_play (h _ f.property) (h _ g.property))
  simpa only [range_comp, Subtype.range_coe] using
    (show IsClosed (range (d.play ∘ ((↑) : s → Packet b))) from hi.isClosedEmbedding.isClosed_range)

open Classical in
/-- Invert on the slow packet subspace. -/
def recover (u : TrigonometricField p) : Packet b :=
  if h : ∃ f, Packet.TSlow .wide f ∧ d.play f = u then h.choose else 0

theorem recover_play (hf : Packet.TSlow w f) : d.recover (d.play f) = f := by
  have hw : Packet.TSlow .wide f := by cases w; exact hf.widen; exact hf
  have h : ∃ g, Packet.TSlow .wide g ∧ d.play g = d.play f := ⟨f, hw, rfl⟩
  rw [recover, dite_eq_left h]
  exact (d.play_inj h.choose_spec.1 hw).mp h.choose_spec.2

/-- Preservation **and** reflection of analytic discs. -/
theorem disc_play {p' : 𝓡 → Packet b} (h : ∀ z, ‖z‖ < 1 → Packet.TSlow w (p' z)) :
    Disc (fun z => d.play (p' z)) ↔ Disc p' := by
  let L := d.play.restrictScalars 𝓡
  refine ⟨fun hd => ?_, fun hd => hd.map L⟩
  let S : Submodule 𝓡 (Packet b) :=
    { carrier := {f | Packet.TSlow w f}
      zero_mem' := Packet.TSlow.zero
      add_mem' := Packet.TSlow.add
      smul_mem' := fun c _ hf => Packet.TSlow.smul hf c }
  have bound f (hf : f ∈ S) : ‖f‖ ≤ ‖L f‖ * 1 :=
    (d.norm_play (w := w) (f := f) hf).symm.trans_le (mul_one _).ge
  obtain ⟨v, hv, e⟩ := Disc.lift_of_detect (f := p') S h L one_pos bound hd
  exact (hv.map S.subtypeL).congr e

theorem rigOn_play {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    {u : Z → Packet b} {s : Set Z} (h : ∀ z ∈ s, Packet.TSlow w (u z)) :
    RigOn (fun z => d.play (u z)) s ↔ RigOn u s := by
  unfold RigOn
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hr =>
    d.disc_play (fun z hz => h _ (hr z hz))

end Deck

/-! ## Preservation and recovery of silence -/

namespace Deck
open HarmonicTransfer.Frame

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]
  {p : Tile X} {b : Tile Y} {f : Packet b}
  {d : Deck p b}

theorem silent_play (ht : ∀ x, t (d.base x) = t x) (hs : Packet.Silent f) :
    TrigonometricField.Silent (d.play f) :=
  fun x hx he => d.play_apply_eq_zero hx fun i => hs i _ (d.dom hx) (by rwa [ht])

theorem silent_play_iff [d.Full] [Panel b] (ht : ∀ x, t (d.base x) = t x)
    {w} (hf : Packet.TSlow w f) : TrigonometricField.Silent (d.play f) ↔ Packet.Silent f := by
  refine ⟨fun h i y hy he => d.apply_zero hf hy (fun s hs x hx hxy => ?_) i, silent_play ht⟩
  apply h _ hx (he.shift_small _)
  rw [← ht, hxy, map_add, add_sub_cancel_left]
  simpa using hs.trans_le (show 1 ≤ ‖emissionTimescale‖ by tfast)

end Deck

namespace Packet

variable {w : Width}

theorem Silent.playQ {f : Qpkt} (hs : Silent f) : TrigonometricField.Silent (playQ f) :=
  Deck.silent_play (d := deckQ) (fun _ => rfl) hs

theorem silent_playQ_iff {f : Qpkt} (hf : TSlow w f) :
    TrigonometricField.Silent (playQ f) ↔ Silent f :=
  Deck.silent_play_iff (d := deckQ) (fun _ => rfl) hf

theorem Silent.playY {f : Ypk} (hs : Silent f) : TrigonometricField.Silent (playY f) :=
  Deck.silent_play (d := deckY) (fun _ => rfl) hs

theorem silent_playY_iff {f : Ypk} (hf : TSlow w f) :
    TrigonometricField.Silent (playY f) ↔ Silent f :=
  Deck.silent_play_iff (d := deckY) (fun _ => rfl) hf

theorem Silent.playS {f : Skt} (hs : Silent f) : TrigonometricField.Silent (playS f) :=
  Deck.silent_play (d := deckS) (fun _ => rfl) hs

theorem silent_playS_iff {f : Skt} (hf : TSlow w f) :
    TrigonometricField.Silent (playS f) ↔ Silent f :=
  Deck.silent_play_iff (d := deckS) (fun _ => rfl) hf

end Packet
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
