module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hinge
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.SwitchScale
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Shave
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Solid

/-!
# Connected compensating family
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Filter Multiplicative
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace Packets

variable {K : OpenNormalSubgroup G} {g : G} {B : ℝ}

private abbrev X := ℝ × ℝ

private theorem local_bound {M : ℝ} (a b : X → Seam G) (x : X)
    (ca : Continuous (fun z : X × TimeGroup G => a z.1 z.2))
    (cb : Continuous (fun z : X × TimeGroup G => b z.1 z.2))
    (ha : ∀ y, (a y).Solid K g) (hb : ∀ y, (b y).Solid K g)
    (box : ∃ T, ∀ᶠ y in 𝓝 x, (a y).InBox T ∧ (b y).InBox T)
    (hs : (a x).Short B) (gain : M < (a x - b x).mass) :
    ∃ c d : Seam G, c.Solid K g ∧ c.Short B ∧ 0 ≤ d ∧ HasCompactSupport d ∧
    M < (c-d).mass ∧ ∀ᶠ y in 𝓝 x, c ≤ a y ∧ b y ≤ d := by
  obtain ⟨T, ht⟩ := box
  obtain ⟨ax, bx⟩ := ht.self_of_nhds
  obtain ⟨e, he, high⟩ := Seam.canopy K g (le_max_right T 0)
  have spare : ∀ᶠ d in 𝓝 (0 : ℝ), M < (a x - b x).mass - 3*d*e.mass :=
    (show Continuous (fun d : ℝ => (a x - b x).mass - 3*d*e.mass) by fun_prop).continuousAt.eventually
      (eventually_gt_nhds (by simpa using gain))
  obtain ⟨δ, hδ, gd⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (spare.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  change 0 < δ at hδ
  obtain ⟨c, hc⟩ := (a x).shaved hδ
  have sub z (hz : c z ≠ 0) : a x z ≠ 0 :=
    ((hc.nonneg z).trans_lt (lt_add_of_pos_right _ hδ) |>.trans_le (hc.gap z hz)).ne'
  have hd := (hb x).add (he.smul hδ.le)
  refine ⟨c, _, ⟨hc.nonneg, hc.compact, hc.level (ha x).level,
    fun z hz => (ha x).mono z (sub z hz)⟩, hs.sub sub, hd.nonneg, hd.compact, ?_, ?_⟩
  · have le : a x ≤ c + (2*δ) • e := by
      intro z
      by_cases h : a x z = 0
      · rw [h]
        exact add_nonneg (hc.nonneg z) (mul_nonneg (by positivity) (he.nonneg z))
      · rw [Seam.add_apply, Seam.smul_apply,
          high z ((ax z h).trans (le_max_left ..)) ((ha x).mono z h), mul_one]
        exact hc.near _
    have hm := Seam.mass_mono le
    rw [map_add, map_smul, smul_eq_mul] at hm
    rw [map_sub] at gd
    rw [map_sub, map_add, map_smul, smul_eq_mul]
    linarith
  · let R : Set (Multiplicative ℝ) := {t | t.toAdd ∈ Set.Icc (-T) T}
    let S : Set (TimeGroup G) := R ×ˢ Set.univ
    have hcS : IsCompact S := (show IsCompact R from
      show IsCompact (Set.Icc (-T) T) from isCompact_Icc).prod isCompact_univ
    let U := {z : X × TimeGroup G | a x z.2 - a z.1 z.2 < δ} ∩
      {z : X × TimeGroup G | b z.1 z.2 - b x z.2 < δ}
    have ho : IsOpen U :=
      (isOpen_lt (((a x).continuous.comp continuous_snd).sub ca) continuous_const).inter
        (isOpen_lt (cb.sub ((b x).continuous.comp continuous_snd)) continuous_const)
    have su : ({x} : Set X) ×ˢ S ⊆ U := by
      rintro ⟨y,z⟩ ⟨hy, -⟩
      change y = x at hy
      simp [U, hy, hδ]
    obtain ⟨V,W,hV,-,Vx,hW,hh⟩ := generalized_tube_lemma isCompact_singleton hcS ho su
    filter_upwards [ht, hV.mem_nhds (Vx rfl)] with y ht' hy
    have htube z (hz : |z.1.toAdd| ≤ T) : a x z - a y z < δ ∧ b y z - b x z < δ :=
      hh (a := (y,z)) ⟨hy, hW ⟨abs_le.mp hz, trivial⟩⟩
    constructor
    · intro z
      by_cases h : c z = 0
      · rw [h]
        exact (ha y).nonneg z
      · linarith [(htube z (ax z (sub z h))).1, hc.gap z h]
    · intro z
      by_cases h : b y z = 0
      · rw [h]
        exact hd.nonneg z
      · have hz := ht'.2 z h
        rw [Seam.add_apply, Seam.smul_apply, high z (hz.trans (le_max_left ..)) ((hb y).mono z h)]
        linarith [(htube z hz).2]

variable {P : Packets G}

theorem Hinge.swing (h : P.Hinge K g B) (M : ℝ) : Nonempty (P.Swing K g B M) := by
  obtain ⟨p, q, hp, hq, hs, ⟨u,v,allow,hh₁,hh₂⟩, l,r,c,hl,hc,top⟩ := h
  let d := min ((p-q).mass-u) ((p-q).flip.mass-v)
  have hd : 0 < d := lt_min (sub_pos.mpr hh₁) (sub_pos.mpr hh₂)
  obtain ⟨D, hD, hM⟩ := exists_gt (max 0 (M / d)) |>.imp fun _ => max_lt_iff.mp
  rw [div_lt_iff₀ hd] at hM
  let s (x : X) := (D + |x.2|) * exp |x.1/2|
  let f (p : Seam G) (x : X) := s x • p.translate x.1
  have sp (x) : 0 < s x := by dsimp [s]; positivity
  have ha x : (f p x).Solid K g := (hp.translate _).smul (sp x).le
  have hb x : (f q x).Solid K g := (hq.translate _).smul (sp x).le
  have short x : (f p x).Short B := (hs.translate _).smul _
  have su (x : X) (y : ℝ) (hy : -y ≤ |x.1/2|) : D + |x.2| ≤ s x * exp y := by
    dsimp [s]
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))
  have core (x : X) (y m u : ℝ) (hy : -y ≤ |x.1/2|) (h : d ≤ m-u) :
      s x * (exp y * u) + M < s x * (exp y * m) := by
    have hi : D ≤ s x * exp y := (le_add_of_nonneg_right (abs_nonneg _)).trans (su x y hy)
    have hz := hM.trans_le (mul_le_mul hi h hd.le (hD.le.trans hi))
    linarith
  have gain x : ∃ u v, P.Allows (f q x - f p x) u v ∧
      u + M < (f p x - f q x).mass ∧ v + M < (f p x - f q x).flip.mass := by
    dsimp [f]
    rw [← smul_sub, ← smul_sub, ← map_sub, ← map_sub]
    refine ⟨_, _, (allow.translate x.1).smul (sp x).le, ?_⟩
    rw [map_smul, map_smul, map_smul, Seam.flip_translate,
      Seam.mass_translate, Seam.mass_translate, neg_div, neg_neg]
    exact ⟨core _ _ _ _ (by rw [neg_neg]; exact le_abs_self _) (min_le_left ..),
      core _ _ _ _ (neg_le_abs _) (min_le_right ..)⟩
  obtain ⟨U, hU⟩ := Seam.exists_box hp.compact
  obtain ⟨V, hV⟩ := Seam.exists_box hq.compact
  refine ⟨⟨_, _, ha, hb, short, gain, ?_, ?_, ?_⟩⟩
  · have cf (p : Seam G) : Continuous (fun z : X × TimeGroup G => f p z.1 z.2) := by
      simp only [f, s, Seam.smul_apply, Seam.translate_apply]
      refine Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) (p.continuous.comp ?_))
      unfold advance
      fun_prop
    intro x
    obtain ⟨_, _, hw, hw', -⟩ := gain x
    refine local_bound _ _ _ (cf p) (cf q) ha hb ?_ (short x)
      (lt_of_le_of_lt (le_add_of_nonneg_left hw.nonneg) hw')
    obtain ⟨K', hK'⟩ := exists_gt |x.1|
    refine ⟨max U V + K', ?_⟩
    filter_upwards [continuous_fst.abs.continuousAt.eventually (eventually_lt_nhds hK')] with y hy
    exact ⟨((hU.translate _).smul _).mono (add_le_add (le_max_left ..) hy.le),
      ((hV.translate _).smul _).mono (add_le_add (le_max_right ..) hy.le)⟩
  · refine ⟨(2*V+1, 0), (0, 0), fun z w hz hw => ?_⟩
    have h1 := (abs_le.mp (hV.translate_at (2*V+1) z (right_ne_zero_of_mul hz))).1
    have h2 := (abs_le.mp (hV.translate_at 0 w (right_ne_zero_of_mul hw))).2
    exact le_trans (by linarith) (le_abs_self _)
  · let δ := (r-l)/3
    refine ⟨δ, by unfold δ; linarith, ?_⟩
    rintro w - wk ⟨m,n,len,supp⟩
    let x : X := (m-l-δ, w.weight 0 / c)
    have win z (hz : w z ≠ 0) {z' : TimeGroup G} (h : |z.1.toAdd - z'.1.toAdd| ≤ δ) :
        (advance (-x.1) z').1.toAdd ∈ Set.Icc l r := by
      rw [advance_time]
      obtain ⟨h1,h2⟩ := supp z hz
      obtain ⟨h3,h4⟩ := abs_le.mp h
      dsimp [x, δ] at *
      constructor <;> linarith
    refine ⟨x, ?_, ?_⟩
    · intro z
      by_cases hz : w z = 0
      · rw [hz]; exact (ha x).nonneg z
      · have h0 := (top _ (win z hz (z' := z) (by rw [sub_self, abs_zero]; dsimp [δ]; linarith))
          (wk z hz)).1
        have h1 : w.weight 0 ≤ (D + |x.2|) * c :=
          (div_le_iff₀ hc).mp ((le_abs_self x.2).trans (le_add_of_nonneg_left hD.le))
        have h2 : |w z| ≤ w.weight 0 :=
          (w.bound_apply z 0).trans (mul_le_of_le_one_left (w.weight_nonneg _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold cone; positivity))))
        unfold f
        rw [Seam.smul_apply, Seam.translate_apply, ← mul_assoc]
        exact (le_abs_self _).trans (h2.trans (h1.trans (mul_le_mul
          (su _ _ (by rw [neg_neg]; exact le_abs_self _)) h0 hc.le
          (mul_nonneg (sp x).le (Real.exp_pos _).le))))
    · intro z z' hz hz'
      have nz := Seam.support_translate x.1 z' (show q.translate x.1 z' ≠ 0 from
        right_ne_zero_of_mul hz')
      exact le_of_not_gt fun h => nz (top _ (win z hz h.le) (hq.mono _ nz)).2

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
