module

public import OAI.NumberTheory.Langlands.Bose.Chord
import OAI.NumberTheory.Langlands.Bose.Denominator

/-! # Chord and exact lenses -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Denominator
open Tensor Filter Topology

private theorem chord {f g : Space → ℝ} (pf : IsPL f) (pg : IsPL g)
    {h k} (hf : h ≤ f) (kg : k ≤ g) (ef : h =ᶠ[𝓝 0] f) (eg : k =ᶠ[𝓝 0] g) :
    ∃ l r : Lens Space, l.Upgrade h f ∧ r.Upgrade k g ∧
      ∀ {a c : ℝ}, 0 ≤ a → 0 ≤ c → a+c = 1 →
        ∃ m : Lens Space,
          m.Upgrade (fun z => a * h z + c * k z) (fun z => a * f z + c * g z) ∧
          ∀ b {A} [CommRing A] (y : A),
            Sheet.Blend a c (l.sheet b y) (r.sheet b y) (m.sheet b y) := by
  let U := {z | h z = f z ∧ k z = g z}
  have hu : U ∈ 𝓝 0 := ef.and eg
  have h0 : 0 ∈ U := mem_of_mem_nhds hu
  obtain ⟨s, hs, t, ht, eq⟩ := pf.exists_aff_chord pg
  have : Nonempty (↥t) := ht.to_subtype
  let D : Fan Space := ⟨↥t, Subtype.val⟩
  have d (z) : t.sup' ht (fun e => aff e z) = D.prof z := by
    refine le_antisymm (Finset.sup'_le _ _ fun e he => Fan.le_prof (D.mem ⟨_, he⟩) z)
      (Fan.prof_le ?_)
    rintro _ ⟨⟨e, he⟩, rfl⟩
    exact Finset.le_sup' (fun e => aff e z) he
  simp_rw [d] at eq
  obtain ⟨m, v, lt, ge, le⟩ := make hu D
  refine ⟨lens m (s.toList.map Prod.fst), lens m (s.toList.map Prod.snd),
    upgrade (hs := hs) h0 v lt ge le ?_ hf (fun _ hz => hz.1),
    upgrade (hs := hs) h0 v lt ge le ?_ kg (fun _ hz => hz.2), ?_⟩
  · simpa using eq 1 0 (by norm_num) le_rfl (by norm_num)
  · simpa using eq 0 1 le_rfl (by norm_num) (by norm_num)
  · intro a c ha hc e
    refine ⟨lens m (s.toList.map (fun p => a • p.1 + c • p.2)),
      upgrade (hs := hs) (e := fun p => a • p.1 + c • p.2) (f := fun z => a*f z+c*g z)
        h0 v lt ge le (eq _ _ ha hc e) ?_ ?_, ?_⟩
    · intro z
      exact add_le_add (mul_le_mul_of_nonneg_left (hf _) ha) (mul_le_mul_of_nonneg_left (kg _) hc)
    · intro z hz; rw [hz.1, hz.2]
    · intro b A _ y
      exact lens_blend b e m s.toList y

open Analysis.Langlands.Square

private theorem down {B f a c} (h : InBand a c B f) :
    ∃ l : Lens ℂ, l.Upgrade B f := by
  let π := WithLp.sndL 2 ℝ ℝ ℂ
  have le : (fun z => B (π z)) ≤ fun z => f (π z) := fun _ => h.le _
  have near : (fun z => B (π z)) =ᶠ[𝓝 0] fun z => f (π z) := by
    have ha : D (π 0) < a := by simpa using h.pos
    filter_upwards [((continuous_D.comp π.continuous).tendsto 0).eventually
      (gt_mem_nhds ha)] with z hz
    exact (le z).eq_or_lt.resolve_right (fun u => hz.not_ge (h.mem _ u).1.le)
  have pf := h.pl.comp_linear π.toLinearMap
  obtain ⟨l, _, hl, _⟩ := chord pf pf le le near near
  refine ⟨l.map (fun e => (e.1.snd, e.2)),
    hl.map (pt 0) rfl (fun _ => id) (fun _ => strictMono_id) ?_⟩
  intro e z
  simp [aff]

public theorem provedChord : ChordAPI where
  chord := chord
  window := by
    intro B f a c h
    unfold windowLens
    split
    · subst f
      exact ⟨Lens.valid_nil _, rfl⟩
    · refine (Lens.upgrade_get (down h)).map (fun z : Space => z.snd)
        rfl (fun _ => id) (fun _ => strictMono_id) ?_
      intro e z
      simp [aff]

end OAI.NumberTheory.Langlands.Bose
