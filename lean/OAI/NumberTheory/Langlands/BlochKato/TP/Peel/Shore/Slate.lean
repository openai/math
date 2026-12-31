module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Linear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Pass

/-!
# AV Peel: rectangles for interpolation

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Filter
open scoped unitInterval

variable (s : Shore K) (p : Port K)

def look (a b : I) :=
  s.J p.f (a * p.ℓ - p.f) (nib b • p.F)

def page (a b : I) := s.X (s.slip p a b)

@[simp] lemma nib_one : nib 1 = 1 := rfl

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma slip_def (a b) :
    s.slip p a b = p.t - s.film.x (coin K p.q ((1-a) * p.ℓ)) -
      s.film.y (coin K p.q ((1-b) * p.F.moment)) := rfl

@[simp] lemma all_slip : s.slip p 1 1 = p.t := by simp [slip,coin]

@[simp] lemma full : s.page p 1 1 = s.X p.t := by simp [page]

lemma slip_half (a : I) : s.bay p a = s.slip p a (σ a) := by simp [bay,slip]
end

structure Slate (R : Rates K) : Prop where
  fit : s.Fit p
  lit : s.film.Lit R
  marks : s.film.Marks R

namespace Slate

variable {s p} {R : Rates K} (h : s.Slate p R)
include h

lemma u (a b) : s.film.u (s.slip p a b) = a * p.ℓ := by
  rw [slip_def,h.lit.u_y,h.lit.u_x,show s.film.u p.t = p.ℓ from h.fit.x,coin_width]
  ring

lemma v (a b) : s.film.v (s.slip p a b) = b * p.F.moment := by
  rw [slip_def,h.lit.v_y,h.lit.v_x,show s.film.v p.t = p.F.moment from h.fit.y,coin_width]
  ring

lemma placed (a b) : s.Placed p.f 0 (s.slip p a b) := by
  unfold slip
  simpa only [sub_zero] using
    (h.fit.place.sub_x (Stamp.foreign h.fit.spare ((1-a)*p.ℓ))).sub_y
      (Stamp.foreign h.fit.spare ((1-b)*p.F.moment))

lemma page_len (a b) :
    spanLen (s.page p a b) = (p.ℓ * p.F.moment * s.film.f p.t) * a * b := by
  change (s.D.E.length (s.film.w (s.slip p a b))).toReal = _
  rw [h.lit.length,h.u,h.v,max_eq_left (mul_nonneg a.2.1 h.fit.length.le),
    max_eq_left (mul_nonneg b.2.1 h.fit.moment.le),slip_def,h.lit.f_y,h.lit.f_x]
  ring

lemma pm {a b c d} (ab : a ≤ b) (cd : c ≤ d) :
    s.page p a c ≤ s.page p b d := by
  let Q (a : I) (r : ℝ) := coin K p.q ((1-a)*r)
  have z {a b : I} {r} (e : a ≤ b) (t : 0 < r) : 0 ≤ Q a r - Q b r := by
    simpa [Q,coin,sub_smul] using coin_nonneg (K := K) (v := p.q) (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (show (a:ℝ) ≤ b from e) 1) t.le))
  change s.film.w (s.slip p _ _) ≤ s.film.w (s.slip p _ _)

  rw [show s.slip p b d = s.slip p a c + s.film.x (Q a p.ℓ - Q b p.ℓ)
      + s.film.y (Q c p.F.moment - Q d p.F.moment) by
    rw [slip_def,slip_def,map_sub,map_sub]; dsimp only [Q]; abel]
  exact (h.lit.grow_x (z ab h.fit.length) _).trans (h.lit.grow_y (z cd h.fit.moment) _)

lemma jm {a b c d} (ab : a ≤ b) (cd : c ≤ d) :
    s.look p b d ≤ s.look p a c := by
  have e : nib c • p.F ≤ nib d • p.F := by
    intro t
    rw [Profile.smul_apply,Profile.smul_apply]
    exact mul_le_mul_of_nonneg_right cd (Profile.nonneg_apply ..)
  exact (J_anti h.lit (h.fit.gentle.smul _) (h.fit.gentle.smul _) e).trans
    (J_shrink h.lit (sub_le_sub_right
      (mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ b from ab) h.fit.length.le) _))

lemma intoW (a b) : s.page p a b ≤ s.W p.f 0 := (h.placed a b).leW h.lit

lemma intoW' (a b) : s.look p a b ≤ s.W p.f 0 :=
  J_le h.lit (h.fit.gentle.smul _) (by simpa using mul_nonneg a.2.1 h.fit.length.le)

lemma suffix_page (a b) :
    s.page p 1 b ≤ s.page p a b ⊔ s.W (p.f - a*p.ℓ) 0 := by
  let A := ink K (a*p.ℓ)
  let B := coin K p.q ((1-a) * p.ℓ)
  have off : Off sky B :=
    Off.of (coin_nonneg (mul_nonneg (unitInterval.one_minus_nonneg a) h.fit.length.le))
      (Stamp.foreign h.fit.spare _)

  have e : B ⊓ A = 0 :=
    (inf_comm ..).trans (off.coin_inf (mul_nonneg a.2.1 h.fit.length.le))
  have d : s.slip p 1 b - s.film.x B = s.slip p a b := by
    simp [B,slip_def,coin]; abel
  have q := (h.placed 1 b).sub_x (Stamp.ink (a*p.ℓ))
  change s.film.w _ ≤ _
  rw [← h.lit.w_sup_x e, d]
  · exact sup_le_sup le_rfl (q.leW h.lit)
  · rw [d,h.lit.u_x,h.u,ink_width,sub_self]

def spot (s : Shore K) (p : Port K) (a b : I) :=
  s.film.marked (nib b • p.F) (ink K (a*p.ℓ))

lemma net_eq (a b) (z : s.A) :
    z ∈ s.look p a b ↔ ∀ᶠ t in s.net p.f 0, z ∈ spot s p a b t := by
  unfold look
  rw [mem_J h.lit (h.fit.gentle.smul _),add_sub_cancel]
  rfl

lemma rank_cut (a b) : ∀ᶠ t in s.net p.f 0,
    (s.page p a b ⊓ spot s p a b t = ⊥) ∧
      (s.page p a b ⊔ spot s p a b t = s.X t) := by
  obtain ⟨r,m⟩ := (h.fit.gentle.smul (nib b)).exists_rated R
  have pos := mul_nonneg a.2.1 h.fit.length.le
  filter_upwards [(h.placed a b).eventually_later,eventually_wide h.lit (r+a*p.ℓ)]
    with t i v
  have w : s.film.Wide r (t - s.film.x (ink K (a*p.ℓ))) := by
    rw [Film.Wide,h.lit.u_x,h.lit.v_x,ink_width]

    exact ⟨lt_sub_iff_add_lt.mpr v.1,(le_add_of_nonneg_right pos).trans_lt v.2⟩
  obtain ⟨q,d,rfl⟩ := i
  rw [Film.cut, ← add_assoc] at w ⊢
  exact h.marks.critical m ((d.off false).coin_inf pos)
    (.coin _ _ _ (d.off true))
    ((h.u a b).trans coin_width.symm)
    ((h.v a b).trans (Profile.moment_smul p.F (nib b)).symm) w

lemma spot_le {t} (q : s.Placed p.f 0 t) (a b) :
    spot s p a b t ≤ s.look p a b := by
  have k := q.leJ h.lit (h.fit.gentle.smul (nib b)) (a*p.ℓ-p.f)
  rw [add_sub_cancel] at k
  exact k

lemma small (a b) : s.page p a b ⊓ s.look p a b = ⊥ := by
  refine bot_unique ?_
  rintro z ⟨i,j⟩
  obtain ⟨_, e, z⟩ := ((h.rank_cut a b).and ((h.net_eq ..).mp j)).exists
  exact e.1.le ⟨i,z⟩

lemma span (a b) : s.page p a b ⊔ s.look p a b = s.W p.f 0 := by
  refine le_antisymm (sup_le (h.intoW ..) (h.intoW' ..)) ?_
  intro z i
  obtain ⟨_, e, z, q⟩ :=
    ((h.rank_cut a b).and (((mem_W h.lit).mp i).and eventually_placed)).exists
  exact sup_le_sup le_rfl (h.spot_le q ..) (e.2.ge z)

lemma peb (a b) : Peb (s.look p a b ⊓ s.page p 1 1) := by
  let U := s.page p a b
  let T := s.page p 1 1
  let L := s.look p a b
  obtain ⟨t, ⟨_,e⟩, q, r⟩ :=
    ((h.rank_cut a b).and (eventually_placed.and (h.placed 1 1).eventually_later)).exists
  let Y := spot s p a b t
  have d : T ≤ U ⊔ Y := by
    obtain ⟨_, m, i⟩ := r
    apply le_trans _ e.ge
    rw [i]
    exact h.lit.grow m.nonneg _
  have i : Y ≤ L := h.spot_le q ..
  have u : L ⊓ U = ⊥ := (inf_comm ..).trans (h.small ..)
  have k : L ⊓ (U ⊔ Y) ≤ Y := by
    apply (inf_sup_le_assoc_of_le U i).trans
    rw [u,bot_sup_eq]
  change Peb (L ⊓ T)
  rw [show L ⊓ T = Y ⊓ T from
    le_antisymm (le_inf ((inf_le_inf le_rfl d).trans k) inf_le_right) (inf_le_inf i le_rfl)]

  let := h.lit.clear
  exact ((h.lit.small_z (h.fit.gentle.smul _) _).sup (h.lit.small _)).inf (h.lit.small _)

omit h [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma narrow (a : I) : s.W (p.f - a*p.ℓ) 0 ≤ s.look p a 1 := by
  unfold look J
  rw [neg_sub]
  exact le_sup_right

lemma narrow' (a) :
    s.look p a 1 ⊓ s.page p 1 1 ≤ s.W (p.f - a*p.ℓ) 0 := by
  apply (inf_le_inf le_rfl (h.suffix_page a 1)).trans
  apply (inf_sup_le_assoc_of_le _ (narrow _)).trans
  rw [inf_comm,h.small,bot_sup_eq]

end Slate

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore
