module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Face

/-! Sector ghost on displaced rays -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Arith TimeGroup _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : ℝ}

open Level

variable [HavePin] [HaveSpectrum] [HaveStabCompat]
  [B.Valid] [B.R.Ambient] [T.Valid] [SecondCountableTopology T.K]
  {F : GField} {i : Option Nat.Primes} {p : Pin}
  (hl : (lie q).IsTape l) (h : artin T F ≤ lie q)

variable [B.R.Grouping] [B.R.GroupingEval]
  [LevelSourceAPI] [KernelAPI] [FocusSlopeAPI]

variable (hw : 0 < w) {v : Place F} (tr : Track T (hue F v)) {d : ℝ}

include tr

lemma rays_van (hd : 0 ≤ d) (z : (lie q).Z) {s : ℝ}
    (hs : 0 ≤ s) (lt : s < scale z * d) :
    ∀ᶠ u in rays hl hw z,
      u.beam (B.place F (((lie q).toArtin h z.2)⁻¹ • v)) s (kPin q l w (dot F v d)) = ⊥ := by
  have nn := dot_nn (v := v) hd
  rcases le_total w (Pin.width (dot F v d)) with cap|cap
  · rw [Grid.bot hl hw.le nn cap]
    exact .of_forall fun u => u.sector _ hs (by rw [Bundle.sat_bot]; exact bot_le)
  let v' := ((lie q).toArtin h z.2)⁻¹ • v
  let n : NNReal := ⟨w,hw.le⟩
  have law := face_laws hl h nn (dot_through ..) (i := hue F v) (w := n) (by rwa [dot_chip])
  have hue : hue F v' = hue F v := hue_smul ..
  have slide := (slide_right h z).mono (solar_thin l)
  apply eventually_map.mpr
  have pr := slide.press nn v' hs (by
    dsimp only [v']; rw [smul_inv_smul,dot_down,ite_eq_left rfl]; exact lt)
  filter_upwards [ray_K hl hw z,slide.small hw,pr] with f k m psi
  apply Lens.sector _ _ hs
  have eq : kPin q l w _ = face hl h _ n _ := (eq_face_dot hl h tr hd (w := n) cap).1

  rw [eq,k]
  exact law.sector (tr.offshoot hue) m (k ▸ (ray hl hw z f).rational) hs
    (fun e => psi _ (tr.expand h hue e))

include h

lemma ghost (hm : t.mult = 1) (hd : 0 ≤ d) :
    Ghost (rays hl hw 1) w F v d (kPin q l w (dot F v d)) where
  clear := (black_dot hl h hw.le tr hd).clear
  rank := by
    rw [(black_dot hl h hw.le tr hd).rank hl hw.le (dot_nn hd),hm,one_mul,dot_width]
  van s hs lt := by
    have a := rays_van hl h hw tr hd 1 hs.le (by simpa using lt)
    rw [Prod.snd_one,map_one,inv_one,one_smul] at a
    exact a

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
