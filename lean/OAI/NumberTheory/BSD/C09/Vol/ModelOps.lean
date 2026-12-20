module

public import OAI.NumberTheory.BSD.C09.Vol.Model
public import OAI.NumberTheory.BSD.C09.Vol.ProfileMass
public import OAI.NumberTheory.BSD.C09.Vol.SilkAPI
public import OAI.NumberTheory.BSD.C09.Vol.SectionOps

/-! # Ordinary integration for wave graphs

Rewrites using effective widths and the actual wave sums. `p` here is
oriented from the probe to the base; `P.aug` accordingly uses the reversal.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09.Model
open HeckeWeil.AR

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G} {N : Numerics}
  (h : Model T N) {ι : Type} [Fintype ι] (a : Arena T ι)

include h

theorem len_sec [ArenaAPI] (P : WGraph ι) :
    len (a.sec (P.profile G)) = N.vol P (P.eff a.w) := by
  rw [a.len_sec, P.eff_profile h.standard, h.vol]

theorem len_sec_of_width [ArenaAPI] (P : WGraph ι) (k)
    (hw : a.w = P.width k) :
    len (a.sec (P.profile G)) = N.vol P k := by
  rw [h.len_sec, hw, P.eff_width]

variable [A.Ambient] [T.Sound]

theorem len_opp [VolumeAPI] (P : WGraph ι) {p : ι → Profile G}
    (hp : ∀ i, T.cost.Regular (p i)) :
    len (a.opp (P.profile G) p) =
      N.vol P (fun i => P.eff a.w i - (p i).mass) := by
  rw [a.len_opp (h.regular_graph _) hp, P.eff_profile h.standard, h.vol]

theorem call_opp_tr [VolumeAPI] (P : WGraph ι) (p : ι → WaveSum)
    (x : ℝ) (z : Z G) :
    a.X.D.callOn (a.opp (P.profile G) (fun i => ((p i).profile G).tr z))
        (-(x * z.freq)) =
      z.freq * N.vol (P.aug (fun i => star (p i)))
        (Sum.elim (fun i => P.eff a.w i - (p i).mass)
          (fun _ => x - ∑ i, (p i).comass)) := by
  rw [h.vol, Edges.profile_aug]
  simpa only [P.eff_profile h.standard, WaveSum.mass_profile _ h.standard,
    WaveSum.comass_profile _ h.standard, WaveSum.profile_star] using
    a.call_opp_tr (P.profile G) (fun i => h.regular (p i)) x z

theorem call_opp [VolumeAPI] (P : WGraph ι) (p : ι → WaveSum) (x : ℝ) :
    a.X.D.callOn (a.opp (P.profile G) (fun i => (p i).profile G)) (-x) =
      N.vol (P.aug (fun i => star (p i)))
        (Sum.elim (fun i => P.eff a.w i - (p i).mass)
          (fun _ => x - ∑ i, (p i).comass)) := by
  simpa using h.call_opp_tr a P p x 1

variable [SilkAPI]

theorem len_oppSilk (s : Silks T) (P : WGraph ι) {p c : ι → Profile G}
    (hp : ∀ i, T.cost.Regular (p i)) (hc : ∀ i, T.cost.Regular (c i)) :
    len (a.oppSilk s (P.profile G) p c) =
      N.vol P (fun i => P.eff a.w i - (p i).mass - (c i).mass) := by
  rw [a.len_oppSilk s (h.regular_graph _) hp hc, P.eff_profile h.standard, h.vol]

theorem call_oppSilk_tr (s : Silks T) (P : WGraph ι) (p : ι → WaveSum)
    {c : ι → Profile G} (hc : ∀ i, T.cost.Regular (c i)) (x : ℝ) (z : Z G) :
    a.X.D.callOn (a.oppSilk s (P.profile G) (fun i => ((p i).profile G).tr z) c)
        (-(x * z.freq)) =
      z.freq * N.vol (P.aug (fun i => star (p i)))
        (Sum.elim (fun i => P.eff a.w i - (p i).mass - (c i).mass)
          (fun _ => x - ∑ i, (p i).comass)) := by
  rw [h.vol, Edges.profile_aug]
  simpa only [P.eff_profile h.standard, WaveSum.mass_profile _ h.standard,
    WaveSum.comass_profile _ h.standard, WaveSum.profile_star] using
    a.call_oppSilk_tr s (h.regular_graph P) (fun i => h.regular (p i)) hc x z

theorem call_oppSilk (s : Silks T) (P : WGraph ι) (p : ι → WaveSum)
    {c : ι → Profile G} (hc : ∀ i, T.cost.Regular (c i)) (x : ℝ) :
    a.X.D.callOn (a.oppSilk s (P.profile G) (fun i => (p i).profile G) c) (-x) =
      N.vol (P.aug (fun i => star (p i)))
        (Sum.elim (fun i => P.eff a.w i - (p i).mass - (c i).mass)
          (fun _ => x - ∑ i, (p i).comass)) := by
  simpa using h.call_oppSilk_tr a s P p hc x 1

end OAI.NumberTheory.BSD.C09.Model
