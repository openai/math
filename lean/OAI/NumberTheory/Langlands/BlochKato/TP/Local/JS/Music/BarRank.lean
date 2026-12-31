module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.Bar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.Detect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene.Backdrop
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Track.Remove
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Error

/-!
# Rank of a bar
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Music
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}
  (m : Music s)
open _root_.NumberField LinearMap

private lemma square {e : Seam K} (he : s.zone e) (d : Paint K) {t} (ht : 0 ≤ t)
    {r c} (pay : m.Pays r c) :
    (F.cut (s.edge e) (s.tx t) (d+s.arch c)).cycles 0 ∘ₗ m.paid _ d pay =
    (F.up _ (le_add_of_nonneg_right (s.arch_nonneg pay.nn))).cycles 0 ∘ₗ
      m.now he d ht r ∘ₗ (F.cut _ (s.tx t) d).cycles 0 := by
  have i : F.Covers (s.edge e) (s.window e t) := F.covers_subset (Set.subset_insert ..)
  refine (m.paid_covers i d pay).trans ?_
  rw [m.paid_local (s.here he ht), comp_assoc]
  rfl

/-- Capacity upper bound. -/
theorem upper (back : s.Backdrop) {J w} (detect : m.Detect J w)
    {e} (he : s.zone e) {d} (hd : s.wrap d)
    {L : GField} {σ : L.G} (hue : e.MonoHue L σ)
    {T : Tile} (wide : w ≤ T.w)
    {t} (ht : 0 ≤ t) {z : DuoLight p} (hz : z*z=z) :
    (T.count : ℝ)^2 * E.rk ((m.bar he d ht T σ).column ∘ₗ s.run he d ht z)
      ≤ J * (T.count : ℝ) * E.rk (s.run he d ht z) := by
  have track := back.trackX he hd
  -- Choose fee covering all samples.
  obtain ⟨c,hc,pay⟩ := m.common (fun i : Samples T J => sample T i)
  have card : (J : ℝ) * T.count = (Fintype.card (Samples T J) : ℝ) := by
    simp [Samples]
  rw [card]
  let n := Fintype.card (Samples T J)
  -- Reduce by repetition to an approximate estimate.
  refine track.remove s.couple.speedX (fun a => m.refrain he (ask T σ a))
    (s.couple.refrain (s.link he).over z) (fun _ _ _ => by rw [← map_mul,hz])
    (sq_nonneg (T.count : ℝ)) (B:=n)
    (fun u => (T.count : ℝ)^2 * endpointError E F (s.edge e) n u (u+s.arch c)) ?_ ht
  intro v t ht finite
  rw [sub_add_eq_add_sub]
  -- Sample bound with global detection after restriction.
  refine cut_error back.pos (back.finite0 he) (back.finite1 he)
    (track.reg.monic ht) finite
    (le_add_of_nonneg_right (s.arch_nonneg hc)) (sq_nonneg _)
    (s.run he v ht z) _
    (fun i => m.paid _ _ (pay i)) (fun i => m.now he v ht (sample T i))
    (fun i => m.square he v ht (pay i)) ?_ (fun i => m.sample_rk he v ht T finite z i)
  exact fun x van => funext (detect he hue T wide pay v x van ht)

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
