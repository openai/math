module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.Bar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Lower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Capacity
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.Raise

/-!
# Probes through Galois labels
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
open _root_.NumberField
variable {e : Seam K} (he : s.zone e) (d : Paint K) {t : ℝ} (ht : 0 ≤ t)

variable {L : GField} {r v : L.G} {g : Gp p}

private lemma xeval {x : Ray p} (hx : x ∈ badge p L r) (a : 𝓞 L) :
    x.face.eval (xpt (label p L r v g) a) =
      g • L.localCp (base p) (v⁻¹ a) := by
  rw [xpt, badge_eval hx, ← L.localCp_localProj]
  change L.localCp _ ((r⁻¹ * label p L r v g) a) = _
  rw [label,mul_assoc,inv_mul_cancel_left]
  rfl

/-- Jump law gives raising operations on the bar,
for the global probes keyed by the y-tag. -/
theorem probe {T : Tile} {j k : ℕ} (hk : 0 < k)
    (sx : t ≤ (fine T).w) (sy : s.duration t ≤ (fine T).w)
    (hw : 4 * (fine T).w * p ≤ (p:ℝ)^j)
    (room : (fine T).w + k * (2 * (p:ℝ)^j) ≤ aperture (fine T).x)
    {z : DuoLight p} (id : z*z=z) (sub : tag p L r v * z = z) :
    Probe (m.bar he d ht T (label p L r v g)) (base p) v g z (p^j) k := by
  intro I b a close
  unfold tag at sub
  constructor
  · refine m.raise he d ht (s.here he ht).left
      ht (F.guard_mem (Set.mem_insert ..) (map_nonneg _ ht))
      hk sx hw room beamX (fun _ => s.couple.duetX ..)
      X X_eq id (badge p L r) (by rw [← sub,← mul_assoc,pane_x])
      (fun i => castBy g (b i)) (xpt (label p L r v g) ∘ a) ?_
    intro i x hx
    rw [Function.comp_apply, xeval hx, castBy_val, Tilt.sharp_smul]
    exact ((isometry_smul _ g).dist_eq _ _).trans_le (close i)
  · refine m.raise he d ht (s.here he ht).right
      (s.duration_nn ht) ((s.link he).guardY ht)
      hk sy hw room beamY (fun _ => s.couple.duetY ..)
      Y Y_eq id (badge p L v) (by rw [← sub,← mul_assoc,pane_y])
      b (ypt ∘ a) ?_
    intro i x hx
    change dist _ (x.face.eval (L.emb (a i))) ≤ _
    rw [badge_eval hx]
    exact close i

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
