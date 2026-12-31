module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.SoundOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular.ByPower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Slide
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Shape calculus from the RAD principle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable [RadAPI]
variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U] [IsReduced R]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

namespace Shape

variable {X Y : Shape B S}

namespace Sound

variable (h : X.Sound E) (hr : B.Radial E)
include h hr

theorem strip_pair {I : Band} (hi : I.Pos) (a b : U) (s t : S) (n : ℕ) (hn : 0 < n) :
    B.PowerPair E I n hn (X.strip I a b s t)
      (X.strip (I.stretch n hn) a (n • b) s (n • t)) :=
  (hr.light S).strip_pair h hi ..

theorem level_pair {I : Band} (hi : I.Pos) (p : U) (t : S) (n : ℕ) (hn : 0 < n) :
    B.PowerPair E I n hn (X.level I p t) (X.level (I.stretch n hn) (n • p) (n • t)) := by
  simpa only [strip, smul_zero, zero_add, h.family_const] using h.strip_pair hr hi 0 p 0 t n hn

theorem cone_pair {I : Band} (hi : I.Pos) (a : U) (s : S) (n : ℕ) (hn : 0 < n) :
    B.PowerPair E I n hn (X.cone I a s) (X.cone (I.stretch n hn) a s) := by
  simpa only [smul_zero, strip_zero] using h.strip_pair hr hi a 0 s 0 n hn

theorem sensor_pair (a : U) (s : S) :
    B.SensorPair E (X.cone .high a s) (X.sensor a s) :=
  (hr.light S).sensor_pair h a s

theorem size_strip {I : Band} (hi : I.Pos) (a b : U) (s t : S) (n : ℕ) (hn : 0 < n) :
    E.size (X.strip (I.stretch n hn) a (n • b) s (n • t)) = E.size (X.strip I a b s t) :=
  (h.strip_pair hr hi a b s t n hn).size_eq hr hi

theorem meet (k : Y.Sound E) : (X.meet Y).Sound E where
  toRegular := h.toRegular.meet k.toRegular
  compact _ _ _ := (B.stone E).inter (h.compact ..) (k.compact ..)
  calibrated hi p t n hn :=
    ((h.level_pair hr hi p t n hn).inf (k.level_pair hr hi p t n hn)).size_eq hr hi

theorem slide_of_regular (B' : Budget R U) (a : U)
    (hk : (X.slide B' a).Regular) : (X.slide B' a).Sound E where
  toRegular := hk
  compact _ _ _ := h.compact_family ..
  calibrated hi p t n hn := by
    simpa only [slide_level, strip, smul_zero, zero_add] using h.size_strip hr hi a p 0 t n hn

theorem shift (hc : B.Closed) (a : U) : (X.shift hc a).Sound E :=
  h.slide_of_regular hr _ _ (h.toRegular.shift hc a)

end Sound

omit [B.toSpectrum.Resonates E] [B.FiniteLength E] in
theorem Sound.backshift {hc : B.Closed} {a : U}
    [(B.shift hc a).toSpectrum.Resonates E] [(B.shift hc a).FiniteLength E]
    {Y : Shape (B.shift hc a) S} (h : Y.Sound E)
    (hr : (B.shift hc a).Radial E) :
    Y.backshift.Sound E :=
  h.slide_of_regular hr _ _ h.toRegular.backshift

theorem meetAll_sound {ι : Sort*} {X : ι → Shape B S} (hr : B.Radial E)
    (h : ∀ i, (X i).Sound E) :
    (meetAll X).Sound E := by
  refine (meetAll_regular hr.closed (fun i => (h i).toRegular)).sound_of_power hr ?_ ?_
  · intro I p t
    refine (B.stone E).inter (B.wire_compact E I p) ?_
    change E.Compact ((⨅ i, (X i).level I p t : AddSubgroup R) : Set R)
    rw [AddSubgroup.coe_iInf]
    exact (B.stone E).iInter fun i => (h i).compact ..
  · intro I hi p t n hn x hx hy
    rw [mem_meetAll_level] at hy ⊢
    exact ⟨hx,fun i => (((h i).level_pair hr hi p t n hn).pow_mem hx).mp (hy.2 i)⟩

theorem Sound.joint {X Y : Shape B (S × ℝ)} (h : X.Sound E)
    (hr : B.Radial E) (k : Y.Sound E) :
    (X.joint Y).Sound E :=
  (hr.light S).joint h k

theorem Sound.triangle {X Y : Shape B ℝ} (h : X.Sound E)
    (hr : B.Radial E) (k : Y.Sound E) :
    (X.triangle Y).Sound E := by
  rw [triangle_eq_joint]
  exact ((h.change rate_snd).joint hr (k.change rate_snd)).change (rate_zero.pair rate_id)

end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
