module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.MigrationPaddle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Boost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Goes.Emulate
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Wind
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PairCuts

/-!
# Migrating the weft

Safe pairs of cuts are safe row by row. Monicity and guard rules thus transfer
to fleets. We can reflect these rules back under emulation: secure pairs are regular
on the target by monicity.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Type} [Ring R]
variable {I : ℕ → Type}

open Filter Scale

namespace Studio

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma SafeCuts.secure {a b : HD I K} (h : SafeCuts a b) :
    ∀ᶠ n in uf.f, ∀ i, Secure (reps a n i) (reps b n i) := by
  cases h with
  | @marks x y a b ne ha hb =>
    filter_upwards [((draw a).mark x).eventually, ((draw b).mark y).eventually,
      (draw_zero.le (draw a)).mp ha, (draw_zero.le (draw b)).mp hb] with n u v ha hb i
    rw [u, v]
    exact .marks ne (ha i) (hb i)
  | @seam_mark x y z E a ne he ha s =>
    filter_upwards [((draw E).seam x y).eventually, ((draw a).mark z).eventually,
      (draw_zero.le (draw E)).mp he, (draw_zero.le (draw a)).mp ha, s.compact (draw E)]
      with n u v he ha s i
    rw [u, v]
    exact .seam_mark ne (he i) (ha i) (s i)
  | @mark_seam z x y a E ne ha he s =>
    filter_upwards [((draw E).seam x y).eventually, ((draw a).mark z).eventually,
      (draw_zero.le (draw E)).mp he, (draw_zero.le (draw a)).mp ha, s.compact (draw E)]
      with n u v he ha s i
    rw [u, v]
    exact .mark_seam ne (ha i) (he i) (s i)
  | @fork x y z E F xy xz yz he hf se sf =>
    filter_upwards [((draw E).seam x y).eventually, ((draw F).seam x z).eventually,
      (draw_zero.le (draw E)).mp he, (draw_zero.le (draw F)).mp hf,
      se.compact (draw E), sf.compact (draw F)] with n u v he hf se sf i
    rw [u, v]
    exact .fork xy xz yz (he i) (hf i) (se i) (sf i)
  | @apart x y E F xy he hf se sf d =>
    filter_upwards [((draw E).seam x y).eventually, ((draw F).seam x y).eventually,
      (draw_zero.le (draw E)).mp he, (draw_zero.le (draw F)).mp hf,
      se.compact (draw E), sf.compact (draw F), d] with n u v he hf se sf d i
    rw [u, v]
    exact .apart xy (he i) (hf i) (se i) (sf i) (d i)

namespace Fabric.Goes.Emulates

open DC

variable {F G : Fabric R (HD I K)} {f : F.A ⟶d G.A} {hf : F.Goes G f}

lemma guard_safe (h : hf.Emulates) (w : G.HBasicWeft)
    {a b c : HD I K} (s : SafeCuts a b) (g : G.Guard {a,b} c) :
    F.Guard {a,b} c :=
  h.guard (by simp) ((w.monic s).regular s.right) g

lemma hBasicWeft (h : hf.Emulates) (w : G.HBasicWeft) : F.HBasicWeft where
  monic s := h.monic (by simp) (((w.monic s).regular s.right).subset (by simp)) (w.monic s)
  guard s g := h.guard_safe w s (w.guard s g)

lemma hWeft (h : hf.Emulates) (w : G.HWeft) : F.HWeft where
  toHBasicWeft := h.hBasicWeft w.toHBasicWeft
  triangle xy xz yz ha hb hc sa sb sc t :=
    h.guard_safe w.toHBasicWeft (.fork xy xz yz ha hb sa sb)
      (w.triangle xy xz yz ha hb hc sa sb sc t)
  grip xy he se ha hb g :=
    h.guard_safe w.toHBasicWeft (.marks xy ha hb) (w.grip xy he se ha hb g)

end Fabric.Goes.Emulates
end Studio

namespace Point.Transfer

open scoped ENNReal

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ)
  (F : ∀ n, I n → Fabric (E n).R (Paint K))

lemma fleet_hBasicWeft (h : ∀ᶠ n in uf.f, ∀ i, (F n i).BasicWeft) : (T.fleet F).HBasicWeft where
  monic {a b} s := by
    apply T.fleet_monic F (.singleton (draw b) s.right) (draw a)
    filter_upwards [h, s.secure] with n h s i
    exact (h i).monic (s i)
  guard {a b c} s e := by
    apply T.fleet_guard F ((Cart.singleton (draw b) s.right).insert (draw a) s.left) (draw c)
    filter_upwards [h, s.secure, e] with n h s e i
    exact (h i).guard (s i) (e i)

lemma fleet_hWeft (h : ∀ᶠ n in uf.f, ∀ i, (F n i).Weft) : (T.fleet F).HWeft where
  toHBasicWeft := T.fleet_hBasicWeft F (h.mono fun n h i => (h i).toBasicWeft)
  triangle {x y z a b c} xy xz yz ha hb hc sa sb sc t := by
    apply T.fleet_guard F
      ((Cart.singleton ((draw b).seam x z) (seam_nonneg hb)).insert
        ((draw a).seam x y) (seam_nonneg ha))
      ((draw c).seam y z)
    filter_upwards [h, (draw_zero.le (draw a)).mp ha, (draw_zero.le (draw b)).mp hb,
      (draw_zero.le (draw c)).mp hc,
      sa.compact (draw a), sb.compact (draw b), sc.compact (draw c), t]
      with n h ha hb hc sa sb sc t i
    exact (h i).triangle xy xz yz (ha i) (hb i) (hc i) (sa i) (sb i) (sc i) (t i)
  grip {x y e a b} xy he se ha hb g := by
    apply T.fleet_guard F
      ((Cart.singleton ((draw b).mark y) (mark_nonneg.mpr hb)).insert
        ((draw a).mark x) (mark_nonneg.mpr ha)) ((draw e).seam x y)
    filter_upwards [h, (draw_zero.le (draw a)).mp ha, (draw_zero.le (draw b)).mp hb,
      (draw_zero.le (draw e)).mp he, se.compact (draw e), g] with n h ha hb he se g i
    exact (h i).grip xy (he i) (se i) (ha i) (hb i) (g i)

lemma fleet_use (v : Pixel.VoyageAPI K) {p : Panel K} (pp : p.OK)
    (h : ∀ᶠ n in uf.f, ∀ i, p.P.Deck p.b (F n i)) : p.Use (T.fleet F) := by
  have w := T.fleet_hWeft F (h.mono fun n h i => (h i).toWeft)
  refine ⟨w, ?_, T.fleet_boost F (h.mono fun n h i => (h i).boost)⟩
  have ok : (p.bed I).OK := p.P.hbed_ok (fun j => (pp j).le)
  have a := T.fleet_aligned F ok (h.mono fun n h i => (h i).loom.toAligned)
  exact ⟨a, w.toHBasicWeft.passes v ok a.covered,
    fun r => T.fleet_reg F (h.mono fun n h i _ => (h i).loom.reg) r⟩

end Point.Transfer

end OAI.NumberTheory.Langlands.BlochKato.TP
