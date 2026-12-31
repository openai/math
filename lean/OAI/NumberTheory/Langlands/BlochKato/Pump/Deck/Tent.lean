module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Portico
import OAI.NumberTheory.Langlands.BlochKato.Monomial
import Mathlib.Tactic.LinearCombination

/-!
# Mixed-area tent

The two triangle contacts of the principal windows force
the roof to have a mixed-area gap even above the join of base
with a triangle of size the summed footprints. Thus, in the
tunnel, this tent is at most the small excess α away from base.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)
  {s : Scale} {b a o : Band B} (w : Belt b a)

open _root_.Filter hiding map_sup map_inf map_top
open scoped ENNReal

def awning (k : Sky G) (r : ℝ) :=
  F.triangle k.p w.s (D.u⁻¹ * r)

def reach (k : Sky G) := w.foot b.D k + w.foot a.D k

def tent (k) := D.awning w k (reach w k) (D.roof w).val

structure Sunny (k : Sky G) : Prop extends (D.tunnel w k).Finite where
  live : w.Live k
  mixed : w.rho k ≤ (D.tunnel w k).d (D.roof w).val (D.tent w k)

variable {d : B.D}

lemma tent_le (k) : D.tent w k ≤ (D.roof w).val :=
  F.triangle_le ..

lemma awning_mono (k r) : Monotone (D.awning w k r) := F.triangle_mono ..

lemma Sunny.alpha_nn {D : Deck F} {w : Belt b a} {k} (f : D.Sunny w k) :
    0 ≤ D.alpha w k :=
  sub_nonneg.mpr (f.mixed.trans (f.bound ..))

variable {D w}

lemma Sunny.tent {k} (f : D.Sunny w k) (x) :
    (D.tunnel w k).d (D.tent w k) x ≤ D.alpha w k := by
  have r := f.add (D.tent_le w k) bot_le
  change _ = (D.tunnel w k).d (D.tunnel w k).hi _ at r
  rw [f.len bot_le] at r
  refine (f.mono le_rfl bot_le).trans (le_sub_iff_add_le'.mpr ?_)
  exact (add_le_add_left f.mixed _).trans_eq r

lemma phys_compact (D : Deck F) (c : (B.age d).Compact) : (B.age (D.phys d)).Compact := by
  rw [phys_eq, map_smul]; exact c.smul _

variable [F.Sound] [VentAPI]

private lemma tip (h : D.Valid) (V : w.Valid s)
    (hd : 0 ≤ d) (c : (B.age d).Compact) :
    ∀ᶠ k in w.weather, ∀ r, D.radar.j k.p k.z
      (F.triangle k.p w.s r (D.sill w d).val)
      (F.triangle k.p w.s (r+D.u⁻¹*w.foot d k) (D.roof w).val) = 0 := by
  refine w.often fun p hp => ?_
  have rt : (D.roof w).Admissible := h.adm_line _
  filter_upwards [h.contact rt fullCell (D.phys_nn hd) (D.phys_compact c) (V.ok.good p hp)]
    with z q r
  have e := q V.ok.pos r
  rw [lower_roof, F.ax.sect_all, F.ax.sect_all, phys_eq, B.foot_smul] at e
  exact e

omit [F.Sound] [VentAPI] in
lemma jet_low (D : Deck F) {k : Sky G} {x y r}
    (h : ENNReal.ofReal r ≤ D.radar.j k.p k.z x y) :
    ENNReal.ofReal (D.u^2 * r) ≤ D.jet k x y := by
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_right h _

lemma Valid.sunny [SecondCountableTopology G]
    (h : D.Valid) (V : w.Valid s) : ∀ᶠ k in w.weather, D.Sunny w k := by
  filter_upwards [tip h V V.left.nnD V.left.compactD, tip h V V.right.nnD V.right.compactD,
    V.ok.live, (h.tight V).finite] with k L R hk fin
  refine ⟨fin, hk, ?_⟩
  have l : (D.sill w b.D).Admissible := h.adm_line _
  have r : (D.sill w a.D).Admissible := h.adm_line _
  have t : (D.roof w).Admissible := h.adm_line _
  have q := h.toJetLaws.mixed t l r fullCell (V.ok.good k.p hk.1) (z := k.z) V.ok.pos
    (mul_nonneg D.upos.le (Matches.foot_nn V.ok V.left.nnD k))
    (mul_nonneg D.upos.le (Matches.foot_nn V.ok V.right.nnD k))
  simp only [F.ax.sect_all, F.basic.rk_top, rk_bot, sub_zero, one_mul] at q
  have m := D.jet_low (k := k) (q (by rw [add_comm]; exact L _) (R _))
  rw [←mul_add] at m
  rw [← ENNReal.ofReal_le_ofReal_iff (Tunnel.nn ..),
    fin.d_ofReal (x := (D.roof w).val) le_rfl,
    sup_comm (D.tent w k)]
  refine (le_of_eq (congrArg _ ?_)).trans m
  unfold Belt.rho Belt.load
  field_simp [D.pos.ne']

lemma Valid.reach_sill [SecondCountableTopology G]
    (h : D.Valid) (V : w.Valid s) (hd : 0 ≤ d) (c : (B.age d).Compact) :
    ∀ᶠ k in w.weather, reach w k ≤ w.foot d k → ∀ x,
      (D.tunnel w k).d (D.sill w d).val x ≤ D.alpha w k := by
  filter_upwards [tip h V hd c, h.sunny V] with k t f ge x
  refine (f.tri _ (D.tent w k) _).trans ((add_le_add ?_ (f.tent x)).trans_eq (zero_add _))
  rw [← ENNReal.ofReal_le_ofReal_iff le_rfl, ENNReal.ofReal_zero]
  have n := t 0
  rw [F.triangle_zero, zero_add] at n
  refine (f.d_le ..).trans ?_
  change D.jet k _ _ ≤ 0
  refine ((D.jet k).anti_right (F.triangle_anti _ _
    (mul_le_mul_of_nonneg_left ge D.upos.le) _)).trans ?_
  rw [jet_eq, n, mul_zero]

omit [F.Sound] [VentAPI] in
lemma jet_high (D : Deck F) {k : Sky G} {x y r}
    (h : D.radar.j k.p k.z x y ≤ ENNReal.ofReal r) :
    D.jet k x y ≤ ENNReal.ofReal (D.u^2 * r) := by
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_right h _

omit [F.Sound] [VentAPI] in
private lemma rescale (D : Deck F) (a b r s : ℝ) :
    D.u^2 * ((D.u⁻¹*r)/s * (a-b)) = r/s * (D.u*a - D.u*b) := by
  rw [← mul_sub]
  field_simp [D.pos.ne']

variable {M N : F.Model}

lemma Valid.angle (h : D.Valid) (V : w.Valid s)
    (m : M.Tame) (n : N.Tame) (le : N ≤ M) :
    ∀ᶠ k in w.weather, D.jet k M.val
      (N.val ⊔ D.awning w k (reach w k) M.val) ≤
        ENNReal.ofReal (reach w k / w.s * D.puff w.toMatches M N k) := by
  refine w.often fun p hp => ?_
  filter_upwards [h.triangle_cok n m le (V.ok.good p hp)] with z q
  have o : D.Open w.toMatches ⟨p, z⟩ :=
    ⟨V.ok.pos, fun i => (h.axis_laws i (V.ok.good p hp)).reads, h.rel_laws.reads⟩
  rw [puff, o.pull, o.pull, ← rescale]
  exact D.jet_high (q V.ok.pos (mul_nonneg D.upos.le
    (add_nonneg (Matches.foot_nn V.ok V.left.nnD _) (Matches.foot_nn V.ok V.right.nnD _))))

lemma Valid.slide (h : D.Valid) (V : w.Valid s)
    (hd : 0 ≤ d) (c : (B.age d).Compact)
    (m : M.Tame) (n : N.Tame) (le : N ≤ M) :
    ∀ᶠ k in w.weather,
      ENNReal.ofReal (w.load d k * D.puff w.toMatches M N k) ≤
        D.jet k M.val (N.val ⊔ (twist (-D.phys d) M).val) := by
  refine w.often fun p hp => ?_
  filter_upwards [h.contact_le n m le (D.phys_nn hd) (D.phys_compact c)
    (V.ok.good p hp)] with z q
  have o : D.Open w.toMatches ⟨p, z⟩ :=
    ⟨V.ok.pos, fun i => (h.axis_laws i (V.ok.good p hp)).reads, h.rel_laws.reads⟩
  rw [Belt.load, puff, o.pull, o.pull, ← rescale]
  apply D.jet_low
  have q := q V.ok.pos
  rw [show B.foot z w.s (D.phys d) = _ from B.foot_smul ..] at q
  exact q

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
