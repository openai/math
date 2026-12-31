module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Manometer
public import OAI.NumberTheory.Langlands.BlochKato.SR.Halo
public import OAI.NumberTheory.Langlands.BlochKato.SR.Lantern.Mould
import OAI.NumberTheory.Langlands.BlochKato.Cal.Complement
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.Probability.Langlands.Cov.HotOrder
import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure.ExposureLaw

/-!
# Fired charts

A blazing patch gives an activated exposure, with calibration of
the hot total and all wired cold columns.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open Probability.Langlands.Cov

namespace Kiln

variable {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)}
    (p : Kiln T U G) (q : Briar G a)

abbrev wheel (x : G.X (.nil _)) : p.toLantern.Trace (p.reg a) a.ι :=
  fun i P => (p.forest.frame _).pt i (q.inflate x P)

abbrev ink (x) := p.toLantern.snap (p.wheel q x)

structure Fired (d : p.TraceOf a) : Prop extends p.Lit where
  mass : 0 < G.mass a
  patch : q.Draft
  flame : p.Blazing q d

variable {p}

lemma Lit.clear (h : p.Lit) (a : T.R) :
    Prism G.n (p.sun a) (G.ins (.start a)) := by
  intro s hs x P Q
  let u := fun i => (p.forest.frame _).pt i x
  have e := (((h.hears.exposure a.stack).right u).gate
    (fun i => T.pack (p.i i) (.start a))).solar P Q hs
  have l := h.watch.solar_close (h.timber.metric _)
    (h.timber.ins (.start a) x P) (h.timber.ins (.start a) x Q) hs
  rw [sun,tendsto_nhds_unique l e,mul_pow,mul_pow,Real.sq_sqrt h.rate.pos.le,
    h.timber.slots,speed]
  ring

namespace Fired

variable {q} {d : p.TraceOf a} (h : p.Fired q d)
include h

lemma tilt {s} (hs : 0 < s) : q.Tilt (p.score (p.blast d s)) (-s) := by
  intro t u; rw [h.flame _ hs]; ring

lemma prism : Prism G.n (p.sun a) q.inflate := by
  refine h.patch.prism (h.valid.law a)
    ⟨h.mass.ne',-1,by norm_num,fun s hs => ?_⟩ (h.clear a)
  rw [mul_neg_one]
  have b := h.valid.blastDose d hs.le
  exact ⟨_,h.valid.reading b,
    h.watch.lip_sq (h.timber.metric _) (Eventually.of_forall fun i => (b i).self.le),h.tilt hs⟩

lemma exposed (x) : Exposure U (speed n) p.w.e p.w.atPhase (p.wheel q x) :=
  h.watch.expose (h.timber.metric _) _ h.rate.pos
    (fun P Q => by rw [h.patch.dist_sq,dist_self,h.timber.slots,speed]; ring)
    (h.patch.aligned h.prism x)

lemma ink_sub {t} (b : Calm U p.X t) (x P Q) :
    p.ink q x t Q - p.ink q x t P =
      (p.score t (q.inflate x Q) - p.score t (q.inflate x P)) / speed n :=
  h.watch.snap (h.timber.metric _) _ b _ _

lemma ink_blast {s} (hs : 0 ≤ s) (x P Q) :
    p.ink q x (p.blast d s) Q - p.ink q x (p.blast d s) P =
      -s * (logVol Q - logVol P) := by
  have b := h.valid.blastDose d hs
  rw [h.ink_sub b.calm,div_eq_iff h.rate.pos.ne']
  rcases hs.eq_or_lt with rfl|pos
  · have l := h.valid.lip b (q.inflate x Q) (q.inflate x P)
    simpa using l
  have g := h.patch.total h.mass.ne' (neg_ne_zero.mpr pos.ne') ?_ (h.tilt pos) x
  · rw [h.timber.slots] at g
    unfold speed; linear_combination g Q - g P
  rw [neg_sq]
  exact h.watch.lip_sq (h.timber.metric _) (Eventually.of_forall fun i => (b i).self.le)

lemma single_heat (x) :
    SatHot (p.ink q x) (p.port d) 1 (1 : Matrix a.ι a.ι ℂ) := by
  rw [satHot_iff]
  intro s hs P r _
  have e : p.blast d s = fun i => Cal.heat (A := p.reg a i) (p.port d i)
      (1 : Matrix a.ι a.ι _) s :=
    funext fun i => T.fire_heat ..
  simp only [Pi.one_apply,←e]
  rw [h.ink_blast hs,logVol_hot,Matrix.rank_one]
  exact le_of_eq (by ring)

lemma columns [Hearing] {F : Type} [Fintype F]
    {b : Stack (Blocks n T.top) F}
    {A M} (k : p.circuit b a.stack A M)
    (v : ∀ i, Into (A i)) (m : Into M)
    (x) : SatCold (p.ink q x) (p.port d) A M := by
  rw [satCold_iff]
  intro s hs P r hr
  change _ ≤ p.ink q x (p.frost A s) _ - p.ink q x (p.frost A s) _
  have e := h.valid.chilly v hs
  rw [h.ink_sub e.calm,le_div_iff₀ h.rate.pos]
  have g := h.patch.cooler (h.valid.law _) h.prism (h.valid.reading e)
    ⟨_,Real.sqrt_nonneg _,fun y z => le_trans (le_abs_self _)
      ((h.valid.lip e y z).trans_eq (mul_comm ..))⟩
    x (cold P M) _ (dist_cold_sq P M) (cold_monotone ..) (s*grain n F) ?_ r hr
  · rw [cold_zero] at g
    unfold grain at g
    exact le_trans (le_of_eq (by ring)) g
  · intro t ht; rw [cold_zero,←mul_assoc,mul_comm t s]
    exact h.chilled v k m hs x P ht

end Fired

/-! Docks. -/

variable (p)

abbrev fork (a b : T.R) :
    ∀ i, p.reg (a.sum b) i ≃ p.reg a i × (b.ι → p.Letter i) :=
  fun i => (T.pack (p.i i) (.plain a b)).symm.toEquiv

abbrev extra (b : T.R) (d : p.TraceOf a) :=
  p.tie (.plain a b) d 0

lemma port_extra (b : T.R) (d : p.TraceOf a) :
    Ports.extend (p.port d) (p.fork a b) = p.port (p.extra b d) := by
  funext i
  apply Port.ext
  · funext x k; cases k with
    | inl k =>
      change _ = p.cut (p.tie (.plain a b) d 0) (Join.plain a b).left i x.1 k + _
      rw [tie_left]; rfl
    | inr k =>
      change _ = p.cut (p.tie (.plain a b) d 0) (Join.plain a b).right i x.1 k + _
      rw [tie_right]; exact (zero_add _).symm
  · funext x v
    apply (p.fork a b i).injective
    unfold Ports.extend Port.pull
    simp only [Equiv.apply_symm_apply]
    unfold Port.prod port socket
    simp only [T.port_shift]
    rfl

abbrev plus (q : Briar G a) (b : T.R) := q.tack (.plain a b)

lemma prod_inflate {q : Briar G a} (h : q.Draft)
    (b : T.R) (k : (plus q b).Draft) (x) (P : Point a.ι) (Q : Point b.ι) :
    (plus q b).inflate x (P.prod Q) = G.ins (.plain a b) (q.inflate x P) Q := by
  exact h.block (.plain a b) k x P Q

namespace Fired
variable {p q} {d : p.TraceOf a} {b : T.R}
    (h : p.Fired q d) (k : p.Fired (plus q b) (p.extra b d))
include h

lemma law (x) : JLaw U.f p.X (speed n) (p.ink q x) :=
  (h.exposed x).jLaw

variable {t : Probes (p.reg a)}

lemma extension (ht : Moderate U.f p.X t) (b) (r) :
    Moderate U.f p.X (extendProbe (p.fork a b) t r) :=
  ht.prod (Y := Words p.Letter _) _ (h.rate.moderate_full _)

lemma extend_K (r) (i) (gi : (t i).Good) (y Q) :
    p.w.K (extendProbe (p.fork a b) t r) i (T.ins _ (.plain a b) y Q) =
      p.w.K t i y + r * lon (T.chart (p.i i) b Q) := by
  obtain ⟨cone,⟨_,_,law⟩,pr⟩ := h.watch.ok i
  unfold Watch.K extendProbe Cal.pair
  erw [law.J_pull (T.pack (p.i i) (.plain a b)).symm _ (gi.product (Tone.good_full ..)),
    Screen.ins,push_symm_push,law.J_prism pr _ _ gi]

lemma extend_score (ht : Moderate U.f p.X t) (b) (r) (x y P Q) :
    let j := Join.plain a b
    let f := p.score (extendProbe (p.fork a b) t r)
    f (G.ins j y Q) - f (G.ins j x P) =
      p.score t y - p.score t x + r * (-speed n * (logVol Q - logVol P)) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (h.watch.reads_close (h.timber.metric _) (h.extension ht b r).bdd
      (h.timber.ins (.plain a b) x P) (h.timber.ins (.plain a b) y Q))
    ((h.watch.reads (h.timber.metric _) ht.bdd x y).add
      ((h.toGood.weighs.longitude b.stack P Q).const_mul r)) ?_
  filter_upwards [ht.good] with i good
  simp only [h.extend_K _ _ good]
  rw [add_sub_add_comm, ←mul_sub]

include k

lemma split (x) (ht : Moderate U.f p.X t) (r) (P : Point a.ι) (Q : Point b.ι) :
    p.ink (plus q b) x (extendProbe (p.fork a b) t r) (P.prod Q) =
      p.ink q x t P - r * logVol Q := by
  have hu := h.extension ht b r
  have eq : (1 : Point a.ι).prod (1 : Point b.ι) = 1 := Point.ext Matrix.fromBlocks_one
  rw [←sub_zero (p.ink ..), ←sub_zero (p.ink q x t P)]
  nth_rw 1 [←(k.law x).origin hu]
  rw [←(h.law x).origin ht,k.ink_sub hu.bdd,h.ink_sub ht.bdd,←eq,
    prod_inflate h.patch b k.patch, prod_inflate h.patch b k.patch,h.extend_score ht,
    logVol_one]
  have := h.rate.pos.ne'
  field_simp
  ring

open _root_.Matrix

lemma dock [Hearing] (x) :
    Dock p.X (speed n) p.circuit a.stack (p.ink q x) (p.port d)
      b.stack (p.fork a b) (p.ink (plus q b) x) where
  law := k.law x
  split := h.split k x
  cold e := by
    rw [p.port_extra]
    exact k.columns (p.circuit.rows e (p.circuit.id _)) (fun _ => into_fromRows_one _)
      (into_fromRows_one _) _
  hot {A M} e := by
    rw [p.port_extra]
    have g : p.circuit a.stack _ (fun i => cgraph (-A i)) (cgraph (-M)) :=
      p.circuit.rows (p.circuit.id _) (p.circuit.neg e)
    simpa only [Cal.graph,neg_neg] using
      (k.columns g (fun _ => into_cgraph _) (into_cgraph _) x).to_hot (k.law x)
        k.rate (Eventually.of_forall fun i => graph_complement (-A i))
        (graph_complement _) (k.single_heat x)

end Fired

lemma Fired.mould [Hearing] {p : Kiln T U G} {q : Briar G a} {d}
    (h : p.Fired q d)
    (one : ∀ b, p.Fired (plus q b) (p.extra b d))
    (two : ∀ b c, p.Fired (plus (plus q b) c) (p.extra c (p.extra b d)))
    (x) :
    p.toLantern.Mould a.stack (p.wheel q x) (p.port d) := by
  refine ⟨h.toIlluminated,h.exposed x,h.law x,?_⟩
  intro F _ _ A
  let b : T.R := ⟨F,A⟩
  refine ⟨_,_,_,h.dock (one b) x,?_⟩
  rw [p.port_extra]
  intro H _ _ D
  exact ⟨_,_,_,(one b).dock (two b ⟨H,D⟩) x⟩

end Kiln


namespace Sky

variable (Y : Sky T) (o : Bool)

abbrev Textile (a : T.R) :=
  ∀ f (w : Y.stage.FaceSpot f), (Y.roof o w).TraceOf a

structure Scorched (q : Briar Y.g a) (d : Y.Textile o a) : Prop extends Y.Ignited where
  mass : 0 < Y.g.mass a
  lines : q.Lines
  blaze {f} (w : Y.stage.FaceSpot f) : (Y.roof o w).Blazing q (d _ w)

variable {Y o}

namespace Ignited
variable (h : Y.Ignited) {l k : Fin 20}
include h

lemma solo_scorched (o) (u : Y.Bright l) :
    Y.Scorched o (Y.star o l).patch (fun _ => Y.weft o) :=
  ⟨h,by rw [h.spot_mass]; norm_num,(u o).lines,fun _ => h.blazing_star _ _ u⟩

lemma duo_scorched (u : Y.Bright l) (v : Y.Bright k)
    (j : Join (T.spotlight o l) (T.spotlight (!o) k) a) :
    Y.Scorched o (duo (Y.star o l) (Y.star (!o) k) j)
      (fun _ w => Y.pattern o w j) :=
  ⟨h,by rw [Y.g.mass_join j,h.spot_mass,h.spot_mass]; norm_num,
    (h.pair _ u v).lines _,fun _ => h.blazing_pair _ _ u v _⟩

end Ignited

namespace Scorched
variable {q : Briar Y.g a} {d : Y.Textile o a} (h : Y.Scorched o q d)
include h

lemma tack {b c} (j : Join a b c) :
    Y.Scorched o (q.tack j) (fun _ w => (Y.roof o w).tie j (d _ w) 0) := by
  refine ⟨h.toIgnited,?_,h.lines.tack _,fun w => (h.roof _ _).valid.blazing_tack (h.blaze w) _⟩
  obtain ⟨w⟩ := h.front_spot
  have := (h.roof o w).rate.pos
  rw [Y.g.mass_join j, ←(h.roof o w).valid.gran b]
  exact add_pos_of_pos_of_nonneg h.mass (by unfold grain; positivity)

variable [Hearing] {f} (w : Y.stage.FaceSpot f)

lemma patch : q.Draft := by
  obtain ⟨w⟩ := h.front_spot
  exact h.draft h.mass h.lines (h.blaze w)

lemma fired : (Y.roof o w).Fired q (d _ w) :=
  ⟨h.roof _ _,h.mass,h.patch,h.blaze w⟩

lemma mould (x) :
    let p := Y.roof o w
    p.toLantern.Mould a.stack (p.wheel q x) (p.port (d _ w)) :=
  (h.fired w).mould (fun _ => (h.tack _).fired w)
    (fun _ _ => ((h.tack _).tack _).fired w) x

end Scorched
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
