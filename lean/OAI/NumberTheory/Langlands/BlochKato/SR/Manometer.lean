module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Blast
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Saturation
public import OAI.NumberTheory.Langlands.BlochKato.SR.Draft
import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure.ExposureLaw
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings

/-!
# Hearing cold circuit rays

Cooling probes, and passive saturation.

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

open _root_.Matrix Probability.Langlands.Cov

lemma peg_refl {F R : Type} [AddCommGroup R] (v : F → R) :
    peg (.refl F) v = v :=
  funext fun _ => peg_on ..

lemma Screen.port_shift (T : Screen B S) (i) {a : T.R} (d)
    (x : T.reg i a) (v) :
    (T.socket i (.refl a.ι) d).shift x v = (x.1,x.2+v) :=
  Prod.ext (add_zero _) (congrArg (x.2+·) (peg_refl v))

lemma beam_opposite {R Y F : Type} [CommRing R] [Finite R]
    [Fintype Y] [Fintype F] [DecidableEq Y]
    {G : Geo finiteKit} {L : Lab finiteKit} (p : Port L Y R)
    {A : Matrix Y F R} (h : Into A)
    {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Cal.Beam G (Cal.heat p (1 : Matrix Y Y R) s) (cool p A t)
      ((-t)*s*G.rate (Cal.reg F R)) := by
  obtain ⟨X,e,w,r⟩ := p.hidden
  rw [heat_as p e hs (by simpa),
    cool_blend (Y := Cal.reg Y R) p e Port.std ht (B := A)]
  · exact .symm (.pad _ (h.beam_full _ ht))
  · exact fun _ _ => r _ _

lemma read_right {L X Y : Lab finiteKit} {G : Geo finiteKit} {Ω : Type}
    {e : Eye G Ω} (he : Resolves e)
    (g : Gate (X.prod Y) L) {t : Tone Y} (ht : t.Good)
    (x y w) :
    e.J (push g (x ⊗ₑ y)) (blend g.symm.toEquiv 0 t) w =
      e.J y t w := by
  obtain ⟨cone,⟨_,_,law⟩,pr⟩ := he
  rw [←blend_symm _ Tone.good_zero ht, ←Tone.full_zero]
  change e.J _ (Tone.pull (g.symm.trans (.swap X Y)) (t.product _)) w = _
  rw [law.J_pull _ _ (ht.product (Tone.good_full ..)),push_trans,
    push_symm_push,push_swap,law.J_prism pr _ _ ht,zero_mul,add_zero]

namespace Kiln

variable {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)}
    (p : Kiln T U G) {F : Type} [Fintype F]
    (A : ∀ i, Matrix a.ι F (p.Letter i))

abbrev frost (t : ℝ) : Probes (p.reg a) :=
  fun i => cool (p.port 0 i) (A i) t

namespace Valid
variable {p A} (h : p.Valid) (v : ∀ i, Into (A i))
include h v

lemma chilly {s} (hs : 0 ≤ s) : p.Dose (p.frost A s) (s^2 * grain n F) := by
  intro i; rw [←h.rate i,sq]; exact (v i).beam _ hs hs

lemma raspy (d) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    p.InTune (p.blast d s) (p.frost A t) (s*(-t*grain n F)) := by
  intro i
  unfold blast Kiln.fire
  rw [T.fire_heat,mul_left_comm,←h.rate i,←mul_assoc]
  exact beam_opposite _ (v i) hs ht

end Valid

abbrev wind (t : ℝ) : Probes (Words p.Letter a.ι) :=
  fun i => cool Port.std (A i) t

private lemma bite {t} (ht : 0 ≤ t) (i) :
    p.frost A t i =
      blend (T.pack _ (.start a)).symm.toEquiv 0 (p.wind A t i) := by
  unfold frost wind
  refine cool_blend _ _ _ ht ?_
  intro x z
  unfold port socket
  rw [T.port_shift]
  refine Prod.ext (Prod.ext rfl (funext (fun j => ?_))) rfl
  cases j

abbrev raw := photo U (speed n) p.loom p.w.e p.w.atPhase

namespace Lit
variable {p A} (h : p.Lit) (v : ∀ i, Into (A i))
include h v

lemma wind_mod {t} (ht : 0 ≤ t) :
    Moderate U.f p.X (p.wind A t) :=
  h.hears.wordRate.moderate_cool _ (Eventually.of_forall v) ht

private lemma wind_read {t} (ht : 0 ≤ t) (x P Q) :
    let f := p.raw.j a.stack (p.wind A t)
    let g := fun R => p.score (p.frost A t) (G.ins (.start a) x R)
    g Q - g P = speed n * (f Q - f P) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (h.watch.reads_close (h.timber.metric _) (h.valid.chilly v ht).calm
      (h.timber.ins (.start a) x P) (h.timber.ins (.start a) x Q))
    ((h.hears.exposure a.stack).tendsto_sub (h.wind_mod v ht) P Q) ?_
  filter_upwards [(h.wind_mod v ht).good] with i good
  simp only [Watch.K,Screen.ins,p.bite A ht]
  rw [read_right (h.watch.ok i) _ good,read_right (h.watch.ok i) _ good]

lemma chilled [Hearing] {b : Stack (Blocks n T.top) F}
    {M} (k : p.circuit b a.stack A M) (m : Into M)
    {t} (ht : 0 ≤ t) (x P) {s} (hs : 0 ≤ s) :
    t*s*grain n F ≤
      p.score (p.frost A t) (G.ins (.start a) x (cold P M s)) -
      p.score (p.frost A t) (G.ins (.start a) x P) := by
  have e := h.heard.fulfills.cold k (Eventually.of_forall v) m
  rw [satCold_iff] at e
  rw [h.wind_read v ht, grain, mul_left_comm _ (speed _)]
  exact mul_le_mul_of_nonneg_left (e t ht P s hs) h.hears.wordRate.pos.le

end Lit
end Kiln
end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Column manometer

The graph test column needed for the draft has a pure marker cooling
probe. Its axis mean agrees with the negative column Busemann
function by passive saturation on one ray + concavity of the mean.
Therefore it saturates from every start, so passes to the fronts.

-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

lemma tits_ray_len {X : Type} [MetricSpace X] [CAT0 X] (ξ : Tits X)
    (x : X) {s} (hs : 0 ≤ s) :
    dist ξ 0 * dist x (ξ.ray x s) = s * dist ξ 0 ^ 2 := by
  have b := ξ.dist_ray x le_rfl hs
  simp [abs_of_nonneg hs] at b
  rw [b]; ring

namespace Sky

lemma AzureArm.column {Y : Sky T} {o t} (ξ : Tits (Y.g.X a))
    (h : Y.AzureArm o t (dist ξ 0)) (z)
    (sat : ∀ r, 0 ≤ r → ∀ w,
      let f := Y.arm o false w (Y.armProbe t)
      f (ξ.ray z r) - f z = r * dist ξ 0 ^ 2)
    (w : Y.stage.FaceSpot none)
    (lip : ∀ x y,
      let f := Y.face o w (Y.frontProbe t)
      f y - f x ≤ dist ξ 0 * dist x y)
    (x y) :
    let f := Y.face o w (Y.frontProbe t)
    ξ.busemann x y = f x - f y := by
  have e := of_one_ray _ ξ h.lip
    (fun x y => by linarith [h.concave x y (1/2) (by norm_num) (by norm_num)]) z
    (fun t ht => (h.agrees (sat t ht)).ge)
  refine of_ray_gains _ _ lip (fun x r hr => ?_) x y
  rw [←tits_ray_len ξ x hr]
  refine h.front ?_ w
  rw [tits_ray_len _ _ hr]
  linarith [e x (ξ.ray x r),ξ.busemann_ray x hr]

end Sky

open _root_.Matrix

abbrev dimer {κ : Type} {E : κ → Type} (a : Rack E)
    {R : Type} [CommRing R] : Matrix (a.sum a).ι a.ι R :=
  fromRows 1 1

lemma dimer_into {κ : Type} {E : κ → Type} (a : Rack E)
    {R : Type} [CommRing R] : Into (dimer a (R := R)) :=
  into_fromRows_one _

namespace Screen
variable (T : Screen B S) (a : T.R)

abbrev manometer : Brush T (T.reg · (a.sum a)) :=
  fun i _ => cool (A := (T.reg i (a.sum a)).lab) (T.socket i (.refl _) 0) (dimer a) 1

lemma manometerCool : (T.manometer a).Cool (grain n a.ι) := by
  refine ⟨a.ι,inferInstance,1,zero_le_one,by simp [grain],
    fun i => ⟨_,dimer_into a,fun x y => mulVec_add ..,fun _ x y => ?_⟩⟩
  have e v : (T.socket i (.refl _) 0).shift x v = x + (0,v) :=
    congrArg (fun z => x + (0,z)) (peg_refl v)
  unfold manometer cool
  split_ifs with h h' h' <;> try rfl
  · obtain ⟨n,v,r⟩ := h
    exact (h' ⟨n,v,r.trans (e _)⟩).elim
  · obtain ⟨n,v,r⟩ := h'
    exact (h ⟨n,v,r.trans (e _).symm⟩).elim
end Screen

namespace Kiln

variable {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)}
   (p : Kiln T U G) (a : T.R)

abbrev gauge := p.score (p.frost (fun _ => dimer a) 1)

namespace Lit
variable {p} (h : p.Lit)
include h

lemma gauge_speed :
    dist (G.column _ (dimer a)) 0 ^ 2 = G.mass a := by
  rw [h.timber.law.column_speed,(dimer_into a).rank]; rfl

lemma gauge_lip (x y) :
    p.gauge a y - p.gauge a x ≤ dist (G.column _ (dimer a)) 0 * dist x y := by
  refine le_trans (le_abs_self _) ((h.valid.lip
    (h.valid.chilly (fun _ => dimer_into a) zero_le_one) y x).trans_eq ?_)
  rw [one_pow,one_mul,h.valid.gran,←h.gauge_speed,Real.sqrt_sq dist_nonneg,mul_comm,
    dist_comm x y]

lemma gauge_on [Hearing] {s} (hs : 0 ≤ s) (x P) :
    let z := G.ins (.start (a.sum a)) x P
    let ξ := G.column _ (dimer a)
    p.gauge a (ξ.ray z s) - p.gauge a z = s*dist ξ 0^2 := by
  refine le_antisymm ((h.gauge_lip a _ _).trans_eq (tits_ray_len _ _ hs)) ?_
  rw [←h.timber.law.cold _ _ _ hs,h.gauge_speed,←h.valid.gran]
  simpa only [one_mul] using h.chilled (fun _ => dimer_into a)
    (p.circuit.rows (p.circuit.id a.stack) (p.circuit.id a.stack))
    (dimer_into a) zero_le_one x P hs

variable {a}

lemma gauge_test {q : Briar G (a.sum a)} {d}
    (v : q.Lines) (s : 0 < G.mass (a.sum a))
    (b : p.Blazing q d)
    (x) {r} (hr : 0 ≤ r) :
    p.gauge a (q.L x 0) - p.gauge a (q.L x (-r)) ≤ r * G.mass a := by
  have pull : p.Pull (p.blast d) (G.mass (a.sum a)) r (q.L x 0) (q.L x (-r)) :=
    ⟨by rw [v.ruler]; ring,fun t ht => by rw [b _ ht]; ring,hr⟩
  have e := h.valid.draft pull s (fun t ht => h.valid.blastDose d ht.le)
    (h.valid.chilly (fun _ => dimer_into a) zero_le_one)
    (fun t ht => h.valid.raspy (fun _ => dimer_into a) d ht.le zero_le_one)
  unfold gauge
  rw [←h.valid.gran]
  linear_combination e

end Lit
end Kiln

namespace Sky.Ignited

variable [Hearing] {Y : Sky T} (h : Y.Ignited)
    {o : Bool} {w : Y.stage.FaceSpot none}

include h

lemma manometer (o : Bool) (w : Y.stage.FaceSpot none) (s : 0 < Y.g.mass a)
    (x y) :
    (Y.g.column _ (dimer a)).busemann x y =
      (Y.roof o w).gauge a x - (Y.roof o w).gauge a y := by
  have eq := (h.roof o w).gauge_speed a
  have k : Y.AzureArm o (fun _ => T.manometer a) (dist (Y.g.column _ (dimer a)) 0) := by
    refine h.axis o ?_ (fun _ => .inr ?_)
    · exact lt_of_le_of_ne dist_nonneg (by intro e; rw [←e] at eq; linarith)
    rw [eq,←(h.roof o w).valid.gran]
    exact T.manometerCool a
  exact k.column _ (Y.g.ins (.start _) (Y.g.o _) 1)
    (fun _ hr v => (h.arch o v).gauge_on a hr _ _) w
    ((h.roof o w).gauge_lip a) x y

lemma draft {q : Briar Y.g a} {d}
    (s : 0 < Y.g.mass a) (v : q.Lines) (b : (Y.roof o w).Blazing q d) :
    q.Draft := by
  refine v.draft (fun r hr => ?_)
  rw [show Briar.testCol a = dimer a from rfl, h.manometer o w s]
  exact (h.roof o w).gauge_test (v.tack _)
    ((add_pos s s).trans_eq (Y.g.mass_join (.plain a a)).symm)
    ((h.roof o w).valid.blazing_tack b _) _ hr

end Sky.Ignited
end OAI.NumberTheory.Langlands.BlochKato.SR
