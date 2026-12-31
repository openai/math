module

public import OAI.NumberTheory.Langlands.Fr.ObservationAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Zoom
import OAI.NumberTheory.Langlands.Fr.TwinBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Rel
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Cofinal
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.EntropyTensorBasic

/-!
Pickup precision via shell experiment refinement. The shell environment
wants a period; fix an arbitrary one and lift the observed quantity by
digit surjectivity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr.Pickup

open EN Lab LatticeModifications Period ArithmeticShtukas.Pulse

variable {p : Nat.Primes} {G : Geo finiteKit} {A : Lab finiteKit}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Pickup p G A ι}
    {M N K : ℝ → Fr p ι} {w s t : ℝ}
    {b c : GL ι ℚ_[p.val]}


structure Kit (P : Pickup p G A ι) (w : ℝ) : Prop where
  play : PlayLaws ι P.meter w

namespace Kit

variable (k : Kit P w)
include k

private abbrev env (P : Pickup p G A ι) (b : GL ι ℚ_[p.val]) : Traj.Env p ι :=
  ⟨⟨1, fun _ _ => 1, Filter.Eventually.of_forall (fun _ _ => rfl)⟩, P.g, b⟩

lemma control : Control G := k.play.good.control

lemma split : Split G := k.play.good.split

lemma caps (ht : 0 ≤ t) (hb : Bounds P.g b M t) :
    Caps (P.D b) (P.X M b t) 0 t :=
  k.play.caps (env P b) ht hb

lemma low (ht : 0 ≤ t) (hb : Bounds P.g b M t) : LowAll (P.X M b t) 0 :=
  letI := k.control
  (k.caps ht hb).lowAll

lemma lon (ht : 0 ≤ t) (hb : Bounds P.g b M t) :
    EN.lon (P.X M b t) = t * w * rate P.g M :=
  k.play.lon (env P b) ht hb

lemma dist_sq (hs : 0 ≤ s) (hst : s ≤ t) (hb : Bounds P.g b M t) :
    dist (P.X M b t) (P.X M b s) ^ 2 = (t-s)^2 * (w * rate P.g M) := by
  rw [← mul_assoc]
  exact k.play.dist_sq (env P b) hs hst hb

lemma cold (hb : Bounds P.g b M 0) : P.X M b 0 = 0 :=
  (k.caps le_rfl hb).eq_anchor.trans (anchor_zero ..)

lemma norm (ht : 0 ≤ t) (hb : Bounds P.g b M t) :
    dist (P.X M b t) 0 ^ 2 = t^2 * (w * rate P.g M) := by
  simpa only [k.cold (hb.mono ht), sub_zero] using k.dist_sq le_rfl ht hb

private lemma precision (ht : 0 ≤ t) (hb : Bounds P.g b M t)
    (hc : Bounds P.g c M t) (le : lat b ≤ lat c) :
    Zoom.Dark (listen (P.D c) (P.view c) (P.X M c t))
      (listen (P.D b) (P.view b) (P.X M b t)) := by
  have := k.control
  choose g hg using fun a => (k.play.valid (env P b)).surj (P.view b a)
  have hg' (a : A) : (env P c).dest.digit (g a) = P.view c a := calc
    _ = relMono (g := P.g) le_rfl le ((env P b).dest.digit (g a)) :=
      (relMono_digit le_rfl le ((env P b).Λ.projP P.g (g a))).symm
    _ = _ := (congrArg (relMono le_rfl le) (hg a)).trans (relMono_digit le_rfl le (P.z a))
  let u (a : A) := (g a).val
  have vb : (env P b).dest.catalyst.q ∘ u = P.view b :=
    funext fun a => ((env P b).dest.catalyst_q _ (g a).property).trans (hg a)
  have vc : (env P c).dest.catalyst.q ∘ u = P.view c :=
    funext fun a => ((env P c).dest.catalyst_q _ (g a).property).trans (hg' a)
  rw [← vb, ← vc]
  have hf : (env P b).Finer (env P c) := ⟨rfl, le_rfl, le⟩
  exact dark (J := (env P c).dest) (J' := (env P b).dest)
    (x := (env P c).point P.meter M t) (x' := (env P b).point P.meter M t)
    (g := u) (t := t) (k.play.valid _) (k.low ht hb) (k.play.refine_point hf ht hb hc)
    rfl (fun a => (g a).property)

open _root_.Filter

lemma strikes_precision (hm : Inside P.g M) (ht : 0 ≤ t) (hb : Bounds P.g b M t)
    (hc : Bounds P.g c M t) (h : P.Strikes M b t) : P.Strikes M c t := by
  obtain ⟨n, hn, l, l'⟩ := ((hm.eventually t).and ((eventually_lat_uniform_pow _ b).and
    (eventually_lat_uniform_pow _ c))).exists
  exact (k.precision ht hn hc l').struck.mp ((k.precision ht hn hb l).struck.mpr h)

lemma heard_precision (hm : Inside P.g M) (ht : 0 ≤ t) (hb : Bounds P.g b M t)
    (hc : Bounds P.g c M t) {y} (h : Heard (P.D b) (P.view b) t (P.X M b t) y) :
    Heard (P.D c) (P.view c) t (P.X M c t) y := by
  obtain ⟨n, hn, l, l'⟩ := ((hm.eventually t).and ((eventually_lat_uniform_pow _ b).and
    (eventually_lat_uniform_pow _ c))).exists
  exact ((k.precision ht hn hc l').heard ht y).mp (((k.precision ht hn hb l).heard ht y).mpr h)

end Kit
end OAI.NumberTheory.Langlands.Fr.Pickup
