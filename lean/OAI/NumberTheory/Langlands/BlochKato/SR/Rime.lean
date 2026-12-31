module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Range
import OAI.NumberTheory.Langlands.BlochKato.Cal.Complement

/-!
# Cooling columns at roof and berth

In fired charts the column reward lower bounds extend to symmetric
segments. The constant cooling brush passes between a pitched berth
and its roof. In particular full marker cooling always transfers;
this gives sunlight at the berth.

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

namespace Kiln.Fired

variable {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)}
    {p : Kiln T U G} {q : Briar G a} {d} (h : p.Fired q d)
include h

/-- Symmetric segment comparison. -/
lemma double (x) (P : ℝ → Point a.ι)
    {D} (line : ∀ s t, dist (P s) (P t)^2 = (s-t)^2*D)
    {t C} (g : p.Dose t C) (r : ℝ) :
    let f := fun u => p.score t (q.inflate x (P u))
    2 * (f r - f 0) ≤ f r - f (-r) := by
  have e := (h.valid.law _).concave (h.valid.reading g) (p := q.inflate x (P 0))
    (h.patch.aligned h.prism x (P (-r)) (P r)) (by
      simp only [h.patch.dist_sq,dist_self,line]; exact le_of_eq (by ring))
  dsimp only; linarith

variable [Hearing] (x : G.X (.nil _))
    {F : Type} [Fintype F] {b : Stack (Blocks n T.top) F}
    {A M} (k : p.circuit b a.stack A M)
    (v : ∀ i, Into (A i)) (m' : Into M)
    {s : ℝ} (hs : 0 ≤ s)
include k v m' hs

lemma slope (Q) {r} (hr : 0 ≤ r) :
    let f := fun P => p.score (p.frost A s) (q.inflate x P)
    s*r*grain n F ≤ f (cold Q M r) - f Q := by
  have e := (satCold_iff ..).mp (h.columns k v m' x) s hs Q r hr
  change _ ≤ p.ink q x (p.frost A s) _ - p.ink q x (p.frost A s) _ at e
  rw [h.ink_sub (h.valid.chilly v hs).calm,le_div_iff₀ h.rate.pos] at e
  exact le_trans (le_of_eq (by unfold grain; ring)) e

lemma slopes (Q) {r} (hr : 0 ≤ r) :
    let f := fun P => p.score (p.frost A s) (q.inflate x P)
    s * (2*grain n F*r) ≤ f (cold Q M r) - f (cold Q M (-r)) := by
  refine le_trans ?_ (h.double x _ (dist_cold_sq Q M) (h.valid.chilly v hs) r)
  simp only [cold_zero]
  linear_combination 2*(h.slope x k v m' hs Q hr)

omit k v m' hs

lemma ice_lower {s} (hs : 0 ≤ s) {r t : ℝ} (le : t ≤ r) :
    let f := p.score (p.frost (a := a) (F := a.ι) 1 s)
    s*(r-t)*G.mass a ≤ f (q.L x r) - f (q.L x t) := by
  have e := h.slope x (p.circuit.id _) (fun _ => into_one) into_one hs
    (ballQ t) (sub_nonneg.mpr le)
  dsimp only at e
  rw [cold_one_scale,scale_ballQ,h.valid.gran,h.patch.ball,h.patch.ball] at e
  simpa using e

lemma ice_tilt {s} (hs : 0 ≤ s) :
    q.Tilt (p.score (p.frost (F := a.ι) 1 s)) s := by
  let f := fun u => p.score (p.frost (F := a.ι) 1 s) (q.L (G.o _) u)
  have e {t r} (le : t ≤ r) : f r - f t = s*(r-t)*G.mass a := by
    refine le_antisymm (le_trans (le_abs_self _)
      ((h.valid.lip (h.valid.chilly (fun _ => into_one) hs) _ _).trans ?_)) (h.ice_lower _ hs le)
    have := h.mass
    rw [h.valid.gran]
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hs (by linarith)) this.le)
    rw [mul_pow,h.patch.ruler,Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  intro t r; change f t - f r = _
  rcases le_total r t with le|le
  · linear_combination e le
  · linear_combination -(e le)

end Kiln.Fired

namespace Screen

variable (T : Screen B S) {a : T.R} {F : Type} [Fintype F]
    (A : ∀ i, Matrix a.ι F (T.Letter i))

abbrev chisel : Brush T (T.reg · a) :=
  fun i _ => cool (A := (T.reg i a).lab) (T.socket i (.refl _) 0) (A i) 1

lemma chisel_smul (s : ℝ) (i g) :
    s • T.chisel A i g = cool (A := (T.reg i a).lab) (T.socket i (.refl _) 0) (A i) s := by
  funext x y; simp [chisel,cool,mul_ite]

lemma chisel_cool (v : ∀ i, Into (A i)) : (T.chisel A).Cool (grain n F) := by
  refine ⟨F,inferInstance,1,zero_le_one,by simp [grain],
    fun i => ⟨_,v i,fun _ _ => mulVec_add ..,fun _ x y => ?_⟩⟩
  have e u : (T.socket i (.refl _) 0).shift x u = x + (0,u) :=
    congrArg (fun z => x + (0,z)) (peg_refl u)
  unfold chisel cool
  split_ifs with h h' h' <;> try rfl
  · obtain ⟨n,u,r⟩ := h
    exact (h' ⟨n,u,r.trans (e _)⟩).elim
  · obtain ⟨n,u,r⟩ := h'
    exact (h ⟨n,u,r.trans (e _).symm⟩).elim

end Screen

namespace Sky

open Analysis.Langlands

variable (Y : Sky T) (o : Bool)
    {r : Ribbon T.music} {z : T.music.Time}

section
variable {F : Type} [Fintype F] (A : ∀ i, Matrix a.ι F (T.Letter i))

lemma chisel_direct (w : Y.Spot) (s) :
    Y.direct o w (T.chisel A) s =
      (Y.berth o w).score ((Y.berth o w).frost (A <| (Y.berth o w).i ·) s) := by
  unfold direct
  refine congrArg _ (funext fun _ => ?_)
  exact T.chisel_smul A s _ _

lemma chisel_refl (v : Y.stage.FaceSpot (some r)) (s) :
    Y.reflected o v (T.chisel A) s =
      (Y.roof o v).score ((Y.roof o v).frost (A <| (Y.roof o v).i ·) s) := by
  unfold reflected
  refine congrArg _ (funext fun _ => ?_)
  exact T.chisel_smul A s _ _

end

abbrev iceberg {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)} (p : Kiln T U G) (a : T.R) (s) :=
  p.score (p.frost (a := a) (F := a.ι) 1 s)

namespace Scorched
variable [Hearing] {Y o} {q : Briar Y.g a} {d : Y.Textile o a}
    (h : Y.Scorched o q d) {w : Y.Spot} (hz : Y.Sees w z)
include h hz

lemma iceberg_leg {s} (hs : 0 < s) : q.Tilt (iceberg (Y.berth o w) a s) s := by
  obtain ⟨r,v,A⟩ := h.aim hz
  let m := min 1 (Age.u z)
  have mp : 0 < m := lt_min zero_lt_one (Age.u_pos _)
  have echo (x) : iceberg (Y.roof o v) a (m*s) x = m * iceberg (Y.berth o w) a s x := by
    have e := h.echo (o := o) A hs (.inl (T.chisel_cool (a := a) 1 (fun _ => into_one))) x
    rw [Y.chisel_direct,Y.chisel_refl] at e
    exact e
  intro t u
  apply mul_left_cancel₀ mp.ne'
  rw [mul_sub,←echo,←echo]
  exact ((h.fired v).ice_tilt (mul_pos mp hs).le t u).trans (by ring)

lemma streak : q.Streak ((Y.berth o w).sun _) := by
  have k := (h.berth o hz).valid
  refine ⟨h.mass.ne',1,by norm_num,fun s hs => ?_⟩
  have e := k.chilly (a := a) (A := 1) (F := a.ι) (fun _ => into_one) hs.le
  rw [k.gran] at e
  rw [mul_one]
  exact ⟨_,k.reading e,
    k.watch.lip_sq (k.timber.metric _) (Eventually.of_forall fun i => (e i).self.le),
    h.iceberg_leg hz hs⟩

lemma full (x P Q) :
    ((Y.berth o w).sun a).Full (q.inflate x P) (q.inflate x Q) := by
  have k := h.berth o hz
  exact h.patch.aligned (h.patch.prism (k.valid.law _) (h.streak hz) (k.clear a)) x P Q

end Scorched

namespace Ignited
variable [Hearing] [Compression] {Y} (h : Y.Ignited)
include h

private lemma sun_of_full (w : Y.Spot) (hz : Y.Sees w z)
    (x y : Y.g.X (T.table o))
    (f : ((Y.berth o w).sun _).Full x y) :
    (h.platform o).Sunny w x y := by
  have k := h.berth o hz
  intro u hu
  change Tendsto _ _ (𝓝 (u * dist x y))
  have e : (Y.berth o w).sun _ u x y = u * dist x y := by
    apply (sq_eq_sq₀ ((k.valid.law _).nonneg hu x y) (by positivity)).mp
    rw [mul_pow]; exact f u hu
  rw [←e]
  exact k.watch.solar (k.timber.metric _) _ _ hu

lemma sunny (w : Y.Spot) (hz : Y.Sees w z) (x P Q) :
    (h.platform o).Sunny w ((h.ports o).ins x P) ((h.ports o).ins x Q) := by
  rw [h.ins,h.ins]
  exact h.sun_of_full _ _ hz _ _ ((h.tray o).full hz x _ _)

lemma foot (x Q) :
    (h.platform o).asPoint ((h.ports o).ins x Q⁻¹) = (Y.tray o).inflate x Q := by
  rw [h.ins]
  change (Y.tray o).inflate x Q⁻¹⁻¹ = _
  rw [inv_inv]

lemma cold_of_wire {F : Type} [Fintype F] {M}
    (b : Stack (Blocks n T.top) F)
    (A : ∀ i, Matrix (T.table o).ι F (T.Letter i))
    (v : ∀ i, Into (A i)) (m' : Into M)
    (k : ∀ r (w : Y.stage.FaceSpot (some r)),
      (Y.roof o w).circuit b (T.table o).stack (A <| (Y.roof o w).i ·) M) :
    (h.platform o).Cold M (grain n F) := by
  have g := T.chisel_cool A v
  refine ⟨_,g,?_⟩
  intro w z hz x Q t ht s hs
  obtain ⟨r,W,B⟩ := h.aim hz
  apply h.declareLow _ B hs (.inl g)
  dsimp only
  erw [h.foot,h.foot,chisel_refl]
  exact ((h.tray o).fired W).slopes x (k _ W) (fun _ => v _) m'
    (mul_pos (lt_min zero_lt_one (Age.u_pos _)) hs).le Q ht

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
