module

public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Booth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll.Brush
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Console
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
public import OAI.NumberTheory.Langlands.Rack.MarkGeo
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.EN.EvalGood.EvalBatch
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.PathGap
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Relay
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice
import OAI.NumberTheory.Langlands.Rack.Maximal

/-!
# Chamber beacon

For any Jensen test sampled on the study domain, the moving physical
pulse (Roller) carries a varying-duration voice at sector level.
At each evaluation it inherits marking from the digit motion, since
the observation is read out via heated tensor cancellation with zero
Busemann at heat input. Stamp: through allowable duration the moved
sheet at the stamped point coincides with the rotated one, so matches
the ordinary voice.

## Rolling path at a single player
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr EN Lab ArithmeticIntersections Meters

namespace Roll

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
    {p : Nat.Primes}

structure Trial (s : Scene ι E κ) (P : PlaceTower) (v : AbovePrime E p)
    (b : GL ι ℚ_[p.val]) (X : ℝ → Fr p.val ι) (T : ℝ) : Prop where
  bounds : Bounds (s.Λ.fin p.val) b X T
  touch : ∃ t > 0, Touch t X (s.path P v)

abbrev heard (s : Scene ι E κ)
    {G : Geo finiteKit} (M : PhysicalModel p G)
    (b : GL ι ℚ_[p.val]) (X : ℝ → Fr p.val ι)
    {A} (z : Watch s.Λ A) (t : ℝ) :=
  Heard (s.env b).lab (z.view b) t ((s.env b).point M X t)

variable {G : Geo finiteKit} {M : PhysicalModel p G}
    {P : PlaceTower} {A} {s : Scene ι E κ} {z : Watch s.Λ A} {v : AbovePrime E p}
    {b : GL ι ℚ_[p.val]} {X : ℝ → Fr p.val ι} {w t T : ℝ}

namespace Trial

lemma mono (h : Trial s P v b X T) (l : t ≤ T) : Trial s P v b X t :=
  ⟨h.bounds.mono l,h.touch⟩

variable [Panel] (h : Trial s P v b X t) (k : Booth s P v M w) (ht : 0 ≤ t)
include h k

lemma rate : Fr.rate (s.Λ.fin p.val) X = s.S.total := by
  obtain ⟨_,tp,x,y⟩ := h.touch
  rw [← k.rate]
  exact (y.rate_le tp (Scene.step ..) h.bounds.step _).antisymm
    (x.rate_le tp h.bounds.step (Scene.step ..) _)

include ht

lemma same (a : Touch t X (s.path P v)) :
    s.through P v b t ∧ (s.env b).point M X t = s.digit P v M b t := by
  have i : s.through P v b t :=
    ⟨Scene.step ..,h.bounds.le,h.bounds.lower.trans a.1,a.2.trans h.bounds.upper⟩
  refine ⟨i,dist_eq_zero.mp (sq_eq_zero_iff.mp ((k.player.point_dist (s.env b)
    a.1 h.bounds i ht).trans ?_))⟩
  change w * (t^2 * (Fr.rate (s.Λ.fin p.val) X - _)) = _
  rw [h.rate k,k.rate,sub_self,mul_zero,mul_zero]

omit ht in
lemma norm {r} (hr : 0 ≤ r) (le : r ≤ t) :
    dist ((s.env b).point M X t) ((s.env b).point M X r)^2 =
      (t-r)^2 * (w * s.S.total) := by
  rw [k.play.dist_sq (s.env b) hr le h.bounds,mul_assoc,← h.rate k]

lemma size :
    dist ((s.env b).point M X t) 0 ^ 2 = t^2 * (w * s.S.total) := by
  have a := h.norm k le_rfl ht
  rwa [(k.play.caps (s.env b) le_rfl (h.bounds.mono ht)).eq_anchor,anchor_zero,sub_zero] at a

omit h k ht [Panel] in
private lemma ray {A : Lab finiteKit} {x y : State G A} {r n : ℝ}
    (hr : 0 ≤ r) (hle : r ≤ 1)
    (nx : dist x 0 ^ 2 = t^2 * n)
    (ny : dist y 0 ^ 2 ≤ (r*t)^2 * n)
    (d : dist x y ^ 2 ≤ (t-r*t)^2 * n) :
    y = interp 0 x r := by
  apply eq_interp hr hle <;> rw [← sq_le_sq₀ dist_nonneg
    (mul_nonneg (by linarith) dist_nonneg), mul_pow, dist_comm 0 x, nx]
  · rw [← mul_assoc, ← mul_pow]
    simpa only [dist_comm 0 y] using ny
  · rw [← mul_assoc, ← mul_pow,sub_mul,one_mul]
    simpa only [dist_comm y x] using d


private lemma sample (z : Watch s.Λ A) :
    dist (listen (s.env b).lab (z.view b) ((s.env b).point M X t)) 0 ^ 2 = t ^ 2 * (w * s.S.total) := by
  rw [listen, dist_push_zero, dist_tens_zero_sq, h.size k ht]
  simp

private lemma shorter (z : Watch s.Λ A) {r} (hr : 0 ≤ r) (le : r ≤ 1) :
    listen (s.env b).lab (z.view b) ((s.env b).point M X (r*t)) =
      interp 0 (listen (s.env b).lab (z.view b) ((s.env b).point M X t)) r := by
  have a := mul_nonneg hr ht
  have l := mul_le_of_le_one_left ht le
  refine ray hr le (h.sample k ht z) ((h.mono l).sample k a z).le ?_
  rw [dist_listen,h.norm k a l]

private lemma struck (e : s.Even z v) :
    Struck (listen (s.env b).lab (z.view b) ((s.env b).point M X t)) := by
  obtain ⟨u,hu,d,d'⟩ := h.touch
  obtain ⟨r,hr,le,m⟩ : ∃ r > 0, r ≤ 1 ∧ r*t ≤ u :=
    if l : t ≤ u then ⟨1,one_pos,le_rfl,(one_mul t).trans_le l⟩ else
      let p := hu.trans (lt_of_not_ge l)
      ⟨_,div_pos hu p, (div_le_one p).mpr (lt_of_not_ge l).le,(div_mul_cancel₀ _ p.ne').le⟩
  have a := mul_nonneg hr.le ht
  obtain ⟨i,j⟩ := (h.mono (mul_le_of_le_one_left ht le)).same k a ⟨d.mono m,d'.mono m⟩
  let := k.control
  let := k.split
  apply struck_end hr le (low_listen _ (k.play.caps (s.env b) ht h.bounds).lowAll)
  rw [← h.shorter k ht z hr.le le,j]
  exact k.through_ring a i (k.rings_even e a)

lemma sings (e : s.Even z v) : ∃ y, heard s M b X z t y := by
  let := k.control
  let := k.split
  exact struck_heard (k.play.caps (s.env b) ht h.bounds) (h.struck k ht e)

lemma volume (e : s.Even z v) {y} (a : heard s M b X z t y) :
    dist y 0 ^ 2 = t ^ 2 * (w * s.S.total) := by
  rw [← h.sample k ht z]
  apply norm_tap _ _ ht (h.struck k ht e) a
  intro r hr
  rw [← h.shorter k ht z hr.1 hr.2]
  exact (h.mono (mul_le_of_le_one_left ht hr.2)).struck k (mul_nonneg hr.1 ht) e

lemma turn (e : s.Even z v) {y} (a : heard s M b X z t y)
    {r} (hr : 0 ≤ r) (le : r ≤ 1) : heard s M b X z (r*t) (interp 0 y r) := by
  have i := mul_nonneg hr ht
  have l := mul_le_of_le_one_left ht le
  obtain ⟨x,j⟩ := (h.mono l).sings k i e
  have d := Heard.dist_times_sq a j ht i
  rw [h.norm k i l] at d
  have := ray hr le (h.volume k ht e a) ((h.mono l).volume k i e j).le d
  exact this ▸ j

omit h ht in
lemma spoke (hb : Bounds (s.Λ.fin p.val) b X t)
    (a : Touch t X (s.path P v))
    {y} (q : heard s M b X z t y) (tp : 0 < t) : s.Spoken P v M z t y := by
  have n : Trial s P v b X t := ⟨hb,t,tp,a⟩
  obtain ⟨i,j⟩ := n.same k tp.le a
  refine ⟨_,i,?_⟩
  unfold Scene.plays
  rwa [← j]
end Trial

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Heard states inherit marking
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab Rack

namespace Roll

open _root_.Filter

private lemma angle {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [CAT0 X] [CAT0 Y] [CompleteSpace Y] {f : X → Y} (h : Isometry f)
    (o : X) (ξ : Tits X) :
    ∃ η : Tits Y, (∀ x, η.busemann (f o) (f x) = ξ.busemann o x) ∧
      ∀ x t, 0 ≤ t → f (ξ.ray x t) = η.ray (f x) t := by
  let η := titsEnd (f ∘ ξ.ray o)
  have g : IsGeoRay (f ∘ ξ.ray o) := by
    intro s t hs ht
    simpa only [Function.comp_apply,h.dist_eq] using ξ.isGeoRay o hs ht
  have d : dist η 0 = dist ξ 0 := g.speed.trans (by
    rw [Function.comp_apply,Function.comp_apply,h.dist_eq,ξ.dist_ray o zero_le_one le_rfl]
    simp)
  have b (x) : η.busemann (f o) (f x) = ξ.busemann o x := by
    refine tendsto_nhds_unique (η.tendsto_dist_sub _ _) ((ξ.tendsto_dist_sub _ _).congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have k : η.ray (f o) t = f (ξ.ray o t) := by simpa using g.titsEnd_ray ht
    rw [k,h.dist_eq,d]
  refine ⟨η,b,fun x t ht => η.eq_ray _ _ ht ?_ ?_⟩
  · rw [h.dist_eq,d]
    simpa [abs_of_nonneg ht] using (ξ.dist_ray x le_rfl ht).le
  · rw [← η.busemann_sub (f o),b,b,ξ.busemann_sub,ξ.busemann_ray _ ht,d]

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {G : Geo finiteKit}
    {F : SGFun finiteKit.groupoid (Row.core C)}
    {Ω : Type} {J : JensenTest Ω} {g : Gens S Ω}

private lemma beam_dist (P : Print G S F 1) {A} (x y : State G A) :
    dist (P x) (P y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [P.dist_sq,show (1 : PosReal).val = 1 from rfl,one_mul])

lemma glitter [MarkGeoAPI.{0,0}] [DeleteAPI.{0,0}]
    (P : Print G S F 1)
    {A : Lab finiteKit} {D : ALab finiteKit} (z : A → D)
    {x : Ω → State G D.lab} {y : Ω → State G A} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ s, Heard D z t (x s) (y s))
    (k : Mark J S g (fun s => P (x s))) :
    Mark J S g (fun s => P (y s)) := by
  let a := fun s => listen D z (x s)
  have m : Mark J S g (fun s => P (a s)) := by
    simp only [a, listen, P.map_push, P.map_tens]
    exact (((Mark.const _).mul k).act _).act _
  obtain ⟨η,b,r⟩ := angle (isometry_iff_dist_eq.mpr (beam_dist P)) 0
    (readDir G (.snd A D.lab))
  have q (s) : η.busemann (P 0) (P (a s)) = 0 := (b _).trans ((h s).struck ht)
  have l : Mark J S g (fun s => η.ray (P (a s)) t) :=
    MarkGeoAPI.result.ray (fun _ => η) (fun _ => rfl)
      (o := fun _ => P 0) (fun _ _ => Mark.const _) m (by simp only [q]; simp) t
  have u (s) : η.ray (P (a s)) t = P (y s ⊗ₑ anchor G D.lab t) :=
    (r (a s) t ht).symm.trans (congrArg _ (h s))
  simp only [u,P.map_tens] at l
  have n := l.act (F.mulIso A D.lab).symm
  simp only [LMS.act_symm_act] at n
  intro _ ge max
  exact DeleteAPI.left max (n ge max) (HasBound.const _) (fun _ => P.centered _)

lemma shorten [MarkGeoAPI.{0,0}] (P : Print G S F 1)
    {A : Lab finiteKit} {x y : Ω → State G A} {d t : ℝ} (ht : 0 < t)
    (k : Mark J S g (fun s => P (x s)))
    (n : ∀ s, dist (x s) 0 = d)
    {τ} (f : τ ∈ J.h) (l : ∀ s, τ s ∈ Set.Icc 0 t)
    (e : ∀ s, y s = interp 0 (x s) (τ s / t)) :
    Mark J S g (fun s => P (y s)) := by
  have a s := div_nonneg (l s).1 ht.le
  have b s := (div_le_one ht).mpr (l s).2
  apply MarkGeoAPI.result.segment (Mark.const (P 0)) k
  · intro s
    rw [beam_dist,beam_dist,beam_dist,e s,dist_comm 0 (interp ..),
      dist_interp_left _ _ (a s) (b s),dist_interp_right _ _ (a s) (b s)]
    ring
  · convert J.h.smul_mem (d/t) f using 1
    ext s
    rw [beam_dist,e s, dist_comm,dist_interp_left _ _ (a s) (b s),
      dist_comm 0,n,Pi.smul_apply,smul_eq_mul]
    ring
  · convert J.h.sub_mem (J.const_mem d) (J.h.smul_mem (d/t) f) using 1
    ext s
    rw [beam_dist,e s,dist_interp_right _ _ (a s) (b s),
      dist_comm 0,n,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Chamber beacon: a moving physical pulse
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr EN Lab ArithmeticIntersections Meters Rack

namespace Roll

variable {B : Base} {E : GField} {N : Sky finiteKit B.R}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

abbrev field (p : Nat.Primes) := Tilt p (Cp p)

def Swept {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
    {Ω : Type} {p : Nat.Primes} {G}
    (M : PhysicalModel p G)
    {F} (P : Print G S F 1)
    (σ : Study (field p)) (V : Set (BLine (field p))) (ξ : Ω → field p)
    (J : JensenTest Ω) (g : Gens S Ω) : Prop :=
  ∀ (D : ALab finiteKit) [PPower p D] (U),
    MovesOn σ V U → Mark J S g (fun s => P (M.read D (U (ξ s))))

variable {A : Lab finiteKit} {Ω : Type}

structure Signal (H : House B N E) (j : Post E)
    (s : Scene ι E κ) (z : Watch s.Λ A)
    (σ : Study (field j.1)) (V : Set (BLine (field j.1))) (L : Brush j.1 κ)
    (ξ : Ω → field j.1) (J : JensenTest Ω) (τ : Ω → ℝ)
    (y : Ω → State (N.loc (spot B j.2)) A) : Prop where
  reg (u) : N.reg (y u)
  volume (u ω) :
    dist (N.periscope (B.prime j.1) ω (y u)) 0 =
      τ u * Real.sqrt (H.w * s.S.total)
  stamp (u) {k m c} : Lead j.1 s.S c → Stamp L (ξ u) k m →
    (∀ a, s.θ j.2 ^ k a = 1) → 0 ≤ m → 0 < τ u → τ u ≤ m*c →
    (s.translate (fun a => k a * logP j.1)).Spoken H.P j.2 (H.loc j) z (τ u) (y u)
  marked {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {F}
      (ω : (spot B j.2).Eval)
      (P : Print (N.fiber (ω.expand (B.prime j.1))) S F 1) (g) :
    Swept (H.meter j.1 _) P σ V ξ J g →
      Mark J S g (fun u => P (N.periscope (B.prime j.1) ω (y u)))

open MeasureTheory in
private lemma reg_of_heard
    {R : Type} [MeasurableSpace R] [TopologicalSpace R] [CompactSpace R] [BorelSpace R]
    {μ : Measure R} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {G : Geo finiteKit} {F : R → Geo finiteKit}
    {reg : ∀ {A}, State G A → Prop}
    {π : ∀ i {A}, State G A → State (F i) A}
    (e : EvalGood G μ F reg π)
    {D : ALab finiteKit} {z : A → D} {x : State G D.lab} {t y}
    (hx : reg x) (h : Heard D z t x y) : reg y := by
  let b := e.batch
  let g := (shear D ⟨z, True.intro⟩).symm
  have a := batch_heat b (b.push g (b.tens (b.zero _) (e.mark_orbit hx))) (.snd ..) t
  have c : reg (y ⊗ₑ anchor G D.lab t) := h ▸ a.1
  let := e.split_base
  simpa using (e.reg_split c).1

variable [N.Good] [N.Grouped] [Panel]
    {H : House B N E} {j : Post E}
    {s : Scene ι E κ} {z : Watch s.Λ A}

private lemma shout
    (lit : H.Lit) (sec : (spot B j.2).SectorOf (B.prime j.1))
    (h : s.Good j.2) (e : s.Even z j.2)
    {b X t} (q : Trial s H.P j.2 b X t) (ht : 0 ≤ t) :
    ∃ y, heard s (H.loc j) b X z t y ∧ N.reg y ∧
      ∀ ω : (spot B j.2).Eval,
        heard s (H.meter j.1 (ω.expand (B.prime j.1))) b X z t
          (N.periscope (B.prime j.1) ω y) := by
  let := lit.good
  obtain ⟨y,a⟩ := q.sings (H.D.booth j h) ht e
  obtain ⟨r,g⟩ := (lit.relay j).point (s.env b) q.bounds ht
  have p := N.periscopeGood sec
  have ry := reg_of_heard p r a
  refine ⟨y,a,ry,fun ω => ?_⟩
  have k := (eval_heard p _ _ _ r ry).mp a ω
  rw [g] at k
  exact k

omit [Panel] in
private lemma length_eq (w T x t : ℝ) (h : x^2 = t^2 * (w*T))
    (hx : 0 ≤ x) (ht : 0 ≤ t) : x = t * Real.sqrt (w*T) := by
  rw [← Real.sqrt_sq hx,h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht]

private lemma beam [MarkGeoAPI.{0,0}] [DeleteAPI.{0,0}]
    {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
    {p : Nat.Primes} {v : AbovePrime E p} {G} {M : PhysicalModel p G} {w} {F}
    {P₀} (h : Booth s P₀ v M w) (e : s.Even z v)
    (P : Print G S F 1)
    {σ : Study (field p)} {V} {ξ : Ω → field p} {J : JensenTest Ω} {g}
    {τ} (a : τ ∈ J.h) {T : ℝ} (t : 0 < T) (l : ∀ u, τ u ∈ Set.Icc 0 T)
    {b : GL ι ℚ_[p.val]} (X : field p → ℝ → Fr p.val ι)
    (q : ∀ u, Trial s P₀ v b (X (ξ u)) T)
    (m : MovesOn σ V (fun u => path (s.Λ.fin p.val) b (X u) T))
    {y : Ω → State G A} (k : ∀ u, heard s M b (X (ξ u)) z (τ u) (y u))
    (r : Swept M P σ V ξ J g) :
    Mark J S g (fun u => P (y u)) := by
  choose x j using fun u => (q u).sings h t.le e
  have : PPower p.val (s.env b).lab :=
    inferInstanceAs (PPower p.val (Period.Rel (s.env b).g b))
  have kx : Mark J S g (fun u => P (x u)) :=
    glitter P (D := (s.env b).lab) (x := fun u => (s.env b).point M (X (ξ u)) T)
      (z.view b) t.le j (r (s.env b).lab
        (fun c => path (s.Λ.fin p.val) b (X c) T) m)
  refine shorten P t kx
    (fun u => length_eq _ _ _ _ ((q u).volume h t.le e (j u)) dist_nonneg t.le) a l ?_
  intro u
  have j' := (q u).turn h t.le e (j u) (div_nonneg (l u).1 t.le)
    ((div_le_one t).mpr (l u).2)
  rw [div_mul_cancel₀ _ t.ne'] at j'
  exact Heard.unique (k u) j'

lemma beacon [Roller] [IsAlgClosed (field j.1)] [MarkGeoAPI.{0,0}] [DeleteAPI.{0,0}]
    (lit : H.Lit) (sec : (spot B j.2).SectorOf (B.prime j.1))
    (h : s.Good j.2) (e : s.Even z j.2)
    {σ : Study (field j.1)} {V L d}
    (adm : σ.Admissible) (op : IsOpen V) (sub : V ⊆ σ.region)
    (wet : Wet σ V L d)
    {ξ : Ω → field j.1} (mem : ∀ u, BLine.pt (ξ u) ∈ V)
    {J : JensenTest Ω} {τ} (a : τ ∈ J.h) (τp : ∀ u, 0 ≤ τ u) :
    ∃ y, Signal H j s z σ V L ξ J τ y := by
  obtain ⟨T,t,l⟩ : ∃ T : ℝ, 0 < T ∧ ∀ u, τ u ∈ Set.Icc 0 T := by
    obtain ⟨R,r⟩ := (J.bounded a).bddAbove
    exact ⟨max 1 R,by positivity,fun u => ⟨τp u,(r ⟨u,rfl⟩).trans (le_max_right ..)⟩⟩
  let X := traceLeg s.S (s.θ j.2) (s.L.eye H.P j.2) (s.Λ.fin j.1) L
  have f := h.frSplit H.P
  obtain ⟨b,bnd,m⟩ := Roller.moves adm op sub wet s.S (s.θ j.2) f t
  have q u : Trial s H.P j.2 b (X (ξ u)) T := by
    obtain ⟨c,r⟩ := get_lead j.1 s.S
    exact ⟨bnd _ (mem u),_, lt_min (mul_pos wet.damp r.1) r.1,
      wet.touch f r (mem u) (min_le_left ..) (min_le_right ..)⟩
  have k u := (q u).mono (l u).2
  choose y hy reg ev using fun u => shout lit sec h e (k u) (τp u)
  have o ω : Booth s H.P j.2 (H.meter j.1 ω) H.w := ⟨lit.player _ _,h⟩
  refine ⟨y,reg,fun u ω => length_eq _ _ _ _
      ((k u).volume (o _) (τp u) e (ev u ω)) dist_nonneg (τp u),?_,?_⟩
  · intro u i n c lead stamp rot np tp le
    let s' := s.translate (fun a => i a * logP j.1)
    have h' : s'.Good j.2 := ⟨h.unram,h.splits⟩
    let := lit.good
    exact Trial.spoke (H.D.booth j h') (k u).bounds
      (stamp.touch f lead rot np le) (hy u) tp
  · intro _ _ _ _ _ ω P g r
    exact beam (o _) e P a t l X q m (fun u => ev u ω) r

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
