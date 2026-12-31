module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.EvolveAPI

/-!
# Acoustic packets for tube stability

The variation potential in each chamber, cut off in time and possibly
modulated, is an acoustic packet. See `Tests`.

We also prove two properties via divergence:
* `Across` (interaction with a fixed tone).
* A transverse energy argument akin to a Morawetz estimate. For a
  packet further localized to a narrow band about a hypersurface,
  its surviving frequencies must propagate tangentially to that
  hypersurface.

Also, `Trial.positive` is the resulting positivity for the total
energy on the slab. It uses the time-strip estimate to discard
boundaries.

Compare ADS (atube), flux positivity; also trilinear estimates
(instead of a direction-dependent multiplier to cancel the
non-aligned interactions, we use a flux argument to cut down the
possibilities).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix Toll.Tactic DecArith FilterAll PolyFamily RealArith

section
open scoped Stability.Gather Toll.Ring

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.FormCalc

variable [Setup]

def kineticPair (e : Fld Legs) (f : Fld Pot) : Fld (Two HP) :=
  fun x => kinetic (e x) (f x)

def drum (e : Fld Legs) (f : Fld Pot) :=
  edge₂ (kineticPair e f)

structure SetPiece (c : Chamber) (e : HF Legs) (m : Hy Mtx) : Prop where
  within : Within (fun m => Thread m 0) m
  even : Evenly 1 0 e
  diff : Peak c.region c.d (fun x => e x - colegs m)

structure Player (c : Chamber) (e : HF Legs) (f : HF Pot) : Prop where
  circuit : Circuit c f
  force : Boxed c 0 (drum e f)

variable {c : Chamber} {e : HF Legs} {m : Hy Mtx} {f g : HF Pot} {a : HF ℝ} {p : ℝ}

lemma cost_on {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    {p : X → Prop} {x : Hy X} (h : Within p x) (F : X → E)
    (hc : ∀ z, p z → ContinuousAt F z) : Size 0 (F x) := by
  obtain ⟨_,hk,hp,he⟩ := h
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn fun z hz =>
    (hc z (hp z hz)).continuousWithinAt
  exact size_shorter (Size.const C) (he.mono fun hx => hC _ hx)

namespace SetPiece

lemma frame (h : SetPiece c e m) : Size 0 m :=
  cost_on h.within id fun _ _ => continuousAt_id

lemma inv (h : SetPiece c e m) : Size 0 m⁻¹ :=
  cost_on h.within Inv.inv fun z hz => continuousAt_matrix_inv _
    (by simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hz.toTimeFrame.det)

lemma det (h : SetPiece c e m) : Size 0 m.det :=
  cost_on h.within Matrix.det fun _ _ => continuous_id.matrix_det.continuousAt

end SetPiece

lemma Chamber.Flat.peak {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HF E} (h : c.Flat f) (hf : Ev (Fine f))
    {z : Hy (V 4)} (hz : Ev (z ∈ c.region)) :
    Peak c.region c.d (fun x => f x - f z) :=
  ⟨filter_all _ => (¡hf).sub (.const _), fun hx => h _ _ hx hz⟩

lemma Chamber.inside (c : Chamber) : Ev (c.region ⊆ slab) := .of_forall fun h => h.1

lemma Chamber.point {z : Hy (V 4)} (h : Ev (z ∈ c.region)) : Ev (z ∈ slab) :=
  h.mono fun hz => hz.1

section
variable [Ready] [Pick] {u v : HF Split}

lemma Backdrop.setting (h : Backdrop u) :
    ∀ᶠ c in chambers, ∀ z : Hy (V 4), Ev (z ∈ c.region) →
      SetPiece c (Split.e ∘ u) (frame z) := by
  have hq : Spot slab 0.001 0 (Split.e ∘ refSol) :=
    (spotRef.map Rules.linear.Split.e).rate (by unfold q₀; norm_num)
  filter_upwards [chamber_flat hq] with c hc z hz
  refine ⟨given.frameMargin _ (Chamber.point hz),h.coframe_even,
    peak_congr (Peak.add ((h.near.shrink c.inside).mono ?_) (hc.peak hq.fine hz)) ?_⟩
  · darith [show c.d ≤ 0.001 from c.width.small]
  · exact .of_forall (funext fun _ => sub_add_sub_cancel ..)

lemma Trial.player [SlabAPI] (t : Trial u v) (h : Backdrop u) :
    ∀ᶠ c in chambers, Player c (Split.e ∘ u) (Split.a ∘ v) := by
  filter_upwards [t.cable.circuit,boxed (t.kinetic_bound h)] with _ hc hf
  exact ⟨hc,hf⟩

end

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {f : HF E} {r : ℝ}

lemma Boxed.press [FiniteDimensional ℝ F] {L : F → E → G} (hL : IsBilinearMap ℝ L)
    (hf : Boxed c r f) {g : HF F} (hg : Peak slab 0 g) :
    Boxed c r (fun x => L (g x) (f x)) := by
  rw [← zero_add r]
  exact ⟨Surf.bi hL hg hf.sea, (Surf.bi hL hg hf.localSea).congr
    (.of_forall (funext fun _ => hL.smul_right ..))⟩

omit [FiniteDimensional ℝ E] in
lemma patch_ext_eq [UIdx] (d : Frm E →ₗ[ℝ] F)
    {a : Fld ℝ} {f : Fld E}
    (ha : Fine (damp c.m a)) (hf : Fine f) :
    extD d (c.patch a f) =
      (fun x => d (long4 (parts (damp c.m a) x) (f x))) + c.patch a (extD d f) :=
  extD_latch d ha hf

lemma Boxed.cross (hf : Boxed c r f) (ha : Mask c p a) (d : Frm E →ₗ[ℝ] F) :
    Sea (r-p) (fun x => d (long4 (parts (damp c.m a) x) (f x))) :=
  (Surf.pi fun i => hf.patch_grad ha i).map d.isLinear

lemma Boxed.ext [FiniteDimensional ℝ F] (d : Frm E →ₗ[ℝ] F)
    (hf : Boxed c r f) (h : Boxed c r (extD d f)) (ha : Mask c p a) :
    Sea (r-p) (extD d (c.patch a f)) :=
  ((hf.cross ha d).add ((h.patch ha.peak).1.mono (by darith [ha.lo]))).congr
    (filter_all _ => (patch_ext_eq _ (¡ha.total).toFine ¡hf.sea.fine).symm)

end

lemma kineticPair_patch (c : Chamber) [UIdx] (a : Fld ℝ) (e : Fld Legs) (f : Fld Pot) :
    kineticPair e (c.patch a f) = c.patch a (kineticPair e f) :=
  funext fun _ => Rules.bi.kinetic.smul_right ..

namespace Player

lemma plays (hf : Player c e f) (ha : Mask c p a) :
    Held c.region 0 (c.patch a f) :=
  hf.circuit.boxed.patch ha.peak

lemma hush (hf : Player c e f) (ha : Mask c p a) :
    Ev (Hush (c.patch a f)) :=
  ha.patch hf.circuit.boxed.sea.fine

lemma drum_bound (hf : Player c e f) (he : SetPiece c e m) (ha : Mask c p a) :
    Sea (-p) (drum e (c.patch a f)) := by
  unfold drum
  simp only [kineticPair_patch]
  rw [← zero_sub]
  exact (hf.circuit.boxed.press Rules.bi.kinetic he.even.peak).ext alt₂ hf.force ha

variable [Ready] [SlabAPI]

lemma doublet (hf : Player c e f) (he : SetPiece c e m) (ha : Mask c p a) :
    ∀ᶠ s in ear, Doublet m s.idx (fence LorAlg) (fun t => s.coeff t (c.patch a f)) := by
  let u : HF Pot := c.patch a f
  let δ : HF Legs := fun x => e x - colegs m
  have hu : Held c.region 0 u := hf.plays ha
  have hδ : Peak c.region c.d δ := he.diff
  have hbug : Sea c.d (kineticPair δ u) := by unfold kineticPair; toll [hδ,hu]
  have hok : Ev (Hush (kineticPair e u)) :=
    filter_all _ => (¡(hf.hush ha)).bi Rules.bi.kinetic ¡he.even.peak.fine
  filter_upwards [coeff_size hu.1, hf.circuit.root.fast ha,hf.circuit.fence ha,
    coeff_size hbug, coeff_size (hf.drum_bound he ha)] with s hs hfast hg hb hd
  refine ⟨hs,hfast,fun t => ?_,hg⟩
  change Gain Size 0 (Wave.kin m s.ray (s.coeff t u))
  simp only [kin_edge]
  by_cases h : Gain Size 0 (s.coeff t u)
  · toll [h,s.ray_size,he.frame]
  have hk := hfast t h
  have h₁ : Gain Size 0
      (d₂ (long4 s.ray (s.coeff t (kineticPair e u)))) := by
    refine gain_congr ?_ (filter_all _ => (s.hit' ¡span ¡hok alt₂ t).symm)
    change Gain Size 0 (s.backspin t • s.coeff (!t) (drum e (c.patch a f)))
    toll [s.fast_back hk t,hd (!t),ha.hi.trans_lt c.tilt_hi]
  have h₂ : Gain Size 0 (d₂ (long4 s.ray (s.coeff t (kineticPair e u))) -
      d₂ (long4 s.ray (s.coeff t (kineticPair δ u)))) := by
    toll [h₁, hb t, s.ray_size, show 0 < c.d from c.width.pos]
  refine gain_congr h₂ (.of_forall ?_)
  intro
  gather_into
  intro x _
  unfold kineticPair δ
  tollring

lemma acoustic [TriAPI] (hf : Player c e f) (he : SetPiece c e m) (ha : Mask c p a) :
    Acoustic m (c.patch a f) :=
  ⟨(hf.plays ha).1.fine,(hf.doublet he ha).mono fun _ =>
    TriAPI.sounds he.within fence_pos⟩

lemma resonant [TriAPI] (hf : Player c e f) (he : SetPiece c e m) (ha : Mask c p a) :
    ∀ᶠ s in ear, ∀ t, ¬Gain Size 0 (s.coeff t (c.patch a f)) → Resonant m s.idx :=
  (hf.acoustic he ha).sounds.mono fun _ h t hx => ((h t).survives hx).2

end Player

/-! ## Cross test from the current identity -/

def arch (e : Fld Legs) (f g : Fld Pot) : Fld Current :=
  fun x => JC (e x) (f x) (g x)

omit [Setup] in
lemma arch_hush [Setup] [UIdx] {e : Fld Legs} {f g : Fld Pot}
    (he : Fine e) (hf : Hush f) (hg : Fine g) :
    Hush (arch e f g) :=
  hf.bi (L := fun y x => pair12 x y) (by poly_fam)
    (he.bi Rules.bi.kinetic hg)

omit [Setup] in
lemma arch_eq [EngineAPI] {e : Fld Legs} {f g : Fld Pot}
    (he : Fine e) (hf : Fine f) (hg : Fine g) :
    edge₃ (arch e f g) = fun x =>
      -pair13 (g x) (drum e f x + pack12 (f x) (edge₁ e x)) - pair13 (f x) (drum e g x) :=
  funext fun _ => EngineAPI.d_JC (he.diff _) (hf.diff _) (hg.diff _)

lemma SetPiece.edge (he : SetPiece c e m) : Peak slab 0 (edge₁ e) :=
  (Evenly.peak (mint_parts Nat.zero_lt_one he.even)).map Rules.linear.d₁

variable [EngineAPI] {b : HF ℝ}

lemma arch_divergence
    (he : SetPiece c e m)
    (hf : Player c e f) (hg : Player c e g)
    (ha : Mask c p a) (hb : Mask c p b) :
    Net (-p) (edge₃ (arch e (c.patch a f) (c.patch b g))) := by
  have hx := (hf.plays ha).1
  have hy := (hg.plays hb).1
  refine Net.congr ?_ (filter_all _ => (arch_eq ¡he.even.peak.fine ¡hx.fine ¡hy.fine).symm)
  toll [hx,hy,he.edge,hf.drum_bound he ha,hg.drum_bound he hb,ha.lo]

omit [EngineAPI] in
lemma gain_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : ℝ} {x y : Hy E}
    (hx : Gain Size v x) (hy : Gain Size v y) : Gain Size v (x-y) := by
  toll [hx,hy]

variable [Ready]

/-- Test with a small function; allow freezing before concluding. -/
lemma arch_test
    (he : SetPiece c e m)
    (hf : Player c e f) (hg : Player c e g)
    (ha : Mask c p a) (hb : Mask c p b)
    {r : HF (V 4)} (hr : Peak c.region 0 r)
    {s : HF ℝ} (hs : Gain (Peak slab) p s)
    (heq : Gain (Peak c.region) 0 (parts s - r)) :
    Gain Size 0 (mean (fun x => contract4 (r x)
      (JC (colegs m) (c.patch a f x) (c.patch b g x)))) := by
  let u : HF Pot := c.patch a f
  let v : HF Pot := c.patch b g
  let j : HF Current := arch e u v
  have hu : Held c.region 0 u := hf.plays ha
  have hv : Held c.region 0 v := hg.plays hb
  have hu' : Ev (Hush u) := hf.hush ha
  have hd : Net (-p) (edge₃ j) := arch_divergence he hf hg ha hb
  have hz : Gain Size 0 (mean (fun x => contract4 (parts s x) (j x))) := by
    have hi : Gain Net 0 (-damp s (edge₃ j)) := by unfold damp; toll [hd,hs]
    obtain ⟨_,_,hs⟩ := hs
    refine gain_congr (reap hi) ?_
    filter_upwards [span,hs.fine,hu',he.even.peak.fine,hv.1.fine] with _ hs ha hu he hv
    have ep : Hush j := arch_hush he hu hv
    rw [mean.neg]
    exact (congrArg Neg.neg (ep.push hs ha alt₃)).trans (neg_neg _)
  have herr : Gain Net 0 (fun x =>
      contract4 ((parts s - r) x) (j x) +
      contract4 (r x) (JC (e x - colegs m) (u x) (v x))) := by
    unfold j arch JC
    toll [heq,hr,hu,hv,he.even.peak,he.diff,show 0 < c.d from c.width.pos]
  change Gain Size 0 (mean (fun x => contract4 (r x) (JC (colegs m) (u x) (v x))))
  refine gain_congr (gain_sub hz (reap herr)) (.of_forall ?_)
  intro
  gather_into
  intro x _
  unfold j arch JC
  rw [Pi.sub_apply]
  tollring

omit [EngineAPI] [Ready] in
lemma peak_tone (s : Zone) (k : Hy Axis) (t : Bool) :
    Peak s 0 (tone k t) :=
  ⟨.of_forall (fine_tone ..),fun _ => size_shorter (Size.const 1) (.of_forall (tone_bound ..))⟩

omit [EngineAPI] [Ready] in
lemma gain_peak_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} (s : Zone) {v : ℝ} (h : Gain Size v x) :
    Gain (Peak s) v (fun _ => x) :=
  let ⟨_,ha,h⟩ := h
  ⟨_,ha,peak_const s h⟩

lemma Player.across
    (hf : Player c e f) (hg : Player c e g) (he : SetPiece c e m)
    (ha : Mask c p a) (hb : Mask c p b)
    {P : Hy (V 4)} {k : Hy Axis} (hP : Size 0 P) (hk : Carrier P k) (t : Bool) :
    Across m P (c.patch a f) (modulate k t (c.patch b g)) := by
  obtain ⟨d,hd,hj⟩ := hk
  let r : HF (V 4) := fun x => tone k t x • P
  let z : Hy ℝ := twist t * d⁻¹ * w^(2:ℝ)
  let s : HF ℝ := z • tone k (!t)
  have hr : Peak c.region 0 r := by
    unfold r
    toll [peak_tone c.region k t, peak_const c.region hP]
  have hz : w^(-0 : ℝ) ≲[loss] d := by simp only [neg_zero,Real.rpow_zero]; exact hd.2
  have hz' : Size 2 z := by unfold z; toll [inv_size hz,Size.wp 2]
  have hs : Gain (Peak slab) p s := by
    unfold s
    toll [peak_const slab hz', peak_tone slab k (!t), ha.hi.trans_lt c.tilt_hi]
  have heq : Gain (Peak c.region) 0 (parts s - r) := by
    obtain ⟨_,hc,h⟩ : Gain (Peak c.region) 0
        (fun x => tone k t x • d⁻¹ • (w^(2:ℝ) • Micro.freq k - d • P)) := by
      toll [gain_peak_const c.region hj, peak_const c.region (inv_size hz), peak_tone c.region k t]
    refine ⟨_,hc,peak_congr h ?_⟩
    filter_upwards [inv_nonzero hz] with _ hn
    funext x
    rw [smul_sub d⁻¹, inv_smul_smul₀ hn, smul_sub]
    change _ - _ = parts s x - tone k t x • P
    congr 1
    funext i
    change _ = pd i (fun x => z * tone k (!t) x) x
    rw [pd_const_mul,pd_tone,twist_flip,Bool.not_not]
    unfold z
    simp only [Pi.smul_apply,smul_eq_mul]
    cases t <;> simp only [twist] <;> rarith
  refine gain_congr (arch_test he hf hg ha hb hr hs heq) (.of_forall ?_)
  intro
  gather_into
  intros
  unfold r JC modulate
  tollring

/-! ## Transverse energy -/

def tab [UIdx] (m : Mtx) (y : V 4) (f : Fld Pot) : ℝ :=
  mean (fun x => fee m y (f x) (f x))

variable {y : Hy (V 4)}

omit [EngineAPI] in
lemma Player.tangent_test [TriAPI] [SlabAPI]
    (hf : Player c e f) (he : SetPiece c e m) (ha : Mask c p a)
    (hy : Size 0 y) :
    Favor (tab m y (c.patch a f)) ∧
    (Gain Size 0 (tab m y (c.patch a f)) →
      ∀ᶠ s in ear, ∀ t, ¬Gain Size 0 (s.coeff t (c.patch a f)) →
        Gain Size 0 (Sym.dotQ m y s.ray)) := by
  have h := (hf.plays ha).1.fine
  have hh := (hf.doublet he ha).mono fun _ hd =>
    TriAPI.transverse he.within fence_pos hd hy
  have h1 := hh.mono fun _ h => h.1
  have hb : Ev (IsBilinearMap ℝ (fee m y)) := .of_forall (bi_fee m y)
  exact ⟨mean_favor hb h h h1,fun hg =>
    (hh.and (mean_balance hb h h hg h1)).mono fun _ hp => hp.1.2 hp.2⟩

def reachKey [UIdx] := w^(0.5:ℝ)

def strikeY [UIdx] (Y : Fld ℝ) := fun x => key (w^(-0.5:ℝ) * Y x)

def holdY [UIdx] (Y : Fld ℝ) := fun x => reachKey * sustain (w^(-0.5:ℝ) * Y x)

structure Transverse (c : Chamber) (y : Hy (V 4)) (Y : HF ℝ) : Prop where
  size : Size 0 y
  pos : Spot slab 0.001 0 Y
  grad : Peak c.region c.d (fun x => parts Y x - y)

variable {Y : HF ℝ}

namespace Transverse
open SmoothBranching.Extensions

omit [EngineAPI] [Ready]

lemma strike (h : Transverse c y Y) : Spot slab 0.8 0 (strikeY Y) :=
  (key_latch.mask h.pos (by norm_num : (0:ℝ) ≤ 0.5)).rate (by norm_num)

lemma hold (h : Transverse c y Y) : Peak slab 0.5 (holdY Y) := by
  unfold holdY reachKey
  toll [peak_const slab (Size.wp 0.5),
    (sustain_latch.mask h.pos (by norm_num : (0:ℝ) ≤ 0.5)).peak]

lemma dhold [UIdx] {Y : Fld ℝ} (h : Fine Y) (x : V 4) :
    parts (holdY Y) x = (strikeY Y x * strikeY Y x) • parts Y x := by
  funext i
  have e := (((sustain_deriv _).comp_hasFDerivAt x
    ((h.diff x).hasFDerivAt.const_mul (w^(-0.5:ℝ)))).pd (i := i))
  change pd i (fun z => sustain (w^(-0.5:ℝ)*Y z)) x =
    strikeY Y x ^ 2 * (w^(-0.5:ℝ)*pd i Y x) at e
  change pd i (holdY Y) x = (strikeY Y x * strikeY Y x) * pd i Y x
  unfold holdY reachKey
  rw [pd_const_mul,e,mul_left_comm,← mul_assoc (w^(0.5:ℝ)),← wp_add,add_neg_cancel,
    Real.rpow_zero,one_mul,sq]

end Transverse

lemma Player.strike
    (hf : Player c e f) (he : SetPiece c e m) (ha : Mask c 0.02 a)
    (hy : Transverse c y Y) :
    Gain Size 0 (tab m y (c.patch (a * strikeY Y) f)) := by
  let r : HF (V 4) := fun x => (strikeY Y x * strikeY Y x) • y
  have hs := hy.strike.peak.shrink c.inside
  have hr : Peak c.region 0 r := by
    unfold r
    toll [hs, peak_const c.region hy.size]
  have hdr : Gain (Peak c.region) 0 (parts (holdY Y) - r) := by
    refine ⟨c.d,c.width.pos,?_⟩
    have h : Peak c.region c.d
        (fun x => (strikeY Y x * strikeY Y x) • (parts Y x - y)) := by toll [hs,hy.grad]
    exact peak_congr h (hy.pos.fine.mono fun h => funext fun x => by
      rw [Pi.sub_apply,Transverse.dhold h, smul_sub])
  have hd := arch_test he hf hf ha ha hr ⟨_,by norm_num,hy.hold⟩ hdr
  have hw : Gain Size 0
      (m.det * dot4 (pull₁ m⁻¹ y) (mean (fun x => contract4 (r x)
        (JC (colegs m) (c.patch a f x) (c.patch a f x))))) := by
    toll [he.det,he.inv,hy.size,hd]
  refine gain_congr hw (.of_forall ?_)
  intro
  unfold tab fee
  gather_into
  intro x _
  unfold r JC Chamber.patch
  simp only [damp,Pi.mul_apply]
  tollring

omit [EngineAPI] [Ready] in
lemma tab_patch [UIdx] (c : Chamber) (m : Mtx) (y : V 4) (a b : Fld ℝ) (f : Fld Pot) :
    tab m y (c.patch (a*b) f) =
      mean (fun x => b x ^ 2 * fee m y (c.patch a f x) (c.patch a f x)) := by
  unfold tab fee
  gather_into
  intro x _
  unfold JC Chamber.patch
  simp only [damp, Pi.mul_apply, sq]
  tollring

/-- Selection multiplier paid for by a transverse Morawetz estimate. -/
structure Stripe (c : Chamber) (y : Hy (V 4)) (b : HF ℝ) : Prop where
  spot : Spot slab 0.8 0 b
  via :
    ∃ (Y : HF ℝ), Transverse c y Y ∧
    ∃ d : HF ℝ, Spot slab 0.8 0 d ∧
      Ev (∀ x ∈ slab, strikeY Y x ^ 2 = b x ^ 2 + d x ^ 2)

omit [EngineAPI] [Ready] in
lemma Stripe.of (hy : Transverse c y Y) (hb : Spot slab 0.8 0 b)
    {d : HF ℝ} (hd : Spot slab 0.8 0 d)
    (he : Ev (∀ x ∈ slab, b x ^ 2 + d x ^ 2 = 1))
    (hs : Ev (∀ x ∈ slab, b x ≠ 0 → |Y x| ≤ reachKey)) :
    Stripe c y b := by
  refine ⟨hb,Y,hy,strikeY Y * d, by toll [hd, hy.strike], ?_⟩
  filter_upwards [he,hs] with _ he hs x hx
  specialize he x hx
  rw [Pi.mul_apply,mul_pow]
  by_cases h : b x = 0
  · have hh : d x ^ 2 = 1 := by simpa [h] using he
    rw [h,hh,mul_one]
    simp
  · rw [strikeY,key_on]
    · rw [one_pow,one_mul,he]
    rw [abs_mul,abs_of_pos (wppos _)]
    refine (mul_le_mul_of_nonneg_left (hs x hx h) (wppos _).le).trans ?_
    rw [reachKey,← wp_add,neg_add_cancel,Real.rpow_zero]

omit [EngineAPI] [Ready] in
lemma Mask.splice (ha : Mask c 0.02 a) (hb : Spot slab 0.8 0 b) :
    Mask c 0.8 (a*b) :=
  (ha.relax (by norm_num) (le_trans (by norm_num) c.tilt_lo)).mul (.spot hb)

variable [SlabAPI] [TriAPI]

lemma Player.stripe
    (hf : Player c e f) (he : SetPiece c e m) (ha : Mask c 0.02 a)
    (h : Stripe c y b) :
    ∀ᶠ s in ear, ∀ t, ¬Gain Size 0 (s.coeff t (c.patch (a*b) f)) →
      Gain Size 0 (Sym.dotQ m y s.ray) := by
  obtain ⟨Y,hy,d,hd,heq⟩ := h.via
  obtain ⟨h₁,h₂⟩ := hf.tangent_test he (ha.splice h.spot) hy.size
  have hv := (hf.tangent_test he (ha.splice hd) hy.size).1
  refine h₂ (h₁.both (hv.transfer (gain_congr (hf.strike he ha hy) ?_)))
  filter_upwards [heq] with _ he
  rw [tab_patch,tab_patch,tab_patch]
  gather_into
  intro x hx
  rw [he x hx]
  rarith

lemma Player.tangent
    (hf : Player c e f) (he : SetPiece c e m) (ha : Mask c 0.02 a)
    {y : Hy (Frm (V 4))}
    (h : ∀ i : Fin 4, 2 ≤ i → Stripe c (y i) b) :
    Tangent m y (c.patch (a*b) f) :=
  ⟨hf.acoustic he (ha.splice (h 2 le_rfl).spot),
    (eventually_all.mpr fun i => eventually_all.mpr fun hi => hf.stripe he ha (h i hi)).mono
      fun _ hh t ht i hi => hh i hi t ht⟩

/-! ## Gradient packets -/

/-- Chamber packet arranged as a gradient. -/
structure Ensemble (c : Chamber) (e : HF Legs) (f : HF (Frm Pot)) : Prop where
  players (i : Fin 4) : Player c e (fun x => f x i)
  boxed : Boxed c 0 f
  curl : Boxed c 0 (edge₁ f)
  root : Rooted c 2 f

omit [EngineAPI] [TriAPI] in
lemma Quartet.ensemble [Pick] {u : HF Split} {v : Hy (Fin 4 → Fld Split)}
    (q : Quartet u v) (h : Backdrop u) :
    ∀ᶠ c in chambers, Ensemble c (Split.e ∘ u) (kineticGroup v) := by
  have a : Sea 0 (kineticGroup v) := Surf.pi (fun i => (q.trial i).pot)
  have b : Sea 0 (edge₁ (kineticGroup v)) :=
    Surf.zero.congr (q.closed.mono (fun h => h.symm))
  have d : Cash 1 2 (kineticGroup v) := Cash.pi (fun i => (q.trial i).negA)
  filter_upwards [eventually_all.mpr (fun i => (q.trial i).player h),
    boxed a, boxed b, rooted d] with _ h a b d
  exact ⟨h,a,b,d⟩

omit [EngineAPI] [TriAPI] [SlabAPI] in
lemma Ensemble.wedge {f : HF (Frm Pot)} (hf : Ensemble c e f) (ha : Mask c p a) :
    ∀ᶠ s in ear, ∀ t, Gain Size 0 (wedgeK s.ray (s.coeff t (c.patch a f))) := by
  have h := hf.boxed.ext alt₁ hf.curl ha
  have hq := ha.patch hf.boxed.sea.fine
  filter_upwards [hf.root.fast ha, coeff_size h] with s hs he t
  by_cases h : Gain Size 0 (s.coeff t (c.patch a f))
  · toll [s.ray_size,h]
  simp only [← d₁_long]
  refine gain_congr ?_ (filter_all _ => (s.hit' ¡span ¡hq alt₁ t).symm)
  toll [s.fast_back (hs t h) t,he (!t),ha.hi.trans_lt c.tilt_hi]

/-! ## Global flux positivity, after time cutoff -/

omit [EngineAPI]

section
omit [TriAPI] [SlabAPI] [Ready]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma listen_eq [UIdx] (c : Chamber) (f : Fld E) :
    listen c.m f = mean (fun x => c.m x ^ 2 • f x) :=
  rfl

lemma chamber_or (c : Chamber) (f : HF E) :
    Ev (listen c.m f = 0) ∨ ∃ z : Hy (V 4), Ev (z ∈ c.region) ∧ Ev (f z ≠ 0) := by
  by_cases h : Ev (∃ z ∈ c.region, f z ≠ 0)
  · exact .inr (let ⟨z,h⟩ := ev_exists.mp h; ⟨z, ev_and.mp h⟩)
  left
  refine (ev_not.mpr h).mono fun h => ?_
  rw [listen_eq]
  gather_into
  intro x hx
  by_cases hx' : c.m x = 0
  · simp [hx']
  have hz : f x = 0 := by_contra fun hh => h ⟨x,⟨hx,hx'⟩,hh⟩
  simp [hz]

lemma chamber_gain_at {f : HF E}
    (h : ∀ᶠ c in chambers, ∀ z : Hy (V 4), Ev (z ∈ c.region) → Ev (f z ≠ 0) →
      Gain Size 0 (listen c.m f)) :
    Gain Size 0 (mean f) := by
  refine chamber_gain (h.mono fun c hc => ?_)
  rcases chamber_or c f with e | ⟨z,hz,he⟩
  · exact ⟨1,zero_lt_one,Size.zero.congr (e.mono fun h => h.symm)⟩
  · exact hc z hz he

lemma chamber_favor_at {f : HF ℝ}
    (h : ∀ᶠ c in chambers, ∀ z : Hy (V 4), Ev (z ∈ c.region) → Favor (listen c.m f)) :
    Favor (mean f) := by
  refine chamber_favor (h.mono fun c hc => ?_)
  rcases chamber_or c f with e | ⟨z,hz,_⟩
  · exact Favor.zero.congr (e.mono fun h => h.symm)
  · exact hc z hz

def bezel (m : Mtx) : Legs := m.det • colegs m

def ttFlux (j : Current) : ℝ := j 0 0

omit [Setup] in
@[toll_rule] lemma ttFlux_linear : IsLinearMap ℝ ttFlux := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def gleam (e : Legs) (x y : Pot) : ℝ := ttFlux (JC e x y)

def positiveForm (m : Mtx) (r : ℝ) (x y : Pot) := flux m x y - r * solid x y

omit [Setup] in
lemma bezel_gleam (m : Mtx) (x y : Pot) : gleam (bezel m) x y = flux m x y := by
  change ttFlux (JC (bezel m) x y) = m.det * ttFlux (JC (colegs m) x y)
  unfold bezel JC
  tollring

omit [Setup] in
@[toll_rule]
lemma positiveForm_bi (m : Mtx) (r : ℝ) : IsBilinearMap ℝ (positiveForm m r) := by
  unfold positiveForm
  constructor <;> intros <;> tollring

end

variable [Pick] {u v : HF Split}

omit [TriAPI] [SlabAPI] in
lemma spot_bezel : Spot slab q₀ 0 (bezel ∘ frame) := by
  unfold Function.comp bezel
  toll [spot_det,spot_frame]

def sparkle [UIdx] (r : ℝ) (f : Fld Pot) :=
  mean (fun x => positiveForm (frame x) r (f x) (f x))

omit [SlabAPI] [TriAPI] [Ready] in
lemma listen_patch_pos [UIdx] (c : Chamber) (r : ℝ) (a : Fld ℝ) (f : Fld Pot) :
    listen c.m (fun x => positiveForm (frame x) r (damp a f x) (damp a f x)) =
      sparkle r (c.patch a f) := by
  rw [listen_eq, sparkle]
  gather_into
  intro x _
  unfold Chamber.patch damp
  rw [sq]
  tollring

lemma sparkle_favor (h : Backdrop u) (t : Trial u v)
    (ha : ∀ c : Chamber, Mask c p a) :
    ∃ r : ℝ, 0 < r ∧ Favor (sparkle r (damp a (Split.a ∘ v))) := by
  obtain ⟨r,hr,hp⟩ := TriAPI.positive port.compact (fun _ hm => port_vertical hm)
    (fence_pos (E := LorAlg))
  refine ⟨r,hr,chamber_favor_at ?_⟩
  filter_upwards [t.player h,h.setting,chamber_flat
    (spot_bezel.rate (by unfold q₀; norm_num))] with c hf he hb z hz
  simp only [listen_patch_pos]
  have hm : Ev (frame z ∈ port.range) :=
    filter_all _ => (¡Tube.sound).mem ¡(Chamber.point hz)
  let f : HF Pot := c.patch a (Split.a ∘ v)
  have h₁ : Held c.region 0 f := hf.plays (ha c)
  have h₀ := h₁.1.fine
  have hm : Favor (mean (fun x => positiveForm (frame z) r (f x) (f x))) :=
    mean_favor (.of_forall (positiveForm_bi _ _)) h₀ h₀
      ((hf.doublet (he z hz) (ha c)).mono fun _ => hp hm)
  have hδ : Peak c.region c.d (fun x => bezel (frame x) - bezel (frame z)) :=
    hb.peak spot_bezel.fine hz
  have err : Gain Net 0 (fun x => -gleam (bezel (frame x) - bezel (frame z)) (f x) (f x)) := by
    unfold gleam JC
    toll [h₁,hδ,show 0 < c.d from c.width.pos]
  change Favor (sparkle r f)
  refine hm.transfer (gain_congr (reap err) (.of_forall ?_))
  intro
  unfold sparkle
  gather_into
  intro x _
  simp only [positiveForm,← bezel_gleam]
  unfold gleam JC
  tollring

omit [SlabAPI] [TriAPI] in
lemma sparkle_gain (r : ℝ) {f g : HF Pot} (hf : Sea 0 f) (hg : Sea 0 g)
    (he : Gain Sea 0 (f - g)) :
    Gain Size 0 (sparkle r f - sparkle r g) := by
  have h : Gain Net 0 (fun x => positiveForm (frame x) r (f x) ((f-g) x) +
      positiveForm (frame x) r ((f-g) x) (g x)) := by
    simp only [positiveForm,← bezel_gleam]
    have hδ : Peak slab 0 (fun x => bezel (frame x)) := spot_bezel.peak
    unfold gleam JC
    toll [hf,hg,he,hδ,peak_const slab (Size.const r)]
  refine gain_congr (reap h) (.of_forall ?_)
  intro
  unfold sparkle
  gather_into
  intro x _
  rw [Pi.sub_apply]
  tollring

omit [Ready] [Pick] [SlabAPI] [TriAPI] in
lemma heed_sq [UIdx] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fld E) :
    mass 0 (damp heed f) ^ 2 = mass incline f ^ 2 := by
  rw [mass_sq_zero,mass_sq]
  simp only [damp, norm_smul, heed, Real.norm_of_nonneg (wt_pos _ _).le]

omit [Ready] [SlabAPI] [TriAPI] in
lemma flare_bound [UIdx] {r : ℝ} (hr : 0 < r) (v : Fld Split)
    (hf : Fine (damp heed (Split.a ∘ v))) :
    sparkle r (damp heed (Split.a ∘ v)) ≤ flare v - r * loudness v ^ 2 := by
  rw [loudness, ← heed_sq]
  apply le_trans _ (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (mass_le_solid hf) hr.le) _)
  apply le_of_eq
  unfold sparkle flare
  gather_into
  intro x _
  unfold positiveForm damp heed
  simp only [sq, Function.comp_apply]
  tollring

lemma flare_of_mask (h : Backdrop u) (t : Trial u v)
    (ha : Ev (Hush a)) (hs : Spot slab 0.02 0 a)
    (he : Gain Sea 0
      (damp a (Split.a ∘ v) - damp heed (Split.a ∘ v))) :
    ∃ r : ℝ, 0 < r ∧ Favor (flare v - r * loudness v ^ 2) := by
  obtain ⟨r,hr,hf⟩ := sparkle_favor h t (fun _ => spot_mask ha hs le_rfl (by norm_num))
  have hb : Sea 0 (damp a (Split.a ∘ v)) := by
    unfold damp
    toll [hs.peak,t.pot]
  have hd : Sea 0 (damp heed (Split.a ∘ v)) := by
    unfold damp
    toll [spot_heed.peak,t.pot]
  exact ⟨r,hr,(hf.transfer (sparkle_gain r hb hd he)).mono
    (hd.fine.mono fun hv => flare_bound hr _ hv)⟩

/-! ## Removing the early and terminal strips -/

omit [TriAPI] [SlabAPI] [Pick] [Ready]

def breath [UIdx] := w ^ (Setup.b / 3)

def openGate [UIdx] := ramp separated breath
def closeGate [UIdx] := ramp (topTime - 2 * breath) breath

def gate [UIdx] : Fld ℝ := fun x => openGate x * (1 - closeGate x)

lemma breath_inv : Size (-0.02) breath⁻¹ := by
  have he [UIdx] : breath⁻¹ = w^(-(Setup.b/3)) := (Real.rpow_neg wpos.le _).symm
  simp only [he]
  exact (Size.wp _).mono (by darith [Setup.b_le])

lemma gate_left : Spot slab 0.02 0 openGate :=
  spot_ramp _ breath_inv

lemma gate_right : Spot slab 0.02 0 closeGate :=
  spot_ramp _ breath_inv

lemma spot_gate : Spot slab 0.02 0 gate := by
  unfold gate
  toll [gate_left,gate_right,Spot.const (p:=0.02) (s:=slab) (Size.const (1:ℝ))]

section
variable [UIdx]

lemma breath_pos : 0 < breath := wppos _

lemma gate_early (x : V 4) (hx : x 0 ≤ separated) : gate x = 0 := by
  rw [gate,openGate,ramp_zero breath_pos hx,zero_mul]

lemma gate_late {x : V 4} (hx : gate x ≠ 0) : separated ≤ x 0 :=
  (lt_of_not_ge fun h => hx (gate_early x h)).le
lemma early_cap (x : V 4) (hx : firstTime + 4 * breath ≤ x 0) : openGate x = 1 := by
  have he : τ ≤ breath := wple (by darith [Setup.b_pos])
  refine ramp_one breath_pos ?_
  change crossing + breath + breath ≤ _
  unfold firstTime at hx
  rarith [hx,he]

lemma terminal_cap (x : V 4) (hx : x 0 ≤ topTime - 4 * breath) : closeGate x = 0 :=
  ramp_zero breath_pos (by rarith [hx,breath_pos])

end

lemma hush_gate : Ev (Hush gate) := by
  refine spot_gate.fine.mono fun hf => ⟨⟨hf,fun x hx => gate_early x
    (hx.2.trans (by unfold rest separated; darith [τpos,wppos (Setup.b/3)]))⟩, fun x hx => ?_⟩
  have he : w ≤ breath := by
    conv_lhs => rw [← Real.rpow_one w]
    exact wple (by darith [Setup.b_le])
  rw [gate,closeGate,ramp_one breath_pos (by rarith [he,hx]),sub_self,mul_zero]

lemma gate_mask : Mask c 0.02 gate :=
  spot_mask hush_gate spot_gate le_rfl (by norm_num)

lemma gate_typed {a : HF ℝ} (ha : Spot slab p 0 a) (hl : 0.02 ≤ p) (hh : p ≤ 1) :
    Ev (Hush (gate * a)) ∧ Spot slab p 0 (gate * a) ∧
    ∀ c : Chamber, Mask c p (gate * a) := by
  have hs : Ev (Hush (gate * a)) :=
    filter_all _ => (¡hush_gate).smul ¡ha.fine
  have h : Spot slab p 0 (gate * a) := by toll [spot_gate.rate hl,ha]
  exact ⟨hs,h,fun _ => spot_mask hs h hl hh⟩

end

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

/-! ## The Maxwell estimate, and strip elimination -/

variable [Setup]

def mirror : Legs → Mtx :=
  blanket port.range (fun m => m⁻¹.adjugate) ∘ legsMat

lemma mirror_cd : ContDiff ℝ ∞ mirror :=
  (blanket_cd ..).comp (by poly_fam)

lemma mirror_agree {e : Legs} (he : legsMat e ∈ port.range) :
    mirror e = (legsMat e)⁻¹.adjugate :=
  (blanket_agree port.compact
    (U := {m : Mtx | m.det ≠ 0})
    (isOpen_ne_fun continuous_id.matrix_det continuous_const)
    (fun _ hm => (port_vertical hm).toTimeFrame.det)
    (fun z (hz : z.det ≠ 0) => by poly_fam; exact hz)
    _ he).eq_of_nhds

/-- Maxwell source determined by the potential and its kinetic exterior derivative. -/
def maxwellSource (e : Fld Legs) (f : Fld Pot) : Fld MaxA :=
  fun x => readH (push (mirror (e x)) (drum e f x + pack12 (f x) (edge₁ e x)))

lemma maxwellSource_law [EngineAPI] [UIdx] {e : Fld Legs} {f : Fld Pot} (he : Fine e)
    (hr : ∀ x ∈ slab, legsMat (e x) ∈ port.range)
    (hf : Fine f) :
    Maxwell.Law (legsMat ∘ e) f (maxwellSource e f) := by
  intro x hx
  have h := EngineAPI.d_kinetic (he.diff x) (hf.diff x)
  change drum e f x = hWedge _ (edge₁ f x) - pack12 _ (edge₁ e x) at h
  rw [maxwellSource, mirror_agree (hr _ hx), h, sub_add_cancel]
  exact (readAt_hWedge (port_vertical (hr x hx)).toTimeFrame.det _).symm

variable [EngineAPI] [MaxAPI] [SlabAPI] [Ready] [Pick] {u v : HF Split}

lemma Trial.strip (t : Trial u v) (h : Backdrop u)
    {γ : ℝ} (hp : 0 < γ) (hb : γ ≤ 0.2) (a : Hy ℝ) :
    Surf {x | |x 0 - a| ≤ w^γ} (γ/4) (Split.a ∘ v) := by
  let e : HF Legs := Split.e ∘ u
  let f : HF Pot := Split.a ∘ v
  have hf : Sea 0 f := t.pot
  have hd : Sea 0 (drum e f) := t.kinetic_bound h
  have he : Evenly 1 0 e := h.coframe_even
  have hm : Evenly 1 0 (legsMat ∘ e) := h.coframe_even.map Rules.linear.legsMat
  refine MaxAPI.strip hm.fine h.protected_frame (fun i _ hx => (hm.pd i).peak.val hx)
    t.negA.quiet hf ?_
    (filter_all _ => maxwellSource_law ¡he.fine ¡h.protected_frame ¡hf.fine)
    ((t.cable.short (by norm_num)).mono (by norm_num)) hp hb _
  have h₁ : Peak slab 0 (fun x => mirror (e x)) := (h.coframe_crisp.post mirror_cd).peak
  have h₂ : Peak slab 0 (edge₁ e) :=
    (Evenly.peak (mint_parts Nat.zero_lt_one he)).map Rules.linear.d₁
  change Sea 0 (maxwellSource e f)
  unfold maxwellSource
  toll [h₁,h₂,hd,hf]

def hem : Zone := {x ∈ slab | gate x ≠ 1}

omit [EngineAPI] [MaxAPI] [SlabAPI] [Ready] [Pick] in
lemma hem_inside : Ev (hem ⊆ slab) :=
  .of_forall fun h => h.1

lemma Trial.fringe (t : Trial u v) (h : Backdrop u) :
    Gain (Surf hem) 0 (Split.a ∘ v) := by
  let γ := Setup.b / 4
  have hp : 0 < γ := by unfold γ; darith [Setup.b_pos]
  have hb : γ ≤ 0.2 := by unfold γ; darith [Setup.b_le]
  refine ⟨_, by exact div_pos hp (by norm_num : (0:ℝ)<4),
    ((t.strip h hp hb firstTime).union (t.strip h hp hb topTime)).shrink ?_⟩
  have he : Ev (4 * breath ≤ w^γ) := by
    have hh : Size (Setup.b/3) (4 * breath) := by
      unfold breath
      toll [Size.const (4:ℝ), Size.wp (Setup.b/3)]
    exact (hh.test (by unfold γ; darith [Setup.b_pos])).mono
      (fun h => (le_abs_self _).trans h)
  filter_upwards [he] with _ he x hx
  obtain ⟨⟨h₀,h₁⟩,hn⟩ := hx
  by_cases a : firstTime + 4 * breath ≤ x 0
  · by_cases b : x 0 ≤ topTime - 4 * breath
    · exact (hn (by rw [gate, early_cap x a, terminal_cap x b, sub_zero, one_mul])).elim
    · right; simp only [Set.mem_ofPred_eq,abs_le]; constructor <;> rarith [h₁,he,b]
  · left; simp only [Set.mem_ofPred_eq,abs_le]; constructor <;> rarith [h₀,he,a]

omit [EngineAPI] [MaxAPI] [SlabAPI] [Ready] [Pick] in
lemma trim_discount {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HF E} (h : Gain (Surf hem) 0 f)
    (hp : Ev (∀ x ∈ slab, gate x = 1 → f x = 0)) : Gain Sea 0 f := by
  obtain ⟨a,ha,hf⟩ := h
  exact ⟨a,ha,(toHeld hf (hp.mono fun h x hx hn => h x hx
    (by_contra fun hh => hn ⟨hx,hh⟩))).1⟩

lemma Trial.trim (t : Trial u v) (h : Backdrop u) :
    Gain Sea 0 (damp (fun x => 1 - gate x * gate x) (Split.a ∘ v)) := by
  unfold damp
  apply trim_discount
  · toll [peak_const hem (Size.const (1:ℝ)),spot_gate.peak.shrink hem_inside,t.fringe h]
  · exact .of_forall fun _ _ he => by beta_reduce; rw [he,one_mul,sub_self,zero_smul]

lemma Trial.positive [TriAPI] (t : Trial u v) (h : Backdrop u) :
    ∃ r : ℝ, 0 < r ∧ Favor (flare v - r * loudness v ^ 2) := by
  obtain ⟨ha,hs,_⟩ := gate_typed (spot_heed.rate (by norm_num)) le_rfl (by norm_num)
  refine flare_of_mask h t ha hs (trim_discount ?_ ?_)
  · unfold damp
    toll [hs.peak.shrink hem_inside,spot_heed.peak.shrink hem_inside,t.fringe h]
  · exact .of_forall fun _ _ he => by rw [Pi.sub_apply,damp,damp,Pi.mul_apply,he,one_mul,sub_self]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
