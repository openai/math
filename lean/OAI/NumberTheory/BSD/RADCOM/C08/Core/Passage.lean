module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Observation
import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Local
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic

/-!
# Cylinder and map rules in the kernel theorem
-/

set_option maxHeartbeats 60000
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rotor
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup} (R : Rotor W G)
variable {A B : W.C.Ob} {X Y X' Y' : W.G.Cut}

/-- Context in which observations can be placed, with a specified factor. -/
structure Context (A B : W.C.Ob) (f : W.G.Cut → W.G.Cut) (d : ℝ) where
  act : R.base.good → ℝ → W.C.Cut → W.C.Cut
  specialize (p) {b X} : 0 < b → W.Visible A X →
    R.spec p b B (f X) = act p b (R.spec p b A X)
  meet (p) {b U V} : 0 < b → U ≤ (R.strip p b A).full → V ≤ (R.strip p b A).full →
    act p b (U ⊓ V) = act p b U ⊓ act p b V
  down (p) {b L U} : 0 < b → b ≤ L → U ≤ (R.strip p L A).full →
    (R.down p L b B).map (act p L U) = act p b ((R.down p L b A).map U)
  scale (p ω) {b U V} : 0 < b → U ≤ (R.strip p b A).full → V ≤ (R.strip p b A).full →
    (R.eval p ω).gap (act p b U) (act p b V) = (R.eval p ω).gap U V * d

variable [W.Strict] [R.Law] {b L : ℝ}

namespace Context
variable {R} {f : W.G.Cut → W.G.Cut} {d : ℝ}
variable (C : R.Context A B f d)

lemma two (p) (hb : 0 < b) (hx : W.Visible A X) (hy : W.Visible A Y) :
    R.spec p b B (f X) ⊓ R.spec p b B (f Y) =
      C.act p b (R.spec p b A X ⊓ R.spec p b A Y) := by
  rw [C.specialize p hb hx, C.specialize p hb hy]
  exact (C.meet p hb (R.spec_le p hb hx) (R.spec_le p hb hy)).symm

include C

lemma drop (s) (hb : 0 < b) (hx : W.Visible A X) (hy : W.Visible A Y) :
    R.dropObs s b B (f X) (f Y) = R.dropObs s b A X Y * d := by
  rw [dropObs, C.specialize _ hb hx, C.specialize _ hb hy,
      C.scale _ _ hb (R.spec_le _ hb hx) (R.spec_le _ hb hy), dropObs]
  ring

lemma relay (s) (hb : 0 < b) (hl : b ≤ L)
    (hx : W.Visible A X) (hy : W.Visible A Y)
    (hx' : W.Visible A X') (hy' : W.Visible A Y') :
    R.relayObs s L b B (f X) (f Y) (f X') (f Y') = R.relayObs s L b A X Y X' Y' * d := by
  have hm := hb.trans_le hl
  have hmap U : (R.down s.1 L b A).map U ≤ (R.strip s.1 b A).full := by
    rw [← (R.down_on _ hb hl _).tgt]
    exact Arr.map_le_full _ _
  rw [relayObs, C.two _ hm hx hy, C.two _ hb hx' hy',
      C.down _ hb hl (inf_le_left.trans (R.spec_le _ hm hx)),
      C.scale _ _ hb (hmap _) (inf_le_left.trans (R.spec_le _ hb hx')), relayObs]
  ring

end Context

variable {x y x' y' : ℝ → W.G.Cut}

lemma leak_context
    (g : R.rotation.Germ) (hb : 0 < b) (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    {f : ℝ → W.G.Cut → W.G.Cut} {d : ℝ → ℝ} (c : ∀ n, R.Context A B (f n) (d n))
    {d₀ : ℝ} (hd : Tendsto d g.U (𝓝 d₀)) :
    R.leak g b B (fun n => f n (x n)) (fun n => f n (y n)) = R.leak g b A x y * d₀ := by
  rw [leak_def]
  refine Tendsto.limUnder_eq (((R.tendsto_dropObs hb g hx hy).mul (hd.comp g.tendsto_U)).congr' ?_)
  exact .of_forall fun i => ((c _).drop i.2 hb (hx _) (hy _)).symm

lemma relay_context {g : R.rotation.Germ} (hb : 0 < b) (hl : b ≤ L)
    (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    (hx' : W.VisibleSeq A x') (hy' : W.VisibleSeq A y')
    {f : ℝ → W.G.Cut → W.G.Cut} {d : ℝ → ℝ} (c : ∀ n, R.Context A B (f n) (d n))
    {d₀ : ℝ} (hd : Tendsto d g.U (𝓝 d₀)) (hr : R.Relay g L b A x y x' y') :
    R.Relay g L b B (fun n => f n (x n)) (fun n => f n (y n))
      (fun n => f n (x' n)) (fun n => f n (y' n)) := by
  rw [relay_iff_obs] at hr ⊢
  have hp := hr.mul (hd.comp g.tendsto_U)
  rw [zero_mul] at hp
  exact hp.congr' (.of_forall fun i =>
    ((c _).relay i.2 hb hl (hx _) (hy _) (hx' _) (hy' _)).symm)

/-! ## Dressing -/

lemma evalSpecRight (p ω) (hb : 0 < b) (a : W.Bundle A)
    (hy : W.Visible B Y) {U} (hu : U ≤ (R.strip p b A).full) :
    R.eval p ω (U * R.spec p b B Y) = R.eval p ω U * len Y := by
  have hy' := R.spec_le p hb hy
  have hle : R.spec p b B Y * U ≤ (R.strip p b B * R.strip p b A).full := by
    rw [Ob.full_mul]
    exact mul_le_mul' hy' hu
  have hloc : (R.eval p ω).Local (R.strip p b B * R.strip p b A).full := by
    rw [strip, Place.red_mul_red]
    exact R.strip_local p hb ω _
  rw [← Ob.map_swap_mul hy' hu,
      (R.eval p ω).map_eq (Ob.mono_swap ..) (hloc.of_le hle) (by rwa [Ob.src_swap]),
      spec, Law.eval_spec_mul p ω hy (R.duration_nonneg p hb) a hu, mul_comm]

lemma evalDress (p ω) (hb : 0 < b) (a : W.Bundle A)
    (hy : W.Visible B Y) {U} (hu : U ≤ (R.strip p b A).full) :
    R.eval p ω ((R.v p).dress (R.duration p b) A B Y U) =
      R.eval p ω U * (W.r B - len Y) + R.eval p ω (R.strip p b A).full * len Y :=
  (R.spec_dom p hy).eval_dress (R.duration_nonneg p hb) a _ (R.strip_local p hb ω _)
    (by
      intro S hs
      rw [← (R.v p).spec_full (R.duration_nonneg p hb) hy.bundle]
      exact R.evalSpecRight p ω hb a hy.bundle.visible_full hs)
    (fun _ => R.evalSpecRight p ω hb a hy) hu

def dressing (a : W.Bundle A) (hy : W.Visible B Y) :
    R.Context A (A * B) (fun X => W.cyl A B X Y) (W.r B - len Y) where
  act p b := (R.v p).dress (R.duration p b) A B Y
  specialize p {_ _} hb hx :=
    ((R.spec_dom p hx).dress_spec (R.duration_nonneg p hb) (R.spec_dom p hy)).symm
  meet p {_ _ _} hb := (R.spec_dom p hy).dress_inf (R.duration_nonneg p hb) a
  down p {_ _ _} hb hl :=
    (R.spec_dom p hy).down_dress (R.duration_nonneg p hb) (R.duration_mono p hl)
  scale p ω {b U V} hb hu hv := by
    rw [LocLen.gap, ← (R.spec_dom p hy).dress_inf (R.duration_nonneg p hb) a hu hv,
        R.evalDress p ω hb a hy hu,
        R.evalDress p ω hb a hy (show U ⊓ V ≤ _ from inf_le_left.trans hu), LocLen.gap]
    ring

/-! ## Embedding -/

def embedding (b : W.Bundle B) {f : W.C.Arr} (hf : f :ₒ A ⟶ B)
    (hm : ∀ p h, ((R.v p).redArr h f).Mono) :
    R.Context A B (W.η.arr f).map 1 where
  act p t := ((R.v p).redArr (R.duration p t) f).map
  specialize p {_ _} ht hx :=
    (R.spec_dom p hx).spec_map_of_mono (R.duration_nonneg p ht) b hf (hm ..)
  meet _ _ _ _ _ _ _ := (hm ..).map_inf ..
  down p _ _ _ ht hl _ := by
    rw [down, ← Arr.map_comp, Place.down_redArr _ (R.duration_nonneg p ht)
        (R.duration_mono p hl) hf, Arr.map_comp]
  scale p ω _ _ _ ht hu hv := by
    rw [mul_one]
    exact (R.eval p ω).gap_map_map (hm ..) ((R.strip_local p ht ω A).of_le hu)
      (by rw [Place.src_redArr, hf.src]; exact hu)
      (by rw [Place.src_redArr, hf.src]; exact hv)

lemma integral_embedding (a : W.Neutral A) (b : W.Neutral B) {f : W.G.Arr}
    (hf : W.Integral A B f) (hm : f.Mono) : Nonempty (R.Context A B f.map 1) := by
  obtain ⟨g, hg, rfl⟩ := hf.lift
  have hs := a.saturated_im b hg
  have he : ShortExact g (B.proj g.im) :=
    ⟨⟨by wt, (Ob.ker_proj hs.le).symm⟩, a.bundle.mono hg.src hm, by wt⟩
  exact ⟨R.embedding b.bundle hg fun p h =>
    ((R.v p).shortExact_redArr h he (by rw [Ob.tgt_proj]; exact hs.bundle)).mono⟩

/-! ## Passage laws -/

lemma rightLeak (g) (hb : 0 < b) (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    {s} (hs : W.VisibleSeq B s) :
    R.leak g b (A * B) (cylSeq W A B x s) (cylSeq W A B y s)
      = R.leak g b A x y * (W.r B - ulen g.U s) :=
  R.leak_context g hb hx hy (fun n => R.dressing hx.bundle (hs n))
    (tendsto_const_nhds.sub (hs.tendsto_ulen _))

lemma leftLeak (g) (hb : 0 < b) (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    {s} (hs : W.VisibleSeq B s) :
    R.leak g b (B * A) (cylSeq W B A s x) (cylSeq W B A s y)
      = (W.r B - ulen g.U s) * R.leak g b A x y := by
  have E {t} (ht : W.VisibleSeq A t) :
      cylSeq W B A s t = fun n => (W.η.arr (A.swap B)).map (cylSeq W A B t s n) := by
    funext n
    rw [W.η.arr_swapT]
    exact (Ob.map_swap_cross (ht n).le (hs n).le).symm
  rw [E hx, E hy, R.leak_context g hb (hx.cyl hs) (hy.cyl hs) (fun _ =>
      R.embedding (hs.bundle.mul hx.bundle) (f := A.swap B) (by wt) (fun p h =>
        ((R.v p).iso_redArr h (Ob.iso_swap _ _)).mono)) tendsto_const_nhds,
      mul_one, R.rightLeak g hb hx hy hs, mul_comm]

public theorem passage_provider : C08.CoreTasks.Passage := by
  intro W _ G R _
  constructor
  · intro g _ _ _ _ _ _ hb hs hx hy
    exact R.leftLeak g hb hx hy hs
  · intro g _ _ _ _ _ _ hb hx hy hs
    exact R.rightLeak g hb hx hy hs
  · intro g _ _ _ _ _ _ _ _ _ hb hl hx hy hx' hy' hs hr
    have t := R.relay_context hb hl hx hy hx' hy' (fun n => R.dressing hx.bundle (hs n))
      (tendsto_const_nhds.sub (hs.tendsto_ulen _)) hr
    exact t
  · intro g _ _ _ _ _ _ hb a b hf hm hx hy
    obtain ⟨c⟩ := R.integral_embedding a b hf hm
    exact (R.leak_context g hb hx hy (fun _ => c) tendsto_const_nhds).trans (mul_one _)
  · intro g _ _ _ _ _ _ _ _ _ hb hl a b hf hm hx hy hx' hy' hr
    obtain ⟨c⟩ := R.integral_embedding a b hf hm
    have t := R.relay_context hb hl hx hy hx' hy' (fun _ => c) tendsto_const_nhds hr
    exact t

end OAI.NumberTheory.BSD.RADCOM.Rotor
