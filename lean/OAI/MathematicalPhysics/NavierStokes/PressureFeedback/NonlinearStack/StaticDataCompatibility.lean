module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Gate
import OAI.Analysis.AsymptoticField.DirectionalDerivative

/-!
# Fitting static banner data to fresh symbol worlds
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Using banners across worlds -/

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

variable {J : ℕ} {w : World I}

namespace Banner
variable {b : Banner I J}

section
variable {f g : Z I → 𝓡}

theorem Nice.add (hf : b.Nice f) (hg : b.Nice g) : b.Nice (fun z => f z + g z) where
  reg := hf.reg.add hg.reg
  loops k p hp := congrArg₂ (· + ·) (hf.loops k p hp) (hg.loops k p hp)
  jet :=
    let ⟨_, a⟩ := hf.jet
    let ⟨_, c⟩ := hg.jet
    ⟨_, fun p hp => (a p hp).add (c p hp)⟩

theorem Nice.mul (hf : b.Nice f) (hg : b.Nice g) : b.Nice (fun z => f z * g z) where
  reg := hf.reg.mul hg.reg
  loops k p hp := congrArg₂ (· * ·) (hf.loops k p hp) (hg.loops k p hp)
  jet :=
    let ⟨_, a⟩ := hf.jet
    let ⟨_, c⟩ := hg.jet
    ⟨_, fun p hp => (a p hp).mul (c p hp)⟩

end

theorem nice_label {f : AsymptoticVector3 → 𝓡} (hr : RegularOn f b.W)
    (hj : ∃ C, ∀ x ∈ b.W, JetBound b.xdirs f x C) :
    b.Nice (fun z => f z.1) where
  reg := hr.comp RegularOn.id.fst fun _ hz => hz.1
  loops := by simp [e]
  jet := by
    obtain ⟨C, hC⟩ := hj
    refine ⟨C, fun z hz => ?_⟩
    have h : PositiveOrderJetBound b.dirs Prod.fst z b.xdirs := by
      refine PositiveOrderJetBound.of_clm (.fst 𝓡 AsymptoticVector3 (I → 𝓡)) (by simp [xdirs]) ?_
      exact fun v hv => (norm_prod_le_iff.mp hv).1
    exact (hC _ hz.1).comp h

theorem OK.grad_nice (hb : b.OK) (k j) : b.Nice (fun z => b.grad k z.1 j) :=
  nice_label ((hb.reg k).apply j) <| (hb.jet k).imp fun _ h x hx => (h x hx).apply j

namespace Fits

variable (h : b.Fits w) {f : Z I → 𝓡} {p : Pt I}
include h

omit [Fintype I] [DecidableEq I] in
theorem mem (hp : p ∈ w.S) : p.2 ∈ b.S := ⟨h.W ▸ hp.2.1, trivial⟩

omit [Fintype I] [DecidableEq I] in
theorem start_mem {z} (hz : z ∈ b.S) : (w.start, z) ∈ w.S :=
  ⟨h.world.start, h.W.symm ▸ hz.1, trivial⟩

omit [DecidableEq I] in
theorem cap_le (z) : ‖b.cap z‖ ≤ ‖w.cap z‖ := by
  simp only [cap, World.cap, h.angles, Prod.norm_def]
  exact max_le_max (dx_le h.rates _) le_rfl

theorem nice (hf : b.Nice f) : w.Nice (fun p => f p.2) where
  reg := hf.reg.comp RegularOn.id.snd fun _ => h.mem
  loops k _ hp := hf.loops k _ (h.mem hp)
  jet := by
    obtain ⟨C, hC⟩ := hf.jet
    refine ⟨C, fun p hp => ?_⟩
    have hg : PositiveOrderJetBound w.dirs Prod.snd p b.dirs := by
      refine PositiveOrderJetBound.of_clm (.snd 𝓡 𝓡 (Z I)) (by simp [dirs, cap]) ?_
      exact fun _ hv => (h.cap_le _).trans hv.2
    exact (hC _ (h.mem hp)).comp hg

theorem printZ (hf : b.Nice f) (hp : p ∈ w.S) :
    w.printZ f (w.here p) = f p.2 :=
  h.world.write_apply (h.nice hf) hp

theorem norm_printZ (hf : b.Nice f) {r : ℝ} :
    ‖w.printZ f‖ ≤ r ↔ ∀ z ∈ b.S, ‖f z‖ ≤ r := by
  rw [h.world.norm_le]
  simp +contextual only [h.printZ hf]
  exact ⟨fun he _ hz => he _ (h.start_mem hz), fun he _ hp => he _ (h.mem hp)⟩

theorem static (hf : b.Nice f) : A.Static (w.printZ f) := by
  apply h.world.ext
  intro p hp
  rw [h.world.initial _ hp, h.printZ hf hp, h.printZ hf (h.start_mem (h.mem hp))]

theorem grad_apply (d k j) (hp : p ∈ w.S) :
    (b.score w d).phase.grad k j (w.here p) = b.grad k p.2.1 j :=
  h.printZ (h.ok.grad_nice k j) hp

theorem wave (d k j) (hp : p ∈ w.S) :
    (b.score w d).wave k j (w.here p) =
      b.ell (b.slot k).castSucc * Banner.diag d j * b.grad k p.2.1 j := by
  rw [Score.wave, A.smul_apply, h.grad_apply _ _ _ hp]
  rfl

theorem wave_one (k) (hp : p ∈ w.S) :
    A.vec (w.here p) ((b.score w 1).wave k) =
      b.ell (b.slot k).castSucc • b.grad k p.2.1 := by
  funext j
  rw [A.vec_apply, h.wave _ _ _ hp]
  simp [Banner.diag_one]

theorem phase (d) : (b.score w d).phase.OK := by
  intro k
  obtain ⟨D, hD, lift⟩ := h.ok.lift k
  refine ⟨D, h.W.symm ▸ hD, fun n => ?_⟩
  obtain ⟨hO, a, ha, he, hg⟩ := lift n
  refine ⟨hO, a, h.W.symm ▸ ha, fun x hx => he x (h.W ▸ hx), ?_⟩
  intro p hp hm j
  rw [h.grad_apply _ _ _ hp]
  exact hg _ ⟨hm, (h.mem hp).1⟩ j

theorem score {d} (hd : 0 < d) : (b.score w d).OK where
  world := h.world
  phase := h.phase _
  ell := h.ok.ell
  d0 := hd
  core := by rw [h.W]; exact h.ok.core
  shift hx := h.ok.shift (h.W ▸ hx)
  gate i a := by rw [h.W]; exact h.ok.gate i a
  cylinder hx := h.ok.cylinder (h.W ▸ hx)

omit h in
private theorem phys_ineq (hw : w.OK) {a c B : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    {g : w.Sym} (hb : ∀ p ∈ w.S, a * ‖g (w.here p)‖ * c ≤ B) :
    a * ‖g‖ * c ≤ B := by
  have ne : w.S.Nonempty := ⟨(w.start, hw.ne.some, 0), hw.start, hw.ne.some_mem, trivial⟩
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hb _ ne.some_mem
  rcases hc.eq_or_lt with rfl | hc
  · simpa using hb _ ne.some_mem
  simp only [← le_div_iff₀ hc, ← le_div_iff₀' ha] at hb ⊢
  exact hw.norm_le.mpr hb

theorem cost {d i P gap} (hf : b.Fast d i P) (hs : b.Slow w.dx d i gap) :
    (b.score w d).Cost i P gap where
  nn := hf.nn
  pos := hs.pos
  fast k j hk := by
    rw [Score.wave, hk, norm_smul, h.angles]
    refine phys_ineq h.world (norm_nonneg _) (norm_nonneg _) (fun p hp => ?_)
    rw [h.grad_apply _ _ _ hp]
    exact hf.own k j hk _ (h.mem hp).1
  slow := hs.label
  earlier k j hk := by
    rw [h.angles]
    refine phys_ineq h.world (norm_nonneg _) (norm_nonneg _) (fun p hp => ?_)
    rw [h.grad_apply _ _ _ hp]
    exact hs.earlier k j hk _ (h.mem hp).1

theorem compact (d) (hf : b.Nice f) :
    (b.score w d).Seal (w.printZ f) ↔ b.Seal f := by
  refine ⟨fun he z hz hx => (h.printZ hf (h.start_mem hz)).symm.trans
    (he _ (h.start_mem hz) hx), fun he p hp hx => (h.printZ hf hp).trans (he _ (h.mem hp) hx)⟩

theorem gated (d) (hf : b.Nice f) :
    (b.score w d).Gated (w.printZ f) ↔ b.Gated f := by
  refine ⟨fun he z hz i a hx => ?_, fun he p hp i a hx => ?_⟩
  · simpa only [h.printZ hf (h.start_mem hz),
      h.printZ hf (h.start_mem (z := (z.1, z.2 + a)) ⟨hz.1, trivial⟩)] using
      he _ (h.start_mem hz) i a hx
  · rw [h.printZ hf hp, h.printZ hf
      (show (p.1, p.2.1, p.2.2 + a) ∈ w.S from ⟨hp.1, hp.2.1, trivial⟩)]
    exact he _ (h.mem hp) i a hx

theorem early (d) {n} (hf : b.Nice f) :
    (b.score w d).Early n (w.printZ f) ↔ b.Early n f := by
  rw [h.world.early_iff]
  refine ⟨fun he x hx θ θ' hg => ?_, fun he p hp θ hg => ?_⟩
  · have mem (θ) := h.start_mem (z := (x, θ)) ⟨hx, trivial⟩
    simpa only [h.printZ hf (mem θ), h.printZ hf (mem θ')] using he _ (mem θ') θ hg
  · rw [h.printZ hf hp, h.printZ hf (show (p.1, p.2.1, θ) ∈ w.S from ⟨hp.1, hp.2.1, trivial⟩)]
    exact he _ (h.mem hp).1 _ _ hg

theorem avgList (l) (hf : b.Nice f) (hp : p ∈ w.S) :
    w.avgList l (w.printZ f) (w.here p) = l.foldr avgOne f p.2 := by
  induction l generalizing p with
  | nil => exact h.printZ hf hp
  | cons k l ih =>
    rw [w.avgList_cons, h.world.avg _ _ hp]
    change intervalIntegral _ _ _ = intervalIntegral _ _ _
    congr 1
    funext t
    have hm : p + t • ea k ∈ w.S := by simpa [ea] using w.mem_S.mp hp
    exact ih hm

theorem avg (d i) (hf : b.Nice f) (hp : p ∈ w.S) :
    ((b.score w d).cell i).avg (w.printZ f) (w.here p) = b.avg i f p.2 :=
  h.avgList _ hf hp

theorem mean (d) {i} (hf : b.Nice f) :
    ((b.score w d).cell i).avg (w.printZ f) = 0 ↔ ∀ z ∈ b.S, b.avg i f z = 0 := by
  refine ⟨fun he z hz => (h.avg d i hf (h.start_mem hz)).symm.trans ?_,
    fun he => h.world.ext fun _ hp => (h.avg d i hf hp).trans (he _ (h.mem hp))⟩
  rw [he]; rfl

theorem voice (d) {i} (hf : b.Voice i f) :
    (b.score w d).stack.pref i.succ (w.printZ f) ∧ (b.score w d).stack.core (w.printZ f) ∧
      ((b.score w d).cell i).avg (w.printZ f) = 0 :=
  ⟨⟨(h.early d hf.toNice).mpr hf.early, (h.gated d hf.toNice).mpr hf.gated⟩,
    (h.compact d hf.toNice).mpr hf.compact, (h.mean d hf.toNice).mpr hf.mean⟩

private theorem slice_jet (g : w.Sym) (hdx : ∀ i, ‖w.dx i‖ ≤ ‖b.dx i‖) {t z}
    (hp : (t, z) ∈ w.S) : JetBound b.dirs (fun y => g (w.here (t, y))) z ‖g‖ := by
  apply JetBound.comp (f := fun z => (t, z)) (h.world.jet g hp)
  refine PositiveOrderJetBound.prod (Q := {t | ‖t‖ ≤ Real.exp (-w.bt)}) (R := {z | ‖w.cap z‖ ≤ 1})
    (.const t w.zero_mem_dirs.1) (.id w.zero_mem_dirs.2 ?_)
  intro v hv
  suffices ‖w.cap v‖ ≤ ‖b.cap v‖ from this.trans hv
  simp only [World.cap, cap, h.angles, Prod.norm_def]
  exact max_le_max (dx_le hdx _) le_rfl

theorem slice (g : w.Sym) (hdx : ∀ i, ‖w.dx i‖ ≤ ‖b.dx i‖) {t} (ht : t ∈ w.U) :
    b.Nice (fun z => g (w.here (t, z))) := by
  have mem {z} (hz : z ∈ b.S) : (t, z) ∈ w.S := ⟨ht, (h.start_mem hz).2⟩
  refine ⟨(h.world.reg g).comp ((RegularOn.const t).prod .id) (fun _ => mem),
    ?_, ‖g‖, fun _ hz => h.slice_jet g hdx (mem hz)⟩
  intro k z hz
  simpa [ea, e] using h.world.loops g k _ (mem hz)

end Fits

/-- Standard world for a banner (unit time). Useful for doing static algebra.
Any fitting world and time can be used via `printZ`. -/
def player (b : Banner I J) : World I :=
  ⟨{t | ‖t‖ ≤ 1}, b.W, 0, 0, b.dx, b.da⟩

section

omit [Fintype I] [DecidableEq I]

theorem OK.fits (hb : b.OK) : b.Fits b.player :=
  ⟨hb, World.unit_ok hb.dx hb.da hb.w_add hb.ne, rfl, fun _ => le_rfl, rfl⟩

theorem OK.open_W (hb : b.OK) : IsOpen b.W := hb.fits.world.open_W

theorem OK.open_S (hb : b.OK) : IsOpen b.S := hb.open_W.prod isOpen_univ

end

theorem Nice.congr (hb : b.OK) {f g} (hf : b.Nice f) (he : EqOn g f b.S) :
    b.Nice g where
  reg := hf.reg.congr he
  loops k p hp := by
    rw [he hp, he (show p + e k ∈ b.S by simpa [S, e] using hp), hf.loops _ _ hp]
  jet := hf.jet.imp fun _ h _ hp => (h _ hp).congr (he.eventuallyEq_of_mem
    (hb.open_S.mem_nhds hp))

namespace Fits

variable (h : b.Fits w) {f : Z I → 𝓡}
include h

theorem nice_of_eq (hdx : ∀ i, ‖w.dx i‖ ≤ ‖b.dx i‖)
    (g : w.Sym) (he : ∀ p ∈ w.S, g (w.here p) = f p.2) :
    b.Nice f :=
  (h.slice g hdx h.world.start).congr h.ok fun _ hz => (he _ (h.start_mem hz)).symm

theorem voice_of_eq {d i} (hf : b.Nice f) (g : w.Sym) (he : ∀ p ∈ w.S, g (w.here p) = f p.2)
    (hp : (b.score w d).stack.pref i.succ g) (hc : (b.score w d).stack.core g)
    (hm : ((b.score w d).cell i).avg g = 0) :
    b.Voice i f := by
  have hg : g = w.printZ f := h.world.ext fun _ hx => (he _ hx).trans (h.printZ hf hx).symm
  subst g
  exact ⟨hf, (h.compact d hf).mp hc, (h.gated d hf).mp hp.2,
    (h.early d hf).mp hp.1, (h.mean d hf).mp hm⟩

end Fits

theorem Fits.da_printZ {f} {p : Pt I} (h : b.Fits w) (hf : b.Nice f)
    (k) (hp : p ∈ w.S) :
    w.daAngle k (w.printZ f) (w.here p) = dirDerivWithin univ (Banner.e k) f p.2 := by
  have e : EqOn (fun x => w.printZ f (w.here x)) (f ∘ Prod.snd) w.S := fun _ => h.printZ hf
  rw [h.world.daAngle _ _ hp,
    dirDerivWithin_congr_near (e.eventuallyEq_of_mem (h.world.open_S.mem_nhds hp))]
  exact (HasRegularDerivAlongAt.id.snd.after f (hf.reg.regAt (h.ok.open_S.mem_nhds (h.mem hp)))).eqn

/-! ## Static launch chords -/

variable {m : Choir I J} {n n' : Fin (J + 2)}

structure Tone (b : Banner I J) (n : Fin (J + 2)) (f : Z I → 𝓡) : Prop extends b.Nice f where
  compact : b.Seal f
  gated : b.Gated f
  early : b.Early n f

section

omit [Fintype I] [DecidableEq I]

theorem chord_on (m n) {z} (hz : z ∈ b.S) :
    b.chord m n z = ∑ i with i.castSucc < n, b.ell i.castSucc * m i z :=
  indicator_of_mem hz _

theorem chord_off (m n) {z} (hz : z ∉ b.S) : b.chord m n z = 0 := indicator_of_notMem hz _

@[simp] theorem chord_zero (b : Banner I J) (m) : b.chord m 0 = 0 := by
  funext z; simp [chord]

end

theorem Voices.mono (h : b.Voices m n) (hn : n' ≤ n) : b.Voices m n' :=
  fun i hi => h i (hi.trans_le hn)

theorem Loud.mono {M} (h : b.Loud m n M) (hn : n' ≤ n) : b.Loud m n' M :=
  ⟨h.nonneg, h.voices.mono hn, fun i hi => h.bound i (hi.trans_le hn)⟩

omit [Fintype I] [DecidableEq I] in
theorem chord_succ (m) (i) {z} (hz : z ∈ b.S) :
    b.chord m i.succ z = b.chord m i.castSucc z + b.ell i.castSucc * m i z := by
  have e : ({k | k.castSucc < i.succ} : Finset (Fin (J + 1))) =
      insert i ({k | k.castSucc < i.castSucc} : Finset (Fin (J + 1))) := by
    ext k; simp [le_iff_eq_or_lt]
  rw [chord_on _ _ hz, chord_on _ _ hz, e, Finset.sum_insert (by simp), add_comm]

theorem Voices.zero_off (h : b.Voices m n) {z} (hz : z.1 ∉ b.core) : b.chord m n z = 0 := by
  by_cases hx : z ∈ b.S
  · rw [chord_on _ _ hx]
    exact Finset.sum_eq_zero fun i hi => by
      rw [(h i (Finset.mem_filter.mp hi).2).compact z hx hz, mul_zero]
  · exact chord_off _ _ hx

open A

/-- Symbol for the entire chord, on any fitting world. -/
def song (b : Banner I J) (w : World I) (m : Choir I J) (n : Fin (J + 2)) : w.Sym :=
  ∑ i with i.castSucc < n, b.ell i.castSucc • w.printZ (m i)

namespace Fits

variable (h : b.Fits w) (v : b.Voices m n)
include h v

theorem song_apply {p} (hp : p ∈ w.S) :
    b.song w m n (w.here p) = b.chord m n p.2 := by
  rw [song, A.sum_apply, chord_on _ _ (h.mem hp)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [A.smul_apply, h.printZ (v i (Finset.mem_filter.mp hi).2).toNice hp]

theorem song_pref (d) : (b.score w d).stack.pref n (b.song w m n) := by
  refine Score.pref_sum fun i hi => ?_
  have hi := (Finset.mem_filter.mp hi).2
  exact Score.pref_mul ((b.score w d).pref_const n (b.ell i.castSucc))
    (Score.pref_mono (h.voice d (v i hi)).1 hi)

end Fits

namespace Voices

variable (v : b.Voices m n) (hb : b.OK)
include v hb

theorem nice : b.Nice (b.chord m n) :=
  hb.fits.nice_of_eq (fun _ => le_rfl) _ (fun _ => hb.fits.song_apply v)

end Voices

theorem Fits.print_chord (h : b.Fits w) (v : b.Voices m n) :
    w.printZ (b.chord m n) = b.song w m n :=
  h.world.ext fun _ hp => (h.printZ (v.nice h.ok) hp).trans (h.song_apply v hp).symm

theorem Voices.tone (v : b.Voices m n) (hb : b.OK) : b.Tone n (b.chord m n) := by
  have hf := v.nice hb
  have he := hb.fits.song_pref v 1
  rw [← hb.fits.print_chord v] at he
  exact ⟨hf, fun _ _ => v.zero_off, (hb.fits.gated _ hf).mp he.2, (hb.fits.early _ hf).mp he.1⟩

theorem Nice.cjet (hb : b.OK) {f} (hf : b.Nice f) {M} (hm : ∀ z ∈ b.S, ‖f z‖ ≤ M)
    {z} (hz : z ∈ b.S) : JetBound b.dirs f z M := by
  let g := b.player.printZ f
  have hp := hb.fits.start_mem hz
  have ht := hb.fits.slice_jet g (fun _ => le_rfl) hp
  have he : EqOn f (fun z => g (b.player.here (b.player.start, z))) b.S :=
    fun _ hz => (hb.fits.printZ hf (hb.fits.start_mem hz)).symm
  exact (ht.congr
    (he.eventuallyEq_of_mem (hb.open_S.mem_nhds hz))).mono ((hb.fits.norm_printZ hf).mpr hm)

theorem Nice.lattice (hb : b.OK) {f} (hf : b.Nice f) {x} (hx : x ∈ b.W)
    {θ θ' : I → 𝓡} (he : ∀ k, θ k - θ' k ∈ cInt) : f (x, θ) = f (x, θ') :=
  let h := hb.fits.nice hf
  h.loops.lattice h.reg.ni hb.fits.world.start hx he

theorem Loud.chord_bound {M} (h : b.Loud m n M) {P : ℝ} (hp : 0 ≤ P)
    (he : ∀ i : Fin (J + 1), i.castSucc < n → ‖b.ell i.castSucc‖ * M ≤ P)
    (z) : ‖b.chord m n z‖ ≤ P := by
  by_cases hz : z ∈ b.S
  · rw [chord_on _ _ hz]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp fun i hi => ?_
    have hi := (Finset.mem_filter.mp hi).2
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (h.bound i hi z hz) (norm_nonneg _)).trans (he i hi)
  · simpa [chord_off _ _ hz]

end Banner

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
