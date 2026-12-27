module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.CoreDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Intrinsic

/-!
# Absolute orbits and core cuts

The two styles of using translation:
* For clear cuts, kernels, and expressions in these inputs, an explicit
  orbit is often most convenient: the `Orbit` lemmas generate translations
  of the expressions in one go.
* For reasoning on core cuts without carrying families around explicitly,
  use the predicate `Core` and the `tr` operation.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Tape
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat

variable {A : Arith}

section
variable {T : Tape A} {F E : Level} {X : A.C} {s : Cut X} {f : TimeAxis → Cut X}

lemma Orbit.mono (hs : T.Orbit F s f) (h : F ≤ E) : T.Orbit E s f :=
  { hs with
    factors := fun _ _ e => hs.factors (by simpa using congrArg (Level.restrTime h) e) }

lemma Orbit.core (hs : T.Orbit F s f) : T.Core F s := ⟨f, hs⟩

lemma Core.mono (hs : T.Core F s) (h : F ≤ E) : T.Core E s :=
  let ⟨_, hm⟩ := hs; (hm.mono h).core
end

lemma isClosed_orbit (T : Tape A) (F : Level) (X : A.C) :
    IsClosed {p : Cut X × (TimeAxis → Cut X) | T.Orbit F p.1 p.2} := by
  refine isClosed_iff_frequently.mpr ?_
  rintro ⟨s,f⟩ h
  constructor
  · have c : Continuous (fun p : Cut X × (TimeAxis → Cut X) => p.2 1) := by fun_prop
    exact isClosed_iff_frequently.mp (isClosed_eq c continuous_fst)
      (s,f) (h.mono fun _ h' => h'.one)
  · intro x y e
    exact isClosed_iff_frequently.mp (isClosed_eq
      ((continuous_apply x).comp continuous_snd) ((continuous_apply y).comp continuous_snd))
      (s,f) (h.mono fun _ h' => h'.factors e)
  · exact isClosed_iff_frequently.mp (isClosed_closure.preimage continuous_snd)
      (s,f) (h.mono fun _ h' => h'.core_family)

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]

theorem translations (F : Level) : T.Translations F := by
  exact deliver T F

theorem orbit_kernel {F : Level} (w : ℝ) {p : Profile} (hp : 0 ≤ p) (hF : p.AtLevel F) :
    T.Orbit F (T.kernel w p) (fun z => T.kernel w (p.right z)) :=
  (T.translations _).kernel w hp hF

variable {X Y : A.C} [Neutral X] [Neutral Y]
variable {s t : Cut X} {u : Cut Y}

lemma orbit_clear (F : Level) (hs : Clear s) : T.Orbit F s (fun _ => s) :=
  ((T.translations _).translation X).clear hs

variable {T} {F E : Level} {f g : TimeAxis → Cut X}

lemma Orbit.continuous (hs : T.Orbit F s f) : Continuous f :=
  ((T.translations _).translation X).continuous hs

lemma Orbit.dist (hs : T.Orbit F s f) (ht : T.Orbit E t g) (z) : dist (f z) (g z) = dist s t :=
  ((T.translations (F ⊔ E)).translation X).isometry (hs.mono le_sup_left) (ht.mono le_sup_right) z

lemma Orbit.unique (hs : T.Orbit F s f) (ht : T.Orbit E s g) : f = g := by
  funext z
  rw [← dist_eq_zero, hs.dist ht, dist_self]

lemma Orbit.move (hs : T.Orbit F s f) (z) : T.Orbit F (f z) (fun y => f (z * y)) :=
  ((T.translations _).translation X).move hs z

lemma Orbit.degree (hs : T.Orbit F s f) (hr : Rational s) (z) :
    Rational (f z) ∧ cutDeg (f z) = z.R * cutDeg s :=
  ((T.translations _).translation X).degree hs hr z

lemma Orbit.rational_iff (hs : T.Orbit F s f) (z) :
    Rational (f z) ↔ Rational s := by
  refine ⟨fun h => ?_, fun h => (hs.degree h z).1⟩
  simpa only [mul_inv_cancel, hs.one] using ((hs.move z).degree h z⁻¹).1

lemma Orbit.inf (hs : T.Orbit F s f) (ht : T.Orbit F t g) :
    T.Orbit F (s ⊓ t) (fun z => f z ⊓ g z) :=
  ((T.translations _).translation X).inf hs ht

lemma Orbit.sup (hs : T.Orbit F s f) (ht : T.Orbit F t g) :
    T.Orbit F (s ⊔ t) (fun z => f z ⊔ g z) :=
  ((T.translations _).translation X).sup hs ht

lemma Orbit.tensor (hs : T.Orbit F s f) {g : TimeAxis → Cut Y} (ht : T.Orbit F u g) :
    T.Orbit F (s ⊗ₖ u) (fun z => f z ⊗ₖ g z) :=
  ((T.translations _).translation X).tensor hs ht

lemma Orbit.push (hs : T.Orbit F s f) (a : X ⟶ Y) :
    T.Orbit F (pushCut a s) (fun z => pushCut a (f z)) :=
  ((T.translations _).translation X).push a hs

lemma Orbit.pull (hs : T.Orbit F s f) (a : Y ⟶ X) :
    T.Orbit F (pullCut a s) (fun z => pullCut a (f z)) :=
  ((T.translations _).translation X).pull a hs

lemma Orbit.uncyl (h : T.Orbit F (H.cylR Y s) (fun z => H.cylR Y (f z)))
    (hm : 0 < mass Y) : T.Orbit F s f :=
  ((T.translations _).translation X).uncyl h hm

lemma Orbit.betweenGE (hs : T.Orbit F s f) (r : ℝ) :
    T.Orbit F (H.betweenGE ⊥ s r) (fun z => H.betweenGE ⊥ (f z) (z.R * r)) :=
  (((T.translations _).translation X).optimize (T.orbit_clear _ (clear_bot X)) hs
    (rational_bot _) bot_le r).2.1

lemma Orbit.betweenGT (hs : T.Orbit F s f) (r : ℝ) :
    T.Orbit F (H.betweenGT ⊥ s r) (fun z => H.betweenGT ⊥ (f z) (z.R * r)) :=
  (((T.translations _).translation X).optimize (T.orbit_clear _ (clear_bot X)) hs
    (rational_bot _) bot_le r).2.2

lemma orbit_bot (T : Tape A) [T.Good] (F : Level) (X : A.C) [Neutral X] :
    T.Orbit F (⊥ : Cut X) (fun _ => ⊥) :=
  T.orbit_clear F (clear_bot X)

lemma orbit_top (T : Tape A) [T.Good] (F : Level) (X : A.C) [Neutral X] :
    T.Orbit F (⊤ : Cut X) (fun _ => ⊤) :=
  T.orbit_clear F (clear_top X)

lemma Orbit.cylL (hs : T.Orbit F s f) (Y : A.C) [Neutral Y] :
    T.Orbit F (H.cylL s Y) (fun z => H.cylL (f z) Y) := hs.tensor (T.orbit_top F Y)

lemma Orbit.cylR (hs : T.Orbit F s f) (Y : A.C) [Neutral Y] :
    T.Orbit F (H.cylR Y s) (fun z => H.cylR Y (f z)) := (T.orbit_top F Y).tensor hs

lemma Orbit.size (hs : T.Orbit F s f) (z) : size (f z) = size s := by
  simpa using hs.dist (T.orbit_bot F X) z

lemma Orbit.dirDist (hs : T.Orbit F s f) (ht : T.Orbit E t g) (z) :
    dirDist (f z) (g z) = dirDist s t := by
  have hi := ((hs.mono (le_sup_left (b := E))).inf (ht.mono le_sup_right)).size z
  rw [SharedCat.dirDist, SharedCat.dirDist, hs.size, hi]

lemma Orbit.le_iff (hs : T.Orbit F s f) (ht : T.Orbit E t g) (z) :
    f z ≤ g z ↔ s ≤ t := by
  rw [← dirDist_eq_zero, hs.dirDist ht, dirDist_eq_zero]

lemma Orbit.tr_eq (hs : T.Orbit F s f) (z) : T.tr z s = f z := by
  obtain ⟨_, h⟩ := Classical.epsilon_spec
    (p := fun g => ∃ F, T.Orbit F s g) ⟨f, F, hs⟩
  exact congrFun (h.unique hs) z

lemma Core.orbit (hs : T.Core F s) : T.Orbit F s (fun z => T.tr z s) := by
  obtain ⟨f, hf⟩ := hs
  rwa [show (fun z => T.tr z s) = f from funext hf.tr_eq]

lemma Orbit.Hcut (hs : T.Orbit F s f) (r z) :
    Hcut (f z) (z.R * r) = z.R * Hcut s r :=
  (((T.translations _).translation X).optimize (T.orbit_clear _ (clear_bot X)) hs
    (rational_bot _) bot_le r).1 z

lemma Core.tr_mem (hs : T.Core F s) (z) : T.Core F (T.tr z s) :=
  (hs.orbit.move z).core

lemma Core.tr_one (hs : T.Core F s) : T.tr 1 s = s := hs.orbit.one

lemma Core.tr_tr (hs : T.Core F s) (y z) : T.tr z (T.tr y s) = T.tr (y * z) s :=
  (hs.orbit.move y).tr_eq z

lemma Core.tr_inv (hs : T.Core F s) (z) : T.tr z⁻¹ (T.tr z s) = s := by
  rw [hs.tr_tr, mul_inv_cancel, hs.tr_one]

lemma Core.continuous_tr (hs : T.Core F s) : Continuous fun z => T.tr z s :=
  hs.orbit.continuous

lemma Core.tr_congr (hs : T.Core F s) {y z} (h : F.resTime y = F.resTime z) :
    T.tr y s = T.tr z s :=
  hs.orbit.factors h

lemma Core.size_tr (hs : T.Core F s) (z) : size (T.tr z s) = size s :=
  hs.orbit.size z

lemma Core.dist_tr (hs : T.Core F s) (ht : T.Core E t) (z) :
    dist (T.tr z s) (T.tr z t) = dist s t :=
  hs.orbit.dist ht.orbit z

lemma Core.dirDist_tr (hs : T.Core F s) (ht : T.Core E t) (z) :
    dirDist (T.tr z s) (T.tr z t) = dirDist s t :=
  hs.orbit.dirDist ht.orbit z

lemma Core.tr_le_tr (hs : T.Core F s) (ht : T.Core E t) (z) :
    T.tr z s ≤ T.tr z t ↔ s ≤ t :=
  hs.orbit.le_iff ht.orbit z

lemma Core.rational_tr (hs : T.Core F s) (z) : Rational (T.tr z s) ↔ Rational s :=
  hs.orbit.rational_iff z

lemma Core.degree_tr (hs : T.Core F s) (hr : Rational s) (z) :
    cutDeg (T.tr z s) = z.R * cutDeg s :=
  (hs.orbit.degree hr z).2

lemma Core.Hcut_tr (hs : T.Core F s) (r z) :
    Hcut (T.tr z s) (z.R * r) = z.R * Hcut s r :=
  hs.orbit.Hcut r z

lemma Core.inf (hs : T.Core F s) (ht : T.Core F t) :
    T.Core F (s ⊓ t) :=
  (hs.orbit.inf ht.orbit).core

lemma Core.tr_inf (hs : T.Core F s) (ht : T.Core F t) (z) :
    T.tr z (s ⊓ t) = T.tr z s ⊓ T.tr z t :=
  (hs.orbit.inf ht.orbit).tr_eq z

lemma Core.sup (hs : T.Core F s) (ht : T.Core F t) :
    T.Core F (s ⊔ t) :=
  (hs.orbit.sup ht.orbit).core

lemma Core.tr_sup (hs : T.Core F s) (ht : T.Core F t) (z) :
    T.tr z (s ⊔ t) = T.tr z s ⊔ T.tr z t :=
  (hs.orbit.sup ht.orbit).tr_eq z

lemma Core.tensor (hs : T.Core F s) (ht : T.Core F u) :
    T.Core F (s ⊗ₖ u) :=
  (hs.orbit.tensor ht.orbit).core

lemma Core.tr_tensor (hs : T.Core F s) (ht : T.Core F u) (z) :
    T.tr z (s ⊗ₖ u) = T.tr z s ⊗ₖ T.tr z u :=
  (hs.orbit.tensor ht.orbit).tr_eq z

lemma Core.cylL (hs : T.Core F s) (Y : A.C) [Neutral Y] :
    T.Core F (H.cylL s Y) :=
  (hs.orbit.cylL Y).core

lemma Core.tr_cylL (hs : T.Core F s) (Y : A.C) [Neutral Y] (z) :
    T.tr z (H.cylL s Y) = H.cylL (T.tr z s) Y :=
  (hs.orbit.cylL Y).tr_eq z

lemma Core.cylR (hs : T.Core F s) (Y : A.C) [Neutral Y] :
    T.Core F (H.cylR Y s) :=
  (hs.orbit.cylR Y).core

lemma Core.tr_cylR (hs : T.Core F s) (Y : A.C) [Neutral Y] (z) :
    T.tr z (H.cylR Y s) = H.cylR Y (T.tr z s) :=
  (hs.orbit.cylR Y).tr_eq z

lemma Core.push (hs : T.Core F s) (a : X ⟶ Y) :
    T.Core F (pushCut a s) :=
  (hs.orbit.push a).core

lemma Core.tr_push (hs : T.Core F s) (a : X ⟶ Y) (z) :
    T.tr z (pushCut a s) = pushCut a (T.tr z s) :=
  (hs.orbit.push a).tr_eq z

lemma Core.pull (hs : T.Core F s) (a : Y ⟶ X) :
    T.Core F (pullCut a s) :=
  (hs.orbit.pull a).core

lemma Core.tr_pull (hs : T.Core F s) (a : Y ⟶ X) (z) :
    T.tr z (pullCut a s) = pullCut a (T.tr z s) :=
  (hs.orbit.pull a).tr_eq z

lemma Core.betweenGE (hs : T.Core F s) (r : ℝ) :
    T.Core F (H.betweenGE ⊥ s r) := (hs.orbit.betweenGE r).core

lemma Core.tr_betweenGE (hs : T.Core F s) (r : ℝ) (z) :
    T.tr z (H.betweenGE ⊥ s r) = H.betweenGE ⊥ (T.tr z s) (z.R * r) :=
  (hs.orbit.betweenGE r).tr_eq z

lemma Core.betweenGT (hs : T.Core F s) (r : ℝ) :
    T.Core F (H.betweenGT ⊥ s r) := (hs.orbit.betweenGT r).core

lemma Core.tr_betweenGT (hs : T.Core F s) (r : ℝ) (z) :
    T.tr z (H.betweenGT ⊥ s r) = H.betweenGT ⊥ (T.tr z s) (z.R * r) :=
  (hs.orbit.betweenGT r).tr_eq z

variable (T)

lemma core_kernel (w : ℝ) {p : Profile} (hp : 0 ≤ p) (hF : p.AtLevel F) :
    T.Core F (T.kernel w p) :=
  (T.orbit_kernel w hp hF).core

lemma tr_kernel (w : ℝ) {p : Profile} (hp : 0 ≤ p) (z) :
    T.tr z (T.kernel w p) = T.kernel w (p.right z) :=
  let ⟨_, hF⟩ := p.level
  (T.orbit_kernel w hp hF).tr_eq z

lemma core_clear (F : Level) (hs : Clear s) : T.Core F s :=
  (T.orbit_clear F hs).core

lemma tr_clear (hs : Clear s) (z) : T.tr z s = s :=
  (T.orbit_clear Classical.ofNonempty hs).tr_eq z

lemma core_bot (F : Level) : T.Core F (⊥ : Cut X) :=
  (T.orbit_bot F X).core

@[simp] lemma tr_bot (z) : T.tr z (⊥ : Cut X) = ⊥ :=
  (T.orbit_bot Classical.ofNonempty X).tr_eq z

lemma core_top (F : Level) : T.Core F (⊤ : Cut X) :=
  (T.orbit_top F X).core

@[simp] lemma tr_top (z) : T.tr z (⊤ : Cut X) = ⊤ :=
  (T.orbit_top Classical.ofNonempty X).tr_eq z

theorem isClosed_core (F : Level) (X : A.C) [Neutral X] :
    IsClosed {x : Cut X | T.Core F x} := by
  refine IsSeqClosed.isClosed ?_
  intro x y hx hy
  change ∀ n, T.Core F (x n) at hx
  choose f hf using hx
  have c z : CauchySeq (fun n => f n z) := by
    rw [Metric.cauchySeq_iff]
    simpa only [fun m n => (hf m).dist (hf n) z] using Metric.cauchySeq_iff.mp hy.cauchySeq
  choose g hg using fun z => cauchySeq_tendsto_of_complete (c z)
  exact ⟨g,(T.isClosed_orbit F X).mem_of_tendsto (hy.prodMk_nhds (tendsto_pi_nhds.mpr hg))
    (Filter.Eventually.of_forall hf)⟩

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
