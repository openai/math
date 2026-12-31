module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure
public import OAI.Analysis.AsymptoticField.ChangeOfChart
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.AnalyticInfrastructure
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix


open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer
open scoped Matrix Matrix.Norms.Elementwise

open SymbolAlgebra MovingDomain Set
open scoped FastCol

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

local notation "ST" => 𝓡 × AsymptoticVector3

namespace World

variable (w : World I) {p : Pt I} (f : w.Sym) (F G : Vec w.Sym) (M N : Mat3 w.Sym)

/-! ## Basics -/

theorem pad_apply (hp : p.2.1 ∈ w.W) : w.pad f p = f (w.here p) := ite_eq_left hp

theorem pad_of_notMem (hp : p.2.1 ∉ w.W) : w.pad f p = 0 := ite_eq_right hp

theorem padV_apply (hp : p.2.1 ∈ w.W) : w.padV F p = A.vec (w.here p) F :=
  funext fun _ => w.pad_apply _ hp

theorem padV_of_notMem (hp : p.2.1 ∉ w.W) : w.padV F p = 0 :=
  funext fun _ => w.pad_of_notMem _ hp

theorem padM_apply (hp : p.2.1 ∈ w.W) : w.padM M p = A.mat (w.here p) M :=
  Matrix.ext fun _ _ => w.pad_apply _ hp

theorem padM_of_notMem (hp : p.2.1 ∉ w.W) : w.padM M p = 0 :=
  Matrix.ext fun _ _ => w.pad_of_notMem _ hp

theorem norm_padV_le (p) : ‖w.padV F p‖ ≤ ‖F‖ := by
  by_cases h : p.2.1 ∈ w.W
  · rw [w.padV_apply _ h]
    exact A.norm_vec_le ..
  · rw [w.padV_of_notMem _ h, norm_zero]
    exact norm_nonneg _

theorem norm_padM_le (p) : ‖w.padM M p‖ ≤ ‖M‖ := by
  by_cases h : p.2.1 ∈ w.W
  · rw [w.padM_apply _ h]
    exact A.norm_mat_le ..
  · rw [w.padM_of_notMem _ h, norm_zero]
    exact norm_nonneg _

/-- Padding is linear. -/
def padL : w.Sym →ₗ[𝓡] (Pt I → 𝓡) where
  toFun := w.pad
  map_add' a b := by funext p; by_cases h : p.2.1 ∈ w.W <;> simp [pad, h]
  map_smul' r a := by funext p; by_cases h : p.2.1 ∈ w.W <;> simp [pad, h]

def padVL : Vec w.Sym →ₗ[𝓡] (Pt I → AsymptoticVector3) where
  toFun := w.padV
  map_add' a b := funext fun p => funext fun i =>
    congrFun (map_add w.padL (a i) (b i)) p
  map_smul' r a := funext fun p => funext fun i =>
    congrFun (map_smul w.padL r (a i)) p

def padML : Mat3 w.Sym →ₗ[𝓡] (Pt I → AsymptoticMatrix3) where
  toFun := w.padM
  map_add' a b := funext fun p => Matrix.ext fun i j =>
    congrFun (map_add w.padL (a i j) (b i j)) p
  map_smul' r a := funext fun p => Matrix.ext fun i j =>
    congrFun (map_smul w.padL r (a i j)) p

theorem padV_zero : w.padV 0 = 0 := map_zero w.padVL
theorem padV_add : w.padV (F + G) = w.padV F + w.padV G := map_add w.padVL ..
theorem padV_sub : w.padV (F - G) = w.padV F - w.padV G := map_sub w.padVL ..
theorem padV_smul (r : 𝓡) : w.padV (r • F) = r • w.padV F := map_smul w.padVL ..

theorem padM_zero : w.padM 0 = 0 := map_zero w.padML
theorem padM_add : w.padM (M + N) = w.padM M + w.padM N := map_add w.padML ..
theorem padM_sub : w.padM (M - N) = w.padM M - w.padM N := map_sub w.padML ..
theorem padM_smul (r : 𝓡) : w.padM (r • M) = r • w.padM M := map_smul w.padML ..

/-! ## Angle-independent readings -/

end World

variable {w : World I} {J : ℕ} {s : Score w J}

namespace World.OK

variable (h : w.OK)
include h

theorem pref_of_indep {f : w.Sym} {n} (hf : ∀ k, A.Indep k f) : s.stack.pref n f :=
  ⟨fun k _ => hf k, fun _ hp _ _ _ => h.eq_of_indep hp (fun k _ => hf k)⟩

theorem through_pad {t x θ η} {f : w.Sym}
    (he : (t, x, θ) ∈ w.S → f (w.here (t, x, η)) = f (w.here (t, x, θ))) :
    w.pad f (t, x, η) = w.pad f (t, x, θ) := by
  unfold pad
  dsimp
  split_ifs with hx
  · by_cases ht : t ∈ w.U
    · exact he ⟨ht, hx, trivial⟩
    · exact (f.fallback (w.here (t, x, η)) fun hp => ht (h.here_mem.mp hp).1).trans
        (f.fallback (w.here (t, x, θ)) fun hp => ht (h.here_mem.mp hp).1).symm
  · rfl

theorem early_pad {n} {f : w.Sym} (hf : s.Early n f) (p : Pt I)
    (θ) (e : ∀ k, (s.slot k).castSucc < n → θ k = p.2.2 k) :
    w.pad f (p.1, p.2.1, θ) = w.pad f p :=
  h.through_pad fun hp => h.early_iff.mp hf p hp θ e

theorem pad_mute {f : w.Sym} (hf : s.stack.pref 0 f) (p : Pt I) :
    w.pad f p = mute (w.pad f) (p.1, p.2.1) :=
  (h.early_pad hf.1 p _ (by simp)).symm

theorem padV_mute {f} (hf : VPred (s.stack.pref 0) f) (p : Pt I) :
    w.padV f p = mute (w.padV f) (p.1, p.2.1) :=
  funext fun i => h.pad_mute (hf i) p

theorem padM_mute {f} (hf : MPred (s.stack.pref 0) f) (p : Pt I) :
    w.padM f p = mute (w.padM f) (p.1, p.2.1) :=
  Matrix.ext fun i j => h.pad_mute (hf i j) p

theorem indep_of_aside {g : w.Sym} {f : ST → 𝓡}
    (he : EqOn (fun p => g (w.here p)) (aside f) w.S) (k) : A.Indep k g := by
  refine h.indep_iff.mpr fun p hp t => ?_
  have hp' : p + t • ea k ∈ w.S := by simpa [ea] using hp
  rw [show g (w.here p) = _ from he hp, show g _ = _ from he hp']
  simp [aside, ea]

theorem indep_aside (f : ST → 𝓡) (k) : A.Indep k (w.write (aside f)) := by
  unfold World.write
  split
  · exact h.indep_of_aside (f := f) (fun _ hp => by
      simp [A.of_apply _ (h.here_mem.mpr hp), h.there_here]) k
  · exact h.indep_iff.mpr (by simp)

theorem pref_aside (s : Score w J) (n) (f : ST → 𝓡) :
    s.stack.pref n (w.write (aside f)) := h.pref_of_indep (h.indep_aside f)

theorem pref_aside_vec (s : Score w J) (n) (f : ST → AsymptoticVector3) :
    VPred (s.stack.pref n) (w.writeV (aside f)) :=
  fun i => h.pref_aside s n fun p => f p i

theorem pref_aside_mat (s : Score w J) (n) (f : ST → AsymptoticMatrix3) :
    MPred (s.stack.pref n) (w.writeM (aside f)) :=
  fun i j => h.pref_aside s n fun p => f p i j

end World.OK

/-! ## Regularity for sealed symbols -/

namespace Score

variable {p : Pt I}

theorem Seal.pad {f} (hf : s.Seal f) (ht : p.1 ∈ w.U) (hx : p.2.1 ∉ s.core) :
    w.pad f p = 0 := by
  by_cases h : p.2.1 ∈ w.W
  · rw [w.pad_apply _ h]; exact hf _ ⟨ht, h, trivial⟩ hx
  · exact w.pad_of_notMem _ h

theorem seal_padV {f} (hf : VPred s.Seal f) (ht : p.1 ∈ w.U) (hx : p.2.1 ∉ s.core) :
    w.padV f p = 0 :=
  funext fun i => (hf i).pad ht hx

theorem seal_padM {f} (hf : MPred s.Seal f) (ht : p.1 ∈ w.U) (hx : p.2.1 ∉ s.core) :
    w.padM f p = 0 :=
  Matrix.ext fun i j => (hf i j).pad ht hx

end Score

namespace World.OK

variable (hw : w.OK) (op : OpenRep w.W) (hi : Inset w.W s.core)
include hw op hi

/-- Extending a field that is already zero off core. -/
theorem reg_extend {E E₀} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : Pt I → E}
    (hr : RegularOn f w.S) (hs : ∀ p, p.1 ∈ w.U → p.2.1 ∉ s.core → f p = 0) :
    RegularOn f (w.U ×ˢ univ) := by
  obtain ⟨V, hv, h₁, h₂⟩ := hi.gap
  refine regularOn_of_pull_cover₂
    (hw.open_U.prod isOpen_univ).uniqueDiffOn NearlyInternalOn.id.snd.fst
    continuousOn_id.snd.fst op hv (fun _ _ => or_iff_not_imp_left.mpr (fun hp => h₁ hp)) ?_ ?_
  · exact hr.mono fun _ hp => ⟨hp.1.1, hp.2, trivial⟩
  · exact (RegularOn.const 0).congr fun p hp => hs p hp.1.1 (h₂ hp.2)

theorem reg_pad {f} (hf : s.Seal f) : RegularOn (w.pad f) (w.U ×ˢ univ) :=
  hw.reg_extend op hi
    ((hw.reg f).congr fun _ hp => w.pad_apply _ hp.2.1) (fun _ ht => hf.pad ht)

theorem reg_padM {f} (hf : MPred s.Seal f) : RegularOn (w.padM f) (w.U ×ˢ univ) :=
  RegularOn.of_entry fun i j => hw.reg_pad op hi (hf i j)

/-- Padding to a wider workspace at the same rates. -/
theorem nice_pad (Ω) {f} (hf : s.Seal f) :
    ({w with W := Ω} : World I).Nice (w.pad f) where
  reg := (hw.reg_pad op hi hf).mono fun _ hp => ⟨hp.1, trivial⟩
  loops k := by
    rintro ⟨t, x, θ⟩ _
    simp [ea]
    exact hw.through_pad fun hp => by simpa [ea] using hw.loops f k _ hp
  jet := by
    refine ⟨‖f‖, fun p hp => ?_⟩
    by_cases h : p.2.1 ∈ w.W
    · have a : p ∈ w.S := ⟨hp.1, h, trivial⟩
      exact (hw.jet f a).congr ((hw.open_S.eventually_mem a).mono
        (fun q hq => w.pad_apply f hq.2.1))
    · obtain ⟨V, hv, h₁, h₂⟩ := hi.gap
      exact ((JetBound.const 0).mono (by simp)).congr
        (((hw.open_U.prod (hv.isOpen.prod isOpen_univ)).eventually_mem ⟨hp.1, h₁ h, trivial⟩).mono
          fun q hq => hf.pad hq.1 (h₂ hq.2.1))

end World.OK

namespace Phase.OK

variable {φ : Phase w} (h : φ.OK) (hw : w.OK) (op : OpenRep w.W) (hi : Inset w.W s.core)
include h hw op hi

theorem sample_pad {f} (hf : s.Seal f) (b) :
    RegularOn (sample φ.theta b (w.pad f)) (w.U ×ˢ univ) := by
  have r : RegularOn (fun p : Pt I => w.pad f (p.1, p.2.1, φ.theta p.2.1 + p.2.2)) (w.U ×ˢ univ) :=
    hw.reg_extend op hi
      ((h.joint hw f).congr fun p hp => w.pad_apply
        (p := (p.1, p.2.1, φ.theta p.2.1 + p.2.2)) _ hp.2.1)
      (fun p ht => hf.pad (p := (p.1, p.2.1, φ.theta p.2.1 + p.2.2)) ht)
  exact r.comp (RegularOn.id.fst.prod (RegularOn.id.snd.prod (.const b))) fun _ hp =>
    ⟨hp.1, trivial⟩

theorem sample_padV {f} (hf : VPred s.Seal f) (b) :
    RegularOn (sample φ.theta b (w.padV f)) (w.U ×ˢ univ) :=
  RegularOn.pi fun i => h.sample_pad hw op hi (hf i) b

theorem sample_padM {f} (hf : MPred s.Seal f) (b) :
    RegularOn (sample φ.theta b (w.padM f)) (w.U ×ˢ univ) :=
  RegularOn.of_entry fun i j => h.sample_pad hw op hi (hf i j) b

end Phase.OK

/-!
## Discs in the symbol algebra
-/

def evaluate (p : Pt I) : w.Sym →L[𝓡] 𝓡 :=
  (A.eval p).toLinearMap.mkContinuous 1 fun f => by simpa using f.norm_apply_le p

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Disc.sym_apply
    {f : 𝓡 → w.Sym} (h : Disc f) (p) :
    Disc (fun z => f z p) :=
  h.map (evaluate p)

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Disc.pad
    {f : 𝓡 → w.Sym} (h : Disc f) (p) :
    Disc (fun z => w.pad (f z) p) := by
  by_cases hp : p.2.1 ∈ w.W
  · exact (Asymptotic.Disc.sym_apply h (w.here p)).congr fun _ _ => (w.pad_apply _ hp).symm
  · exact (Disc.const 0).congr fun _ _ => (w.pad_of_notMem _ hp).symm

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Disc.sym_mat
    {f : 𝓡 → Mat3 w.Sym} (h : Disc f) (p) :
    Disc (fun z => A.mat p (f z)) :=
  Disc.of_entry fun i j =>
    Asymptotic.Disc.sym_apply (h.entry i j) p

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Disc.padV
    {f : 𝓡 → Vec w.Sym} (h : Disc f) (p) :
    Disc (fun z => w.padV (f z) p) :=
  Disc.pi fun i => Asymptotic.Disc.pad (h.apply i) p

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Disc.padM
    {f : 𝓡 → Mat3 w.Sym} (h : Disc f) (p) :
    Disc (fun z => w.padM (f z) p) :=
  Disc.of_entry fun i j =>
    Asymptotic.Disc.pad (h.entry i j) p

namespace World.OK

variable (hw : w.OK)
include hw

theorem disc_iff {f : 𝓡 → w.Sym} : Disc f ↔ ∀ p ∈ w.S, Disc (fun z => f z (w.here p)) := by
  rw [disc_iff_family (fun p : w.S => evaluate (w.here p))]
  · exact Subtype.forall
  · intro _ _; rw [hw.norm_le]; symm; exact Subtype.forall

theorem disc_mat_iff {f : 𝓡 → Mat3 w.Sym} :
    Disc f ↔ ∀ p ∈ w.S, Disc (fun z => A.mat (w.here p) (f z)) :=
  ⟨fun h _ _ => Asymptotic.Disc.sym_mat h _,
   fun h => Disc.of_entry fun i j => hw.disc_iff.mpr fun p hp =>
    (h p hp).entry i j⟩

end World.OK

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
