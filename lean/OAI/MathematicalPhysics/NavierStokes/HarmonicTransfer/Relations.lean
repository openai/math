module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.Derivative

/-!
# Local agreement and periodicity

Two coefficientwise properties, useful especially on open sets since they
propagate to derivatives:

* Agreement of two packets within a region in the explicit variables.
* Periodicity under a translation in those variables; this does not
  require the tile domain itself to be invariant.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-! ## Local agreement

Convenient e.g. for the microstructure feedback:
a startup modification is supported away from points needing the
exact vertical primitive. Near those points, all packet differential
expressions are unaffected.
-/

namespace Packet

variable {b : Tile X}

def Agree (s : Set X) (f g : Packet b) : Prop :=
  ∀ i x, x ∈ b.dom → x ∈ s → f i x = g i x

lemma ev_part (x : X) (r : Label → Prop) (f : Packet b) :
    ev x (Pack.part r f) = Pack.part r (ev x f) :=
  Pack.map_part (TrigonometricField.evL x) _ _

namespace Agree

variable {s t : Set X} {f g h k : Packet b}

@[refl] lemma refl (s : Set X) (f : Packet b) : Agree s f f := fun _ _ _ _ => rfl

lemma of_eq (p : f = g) : Agree s f g := by rw [p]

@[symm] lemma symm (p : Agree s f g) : Agree s g f := fun i x hx hxs => (p i x hx hxs).symm

@[trans] lemma trans (p : Agree s f g) (q : Agree s g h) : Agree s f h :=
  fun i x hx hxs => (p i x hx hxs).trans (q i x hx hxs)

lemma mono (p : Agree s f g) (ts : t ⊆ s) : Agree t f g :=
  fun i x hx hxt => p i x hx (ts hxt)

lemma union (p : Agree s f g) (q : Agree t f g) : Agree (s ∪ t) f g :=
  fun i x hx => Or.rec (p i x hx) (q i x hx)

lemma of_ev (p : ∀ x ∈ b.dom, x ∈ s → ev x f = ev x g) : Agree s f g :=
  fun i x hx hxs => DFunLike.congr_fun (p x hx hxs) i

lemma ev_eq (p : Agree s f g) {x : X} (hx : x ∈ b.dom) (hxs : x ∈ s) :
    ev x f = ev x g :=
  Pack.ext fun i => p i x hx hxs

lemma add (p : Agree s f g) (q : Agree s h k) : Agree s (f + h) (g + k) :=
  fun i x hx hxs => congrArg₂ (· + ·) (p i x hx hxs) (q i x hx hxs)

lemma sub (p : Agree s f g) (q : Agree s h k) : Agree s (f - h) (g - k) :=
  fun i x hx hxs => congrArg₂ (· - ·) (p i x hx hxs) (q i x hx hxs)

lemma neg (p : Agree s f g) : Agree s (-f) (-g) :=
  fun i x hx hxs => congrArg Neg.neg (p i x hx hxs)

lemma mul (p : Agree s f g) (q : Agree s h k) : Agree s (f * h) (g * k) :=
  of_ev fun _ hx hxs => by rw [map_mul, map_mul, p.ev_eq hx hxs, q.ev_eq hx hxs]

lemma mul_left (p : Agree s f g) (h : Packet b) : Agree s (h * f) (h * g) :=
  (refl _ _).mul p

lemma mul_right (p : Agree s f g) (h : Packet b) : Agree s (f * h) (g * h) :=
  p.mul (refl _ _)

lemma pow (p : Agree s f g) (n : ℕ) : Agree s (f ^ n) (g ^ n) :=
  of_ev fun _ hx hxs => by rw [map_pow, map_pow, p.ev_eq hx hxs]

lemma of_inverse (p : Agree s f g) (left : h * f = 1) (right : g * k = 1) :
    Agree s h k := by
  have r := (p.mul_left h).mul_right k
  rw [left, one_mul, mul_assoc, right, mul_one] at r
  exact r.symm

lemma inverse (p : Agree s f g) (hf : IsUnit f) (hg : IsUnit g) :
    Agree s (Ring.inverse f) (Ring.inverse g) :=
  p.of_inverse (Ring.inverse_mul_cancel _ hf) (Ring.mul_inverse_cancel _ hg)

lemma part (p : Agree s f g) (r : Label → Prop) :
    Agree s (Pack.part r f) (Pack.part r g) :=
  of_ev fun _ hx hxs => by rw [ev_part, ev_part, p.ev_eq hx hxs]

lemma scale (p : Agree s f g) (r : Label → 𝓒) {c : ℝ} (hr : ∀ i, ‖r i‖ ≤ c) :
    Agree s (Pack.scale r hr f) (Pack.scale r hr g) :=
  fun i x hx hxs => congrArg (r i • ·) (p i x hx hxs)

lemma da (p : Agree s f g) : Agree s (da f) (da g) :=
  p.scale _ _

lemma mean (p : Agree s f g) : Agree s (mean f) (mean g) :=
  p.part _

lemma pane (p : Agree s f g) : Agree s (pane f) (pane g) :=
  p.part _

lemma smul (p : Agree s f g) (c : 𝓡) : Agree s (c • f) (c • g) :=
  fun i x hx hs => congrArg (c • ·) (p i x hx hs)

lemma kp (p : Agree s f g) : Agree s (kp f) (kp g) := p.part _

lemma boost (p : Agree s f g) : Agree s (boost f) (boost g) :=
  p.scale _ _

lemma relax (p : Agree s f g) : Agree s (relax f) (relax g) :=
  p.scale _ _

lemma pd (p : Agree s f g) (hs : IsOpen s) (v : X) :
    Agree s (pd v f) (pd v g) := by
  intro i x hx hxs
  apply TrigonometricField.pd_congr hx hx
  filter_upwards [b.isOpen.mem_nhds hx, hs.mem_nhds hxs] with y hy hys
  exact p i y hy hys

variable [Frame X]

lemma dt (p : Agree s f g) (hs : IsOpen s) : Agree s (dt f) (dt g) :=
  p.pd hs _

lemma dz (p : Agree s f g) (hs : IsOpen s) : Agree s (dz f) (dz g) :=
  p.pd hs _

lemma red (p : Agree s f g) (hs : IsOpen s) : Agree s (red f) (red g) := by
  rw [red_eq, red_eq]
  exact (p.mean.dz hs).relax.add p.pane

lemma gz (p : Agree s f g) (hs : IsOpen s) : Agree s (gz f) (gz g) := by
  rw [gz_eq, gz_eq]
  exact p.mean.boost.add (p.pane.dz hs)

end Agree

lemma agree_iff_ev {s : Set X} {f g : Packet b} :
    Agree s f g ↔ ∀ x ∈ b.dom, x ∈ s → ev x f = ev x g :=
  ⟨fun h _ => h.ev_eq, Agree.of_ev⟩

lemma isClosed_agree (s : Set X) : IsClosed {p : Packet b × Packet b | Agree s p.1 p.2} := by
  simp only [agree_iff_ev, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_ev x).comp continuous_fst) ((continuous_ev x).comp continuous_snd)

lemma Agree.limit {s : Set X} {f g : ℕ → Packet b} {u v}
    (hf : Tendsto f atTop (𝓝 u)) (hg : Tendsto g atTop (𝓝 v))
    (h : ∀ n, Agree s (f n) (g n)) : Agree s u v :=
  (isClosed_agree s).mem_of_tendsto (hf.prodMk_nhds hg) (.of_forall h)

end Packet

/-! ## Periodicity -/

section
variable {b : Tile X}

def TrigonometricField.Periodic (v : X) (f : TrigonometricField b) : Prop :=
  ∀ ⦃x⦄, x ∈ b.dom → x + v ∈ b.dom → f (x + v) = f x

def Packet.Periodic (v : X) (f : Packet b) : Prop :=
  ∀ i, (f i).Periodic v

variable [Frame X]

abbrev TrigonometricField.ZPeriodic (p : 𝓡) (f : TrigonometricField b) := f.Periodic (p • Frame.ez)
abbrev Packet.ZPeriodic (p : 𝓡) (f : Packet b) := Periodic (p • Frame.ez) f

end

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {a : Tile X} {b : Tile Y} {v : X} {w : Y}

namespace TrigonometricField

theorem isClosed_periodic (a : Tile X) (v : X) :
    IsClosed {f : TrigonometricField a | f.Periodic v} := by
  simp only [Periodic, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) (continuous_apply _)

variable {f g : TrigonometricField a}

theorem Periodic.zero : Periodic v (0 : TrigonometricField a) := fun _ _ _ => rfl

theorem Periodic.one : Periodic v (1 : TrigonometricField a) := fun _ _ _ => rfl

theorem Periodic.const (z : 𝓒) : Periodic v (const z : TrigonometricField a) := fun _ _ _ => rfl

theorem Periodic.add (hf : Periodic v f) (hg : Periodic v g) : Periodic v (f + g) :=
  fun _ h k => congrArg₂ (· + ·) (hf h k) (hg h k)

theorem Periodic.neg (hf : Periodic v f) : Periodic v (-f) :=
  fun _ h k => congrArg Neg.neg (hf h k)

theorem Periodic.sub (hf : Periodic v f) (hg : Periodic v g) : Periodic v (f - g) :=
  fun _ h k => congrArg₂ (· - ·) (hf h k) (hg h k)

theorem Periodic.mul (hf : Periodic v f) (hg : Periodic v g) : Periodic v (f * g) :=
  fun _ h k => congrArg₂ (· * ·) (hf h k) (hg h k)

theorem Periodic.pow (hf : Periodic v f) (n : ℕ) : Periodic v (f ^ n) :=
  fun _ h k => congrArg (· ^ n) (hf h k)

theorem Periodic.smul {R : Type} [CommSemiring R] [Algebra R 𝓒]
    (hf : Periodic v f) (r : R) : Periodic v (r • f) :=
  fun _ h k => congrArg (r • ·) (hf h k)

theorem Periodic.star (hf : Periodic v f) : Periodic v (star f) :=
  fun _ h k => congrArg Star.star (hf h k)

theorem Periodic.pd (hf : Periodic v f) (d : X) : Periodic v (pd d f) := by
  intro x h k
  have e : f =ᶠ[𝓝 x] fun y => f (y + v) := by
    filter_upwards [a.isOpen.mem_nhds h, (continuous_add_const v).continuousAt
      (a.isOpen.mem_nhds k)] with _ h' k'
    exact (hf h' k').symm
  rw [pd_apply _ _ k, pd_germ h e, dirDerivWithin_comp_add_right]

theorem Periodic.pull {φ : Y → X} (hf : Periodic v f) (m : b.Maps a φ)
    (hφ : ∀ x ∈ b.dom, x + w ∈ b.dom → φ (x + w) = φ x + v) :
    Periodic w (pull m f) := by
  intro x h k
  rw [pull_apply _ _ k, pull_apply _ _ h, hφ _ h k]
  exact hf (m.mapsTo h) (hφ _ h k ▸ m.mapsTo k)

theorem Periodic.fst (hf : Periodic v f) (w : Y) :
    Periodic (v, w) (fst (b := b) f) :=
  hf.pull _ fun _ _ _ => rfl

theorem Periodic.slice {f : TrigonometricField (a.prod b)} (hf : Periodic (v, 0) f)
    (y : Y) : Periodic v (slice y f) := by
  apply hf.pull
  intro x _ _
  exact Prod.ext rfl (add_zero _).symm

end TrigonometricField

namespace Packet

theorem isClosed_periodic (a : Tile X) (v : X) : IsClosed {f : Packet a | f.Periodic v} :=
  Pack.isClosed_coeff (fun _ => TrigonometricField.Periodic v)
    (fun _ => TrigonometricField.isClosed_periodic a v)

variable {f g : Packet a}

theorem Periodic.ev (hf : Periodic v f) {x : X} (h : x ∈ a.dom) (k : x + v ∈ a.dom) :
    ev (x + v) f = ev x f :=
  Pack.ext fun i => hf i h k

theorem periodic_of_ev (h : ∀ x ∈ a.dom, x + v ∈ a.dom → ev (x + v) f = ev x f) :
    Periodic v f :=
  fun i _ h₁ h₂ => DFunLike.congr_fun (h _ h₁ h₂) i

theorem periodic_single (i : Label) {f : TrigonometricField a} (hf : f.Periodic v) :
    Periodic v (Pack.single i f) :=
  periodic_of_ev fun _ h k => by rw [ev_single, ev_single, hf h k]

theorem Periodic.zero : Periodic v (0 : Packet a) :=
  fun _ => TrigonometricField.Periodic.zero

theorem Periodic.one : Periodic v (1 : Packet a) :=
  periodic_single 0 TrigonometricField.Periodic.one

theorem Periodic.add (hf : Periodic v f) (hg : Periodic v g) : Periodic v (f + g) :=
  fun i => (hf i).add (hg i)

theorem Periodic.neg (hf : Periodic v f) : Periodic v (-f) :=
  fun i => (hf i).neg

theorem Periodic.sub (hf : Periodic v f) (hg : Periodic v g) : Periodic v (f - g) :=
  fun i => (hf i).sub (hg i)

theorem Periodic.mul (hf : Periodic v f) (hg : Periodic v g) : Periodic v (f * g) :=
  periodic_of_ev fun _ h k => by rw [map_mul, map_mul, hf.ev h k, hg.ev h k]

theorem Periodic.pow (hf : Periodic v f) (n : ℕ) : Periodic v (f ^ n) :=
  periodic_of_ev fun _ h k => by rw [map_pow, map_pow, hf.ev h k]

theorem Periodic.smul {R : Type} [CommSemiring R] [Algebra R 𝓒]
    [ContinuousConstSMul R (TrigonometricField a)]
    (hf : Periodic v f) (r : R) : Periodic v (r • f) :=
  fun i => (hf i).smul _

theorem Periodic.star (hf : Periodic v f) : Periodic v (star f) :=
  fun i => (hf (-i)).star

theorem Periodic.pd (hf : Periodic v f) (d : X) : Periodic v (pd d f) :=
  fun i => (hf i).pd _

theorem Periodic.da (hf : Periodic v f) : Periodic v (da f) :=
  fun i => (hf i).smul _

theorem Periodic.pull {φ : Y → X} (hf : Periodic v f) (m : b.Maps a φ)
    (hφ : ∀ x ∈ b.dom, x + w ∈ b.dom → φ (x + w) = φ x + v) :
    Periodic w (Pack.map (TrigonometricField.pull m) f) :=
  fun i => (hf i).pull m hφ

theorem Periodic.fst (hf : Periodic v f) (w : Y) :
    Periodic (v, w) (Pack.map (TrigonometricField.fst (b := b)) f) :=
  fun i => (hf i).fst _

theorem Periodic.slice {f : Packet (a.prod b)} (hf : Periodic (v, 0) f)
    (y : Y) : Periodic v (Pack.map (TrigonometricField.slice y) f) :=
  fun i => (hf i).slice _

end Packet

section Axial
variable [Frame X] {p : 𝓡}

theorem TrigonometricField.zPeriodic_iff {f : TrigonometricField (a.prod b)} :
    f.ZPeriodic p ↔ f.Periodic (p • Frame.ez, 0) := by
  simp [ZPeriodic, Frame.ez_prod]

theorem Packet.zPeriodic_iff {f : Packet (a.prod b)} :
    f.ZPeriodic p ↔ f.Periodic (p • Frame.ez, 0) := by
  simp [ZPeriodic, Frame.ez_prod]

theorem TrigonometricField.ZPeriodic.fst {f : TrigonometricField a} (hf : f.ZPeriodic p) :
    (fst (b := b) f).ZPeriodic p :=
  zPeriodic_iff.mpr (Periodic.fst hf 0)

theorem Packet.ZPeriodic.fst {f : Packet a} (hf : f.ZPeriodic p) :
    ZPeriodic p (Pack.map (TrigonometricField.fst (b := b)) f) :=
  zPeriodic_iff.mpr (Periodic.fst hf 0)

theorem TrigonometricField.ZPeriodic.slice
    {f : TrigonometricField (a.prod b)} (hf : f.ZPeriodic p) (y : Y) :
    (slice y f).ZPeriodic p :=
  (zPeriodic_iff.mp hf).slice y

theorem Packet.ZPeriodic.slice {f : Packet (a.prod b)} (hf : f.ZPeriodic p) (y : Y) :
    ZPeriodic p (Pack.map (TrigonometricField.slice y) f) :=
  (zPeriodic_iff.mp hf).slice y

end Axial

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
