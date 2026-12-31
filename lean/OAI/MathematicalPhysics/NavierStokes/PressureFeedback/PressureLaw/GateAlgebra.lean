module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scene
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.HorizontalLocalOperators

/-!
# Gate algebra

Paper III Part N. Algebraic properties of the gates (`Shot.OK.runs`):
support, adjoints, binomial expansion. Also regularity under indexing.
Imports the kernel calculus interface `Projection`.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Spatial actions
-/

variable {Ω : Set AsymptoticVector3}

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀]
    [NormedAddCommGroup F] [NormedSpace 𝓡 F]
variable {T : (AsymptoticVector3 → E) → AsymptoticVector3 → F}

theorem LinearDomain.reg [ModelVectorSpace E E₀] :
    LinearDomain (fun f : AsymptoticVector3 → E => RegularOn f Ω) :=
  ⟨RegularOn.const 0, fun h => h.add, fun h a => (RegularOn.const a).smul h⟩

namespace Act

theorem source [ModelVectorSpace E E₀] (h : Act Ω (fun f => RegularOn f Ω) T) :
    Act Ω (Source Ω) T :=
  ⟨.source, fun f => h.reg f.reg, h.congr, fun f g => h.linear f.reg g.reg⟩

theorem smulRight [ModelVectorSpace E E₀] {v : AsymptoticVector3 → E} (hv : RegularOn v Ω) :
    Act Ω (fun f : AsymptoticVector3 → 𝓡 => RegularOn f Ω) (fun f x => f x • v x) :=
  ⟨.reg, fun h => h.smul hv, fun e _ hx => congrArg (· • _) (e hx),
    fun _ _ _ _ _ _ => by simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]⟩

theorem multiply {v : AsymptoticVector3 → 𝓡} (hv : RegularOn v Ω) :
    Act Ω (fun f => RegularOn f Ω) (fun f x => v x * f x) := by
  simp_rw [mul_comm (v _)]
  exact smulRight hv

end Act

namespace Canal

theorem act [ModelVectorSpace E E₀] (h : Hose Ω T) : Act Ω (fun f => RegularOn f Ω) T :=
  ⟨.reg, h.reg, h.congr, fun f g c d =>
    (h.add ((RegularOn.const c).smul f) ((RegularOn.const d).smul g)).trans
      (fun _ hx => congrArg₂ (· + ·) (h.smul f _ hx) (h.smul g _ hx))⟩

theorem carriesSource (h : Hose Ω T) {f} (hf : Source Ω f) : Source Ω (T f) := by
  obtain ⟨K, hk, hs, hi⟩ := hf.tucked
  exact ⟨h.reg hf.reg, K, hk, hs, h.inside hk.isClosed hi⟩

end Canal
end

/-!
## Iterated commutation
-/

/-- Binomial expansion, padded. -/
private theorem padded (a b : 𝓡) {j m : ℕ} (h : j < m) :
    (a + b) ^ j = ∑ k : Fin m, (j.choose k : 𝓡) * a ^ (j - k) * b ^ k.val := by
  rw [add_comm, add_pow]
  let f k := (j.choose k : 𝓡) * a ^ (j - k) * b ^ k
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range f m).symm
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono h) ?_)
  · exact Finset.sum_congr rfl fun k _ => by dsimp [f]; ring
  · intro k _ hk
    have : j < k := Nat.not_lt.mp (mt Finset.mem_range.mpr hk)
    simp [f, Nat.choose_eq_zero_of_lt this]

namespace Act

variable {T : (AsymptoticVector3 → 𝓡) → AsymptoticVector3 → 𝓡}

/-- Operate on a binomial weight times an input. Used both here and
in the kernel estimates (re-centering a polynomial weight). -/
theorem binomial {D} (h : Act Ω D T) {f g : AsymptoticVector3 → 𝓡} (a : 𝓡) (b : AsymptoticVector3 → 𝓡)
    (hf : ∀ k : ℕ, D (fun y => b y ^ k * f y)) {j m : ℕ} (hj : j < m)
    (e : EqOn g (fun y => (a + b y) ^ j * f y) Ω) {x} (hx : x ∈ Ω) :
    T g x = ∑ k : Fin m, (j.choose k : 𝓡) * a ^ (j - k) * T (fun y => b y ^ k.val * f y) x := by
  let p (k : Fin m) := ((j.choose k : 𝓡) * a ^ (j - k)) • (fun y => b y ^ k.val * f y)
  have v : EqOn g (∑ k, p k) Ω := by
    intro y hy
    refine (e hy).trans ?_
    dsimp only
    rw [padded _ _ hj, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
  rw [h.congr v hx, h.sum (u := p) (fun k => h.domain.smul (hf k.val) _) hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => h.smul (hf k.val) _ hx

variable (h : Act Ω (fun f => RegularOn f Ω) T)
include h
variable {w : AsymptoticVector3 → 𝓡} (hw : RegularOn w Ω)
include hw

theorem iterate (j : ℕ) :
    Act Ω (fun f => RegularOn f Ω) (ad w T j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have m := multiply hw
    exact (m.comp ih ih.reg).difference (ih.comp m m.reg)

/-- Pointwise difference-weight description of iterated commutation. -/
theorem anchor {f} (hf : RegularOn f Ω) (j : ℕ) {x} (hx : x ∈ Ω) :
    ad w T j f x = T (fun y => (w x - w y) ^ j * f y) x := by
  induction j generalizing f with
  | zero => simp [ad]
  | succ j ih =>
    let g y := (w x - w y) * f y
    have e : g = w x • f - (fun y => w y * f y) := funext fun _ => sub_mul ..
    have a := h.iterate hw j
    calc
      _ = ad w T j g x := by
        rw [ad, e, a.sub (f := w x • f) ((RegularOn.const (w x)).smul hf) (hw.mul hf) hx,
          Pi.sub_apply, a.smul hf _ hx]
        rfl
      _ = _ := by rw [ih (((RegularOn.const (w x)).sub hw).mul hf)]; simp only [pow_succ, mul_assoc]

theorem expand {f} (hf : RegularOn f Ω) {j m : ℕ} (hj : j < m) {x} (hx : x ∈ Ω) :
    ad w T j f x = ∑ k : Fin m, (j.choose k : 𝓡) * w x ^ (j - k) *
      T (fun y => (-w y) ^ k.val * f y) x := by
  rw [h.anchor hw hf j hx]
  exact h.binomial (w x) (-w) (fun k => (hw.neg.pow k).mul hf) hj
    (fun _ _ => by rw [sub_eq_add_neg]; rfl) hx

end Act

namespace Kernel

abbrev MonoOp := (AsymptoticVector3 → 𝓡) → AsymptoticVector3 → 𝓡

/-- A pair of transposed operators with compactly supported outputs. -/
structure Transposes (s : Shot) (Ω : Set AsymptoticVector3) (T S : MonoOp) : Prop where
  left : ∀ {f}, RegularOn f Ω → Source Ω (T f)
  right : ∀ {g}, RegularOn g Ω → Source Ω (S g)
  adjoint : ∀ {f g}, RegularOn f Ω → RegularOn g Ω →
    s.vol Ω (fun x => T f x * g x) = s.vol Ω (fun x => f x * S g x)

variable {T S : MonoOp}
variable {s : Shot} {w : AsymptoticVector3 → 𝓡}

/-- Passing commutation across the pairing negates the multiplier. -/
theorem Transposes.iterated (h : Transposes s Ω T S)
    (hs : s.OK Ω) (ho : OpenRep Ω)
    (hw : RegularOn w Ω) (j : ℕ) :
    Transposes s Ω (ad w T j) (ad (-w) S j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have hn : RegularOn (-w) Ω := hw.neg
    refine ⟨fun hf => ((ih.left hf).smul_left hw).sub (ih.left (hw.mul hf)),
      fun hg => ((ih.right hg).smul_left hn).sub (ih.right (hn.mul hg)), ?_⟩
    intro f g hf hg
    -- Compare negatives: on both sides a sum, on (f, -wg) and (wf, g)
    have a := hn.mul hg
    have b := hw.mul hf
    have split {p q r : AsymptoticVector3 → 𝓡} (hp : Source Ω p) (hq : Source Ω q)
        (e : EqOn r (fun x => -(p x + q x)) Ω) :
        -s.vol Ω r = s.vol Ω p + s.vol Ω q := by
      rw [s.vol_congr e, hs.vol_neg ho (hp.add hq), neg_neg, hs.vol_add ho hp hq]
    refine neg_inj.mp <|
      (split ((ih.left hf).smul_right a) ((ih.left b).smul_right hg) ?_).trans <|
      (congrArg₂ (· + ·) (ih.adjoint hf a) (ih.adjoint b hg)).trans
        (split ((ih.right a).smul_left hf) ((ih.right hg).smul_left b) ?_).symm
    all_goals
      intro x hx
      simp only [ad, smul_eq_mul, Pi.neg_apply]
      ring

end Kernel

/-!
## Raw transmission
-/

open Kernel

namespace Shot

theorem watch_of_smul (s : Shot) {R W : AsymptoticVector3 → AsymptoticMatrix3}
    {x : AsymptoticVector3} {c : 𝓡}
    (h : R x = c • W x) (z) :
    s.watch R z x = c * s.watch W z x := by
  have col (A : AsymptoticMatrix3) i : (c • A).col i = c • A.col i := rfl
  simp only [watch, h, smul_mul_assoc, col, smul_dotProduct, smul_eq_mul, mul_add]

/-- Read a reduced stress. -/
def signal (s : Shot) (Ω : Set AsymptoticVector3)
    (W S : AsymptoticVector3 → AsymptoticMatrix3) : AsymptoticVector3 → 𝓡 :=
  s.watch W (s.tr Ω (-s.divT S))

/-- Source injected by a stress. -/
def kickT (s : Shot) (S : AsymptoticVector3 → AsymptoticMatrix3) :
    AsymptoticVector3 → AsymptoticVector3 :=
  -s.divT S

namespace OK

variable {s : Shot} (hs : s.OK Ω) (ho : OpenRep Ω)
include hs ho
variable {R W S : AsymptoticVector3 → AsymptoticMatrix3}

private theorem kicker : Hose Ω s.kickT :=
  (hs.hose_divT ho).map (fun _ x => -x)
    (fun _ _ _ => neg_add ..) (fun _ _ _ => (smul_neg ..).symm) RegularOn.id.snd.neg

private theorem observe (hR : Source Ω R) {f : AsymptoticVector3 → 𝓡} (hf : RegularOn f Ω)
    {z : AsymptoticVector3 → AsymptoticVector3} (hz : RegularOn z Ω) :
    s.vol Ω (fun x => f x * s.watch R z x) =
      s.vol Ω (fun x => s.kickT (fun y => f y • R y) x ⬝ᵥ z x) := by
  have a := hs.watch_adj ho (hR.smul_left hf)
  refine (s.vol_congr ?_).trans ((a.ibp hz).trans ?_)
  · exact fun _ _ => (s.watch_of_smul rfl z).symm
  · refine (hs.vol_neg ho (a.src.dot_right hz)).symm.trans (s.vol_congr ?_)
    intro x _; simp [kickT]

variable [Projection]

theorem signal_act (w : RegularOn W Ω) : Act Ω (Source Ω) (s.signal Ω W) := by
  have t := hs.tr_shot ho
  have k := hs.kicker ho
  exact ((hs.hose_watch ho w).act.comp t.toAct t.reg).comp k.act.source k.carriesSource

theorem signal_source (h : Source Ω S) (w : Source Ω W) :
    Source Ω (s.signal Ω W S) :=
  (hs.hose_watch_left ho ((hs.tr_shot ho).reg ((hs.kicker ho).carriesSource h))).carriesSource w

theorem raw_act (hR : Source Ω R) (hw : RegularOn W Ω) :
    Act Ω (fun f => RegularOn f Ω) (s.raw Ω R W) :=
  (hs.signal_act ho hw).comp (Act.smulRight hR.reg) hR.smul_left

/-- Raw transmission has adjoint given by swapping channels. Testing at
the receiving end amounts, by integration by parts, to sourcing on that same
channel (lemma `observe`); now use symmetry of the transition operator. -/
theorem raw_transposes (hR : Source Ω R) (hW : Source Ω W) :
    Transposes s Ω (s.raw Ω R W) (s.raw Ω W R) := by
  refine ⟨fun hf => hs.signal_source ho (hR.smul_left hf) hW,
    fun hg => hs.signal_source ho (hW.smul_left hg) hR, ?_⟩
  intro f g hf hg
  have i := (hs.kicker ho).carriesSource (hR.smul_left hf)
  have j := (hs.kicker ho).carriesSource (hW.smul_left hg)
  have t := hs.tr_shot ho
  refine (s.vol_congr (fun _ _ => mul_comm ..)).trans
    ((hs.observe ho hW hg (t.reg i)).trans ?_)
  exact (t.adjoint j i).symm.trans ((s.vol_congr (fun _ _ => dotProduct_comm ..)).trans
    (hs.observe ho hR hf (t.reg j)).symm)

end OK
end Shot

/-!
## Gate identities
-/

namespace Shot

/-- The pre coefficient in binomial expansion. -/
def binPre (s : Shot) (c : AsymptoticVector3 → Duo)
    (n : AsymptoticVector3) (k : ℕ) (x : AsymptoticVector3) : Duo :=
  (-(n ⬝ᵥ s.Y x)) ^ k • c x

/-- The post coefficient in binomial expansion. -/
def binPost (s : Shot) (d : AsymptoticVector3 → Duo)
    (n : AsymptoticVector3) (j k : ℕ) (x : AsymptoticVector3) : Duo :=
  ((j.choose k : 𝓡) * (n ⬝ᵥ s.Y x) ^ (j - k)) • d x

end Shot

namespace Kernel

/-- Identities for a gate. -/
structure Runs (s : Shot) (Ω : Set AsymptoticVector3)
    (u v : AsymptoticVector3 → AsymptoticVector3) (c d : AsymptoticVector3 → Duo)
    (n : AsymptoticVector3) (j : ℕ) : Prop
    extends Act Ω (fun f => RegularOn f Ω) (s.gate Ω u v c d n j) where
  support : ∀ {Q}, Inside Ω Q d → ∀ f, Inside Ω Q (s.gate Ω u v c d n j f)
  adjoint : ∀ {f g}, RegularOn f Ω → RegularOn g Ω →
    s.vol Ω (fun x => s.gate Ω u v c d n j f x * g x) =
    s.vol Ω (fun x => f x * s.gate Ω v u d c (-n) j g x)
  anchored : ∀ {f}, RegularOn f Ω → ∀ {x}, x ∈ Ω →
    s.gate Ω u v c d n j f x = s.raw Ω (s.lead u c) (s.lead v d)
      (fun y => (n ⬝ᵥ s.Y x - n ⬝ᵥ s.Y y) ^ j * f y) x
  expand : ∀ {f}, RegularOn f Ω → ∀ {m : ℕ}, j < m →
    EqOn (s.gate Ω u v c d n j f) (fun x =>
      ∑ k : Fin m, s.raw Ω (s.lead u (s.binPre c n k)) (s.lead v (s.binPost d n j k)) f x) Ω

end Kernel

namespace Shot

theorem lead_of_smul (s : Shot) {c d : AsymptoticVector3 → Duo} {x} {a : 𝓡}
    (h : c x = a • d x) (u) :
    s.lead u c x = a • s.lead u d x := by
  rw [lead, h]
  exact Lamp.attack_smul ..

/-- Covariance in pre- and post-coefficients. Pointwise on output side;
no regularity needed. -/
theorem gate_scale (s : Shot) (u v : AsymptoticVector3 → AsymptoticVector3)
    (c d : AsymptoticVector3 → Duo) (n j)
    {c' d' : AsymptoticVector3 → Duo} {x} {b : 𝓡} {a : AsymptoticVector3 → 𝓡}
    (hc : ∀ y, c' y = a y • c y) (hd : d' x = b • d x) (f) :
    s.gate Ω u v c' d' n j f x = b * s.gate Ω u v c d n j (a * f) x := by
  unfold gate gateTensor
  induction j generalizing f with
  | zero =>
    have e : (fun y => f y • s.lead u c' y) = (fun y => (a * f) y • s.lead u c y) := by
      funext y
      rw [s.lead_of_smul (hc y), Pi.mul_apply, mul_comm, mul_smul]
    simp only [ad, raw, e]
    exact s.watch_of_smul (s.lead_of_smul hd v) _
  | succ j ih =>
    simp only [ad, ih, smul_eq_mul, mul_sub]
    rw [mul_left_comm, show a * (fun y => (n ⬝ᵥ s.Y y) * f y) =
      fun y => (n ⬝ᵥ s.Y y) * (a * f) y from funext fun _ => mul_left_comm ..]

theorem gate_support (s : Shot) {Q d} (hd : Inside Ω Q d) (u v c n j f) :
    Inside Ω Q (s.gate Ω u v c d n j f) := by
  refine Inside.of_zero fun x hx hq => ?_
  have h : d x = (0 : 𝓡) • d x := (hd.zero_at hx hq).trans (zero_smul _ _).symm
  rw [s.gate_scale u v c d n j (a := 1) (fun _ => (one_smul ..).symm) h, zero_mul]

namespace OK

variable [Projection] {s : Shot} (hs : s.OK Ω) (ho : OpenRep Ω)
include hs ho
variable {u v : AsymptoticVector3 → AsymptoticVector3} {c d : AsymptoticVector3 → Duo}
variable (hu : RegularOn u Ω) (hv : RegularOn v Ω) (hc : Source Ω c) (hd : Source Ω d)
include hu hv hc hd

theorem runs (n j) : Runs s Ω u v c d n j := by
  have r := (hs.hose_lead ho hu).carriesSource hc
  have w := (hs.hose_lead ho hv).carriesSource hd
  have h := hs.raw_act ho r w.reg
  have z := (RegularOn.const n).dot hs.regY
  exact {
    toAct := h.iterate z j
    support hi := s.gate_support hi u v c n j
    adjoint := by
      unfold gate gateTensor
      rw [show (fun y => -n ⬝ᵥ s.Y y) = -(fun y => n ⬝ᵥ s.Y y) from funext fun _ =>
        neg_dotProduct ..]
      exact ((hs.raw_transposes ho r w).iterated hs ho z j).adjoint
    anchored hf _ hx := h.anchor z hf j hx
    expand := by
      intro f hf m hm x hx
      refine (h.expand z hf hm hx).trans (Finset.sum_congr rfl fun k _ => ?_)
      exact (s.gate_scale u v c d n 0 (a := fun y => (-(n ⬝ᵥ s.Y y)) ^ k.val)
        (c' := s.binPre c n k) (d' := s.binPost d n j k)
        (fun _ => rfl) rfl f).symm
  }

end OK
end Shot

/-!
## Gate regularity
-/

namespace Vie

variable [Projection] {g : Vie} {b : Board}

theorem reg_gate (h : Scene b.U b.Ω g.shot)
    {u v : FieldOn AsymptoticVector3} (hu : RegularOn u b.dom) (hv : RegularOn v b.dom)
    {c d : FieldOn Duo} (hc : b.Payload c) (hd : RegularOn d b.dom)
    {n} (hn : RegularOn n b.U) (j : ℕ) {f} (hf : RegularOn f b.dom) :
    RegularOn (fun p => (g.shot p.1).gate b.Ω (slice u p.1) (slice v p.1)
      (slice c p.1) (slice d p.1) (n p.1) j (slice f p.1) p.2) b.dom := by
  induction j generalizing f with
  | succ j ih =>
    have w := (hn.comp RegularOn.id.fst mapsTo_fst_prod).dot h.regY
    exact (w.mul (ih hf)).sub (ih (w.mul hf))
  | zero =>
    have o : IsOpen b.dom := h.op.isOpen.prod h.openΩ.isOpen
    have l : RegularOn g.L b.dom := h.regL
    have r : RegularOn g.density b.dom := h.regDensity
    have dT := duct_divT o l r (r.inv fun _ hp => ((h.shot_ok _ hp.1).density_pos hp.2).ne')
    have eu := canal_attack (loc := Prod.snd) o l hu
    have ev := canal_attack (loc := Prod.snd) o l hv
    have rd := duct_watch o l (ev.reg hd)
    have em := (dT.reg (hf.smul (eu.reg hc.reg))).neg
    obtain ⟨K, hk, hs, hi⟩ := hc.packed
    have esc := (dT.holds hk.isClosed ((eu.holds hk.isClosed hi).smul f)).neg
    have result := rd.reg (h.tr_scene.reg ⟨em, K, hk, hs, esc⟩)
    exact result

open Index

/-- Gates acting at indexed times with indexed slot data. Use a scene
parameterized just by a tube of index tags. The commutation count may vary
via `Select`. -/
theorem OK.store_gate (h : g.OK b) (hb : b.OK)
    {ι : Type} [Index ι] {t : ι → 𝓡} (ht : Varies t) (hw : ∀ i, t i ∈ b.U)
    {u v c d} (hu : Store b.Ω u) (hv : Store b.Ω v)
    (hc : Store b.Ω c) (hd : Store b.Ω d)
    {Q} (hq : KSet Q) (hs : Q ⊆ b.Ω) (hi : ∀ i, Inside b.Ω Q (c i))
    {n j} (hn : Varies n) (hj : Select j) {f} (hf : Store b.Ω f) :
    Store b.Ω (fun i => (g.shot (t i)).gate b.Ω (u i) (v i) (c i) (d i) (n i) (j i) (f i)) := by
  let r (k : ℕ) i := (g.shot (t i)).gate b.Ω (u i) (v i) (c i) (d i) (n i) k (f i)
  refine hj.store (f := r) (fun k => ?_)
  let l : Vie := fun p => g (t (tick p.1), p.2)
  exact Vie.reg_gate (g := l) (b := ⟨tube ι, b.Ω⟩)
    ((h.asScene hb).comp openRep_tube ht.reg (fun _ _ => hw _))
    hu.joint hv.joint ⟨hc.joint, Q, hq, hs, fun a _ => hi (tick a)⟩ hd.joint hn.reg k hf.joint

end Vie
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
