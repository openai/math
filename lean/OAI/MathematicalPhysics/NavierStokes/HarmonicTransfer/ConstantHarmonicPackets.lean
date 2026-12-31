module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations

/-!
# Constant-harmonic packets

For example the quiet background for emission (Paper II, A13.2),
see `Bed`. Here we identify the appropriate subspace and collect
some useful facts. In particular reduction is simply axial
differentiation on such packets. We also give a convenient API
(`OfReal`) to move between packet estimates and field estimates.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

namespace Packet

/-! ## Coefficient support -/

variable {a : Tile X}

/-- Only the zero label. -/
def Sole (f : Packet a) : Prop := ∀ i, i ≠ 0 → f i = 0

/-- Real packet with only the zero label. -/
structure Single (f : Packet a) : Prop where
  real : star f = f
  sole : Sole f

variable {f g : Packet a}

namespace Sole

theorem ext (h : Sole f) (k : Sole g) (he : f 0 = g 0) : f = g := by
  refine Pack.ext fun i => ?_
  by_cases hi : i = 0
  · exact hi ▸ he
  · rw [h _ hi, k _ hi]

theorem single_zero (v : TrigonometricField a) : Sole (Pack.single 0 v) :=
  fun _ hi => Pack.single_of_ne hi _

theorem single (h : Sole f) : f = Pack.single 0 (f 0) :=
  h.ext (single_zero _) (Pack.single_self ..).symm

theorem norm (h : Sole f) : ‖f‖ = ‖f 0‖ := by
  conv_lhs => rw [h.single, Pack.norm_single]

theorem norm_ev (h : Sole f) (x : X) : ‖ev x f‖ = ‖f 0 x‖ := by
  conv_lhs => rw [h.single, ev_single, Pack.norm_single]

theorem mul_apply (h : Sole f) (v : Packet a) (i) :
    (f * v) i = f 0 * v i := by
  conv_lhs => rw [h.single, Pack.single_mul_apply, sub_zero]

theorem mul (h : Sole f) (k : Sole g) : Sole (f * g) :=
  fun i hi => by rw [h.mul_apply, k _ hi, mul_zero]

theorem zero : Sole (0 : Packet a) := fun _ _ => rfl

theorem one : Sole (1 : Packet a) := single_zero _

theorem ofNat (n : ℕ) [n.AtLeastTwo] : Sole (ofNat(n) : Packet a) := single_zero _

theorem add (h : Sole f) (k : Sole g) : Sole (f + g) :=
  fun i hi => by rw [Pack.add_apply, h i hi, k i hi, add_zero]

theorem neg (h : Sole f) : Sole (-f) :=
  fun i hi => by rw [Pack.neg_apply, h i hi, neg_zero]

theorem sub (h : Sole f) (k : Sole g) : Sole (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem smul {R : Type} [Semiring R] [Module R (TrigonometricField a)]
    [ContinuousConstSMul R (TrigonometricField a)]
    (h : Sole f) (c : R) : Sole (c • f) :=
  fun i hi => by rw [Pack.smul_apply, h i hi, smul_zero]

theorem pow (h : Sole f) (n : ℕ) : Sole (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem single_star (h : Sole f) : star f = Pack.single 0 (star (f 0)) := by
  conv_lhs => rw [h.single, Pack.star_single, neg_zero]

theorem star (h : Sole f) : Sole (star f) := h.single_star ▸ single_zero _

theorem pd (h : Sole f) (v) : Sole (pd v f) :=
  fun i hi => by rw [pd_apply, h i hi, map_zero]

theorem total (h : Sole f) : f.total = f 0 := by
  conv_lhs => rw [h.single, Pack.total_single]

theorem isUnit_iff (h : Sole f) : IsUnit f ↔ IsUnit (f 0) :=
  ⟨fun u => by rw [← h.total]; exact u.map Pack.totalRing, fun v => by
    rw [h.single]
    exact v.map Pack.embed⟩

theorem inverse_single (h : Sole f) :
    Ring.inverse f = Pack.single 0 (Ring.inverse (f 0)) := by
  by_cases hu : IsUnit f
  · refine left_inv_eq_right_inv (Ring.inverse_mul_cancel f hu) ?_
    nth_rw 1 [h.single]
    rw [Pack.single_mul_single, Ring.mul_inverse_cancel _ (h.isUnit_iff.mp hu), add_zero]
    rfl
  · rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ (h.isUnit_iff.not.mp hu),
      Pack.single_zero]

theorem inverse (h : Sole f) : Sole (Ring.inverse f) :=
  h.inverse_single ▸ single_zero _

theorem low (h : Sole f) (i) (hi : ¬ Label.low i) : f i = 0 :=
  h i (fun e => hi (by rw [e]; exact Label.low_zero))

theorem da_eq (h : Sole f) : da f = 0 := by
  rw [h.single, da_single, map_zero, zero_smul, Pack.single_zero]

theorem pane_eq (h : Sole f) : pane f = 0 :=
  (pane_eq_zero_iff f).mpr h.da_eq

theorem mean_eq (h : Sole f) : mean f = f := by
  simpa only [h.pane_eq, add_zero] using mean_add_pane f

variable [Frame X]

theorem dt (h : Sole f) : Sole (dt f) := h.pd _

theorem dz (h : Sole f) : Sole (dz f) := h.pd _

theorem gz_eq (h : Sole f) : gz f = f := by
  refine Pack.ext fun i => ?_
  rw [gz_apply]
  by_cases hi : i = 0
  · simp [hi]
  · simp [h i hi]

theorem red_eq (h : Sole f) : red f = Packet.dz f := by rw [← red_gz, h.gz_eq]

end Sole

theorem isClosed_sole : IsClosed {f : Packet a | Sole f} := by
  simp only [Sole, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (Pack.continuous_apply _) continuous_const

theorem single_iff (f : Packet a) : Single f ↔ star f = f ∧ Sole f :=
  ⟨fun h => ⟨h.real, h.sole⟩, fun h => ⟨h.1, h.2⟩⟩

theorem isClosed_single : IsClosed {f : Packet a | Single f} := by
  simp only [single_iff, Set.ofPred_and]
  exact (isClosed_eq continuous_star continuous_id).inter isClosed_sole

namespace Single

theorem single_zero {v : TrigonometricField a} (hv : star v = v) : Single (Pack.single 0 v) :=
  ⟨by rw [Pack.star_single, neg_zero, hv], Sole.single_zero _⟩

theorem star_zero_eq (h : Single f) : star (f 0) = f 0 := by
  conv_rhs => rw [← h.real, Pack.star_apply, neg_zero]

theorem zero : Single (0 : Packet a) := ⟨star_zero _, Sole.zero⟩

theorem one : Single (1 : Packet a) := ⟨star_one _, Sole.one⟩

theorem ofNat (n : ℕ) [n.AtLeastTwo] : Single (ofNat(n) : Packet a) :=
  ⟨star_ofNat _, Sole.ofNat _⟩

theorem inverse (h : Single f) : Single (Ring.inverse f) :=
  ⟨by rw [← Ring.inverse_star, h.real], h.sole.inverse⟩

theorem neg (h : Single f) : Single (-f) := ⟨by rw [star_neg, h.real], h.sole.neg⟩

theorem add (h : Single f) (k : Single g) : Single (f + g) :=
  ⟨by rw [star_add, h.real, k.real], h.sole.add k.sole⟩

theorem sub (h : Single f) (k : Single g) : Single (f - g) :=
  ⟨by rw [star_sub, h.real, k.real], h.sole.sub k.sole⟩

theorem mul (h : Single f) (k : Single g) : Single (f * g) :=
  ⟨by rw [star_mul', h.real, k.real], h.sole.mul k.sole⟩

theorem smul (h : Single f) (r : 𝓡) : Single (r • f) :=
  ⟨by rw [star_smul, star_trivial, h.real], h.sole.smul _⟩

theorem smul_complex (h : Single f) {c : 𝓒} (hc : star c = c) : Single (c • f) :=
  ⟨by rw [star_smul, hc, h.real], h.sole.smul _⟩

theorem pow (h : Single f) (n : ℕ) : Single (f ^ n) :=
  ⟨by rw [star_pow, h.real], h.sole.pow n⟩

theorem pd (h : Single f) (v) : Single (pd v f) :=
  ⟨by rw [← pd_star, h.real], h.sole.pd v⟩

variable [Frame X]

theorem dt (h : Single f) : Single (dt f) := h.pd _

theorem dz (h : Single f) : Single (dz f) := h.pd _

theorem red (h : Single f) : Single (red f) := h.sole.red_eq.symm ▸ h.dz

theorem gz (h : Single f) : Single (gz f) := h.sole.gz_eq.symm ▸ h

end Single

theorem Single.cim_eq (h : Single f) (x : X) : cim (f 0 x) = 0 := by
  rw [← star_eq_iff, ← TrigonometricField.star_apply, h.star_zero_eq]

theorem Single.cre_eq (h : Single f) (x : X) : (cre (f 0 x) : 𝓒) = f 0 x :=
  cext (cre_ofReal _) ((cim_ofReal _).trans (h.cim_eq x).symm)

theorem Single.ext (h : Single f) (k : Single g)
    (he : ∀ x ∈ a.dom, cre (f 0 x) = cre (g 0 x)) : f = g :=
  h.sole.ext k.sole (TrigonometricField.ext fun x hx => cext (he x hx)
    ((h.cim_eq x).trans (k.cim_eq x).symm))

variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {b : Tile Y}

theorem Sole.map (h : Sole f)
    (L : TrigonometricField a →L[𝓒] TrigonometricField b) : Sole (Pack.map L f) :=
  fun i hi => by rw [Pack.map_apply, h i hi, map_zero]

theorem Single.map (h : Single f) (L : TrigonometricField a →L[𝓒] TrigonometricField b)
    (hL : ∀ v, L (star v) = star (L v)) : Single (Pack.map L f) :=
  ⟨by rw [← Pack.lift_star L hL, h.real], h.sole.map _⟩

variable {ι : Type*} {s : Finset ι} {u : ι → Packet a}

theorem Single.sum (hu : ∀ i ∈ s, Single (u i)) : Single (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => Single.add) Single.zero hu

end Packet

/-!
## Packing a real field

For instance, a velocity or a population (see the speed layout). Support
at label zero; everything can be checked on that coefficient (the field
itself). We only care about the function on the tile.

Use `OfReal` and `OfReal.cjet` with local budgets and directions varying from
point to point. Use `RealJet` to turn global uniform jet bounds into rates.
`realPkt` builds the packet from a regular field with suitable bounds.
-/

open Set
variable {b : Tile X}

/-- Label-zero packet of `f`; for a field outside the packet space we give
no spec. -/
def realPkt (b : Tile X) (f : X → 𝓡) : Packet b :=
  Pack.single 0 (TrigonometricField.build b fun x => f x)

namespace Packet

theorem ev_real_smul (x) (a : 𝓡) (p : Packet b) : ev x (a • p) = a • ev x p := rfl

/-- Packet representing the real function `f`. -/
structure OfReal (p : Packet b) (f : X → 𝓡) : Prop where
  sole : Sole p
  val {x} (hx : x ∈ b.dom) : p 0 x = f x

variable {V : Set X} {f : X → 𝓡} {p : Packet b} {A : ℝ}

namespace OfReal

theorem pack (hf : b.Fits (fun x => f x)) : OfReal (realPkt b f) f where
  sole := .single_zero _
  val hx := by rw [realPkt, Pack.single_self, TrigonometricField.build_apply hf hx]

theorem of_ev (he : ∀ x ∈ b.dom, ev x p = Pack.single 0 (f x : 𝓒)) :
    OfReal p f where
  sole i hi := TrigonometricField.ext fun x hx => by rw [← ev_apply, he x hx, Pack.single_of_ne hi]; rfl
  val hx := by rw [← ev_apply, he _ hx, Pack.single_self]

variable (hf : OfReal p f)
include hf

theorem ev {x} (hx : x ∈ b.dom) : ev x p = algebraMap 𝓡 _ (f x) := by
  rw [hf.sole.single, ev_single, hf.val hx]
  rfl

theorem real : star p = p := by
  refine hf.sole.star.ext hf.sole (TrigonometricField.ext fun x hx => ?_)
  rw [Pack.star_apply, neg_zero, TrigonometricField.star_apply, hf.val hx, star_ofReal]

theorem single : Single p := ⟨hf.real, hf.sole⟩

theorem norm_le (h : ∀ x ∈ b.dom, ‖f x‖ ≤ A) : ‖p‖ ≤ A :=
  norm_le_ev fun x hx => by rw [hf.ev hx, norm_algebraMap']; exact h x hx

theorem periodic {v} (hp : ∀ x ∈ b.dom, x + v ∈ b.dom → f (x + v) = f x) :
    p.Periodic v :=
  periodic_of_ev fun x hx hx' => by rw [hf.ev hx', hf.ev hx, hp x hx hx']

theorem da : da p = 0 := hf.sole.da_eq

open Filter Topology

private theorem germ {x} (hx : x ∈ b.dom) :
    p 0 =ᶠ[𝓝 x] (fun y => (f y : 𝓒)) :=
  eventually_of_mem (b.isOpen.mem_nhds hx) fun _ => hf.val

theorem cjet {x} (hx : x ∈ b.dom) (h : JetBound V f x A) : JetBound V (p 0) x A :=
  h.ofReal.congr (hf.germ hx)

theorem regAt {x} (hx : x ∈ b.dom) : RegularAt f x := by
  refine (((p 0).reg.regAt (b.isOpen.mem_nhds hx)).clm cre).congr ?_
  filter_upwards [hf.germ hx] with y hy
  rw [hy, cre_ofReal]

theorem pd_val (v) {x} (hx : x ∈ b.dom) :
    pd v p 0 x = ↑(dirDerivWithin univ v f x) := by
  rw [pd_apply, TrigonometricField.pd_apply _ _ hx, ← (hf.regAt hx).cdr.dirDerivWithin_ofReal]
  exact cds_congr_nhds (hf.germ hx) [v]

theorem pd_val_zero {v x} (hx : x ∈ b.dom) (hinv : ∀ t : 𝓡, f (x + t • v) = f x) :
    pd v p 0 x = 0 := by
  have d := hasDerivAt_dirDerivWithin_line (hf.regAt hx).diff v
  simp only [hinv] at d
  rw [hf.pd_val v hx, d.unique (hasDerivAt_const _ _), map_zero]

theorem pd_zero {v} (hinv : ∀ x ∈ b.dom, ∀ t : 𝓡, f (x + t • v) = f x) :
    pd v p = 0 :=
  (hf.sole.pd v).ext .zero (TrigonometricField.ext fun x hx => hf.pd_val_zero hx (hinv x hx))

end OfReal

/-- A real packet with a uniform jet bound. -/
structure RealJet (p : Packet b) (f : X → 𝓡) (V : Set X) (A : ℝ) : Prop extends OfReal p f where
  jet (x) (hx : x ∈ b.dom) : JetBound V f x A

namespace RealJet

theorem pack (cap : b.cap ⊆ V) (reg : RegularOn f b.dom)
    (jet : ∀ x ∈ b.dom, JetBound V f x A) :
    RealJet (realPkt b f) f V A :=
  ⟨.pack ⟨reg.ofReal, A, fun x hx => (jet x hx).ofReal.mono_set cap⟩, jet⟩

variable (hf : RealJet p f V A)
include hf

theorem norm_le : ‖p‖ ≤ A :=
  hf.toOfReal.norm_le fun x hx => (hf.jet x hx).norm

variable {s : 𝓡} {v : X}

theorem rateAt (hs : s ≠ 0) (hv : s⁻¹ • v ∈ V) {x} (hx : x ∈ b.dom) :
    TrigonometricField.RateAt v ‖s‖ (p 0) x A := by
  rw [TrigonometricField.rateAt_iff_norm hx hs]
  exact (hf.cjet hx (hf.jet _ hx)).mono_set (singleton_subset_iff.mpr hv)

theorem rate (hs : s ≠ 0) (hv : s⁻¹ • v ∈ V) :
    ∀ i, TrigonometricField.Rate v (fun _ => ‖s‖) (p i) := by
  intro i
  by_cases h : i = 0
  · subst i
    exact ⟨_, fun _ => hf.rateAt hs hv⟩
  · rw [hf.sole _ h]
    exact .zero

theorem rate_one (hv : v ∈ V) :
    ∀ i, TrigonometricField.Rate v (fun _ => 1) (p i) := by
  simpa only [norm_one] using hf.rate (s := 1) (v := v) one_ne_zero (by rwa [inv_one, one_smul])

theorem pd_le (hs : s ≠ 0) (hv : s⁻¹ • v ∈ V) :
    ‖Packet.pd v p‖ ≤ A * ‖s‖ := by
  rw [(hf.sole.pd v).norm, Packet.pd_apply]
  refine TrigonometricField.norm_le fun x hx => ?_
  simpa only [TrigonometricField.pdn_one, pow_one] using hf.rateAt hs hv hx 1

end RealJet
end Packet

/-- `f` realized by `realPkt`, with a jet bound. -/
abbrev Tile.RealFits (b : Tile X) (V : Set X) (f : X → 𝓡) (A : ℝ) :=
  Packet.RealJet (realPkt b f) f V A

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
