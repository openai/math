module

import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Collapse
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Tone.Central
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Amplification.Picard
public import OAI.Analysis.AsymptoticField.Flow.Linear
public import OAI.Analysis.NormEstimates.Absorption


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell.Amplification

open Analysis.AsymptoticField Set
open scoped FastCol Estimates Costs

variable [Scale]

section

namespace Damping

def mass (d : 𝓡 → 𝓡) (a t : 𝓡) := cexp (-intervalIntegral a t d)

def drift (d : 𝓡 → 𝓡) (t : 𝓡) (x : 𝓒) := (-(d t)) • x

structure OK (d : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternal d
  nonneg (t) : 0 ≤ d t

lemma of_fog [Params] {b : Tone} {d} (h : b.Fog d) : OK d :=
  ⟨h.ni, h.nonneg⟩

variable {d : 𝓡 → 𝓡} {a b : 𝓡}

lemma mass_self : mass d a a = 1 := by simp [mass]

namespace OK
variable (h : OK d)
include h

lemma small (hab : Tone.Travel d a b) : -intervalIntegral a b d ≤ 0 := by
  rcases hab with hab | rfl
  · exact neg_nonpos.mpr (intervalIntegral_nonneg hab (h.ni.mono (subset_univ _))
      fun _ _ => h.nonneg _)
  simp [Pi.zero_def]

lemma cost (hab : Tone.Travel d a b) : ‖mass d a b‖ ≤ 1 :=
  DiffRules.norm_cexp_le_one ((h.small hab).trans zero_le_one)

lemma slope (hab : Tone.Travel d a b) :
    HasDerivAt (fun t => mass d t b) (mass d a b * d a) a := by
  suffices hs : HasDerivAt (fun t => -intervalIntegral t b d) (d a) a from
    (hasDerivAt_cexp (.of_nonpos (h.small hab))).comp a hs
  rw [show (fun t => -intervalIntegral t b d) = (fun t => intervalIntegral b t d) from
    funext fun t => (intervalIntegral_symm (h.ni.mono (subset_univ _))).symm]
  exact hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_intervalIntegral ordConnected_univ h.ni trivial trivial)

lemma ni_dose (b : 𝓡) : NearlyInternal (fun t => intervalIntegral t b d) :=
  NearlyInternalOn.ci (F := fun _ => d)
    (h.ni.comp NearlyInternalOn.id.snd (fun _ _ => trivial)) .id (.const _)

lemma ni_mass (hab : Tone.Travel d a b) : NearlyInternalOn (fun t => mass d t b) (uIcc a b) :=
  ((h.ni_dose b).mono (subset_univ _)).neg.cexp fun _ ht =>
    .of_nonpos (h.small (hab.split ht).2)

variable {f g : 𝓡 → 𝓒}

lemma cancel (hab : Tone.Travel d a b) {x}
    (hd : HasDerivWithinAt f (drift d x (f x) + g x) (uIcc a b) x)
    (hx : x ∈ uIcc a b) :
    HasDerivWithinAt (fun t => mass d t b • f t) (mass d x b • g x) (uIcc a b) x := by
  refine (((h.slope (hab.split hx).2).hasDerivWithinAt).smul hd).congr_deriv ?_
  simp only [drift, Algebra.smul_def, map_mul, map_neg]
  ring

lemma terminal (hab : Tone.Travel d a b)
    (hf : NearlyInternalOn f (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt f (drift d t (f t) + g t) (uIcc a b) t) :
    f b = mass d a b • f a + intervalIntegral a b (fun t => mass d t b • g t) := by
  rw [intervalIntegral_eq_sub ((h.ni_mass hab).smul hf)
    (fun t ht => h.cancel hab (hd t ht) ht), mass_self, one_smul, add_sub_cancel]

lemma stable (hab : Tone.Travel d a b) : LinStable (drift d) a b 1 := by
  refine ⟨zero_le_one, (h.ni.mono (subset_univ _)).liftLeft.neg.smul NearlyInternalOn.id.snd,
    fun t _ => ⟨(-d t) • ContinuousLinearMap.id _ _, rfl⟩,
    fun s hs t ht y hy => ?_⟩
  have tr := ((hab.split hs).2.split ht).1
  rw [h.terminal (g := fun _ => 0) tr hy.ni (by simpa using hy.deriv)]
  simp only [smul_zero, intervalIntegral_const, add_zero]
  trop [h.cost tr]

/-- Converse direction for zero launch. -/
lemma response (hab : Tone.Travel d a b)
    (hg : NearlyInternalOn g (uIcc a b))
    (he : ∀ t ∈ uIcc a b, f t = intervalIntegral a t (fun u => mass d u t • g u)) :
    ∀ t ∈ uIcc a b, HasDerivWithinAt f (drift d t (f t) + g t) (uIcc a b) t := by
  obtain ⟨z, hz, ha⟩ := ((h.stable hab).affine_good hg 0).exists_traj
  apply CTraj.deriv (v := fun t x => drift d t x + g t)
  refine hz.congr (fun t ht => ?_)
  have hz' := hz.mono (uIcc_subset_uIcc_left ht)
  rw [he t ht, h.terminal (hab.split ht).1 hz'.ni hz'.deriv, ha, smul_zero, zero_add]

end OK
end Damping

variable {d : 𝓡 → 𝓡} {a b : 𝓡} {c : Channel} {q : Pitch} {g v : Cloth 𝓒}

/-- Discount with enough accumulated damping to cover a dose of $d$. -/
structure Discount (d : 𝓡 → 𝓡) (δ : 𝓡 → 𝓡 → 𝓡) (p : 𝓡 → 𝓡) : Prop
    extends Damping.OK d where
  path : NearlyInternal p
  enough (a b : 𝓡) : a ≤ b → p b - p a + intervalIntegral a b d ≤ 0
  formula (a b : 𝓡) : a ≤ b → δ b a = cexp (p b - p a)

/-- Reweight both trajectory and source by a multiplier. -/
def tint (m : 𝓡 → 𝓡) (v : Cloth 𝓒) (t y : 𝓡) := m t • v t y

lemma Line.tint_drive {I} (hc : Line c q I) (m : 𝓡 → 𝓡)
    (hv : Wrap I v) {t} (ht : t ∈ I) (y) :
    c.drive q (tint m v) t y = m t • c.drive q v t y := by
  have e : tint m v t = (m t : 𝓒) • v t := by
    funext y; rw [tint, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
  rw [Line.drive_eq, e, (hc.at_time ht).smul (hv.loop ht),
    Pi.smul_apply, smul_eq_mul, Algebra.smul_def (m t)]
  rfl

lemma wrap_tint {I} {m : 𝓡 → 𝓡} (hm : NearlyInternalOn m I) (hv : Wrap I v) :
    Wrap I (tint m v) :=
  (Wrap.liftT hm).smul hv

namespace Discount
variable {δ : 𝓡 → 𝓡 → 𝓡} {p : 𝓡 → 𝓡}

/-- The excess discount from `a` to `b`, after accounting for damping. -/
def excess (d p : 𝓡 → 𝓡) (b a : 𝓡) := cexp (p b - p a + intervalIntegral a b d)

lemma excess_self : excess d p b b = 1 := by simp [excess]

variable (h : Discount d δ p)
include h

lemma drop (hab : a ≤ b) : p b - p a ≤ 0 := by
  have hs := h.small (.inl hab)
  exact (le_add_of_nonneg_right (neg_nonpos.mp hs)).trans (h.enough _ _ hab)

lemma cost_excess (hab : a ≤ b) : ‖excess d p b a‖ ≤ 1 :=
  DiffRules.norm_cexp_le_one ((h.enough a b hab).trans zero_le_one)

lemma discount (hab : a ≤ b) : ‖δ b a‖ ≤ 1 := by
  rw [h.formula _ _ hab]
  exact DiffRules.norm_cexp_le_one ((h.drop hab).trans zero_le_one)

lemma chain {u} (l : a ≤ u) (r : u ≤ b) : δ b a = δ b u * δ u a := by
  rw [h.formula _ _ (l.trans r), h.formula _ _ r, h.formula _ _ l,
    ← cexp_add (.of_nonpos (h.drop r)) (.of_nonpos (h.drop l)),
    sub_add_sub_cancel]

lemma ni_discount : NearlyInternalOn (Function.uncurry δ) {z | z.2 ≤ z.1} :=
  (((h.path.comp NearlyInternalOn.id.fst (fun _ _ => trivial)).sub
    (h.path.comp NearlyInternalOn.id.snd (fun _ _ => trivial))).cexp
      fun _ hs => .of_nonpos (h.drop hs)).congr fun _ hs => h.formula _ _ hs

lemma ni_slice (t) : NearlyInternalOn (δ t) (Iic t) :=
  h.ni_discount.comp ((NearlyInternalOn.const t).prod .id) (fun _ hs => hs)

lemma ni_excess (b) : NearlyInternalOn (excess d p b) (Iic b) :=
  ((((NearlyInternalOn.const (p b)).sub h.path).add (h.ni_dose b)).mono
    (subset_univ _)).cexp fun _ hs => .of_nonpos (h.enough _ _ hs)

lemma cocycle {u} (l : a ≤ u) (r : u ≤ b) :
    excess d p b u * δ u a = Damping.mass d a u * excess d p b a := by
  unfold excess Damping.mass
  rw [h.formula _ _ l,
    ← cexp_add (.of_nonpos (h.enough _ _ r)) (.of_nonpos (h.drop l)),
    ← cexp_add (.of_nonpos (h.small (.inl l))) (.of_nonpos (h.enough _ _ (l.trans r))),
    ← intervalIntegral_add_adjacent (a := a) (b := u) (c := b)
      (h.ni.mono (subset_univ _)) (h.ni.mono (subset_univ _))]
  congr 1
  abel

/-- After absorbing excess discount we can differentiate; we have converted
the remaining discount into damping. -/
lemma ray (hab : a ≤ b) (hc : Line c q (uIcc a b))
    (hg : Wrap (uIcc a b) g) (hv : Wrap (uIcc a b) v)
    (he : ∀ t ∈ uIcc a b, ∀ y, v t y = intervalIntegral a t
      (fun u => δ t u • (c.drive q v u y + g u y))) :
    Ray c q d (uIcc a b) (tint (excess d p b) g) (tint (excess d p b) v) := by
  have nm := (h.ni_excess b).mono
    (show uIcc a b ⊆ Iic b by rw [uIcc_of_le hab]; exact fun _ ht => ht.2)
  refine ⟨wrap_tint nm hg, wrap_tint nm hv, fun _ hs y => h.response (.inl hab)
    (hc.rhsNI (wrap_tint nm hg) (wrap_tint nm hv) y) ?_ _ hs⟩
  intro t ht
  have sub := uIcc_subset_uIcc_left ht
  rw [tint, he t ht]
  rw [uIcc_of_le hab] at ht
  have le : uIcc a t ⊆ Iic t := by rw [uIcc_of_le ht.1]; exact fun _ hh => hh.2
  rw [← intervalIntegral_smul (((h.ni_slice t).mono le).smul ((hc.rhsNI hg hv y).mono sub))]
  refine intervalIntegral_congr (fun u hu => ?_)
  rw [hc.tint_drive _ hv (sub hu), tint, ← smul_add, smul_smul, smul_smul, h.cocycle (le hu) ht.2]

end Discount

/-- Conversely a cheap integrating factor makes damping disappear; this is useful on
the early interval where we have a crude bound on undamped solutions. -/
lemma Ray.clear (hab : Tone.Travel d a b) (hm : Damping.OK d)
    (hc : Line c q (uIcc a b)) (hv : Ray c q d (uIcc a b) g v) :
    Ray c q 0 (uIcc a b) (tint (fun t => Damping.mass d t b) g)
      (tint (fun t => Damping.mass d t b) v) := by
  refine ⟨wrap_tint (hm.ni_mass hab) hv.source, wrap_tint (hm.ni_mass hab) hv.wrap,
    fun t ht y => ?_⟩
  rw [Pi.zero_apply, neg_zero, zero_smul, zero_add,
    hc.tint_drive _ hv.wrap ht y]
  unfold tint; rw [← smul_add]
  exact hm.cancel (g := fun u => c.drive q v u y + g u y) hab (hv.deriv _ ht y) ht

lemma Valid.early_bound [p : Params] [Separated p] {w B} {M} (h : Valid w B)
    (sub : uIcc a b ⊆ w.early) (hab : Tone.Travel d a b) (fog : B.T.Fog d)
    (hv : Ray B.c B.q d (uIcc a b) g v) (hg : Within (uIcc a b) g M)
    (hf : ∀ y, ‖v a y‖ ≤ M) (y) :
    ‖v b y‖ ≤ cap 811.68 * M := by
  have hm := Damping.of_fog fog
  have e := h.direct ordConnected_uIcc sub
  have hu := hv.clear hab hm e.toLine
  suffices ‖tint (fun t => Damping.mass d t b) v b y‖ ≤ cap 811.68 * M by
    simpa [tint, Damping.mass_self]
  refine e.bound left_mem_uIcc hu ?_ ?_ (bdd_closed hu.wrap) b right_mem_uIcc y
  · intro t ht z; rw [tint]; trop [hm.cost (hab.split ht).2, hg t ht z]
  · intro z; rw [tint]; trop [hm.cost hab, hf z]

end

/-!
## Late propagation through the observation

A would-be trajectory determines a predicted edge via a linear
Duhamel solve. Its feedback operator is tiny (the projection error);
we give bounds strong enough for an a priori estimate and to
build a solver later on.

-/

variable [p : Params] {b : Program}

namespace Program
variable (b)

/-- Defect in intertwining generators (`gen` undamped). -/
def defect (t : 𝓡) (f : Row) :=
  b.Z (K b.d.bed (b.s t) b.q f) - b.T.gen b.s 0 t (b.Z f)

/-- Center source including projection error. -/
def src (g v : Cloth 𝓒) (t : 𝓡) := b.Z (g t) + b.defect t (v t)

/-- Prediction based on $v$. -/
def center (d : 𝓡 → 𝓡) (a : 𝓡) (f : Row) (g v : Cloth 𝓒) (t : 𝓡) :=
  cflow (b.T.gen b.s d) a t (b.Z f) +
    intervalIntegral a t (fun u => cflow (b.T.gen b.s d) u t (b.src g v u))

variable {f k : Row}

lemma z_sub (hf : Loop f) (hk : Loop k) : b.Z (f - k) = b.Z f - b.Z k :=
  b.d.Z_sub hf.ni hk.ni _

lemma z_smul (hf : Loop f) (c : 𝓒) : b.Z (c • f) = c • b.Z f :=
  b.d.Z_smul hf.ni c _

lemma z_zero : b.Z 0 = 0 := by simpa using b.z_smul (Loop.const 0) 0

lemma z_real (hf : Loop f) (r : 𝓡) : b.Z (r • f) = r • b.Z f := by
  simpa only [IsScalarTower.algebraMap_smul] using b.z_smul hf r

lemma z_add (hf : Loop f) (hk : Loop k) : b.Z (f + k) = b.Z f + b.Z k :=
  (sub_eq_iff_eq_add.mp ((b.z_sub (f := f + k) (hf.add hk) hk).symm.trans
    (congrArg b.Z (add_sub_cancel_right f k))))

end Program

private def charge (d : Pulse) (i : Side) (ρ y : 𝓡) (v : 𝓒) :=
  d.bump i y * ((i.root : 𝓒) * (wave (ρ * y) * v))

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X}
  {d : X → Pulse} {v : X → Row}

private lemma ni_charge (i) (hd : NearlyInternalOn (fun z => (d z.1).bump i z.2) (U ×ˢ univ))
    (hv : NearlyInternalOn (Function.uncurry v) (U ×ˢ univ)) (ρ) :
    NearlyInternalOn (fun z => charge (d z.1) i ρ z.2 (v z.1 z.2)) (U ×ˢ band) :=
  (hd.ofReal.mul ((NearlyInternalOn.const _).mul
    (((NearlyInternalOn.const ρ).mul NearlyInternalOn.id.snd).wave.mul hv))).mono
    (prod_mono Subset.rfl (subset_univ _))

lemma ni_Z (hd : ∀ i, NearlyInternalOn (fun z => (d z.1).bump i z.2) (U ×ˢ univ))
    (hv : NearlyInternalOn (Function.uncurry v) (U ×ˢ univ)) (ρ) :
    NearlyInternalOn (fun x => (d x).Z ρ (v x)) U := by
  have r i : NearlyInternalOn (fun x => (d x).mean i (Tip ρ (v x) i)) U :=
    NearlyInternalOn.intervalIntegral_const (ni_charge i (hd i) hv ρ)
  exact (r _).prod (r _)
end

variable {I : Set 𝓡} {d : 𝓡 → 𝓡} {g v : Cloth 𝓒} {a t : 𝓡} {f : Row}

lemma Program.ni_z (b : Program) (hv : Wrap I v) :
    NearlyInternalOn (fun t => b.Z (v t)) I :=
  ni_Z (d := fun _ => b.d) (fun i => (b.d.ni_bump i).liftRight) hv.ni _

lemma Program.derive_z (b : Program) (hi : I.OrdConnected)
    (hv : Wrap I v) (hg : Wrap I g)
    (hd : ∀ t ∈ I, ∀ y, HasDerivWithinAt (fun u => v u y) (g t y) I t)
    (ht : t ∈ I) :
    HasDerivWithinAt (fun t => b.Z (v t)) (b.Z (g t)) I t := by
  have row i : HasDerivWithinAt
      (fun t => b.d.mean i (Tip b.q.ρ (v t) i))
      (b.d.mean i (Tip b.q.ρ (g t) i)) I t :=
    derive_intervalIntegral hi (f := fun t y => charge b.d i b.q.ρ y (v t y))
      (g := fun t y => charge b.d i b.q.ρ y (g t y))
      (ni_charge (d := fun _ => b.d) i (b.d.ni_bump i).liftRight hv.ni _)
      (ni_charge (d := fun _ => b.d) i (b.d.ni_bump i).liftRight hg.ni _)
      (fun t ht y _ => (((hd t ht y).const_mul _).const_mul _).const_mul _) ht
  exact (row _).prodMk (row _)

lemma Ray.projected (hv : Ray b.c b.q d I g v) (hc : Line b.c b.q I)
    (hd : b.T.Fog d) (ht : t ∈ I) :
    HasDerivWithinAt (fun t => b.Z (v t))
      (b.T.gen b.s d t (b.Z (v t)) + b.src g v t) I t := by
  have g₁ := (Wrap.liftT hd.ni.neg).smul hv.wrap
  have g₂ := hc.drive hv.wrap
  refine (b.derive_z hc.ord hv.wrap (g₁.add (g₂.add hv.source)) hv.deriv ht).congr_deriv ?_
  change b.Z ((-d t) • v t + (b.c.drive b.q v t + g t)) = _
  rw [b.z_add (f := (-d t) • v t) (k := b.c.drive b.q v t + g t) (g₁.loop ht)
      ((g₂.add hv.source).loop ht),
    b.z_real (hv.wrap.loop ht), b.z_add (g₂.loop ht) (hv.source.loop ht)]
  rw [Program.src, Program.defect]
  show _ = _ + (_ + (b.Z (b.c.drive b.q v t) - _))
  rw [Tone.gen, Tone.gen, Pi.zero_apply, zero_smul, neg_smul]
  abel

namespace Late

variable (h : Late b I)
include h

lemma stable [Separated p]
    (hd : b.T.Fog d) (ha : a ∈ I) (ht : t ∈ I) (tr : Tone.Travel d a t) :
    LinStable (b.T.gen b.s d) a t (b.T.cost a t) :=
  Tone.Ready.stable (h.ready hd ha ht tr)

lemma prediction [Separated p]
    (hd : b.T.Fog d) (ha : a ∈ I) (hv : Ray b.c b.q d I g v)
    (ht : t ∈ I) (tr : Tone.Travel d a t) :
    b.Z (v t) = b.center d a (v a) g v t := by
  have sub := h.ord.uIcc_subset ha ht
  exact (h.stable hd ha ht tr).duhamel ((b.ni_z hv.wrap).mono sub)
    (fun _ hu => (hv.projected h.toLine hd (sub hu)).mono sub)

variable [Separated p]

lemma ni_src (hg : Wrap I g) (hv : Wrap I v) : NearlyInternalOn (b.src g v) I :=
  (b.ni_z hg).add ((b.ni_z (h.drive hv)).sub
    (Tone.ni_gen (.const b.T) h.ni (fun _ _ => h.tone) h.pos
      (.const 0) (b.ni_z hv)))

lemma collapse (ht : t ∈ I) : Collapse b.d (b.s t) b.q b.m :=
  collapsed h.pulse (h.focus.late t ht) h.tone

lemma drive_price (hv : Wrap I v) (ht : t ∈ I) {V} (hb : ∀ y, ‖v t y‖ ≤ V) (y) :
    ‖b.c.drive b.q v t y‖ ≤
      max (cap 705 * ‖b.Z (v t)‖) ((cap 720)⁻¹ * V) := by
  rw [Channel.drive, norm_mul, norm_neg, norm_cI, one_mul]
  exact (h.collapse ht).cost (hv.loop ht) hb y

lemma defect (ht : t ∈ I) (hf : Loop f) {V} (hb : ∀ y, ‖f y‖ ≤ V) :
    ‖b.defect t f‖ ≤ (cap 720)⁻¹ * V := by
  have hh : Loop (H b.d.bed (b.s t) b.q f) := (h.at_time ht).loop_H hf
  rw [Program.defect, K, b.z_smul hh, Tone.gen, Pi.zero_apply, zero_smul, sub_zero,
    ← smul_sub, norm_smul, norm_neg, norm_cI, one_mul]
  exact (h.collapse ht).center h.pulse hf hb hh.ni

end Late

/-! ## Late estimates -/

/-- Uniform bound, relative to the current cost (potentially resonant
growth along the way). -/
def Price (b : Program) (I : Set 𝓡) (a : 𝓡) (v : Cloth 𝓒) (V : ℝ) :=
  ∀ t ∈ I, ∀ y, ‖v t y‖ ≤ V * b.T.cost a t

def TipPrice (b : Program) (I : Set 𝓡) (a : 𝓡) (v : Cloth 𝓒) (X : ℝ) :=
  ∀ t ∈ I, ‖b.Z (v t)‖ ≤ X * b.T.cost a t

variable {G V F : ℝ}

lemma price_within (hb : Within I v V) : Price b I a v V :=
  fun t ht y => (hb t ht y).trans
    (le_mul_of_one_le_right (within_nonneg hb ht) (b.T.cost_one ..))

lemma Price.nonneg (hv : Price b I a v V) (ht : t ∈ I) : 0 ≤ V :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hv t ht 0)) (b.T.cost_pos ..)

namespace Late
variable [Separated p] (h : Late b I)
include h

/-- Error in the homogeneous center approximation: even though this
error gets amplified by the center flow, this doesn't happen twice
on the same stretch, so we can measure relative to the growing cost. -/
lemma center_error (hd : b.T.Fog d) (ha : a ∈ I) (ht : t ∈ I)
    (tr : Tone.Travel d a t) (hg : Wrap I g) (hv : Wrap I v)
    (pg : Price b I a g G) (pv : Price b I a v V) (f) :
    ‖b.center d a f g v t - cflow (b.T.gen b.s d) a t (b.Z f)‖ ≤
      max G ((cap 720)⁻¹ * V) * b.T.cost a t := by
  rw [Program.center, add_sub_cancel_left]
  have sub := h.ord.uIcc_subset ha ht
  have H := h.stable hd ha ht tr
  apply norm_intervalIntegral_le_short (H.niOn_cflow .id (.const _) ((h.ni_src hg hv).mono sub)
    (fun _ hu => hu) (fun _ _ => right_mem_uIcc)) (short_norm (h.short a ha t ht))
  intro u hu
  have ui := sub hu
  apply ((h.stable hd ui ht (tr.split hu).2).cflow_bound _).trans
  have z : ‖b.Z (g u)‖ ≤ G * b.T.cost a u :=
    b.d.Z_norm (hg.loop ui).ni (pg u ui) _
  rw [Program.src]
  trop [b.T.cost_comp hu, z, h.defect ui (hv.loop ui) (pv u ui),
    pv.nonneg ha, pg.nonneg ha]

lemma center_price (hd : b.T.Fog d) (ha : a ∈ I) (ht : t ∈ I) (tr : Tone.Travel d a t)
    (hf : Loop f) (hg : Wrap I g) (hv : Wrap I v) (pf : ∀ y, ‖f y‖ ≤ F)
    (pg : Price b I a g G) (pv : Price b I a v V) :
    ‖b.center d a f g v t‖ ≤ max (max F G) ((cap 720)⁻¹ * V) * b.T.cost a t := by
  have z : ‖b.Z f‖ ≤ F := b.d.Z_norm hf.ni pf _
  trop [z, (h.stable hd ha ht tr).cflow_bound (b.Z f),
    h.center_error hd ha ht tr hg hv pg pv f, pg.nonneg ha, pv.nonneg ha]

lemma motion_price {X} (hv : Wrap I v) (pv : Price b I a v V)
    (pz : TipPrice b I a v X) (ha : a ∈ I) (ht : t ∈ I) {u} (hu : u ∈ uIcc a t) (y) :
    ‖b.c.drive b.q v u y‖ ≤
    max (cap 705 * X) ((cap 720)⁻¹ * V) * b.T.cost a t := by
  have ui := h.ord.uIcc_subset ha ht hu
  apply (h.drive_price hv ui (pv u ui) y).trans
  have hx : 0 ≤ X := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (pz u ui)) (b.T.cost_pos ..)
  trop [b.T.cost_comp hu, pv.nonneg ha, hx, pz u ui]

/-- Bootstrap. Tiny projection error controls the observation, which
controls the RHS of the original equation. -/
lemma improve (hd : b.T.Fog d) (ha : a ∈ I) (tr : ∀ t ∈ I, Tone.Travel d a t)
    (hv : Ray b.c b.q d I g v) (pg : Price b I a g G) (pv : Price b I a v V)
    (pf : ∀ y, ‖v a y‖ ≤ G) :
    Price b I a v (max (cap 705 * G) (ratio * V)) := by
  have pz : TipPrice b I a v (max G ((cap 720)⁻¹ * V)) := by
    intro t ht
    rw [h.prediction hd ha hv ht (tr t ht)]
    simpa only [max_self] using h.center_price hd ha ht (tr t ht)
      (hv.wrap.loop ha) hv.source hv.wrap pf pg pv
  have hn := pg.nonneg ha
  have hp := pv.nonneg ha
  intro t ht y
  have sub := h.ord.uIcc_subset ha ht
  have bound u (hu : u ∈ uIcc a t) : ‖b.c.drive b.q v u y + g u y‖ ≤
      max (cap 705 * G) (ratio * V) * b.T.cost a t := by
    unfold ratio
    trop [b.T.cost_comp hu, pg u (sub hu) y, hn, hp,
      h.motion_price hv.wrap pv pz ha ht hu y]
  apply (((Damping.of_fog hd).stable (tr t ht)).forced_bound ((hv.wrap.time y).mono sub)
    (fun u hu => (hv.deriv u (sub hu) y).mono sub) bound).trans
  unfold ratio
  trop [short_norm (h.short a ha t ht), pf y, hn, hp]
end Late

lemma Late.bound [Separated p]
    (h : Late b I) (hd : b.T.Fog d) (ha : a ∈ I) (tr : ∀ t ∈ I, Tone.Travel d a t)
    (hv : Ray b.c b.q d I g v) (pg : Price b I a g G)
    (pf : ∀ y, ‖v a y‖ ≤ G) (bdd : Bdd I v) :
    Price b I a v (cap 705 * G) := by
  obtain ⟨M, hM⟩ := bdd
  have test : AbsorptionTest (Price b I a v) :=
    .all fun t => .all fun _ => .all fun _ =>
      (AbsorptionTest.bound _).scaleRight (b.T.cost_pos a t).le
  exact test.absorb_max
    (mul_nonneg (Real.exp_pos _).le (pg.nonneg ha)) ratio_ok.2
    ⟨M, price_within hM⟩ (fun _ _ pv => h.improve hd ha tr hv pg pv pf)

variable [Separated p] {w : Span}

/-! ## Full trajectory estimates -/

def Season (w : Span) (I : Set 𝓡) := I ⊆ w.early ∨ I ⊆ w.late

namespace Valid
variable (h : Valid w b)
include h

lemma season_bound (seg : Season w (uIcc a t)) (hd : b.T.Fog d) (tr : Tone.Travel d a t)
    (hv : Ray b.c b.q d (uIcc a t) g v) (pg : Price b (uIcc a t) a g G)
    (pf : ∀ y, ‖v a y‖ ≤ G) (y) :
    ‖v t y‖ ≤ cap 811.68 * G * b.T.cost a t := by
  have hp := pg.nonneg left_mem_uIcc
  rcases seg with seg | seg
  · rw [mul_assoc]
    refine h.early_bound seg tr hd hv (fun u hu z => (pg u hu z).trans ?_)
      (fun z => (pf z).trans ?_) y
    · trop [hp, b.T.cost_comp hu]
    · trop [hp]
  · apply ((h.late ordConnected_uIcc seg).bound hd left_mem_uIcc
      (fun _ hx => (tr.split hx).1) hv pg pf (bdd_closed hv.wrap) t right_mem_uIcc y).trans
    trop [hp]

omit h [Params] [Separated p] in
private lemma split_season (sub : uIcc a t ⊆ w.I) :
    Season w (uIcc a t) ∨ w.gate ∈ uIcc a t ∧
    Season w (uIcc a w.gate) ∧ Season w (uIcc w.gate t) := by
  rcases lt_or_ge (max a t) w.gate with l | l
  · exact .inl (.inl fun _ hu => ⟨sub hu, hu.2.trans l.le⟩)
  rcases lt_or_ge w.gate (min a t) with r | r
  · exact .inl (.inr fun _ hu => ⟨sub hu, r.le.trans hu.1⟩)
  have mid : w.gate ∈ uIcc a t := ⟨r, l⟩
  have side {s} (hs : uIcc s w.gate ⊆ w.I) : Season w (uIcc s w.gate) := by
    rcases le_total s w.gate with l | l
    · exact .inl fun _ hu => ⟨hs hu, hu.2.trans_eq (max_eq_right l)⟩
    · exact .inr fun _ hu => ⟨hs hu, (min_eq_right l).symm.trans_le hu.1⟩
  refine .inr ⟨mid, side ((uIcc_subset_uIcc_left mid).trans sub), ?_⟩
  rw [uIcc_comm]
  apply side
  rw [uIcc_comm]
  exact (uIcc_subset_uIcc_right mid).trans sub

/-- A priori estimate, including reverse direction (if damping absent). -/
lemma bound (sub : uIcc a t ⊆ w.I) (hd : b.T.Fog d) (tr : Tone.Travel d a t)
    (hv : Ray b.c b.q d (uIcc a t) g v) (pg : Price b (uIcc a t) a g G)
    (pf : ∀ y, ‖v a y‖ ≤ G) (y) :
    ‖v t y‖ ≤ cap 811.69 * G * b.T.cost a t := by
  have hp := pg.nonneg left_mem_uIcc
  rcases split_season sub with seg | ⟨m, l, r⟩
  · exact (h.season_bound seg hd tr hv pg pf y).trans (by trop [hp])
  have il := uIcc_subset_uIcc_left m
  have ir := uIcc_subset_uIcc_right m
  have pl : Price b (uIcc a w.gate) a g G := fun _ hu => pg _ (il hu)
  have pr : Price b (uIcc w.gate t) w.gate g (cap 811.68 * G * b.T.cost a w.gate) := by
    intro u hu z
    apply (pg u (ir hu) z).trans
    trop [hp, b.T.cost_comp m, b.T.cost_comp hu, b.T.cost_comp (ir hu)]
  apply (h.season_bound r hd (tr.split m).2 (hv.mono ir) pr
    (h.season_bound l hd (tr.split m).1 (hv.mono il) pl pf) y).trans
  trop [hp, b.T.cost_comp m]

lemma plain_price (hc : Clear b) (ord : I.OrdConnected) (sub : I ⊆ w.I) (ha : a ∈ I)
    (hv : Ray b.c b.q 0 I g v) (pg : Within I g G) (pf : ∀ y, ‖v a y‖ ≤ G) :
    Price b I a v (cap 811.69 * G) := by
  intro t ht
  have seg := ord.uIcc_subset ha ht
  exact h.bound (seg.trans sub) hc.fog (.inr rfl) (hv.mono seg)
    (price_within (fun _ hu => pg _ (seg hu))) pf

lemma unique (hc : Clear b) (ord : I.OrdConnected) (sub : I ⊆ w.I) (ha : a ∈ I)
    {v' : Cloth 𝓒} (hv : Ray b.c b.q 0 I g v) (hv' : Ray b.c b.q 0 I g v')
    (he : v a = v' a) :
    EqOn v v' I := by
  intro t ht
  funext y
  have hb := h.plain_price hc ord sub ha (Ray.sub (h.line.mono sub ord) hv hv')
    (G := 0) (by simp [Within]) (by simp [he]) t ht y
  simpa [sub_eq_zero] using hb

end Valid

/-! ## Discounted and high-frequency stability -/

/-- Trade the growing center cost for a weight that grows fast enough. -/
lemma Valid.resilient {d : 𝓡 → 𝓡} (h : Valid w b) (k : Battery)
    {q : 𝓡} (hq : q ∈ Icc w.start w.stop)
    {δ s} (shade : Discount d δ s) (fog : b.T.Fog d)
    (shift : ‖b.q.ρ‖ ≤ cap 796.75)
    {W : 𝓡 → ℝ} (one : ∀ t, 1 ≤ W t) (mono : Monotone W)
    (adm : b.T.m = 1 → W = b.T.boost) :
    (k.rig w b.d b.s).Resilient q b.q W δ := by
  refine ⟨h.pitch, h.frequency, shift, one, mono, shade.ni_slice,
    fun _ _ hl => shade.discount hl, ?_⟩
  intro g v M hg hv pg he t ht y
  change t ∈ Icc w.start q at ht
  change ∀ s ∈ Icc w.start q, ∀ z,
      v s z = intervalIntegral w.start s (fun u => δ s u • (b.c.drive b.q v u z + g u z)) at he
  have sub : uIcc w.start t ⊆ Icc w.start q := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have into := sub.trans ((Icc_subset_Icc_right hq.2).trans
    (h.span.ord.out h.span.start h.span.stop))
  have ray := shade.ray ht.1 (h.line.mono into ordConnected_uIcc)
    (hg.mono sub) (hv.mono sub) (fun r hr => he _ (sub hr))
  have ad u (hu : u ≤ t) : W u * b.T.cost u t ≤ W t := by
    by_cases hm : b.T.m = 1
    · rw [adm hm, b.T.cost_le hu, mul_div_cancel₀ _ (b.T.boost_pos u).ne']
    rw [b.T.cost_eq_one hm, mul_one]
    exact mono hu
  have pos : 0 ≤ M :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (pg t ht 0))
      (zero_lt_one.trans_le (one t))
  have src : Price b (uIcc w.start t) w.start (tint (Discount.excess d s t) g)
      (M * W t / b.T.cost w.start t) := by
    intro u hu z
    have le : u ≤ t := ((uIcc_of_le ht.1) ▸ hu : u ∈ Icc w.start t).2
    rw [tint]
    trop [pg u (sub hu) z, b.T.cost_comp hu, one u, one t, ad u le, pos, shade.cost_excess le]
  have est := h.bound into fog (.inl ht.1) ray src (fun y => by
    rw [tint, he _ (sub left_mem_uIcc), intervalIntegral_same, smul_zero]
    trop [pos, one t]) y
  rw [tint, Discount.excess_self, one_smul] at est
  trop [est, pos, one t]

omit [Separated p] in
lemma discount_high {m} (hm : 2 ≤ m) (focus) :
    Discount (damp m focus) (fun t s => cexp (Λ * (bump m focus t - bump m focus s)))
      (fun t => Λ * bump m focus t) := by
  refine ⟨⟨ni_damp hm _, damp_nonneg _ _⟩, ?_, ?_, ?_⟩
  · have z a : NearlyInternal (fun t => ramp m a (u focus t)) :=
      NearlyInternalOn.min (.const _) (.max (.const _) (.sub (.const _)
        (.mul (.const _) (.sub .id (.const _)))))
    exact NearlyInternalOn.mul (.const _) (.mul (.const _) ((z _).add (z _)))
  · intro a b hab
    rw [← mul_sub, ← neg_nonneg, neg_add, neg_mul_eq_mul_neg, neg_sub, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (intervalIntegral_damp hm _ hab)
  · intro a b _; rw [mul_sub]

lemma armored (k : Battery) {d s} (hr : Run w d s) :
    (k.rig w d s).Armored := by
  intro q hq m W δ hs ρ hρ
  cases hs with
  | std n hn =>
    have low := valid_swift hr (nat_carrier hn)
      ((nat_cap n).trans (show _ ≤ ‖sp 1.4‖ by trop [])) hρ
    have shade : Discount 0 (fun _ _ => 1) 0 :=
      ⟨⟨NearlyInternalOn.const _, fun _ => le_rfl⟩, NearlyInternalOn.const _,
        by simp [Pi.zero_def], by simp⟩
    refine low.resilient k hq shade (.clear (nat_cap n)) hρ
      (fun _ => one_le_norm_rise ..) (monotone_norm_rise _) (fun hm => ?_)
    funext t; rw [Tone.boost, ite_eq_left hm]; rfl
  | high m hm hc =>
    have high := valid_swift hr (.inr hm)
      (by trop [norm_mono (zero_le_two.trans hm) hc]) hρ
    refine high.resilient k hq (discount_high hm (k.rig w d s).focus) (.high hm) hρ
      (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun hm1 => ?_)
    exact False.elim ((one_lt_two.trans_le hm).ne' hm1)

end PressureFeedback.ShearAmplifier.Cell.Amplification

end

end OAI.MathematicalPhysics.NavierStokes
