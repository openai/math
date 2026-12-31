module

public import OAI.NumberTheory.Langlands.BlochKato.World.View
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Period
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ActualAlignment

/-!
# Tangent apertures via reflected short windows

Two rules suffice for passing from primal RF to a tangent:
* one-sided specialization inequality at a chosen evaluation;
* intersection compatibility whenever exact on short windows.

Slabs give whole-period access at every prime. Retained primes
also see the sigma algebra (joining panels) and the shift by Frobenius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

open Spines
variable {U : Space}

/-- Interface relating the reflected tangent to short-window tests
at a primal evaluation. -/
structure Mirror (p : Nat.Primes) (e : B.P.Eval p)
    (c : Glint W.mega.space U) : Prop where
  le (P : Pack) {x y} {δ : ℝ} (pos : 0 < δ)
    (gap : ∀ a b, a ≤ b → b - a ≤ δ →
      e.gap (W.spot p P a b x) (W.spot p P a b y) = 0) :
    c.cut (W.printRF P y) ≤ c.cut (W.printRF P x)
  sup (P : Pack) {x y z} (lx : z ≤ x) (ly : z ≤ y)
    (eq : ∀ a b, W.spot p P a b z = W.spot p P a b x ⊓ W.spot p P a b y) :
    c.cut (W.printRF P z) = c.cut (W.printRF P x) ⊔ c.cut (W.printRF P y)

namespace Mirror
open _root_.MeasureTheory TimeGroup

variable {W} {p : Nat.Primes} {e : B.P.Eval p}
    (c : Glint W.mega.space U)

def dot (P : Pack) (f : Profile (C.G k)) : Cut U :=
  c.cut (Spines.light W.stage.slots 0 P f)

lemma rk_dot (P : Pack) (f) :
    (dot c P f).rk = min P.size f.mass := by
  have md : W.stage.slots.MDS := W.stage.mds
  rw [dot,Obs.rk_cut,c.one,one_mul,light,md.rk_atPack]
  simp

lemma dot_mono (P : Pack) : Monotone (dot c P) := by
  have md : W.stage.slots.MDS := W.stage.mds
  intro f g le
  exact c.cut_mono ((md.atPack_interp P).mono (Finsupp.single_le_single.mpr le))

lemma dot_eq (P) {f g} (le : f ≤ g) (eq : f.mass = g.mass) :
    dot c P f = dot c P g :=
  Cut.eq_of_le_of_rk_ge (dot_mono c P le) (by rw [rk_dot,rk_dot,eq])

lemma dot_ae (P) {f g : Profile (C.G k)} (e : f =ᵐ[kappa _] g) :
    dot c P f = dot c P g :=
  have sz : (f ⊓ g).mass = g.mass :=
    by
      apply integral_congr_ae
      filter_upwards [e] with z eq
      rw [Profile.inf_apply,eq,inf_idem]
  (dot_eq c P inf_le_left (sz.trans (integral_congr_ae e.symm))).symm.trans
    (dot_eq c P inf_le_right sz)

section
variable {c} [LengthComplete B.R.G] (h : W.Aligned) (m : W.Mirror p e c)
include h m

lemma solid (P : Pack) {d} (hd : 0 ≤ d) (hw : d ≤ P.size) :
    dot c P (stripe (C.G k) p d) = c.cut (W.radix p P d) := by
  have l := logPrime_pos p
  rw [stripe,dot_ae c P (Panel.paint_const_ae _)]
  let X (t : ℝ) := dot c P (Profile.slab 0 (logPrime p) (t / logPrime p))
  let Y := c.cut (W.radix p P d)
  have rX (t) (ht : 0 ≤ t) (ht' : t ≤ d) : (X t).rk = t := by
    rw [rk_dot,Profile.mass_slab,sub_zero,max_eq_left l.le,max_eq_left (div_nonneg ht l.le),
      mul_div_cancel₀ _ l.ne',min_eq_right (ht'.trans hw)]
  have rY : Y.rk = d := by
    rw [Obs.rk_cut,c.one,one_mul,h.rk_radix _ _ hd hw]
  have ge : d ≤ (X d ⊓ Y).rk := by
    by_contra! lt
    obtain ⟨t,loc,tiny⟩ := exists_between lt
    have ht := lt_of_le_of_lt (Cut.rk_nonneg _) loc
    have sm : X t ≤ X d :=
      dot_mono c P (slab_mono le_rfl le_rfl
        (div_le_div_of_nonneg_right tiny.le l.le) (div_nonneg ht.le l.le))
    have ap : X t ≤ Y := by
      unfold X Y; rw [dot,h.light,radix]
      refine m.le P (sub_pos.mpr tiny) fun a b hab depth => ?_
      have cancel := div_mul_cancel₀ t l.ne'
      rw [Arith.Place.Eval.gap,inf_of_le_left (h.slab p P l.le (by simp)
        (div_pos ht l) le_rfl (cancel.trans_le tiny.le) hw hab (by simpa only
          [cancel,Real.exp_zero,mul_one] using depth)),sub_self]
    exact loc.not_ge ((rX t ht.le tiny.le).ge.trans (Cut.rk_mono (le_inf sm ap)))
  exact (Cut.eq_of_le_of_rk_ge inf_le_left ((rX _ hd le_rfl).le.trans ge)).symm.trans
    (Cut.eq_of_le_of_rk_ge inf_le_right (rY.le.trans ge))

end

section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

omit [Group G] [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
lemma wall (f : Panel G p) : ∃ d, 0 ≤ d ∧ f ≤ Mask.const d := by
  obtain ⟨d,h,t⟩ := Mask.bounded f
  exact ⟨d,h,Mask.le_def.mpr fun z => (le_abs_self _).trans (t z)⟩

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] in
lemma paint_sup (x y : Panel G p) :
    Panel.paint (x ⊔ y) = Panel.paint x ⊔ Panel.paint y := by
  ext z
  by_cases a : z ∈ phaseSet G p
  · simp only [Profile.sup_apply]
    let q : Phase G p := ⟨z,a⟩
    rw [Panel.paint_coe _ q,Panel.paint_coe _ q,Panel.paint_coe _ q,Mask.sup_apply,
      sup_sup_sup_comm,sup_idem]
  · rw [Profile.sup_apply,Panel.paint_off _ a,Panel.paint_off _ a,Panel.paint_off _ a,sup_idem]

lemma mass_clip {f : Panel G p} {d} (l : f ≤ Mask.const d) :
    (Panel.paint f ⊓ Profile.slab 0 (logPrime p) d).mass = (Panel.paint f).mass := by
  apply integral_congr_ae
  filter_upwards [Panel.paint_const_ae (G := G) (p := p) d] with z e
  rw [Profile.inf_apply,← e,inf_of_le_left (Panel.paint_mono l z)]

end

lemma dot_clip (P : Pack) {f : Panel (C.G k) p} {d} (l : f ≤ Mask.const d) :
    dot c P (Panel.paint f ⊓ Profile.slab 0 (logPrime p) d) = dot c P (Panel.paint f) :=
  dot_eq c P inf_le_left (mass_clip l)

lemma dot_clip_right (P : Pack) {f : Panel (C.G k) p} {d} (l : f ≤ Mask.const d) (z) :
    dot c P ((Panel.paint f ⊓ Profile.slab 0 (logPrime p) d).right z) =
      dot c P ((Panel.paint f).right z) :=
  dot_eq c P (Profile.right_mono _ inf_le_left) (by rw [Profile.mass_right,Profile.mass_right,mass_clip l])

private lemma valid (h : W.Aligned) (hp : p ∈ C.good) :
    W.P.label.ValidAt p (W.P.motion.h p) where
  tape := h.tape
  label := h.projector.phase.label
  mem := h.uses p
  localAt := h.projector.phase.localAt (h.projector.retained hp)

variable {c} [LengthComplete B.R.G] (h : W.Aligned) (m : W.Mirror p e c)
include h m

lemma join (hp : p ∈ C.good) (P : Pack) {d} (hd : 0 ≤ d) (hw : d * logPrime p ≤ P.size)
    {f g} (l : f ⊔ g ≤ Profile.slab 0 (logPrime p) d) :
    dot c P (f ⊔ g) = dot c P f ⊔ dot c P g := by
  have v := valid h hp
  simp only [dot,h.light]
  have k := v.label.kernel_laws v.tape P.size_pos.le
  exact m.sup P (k.anti le_sup_left) (k.anti le_sup_right) (v.sp_sup_slab (by simp) hd hw l)

lemma union (hp : p ∈ C.good) (x y : Panel (C.G k) p) (M : ℝ) :
    ∃ P, M < Pack.size P ∧
      dot c P (Panel.paint (x ⊔ y)) = dot c P (Panel.paint x) ⊔ dot c P (Panel.paint y) := by
  obtain ⟨d,dd,l⟩ := wall (x ⊔ y)
  obtain ⟨P,_,w,_⟩ := wide_pair (max M (d * logPrime p))
  obtain ⟨hw,hw'⟩ := max_lt_iff.mp w
  refine ⟨P,hw,?_⟩
  rw [← dot_clip c P l, ← dot_clip c P (le_sup_left.trans l),
    ← dot_clip c P (le_sup_right.trans l),paint_sup,inf_sup_right]
  exact m.join h hp P dd hw'.le (sup_le inf_le_right inf_le_right)

variable [Arith.EvalRank]

lemma through (hp : p ∈ C.good) (P : Pack) {d} (hd : 0 ≤ d) (hw : d * logPrime p ≤ P.size)
    {f} (l : f ≤ Profile.slab 0 (logPrime p) d) (n : ℤ) {τ : ℝ} (tiny : 0 < τ) :
    dot c P f ≤ dot c P
      ((f + Profile.slab 0 (logPrime p) τ).right (phaseStep p (W.P.motion.h p e) ^ n)) := by
  let t := phaseStep p (W.P.motion.h p e) ^ n
  let g := (f + Profile.slab 0 (logPrime p) τ).right t
  have v := valid h hp
  have lpos := logPrime_pos p
  let D := min (Real.exp t.1.toAdd) (Real.exp 0)
  simp only [dot,h.light]
  refine m.le P (δ := τ * (logPrime p * D)) (by unfold D; positivity)
    fun a b _ dep => ?_
  change e.gap (W.P.label.spKernel p P.size a b g)
    (W.P.label.spKernel p P.size a b f) = _
  rw [v.sp_slab (by simp) hd hw l]
  apply v.sp_actual_aligned e P.size_pos.le (-n)
  rw [zpow_neg]
  change _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Aligned p t⁻¹ (b - a) g f
  intro z hz
  have loc := ((le_slab hd).mp l _ hz).1
  have gap : g z - f (z * t⁻¹) = τ := by
    rw [Profile.right_apply,Profile.add_apply,
      Profile.bar_mem _ _ ⟨loc,Set.mem_univ _⟩,max_eq_left tiny.le,add_sub_cancel_left]
  have dt : t.1.toAdd ≤ z.1.toAdd := sub_nonneg.mp (by simpa [sub_eq_add_neg] using loc.1.le)
  rw [gap,aperture]
  exact dep.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (min_le_min (Real.exp_le_exp.mpr dt) (Real.exp_le_exp.mpr loc.1.le)) lpos.le) tiny.le)

lemma move (hp : p ∈ C.good) (P : Pack) {d} (hd : 0 ≤ d) (hw : d * logPrime p ≤ P.size)
    {f} (l : f ≤ Profile.slab 0 (logPrime p) d) (n : ℤ) :
    dot c P (f.right (phaseStep p (W.P.motion.h p e) ^ n)) = dot c P f := by
  let X := dot c P (f.right (phaseStep p (W.P.motion.h p e) ^ n))
  let Y := dot c P f
  have pos := logPrime_pos p
  have eq : X.rk = Y.rk := by simp [X,Y,rk_dot]
  have bound : (X ⊔ Y).rk ≤ Y.rk := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have tiny := div_pos hε pos
    refine (Cut.rk_mono (sup_le ?_ (m.through h hp P hd hw l n tiny))).trans ?_
    · exact dot_mono c P (Profile.right_mono _ (le_add_of_nonneg_right (Profile.nonneg _)))
    rw [rk_dot, rk_dot,Profile.mass_right,Profile.mass_add,Profile.mass_slab,sub_zero,
      max_eq_left pos.le,max_eq_left tiny.le,mul_div_cancel₀ _ pos.ne',← min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right hε.le) le_rfl
  exact (Cut.eq_of_le_of_rk_ge le_sup_left (bound.trans eq.ge)).trans
    (Cut.eq_of_le_of_rk_ge le_sup_right bound).symm

theorem aperture {T : Surface (C.G k)} (good : T.good = C.good)
    (chosen : p ∈ C.good → W.P.motion.h p e = T.phi p) :
    Aperture W.stage.slots 0 T p (W.radix p) c where
  solid P := m.solid h P
  union hp := m.union h (good ▸ hp)
  shift hp x n M := by
    have hp' : p ∈ C.good := good ▸ hp
    obtain ⟨d,dd,l⟩ := wall x
    obtain ⟨P,_,w,_⟩ := wide_pair (max M (d * logPrime p))
    obtain ⟨hw,hw'⟩ := max_lt_iff.mp w
    refine ⟨P,hw,?_⟩
    rw [← chosen hp',← dot,← dot,← dot_clip_right c P l,← dot_clip c P l]
    exact m.move h hp' P dd hw'.le inf_le_right n

end Mirror
end OAI.NumberTheory.Langlands.BlochKato.World
