module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PinBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Returns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScaleVP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.ScaledExchange


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

section
noncomputable section

/-! ## Toll invertibility -/

-- Reciprocal of a positive integer toll acts centrally after rationalization.
-- Arch weight bounded and denominators locally bounded (the toll
-- itself is moderate).

namespace BSD.P4.Leg

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace ReciprocalProof

variable {I : Type} {b : Budget I} (z : Toll b)

def denom (i : I) : ℕ := (z.val i).toNat

def val (i : I) : ℚ := (denom z i : ℚ)⁻¹

variable {z} (h : ∀ i, 0 < z.val i)
include h

lemma denom_val (i : I) : (denom z i : ℤ) = z.val i :=
  Int.toNat_of_nonneg (h i).le

lemma denom_pos (i : I) : 0 < denom z i := by
  have : (0 : ℤ) < denom z i := by rw [denom_val h]; exact h _
  exact_mod_cast this

lemma mul_val (i : I) : (z.val i : ℚ) * val z i = 1 := by
  rw [val, ← denom_val h i, Int.cast_natCast]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (denom_pos h i).ne')

lemma localDenom {R : Type*} [Ring R] (S : Subring R) (f : ℚ →+* R) :
    LocalDenom S b (fun i => f (val z i)) := by
  obtain ⟨P, hP⟩ := (b.moderate z.scaled).bound
  intro t
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (P.eval t))
  refine ⟨m.factorial, m.factorial_pos, fun i hi => ?_⟩
  have le : (z.val i : ℝ) ≤ m :=
    (le_abs_self _).trans ((hP i).trans ((Real.exp_le_exp.mpr (P.mono (by
      rwa [abs_of_nonneg (zero_le_one.trans (b.one_le_u i))]))).trans hm.le))
  rw [← denom_val h i] at le
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (denom_pos h i) (show _ ≤ m by exact_mod_cast le)
  rw [hk, Nat.mul_comm, nsmul_eq_mul, Nat.cast_mul, mul_assoc,
    ← Int.cast_natCast (denom z i), denom_val h,
    ← map_intCast f, ← map_mul, mul_val h, map_one, mul_one]
  exact natCast_mem S _

open P3.Vol

lemma one (i : I) : ‖(val z i : ℝ)‖ ≤ 1 := by
  simp only [val, Rat.cast_inv, Rat.cast_natCast, norm_inv, Real.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (denom_pos h i))

lemma tame (R : Realization) :
    R.W.plotAQ.Tame b (fun i => algebraMap ℚ _ (val z i)) := by
  refine R.W.plotAQ_tame_iff.mpr ⟨?_, localDenom h _ _⟩
  have e : R.W.archAQ.comp (algebraMap ℚ _) =
      (algebraMap ℝ _).comp (algebraMap ℚ ℝ) :=
    Subsingleton.elim _ _
  simp only [← RingHom.comp_apply, e]
  simp only [RingHom.comp_apply, eq_ratCast]
  simp only [Algebra.algebraMap_eq_smul_one]
  exact ScaledWeight.smul_moderate ((archPlot R.W.arch).bit (fun _ => Or.inr rfl))
    ((Moderate.const _ 1).of_le' (fun i => by simpa using one h i))

section

variable {R : Type*} [Ring R] [Algebra ℚ R] {L : Plot R}
variable {S : I → Subring R} [∀ i, HoldsScalars ℚ (S i)]

omit h in
def pay (t : L.Tame b (fun i => algebraMap ℚ _ (val z i))) :
    CatCenter (VP L b S) where
  app X :=
    ⟨fun i => val z i • 𝟙 _,
     fun i => Proj.Hom.over_smul (X.over i).id _, by
       change VP.Good X X (fun i => val z i • 𝟙 _)
       intro p q hp hq
       have hf := X.compare hp hq
       refine ⟨hf.row, hf.col, ?_⟩
       refine ((t.comp Sigma.fst).mul hf.tame).congr fun i => ?_
       rw [present, present, Presentation.encode_smul, Matrix.smul_apply, Algebra.smul_def]⟩
  naturality := by
    intro X Y f
    refine VP.Hom.ext fun i => ?_
    simp

lemma unit (t : L.Tame b (fun i => algebraMap ℚ _ (val z i))) :
    IsUnit (z.center : CatCenter (VP L b S)) := by
  refine .of_mul_eq_one (pay t) ?_
  refine CatCenter.ext _ _ fun X => ?_
  rw [CatCenter.mul_app]
  refine VP.Hom.ext fun i => ?_
  change (z.val i • 𝟙 _) ≫ (val z i • 𝟙 _) = 𝟙 (X.raw i)
  rw [Preadditive.zsmul_comp, Category.id_comp,
    ← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_val h, one_smul]

end

end ReciprocalProof

variable {I : Type} {b : Budget I}

public lemma toll_vp {R R' : Type*} [Ring R] [Ring R'] {L : Plot R} {L' : Plot R'}
    {S : I → Subring R} {S' : I → Subring R'}
    (z : Toll b) (F : PlotHom L L') (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i) :
    z.center.Pairs z.center (F.vp hs) := by
  intro X
  refine VP.Hom.ext fun i => ?_
  simp

public lemma toll_unit (R : Realization) (z : Toll b) (h : ∀ i, 0 < z.val i)
    (s : I → Set ℝ) :
    IsUnit (z.center : CatCenter (VP R.W.plotAQ b (fun i => R.paletteAQ.live (s i)))) :=
  ReciprocalProof.unit h (ReciprocalProof.tame h R)

public lemma iso_rat {C : Context} (W : WX C) (z : Toll W.b) (h : ∀ i, 0 < z.val i)
    {T : Type*} [Preorder T]
    {X Y : Sh W.I T (Obj (W.vpG (.clear _)))} (f : X ⟶ Y) (hf : z.sh.Invertible f) :
    IsIso ((Sh.push (Obj.change ((Glass.rat C.R).pushVP W))).map f) := by
  apply -synthAssignedInstances CatCenter.Invertible.isIso (z := z.sh)
  · refine hf.map ?_
    exact (toll_vp z _ _).onObj.onSh
  · exact ((toll_unit C.R z h _).map CatCenter.onObj).map CatCenter.onSh

end BSD.P4.Leg

end
end

@[expose] public section
noncomputable section

/-! ## Single-prime steps -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Leg

namespace Fare

def arch {α : Type} {b : Log.Budget α} (a : Fare b) : Cut (Ctrl b.u Pole) :=
  (atlas (Ctrl b.u Pole)).cut false a.s

lemma arch_val {α : Type} {b : Log.Budget α} (a : Fare b) :
    a.arch.val = a.s.val • Ctrl.const b.u Pole.H := rfl

variable {C : Context} {W : WX C} (a : Fare W.b)

open LegTwist QSlot Log

/-- Any toll scale inverting the Tate step on the pin
also inverts the leg there. -/
lemma scaled (z : Toll W.b) (j : W.I) (P : Cut W.P)
    (h : ∀ w, W.Valid w →
      z.sh.Invertible (QSlot.map [pinCut j P] (a.step.rise j w).nat))
    {w} (hw : W.Valid w) :
    z.sh.Invertible
      (increase (QSlot (W.station.X w) [pinCut j P]) (legCut j a.leg)) := by
  obtain ⟨y, hy, ⟨e⟩⟩ := a.pad j hw
  rw [← cut]
  specialize h y hy
  rw [← Sat.nat_qslot] at h
  exact scaled_iso (QSlot.mapIso _ e)
    (scaled_crossing (z := z.center.onObj.onDiagram)
      ((a.step.inverted j hy).qslot _) h ((a.step.invertible j hy rfl).qslot _))

/-- Archimedean pin. Step invertible by comparison of Betti charts. -/
lemma arch_unpinned (k : Glass C.R) :
    W.Unpinned k a.leg a.arch := by
  apply Unpinned.push
  rw [Unpinned.iff_leg]
  intro w hw j
  exact (a.scaled 1 j a.arch (fun y hy => by
    rw [map_one, CatCenter.invertible_one]
    exact W.station.isIso_cutoff_right_arch _ _ _ _ a.s a.step.cd
      (a.step.src_ok j) (a.step.tgt_ok j) a.ok.poly hy) hw).isIso (by rw [map_one]; exact isUnit_one)

/-- Finite pin over a linearly controlled prime (log cost). -/
lemma repaid (p : PinPrime W.b.u) {w} (hw : W.Valid w) (j : W.I) :
    (a.ok.toll p).sh.Invertible
      (increase (QSlot (W.station.X w) [pinCut j (p.pole a.s)]) (legCut j a.leg)) :=
  a.scaled _ _ _ (fun y hy => by
    have h := (Station.Returns.repays_right (S := W.station) p _ j a.ok a.step.cd
      (a.step.src_ok j) (a.step.tgt_ok j) hy).inv
    rw [rate, pow_one] at h
    exact h) hw

/-- The toll is a unit rationally. -/
lemma prime_unpinned (p : PinPrime W.b.u) :
    W.Unpinned (.rat _) a.leg (p.pole a.s) := by
  rw [Unpinned.iff_leg]
  intro w hw j
  exact Crossing.via (Crossing.slot_iso W _ _ _).some.symm <|
    iso_rat W _ (a.ok.toll_pos p) _ (a.repaid p hw j)

def batch {α : Type} {b : Log.Budget α} (a : Fare b)
    (P : PinBatch b.u) : Cut (Ctrl b.u Pole) :=
  ⟨a.s.val • P.total, fun i x => mul_nonneg (a.s.prop i) (P.total_nonneg i x)⟩

end Fare

variable {C : Context} (W : WX C)

lemma single_arch (k : Glass C.R) (l : Cut W.L) (p : Cut W.P)
    (hp : ∀ i x, Pole.H x = 0 → p.val i x = 0) (h : Priced p.val l.val) :
    W.Unpinned k l p := by
  refine Unpinned.by_fare h (fun a b => (a.arch_unpinned k).shrink ?_)
  intro i x
  rw [Fare.arch_val]
  change p.val i x ≤ a.s.val i * Pole.H x
  have : Pole.H x = 1 ∨ Pole.H x = 0 := by
    rw [Pole.H, Pole.atBase_apply]; split <;> simp
  rcases this with e|e
  · simpa [e] using b i x
  · rw [hp i x e, e, mul_zero]

lemma mixed (batch : ∀ a : Fare W.b, ∀ P : PinBatch W.b.u,
      W.Unpinned (.rat _) a.leg (a.batch P))
    (l : Cut W.L) (p : Cut W.P)
    (hp : ∀ i, (p.val i).IsPin) (h : Priced p.val l.val) :
    W.Unpinned (.rat _) l p := by
  refine Unpinned.by_fare h (fun a b => ?_)
  obtain ⟨P, e⟩ := exists_pin_batch_cover p.val hp a.s.val a.s.prop b
  refine ((a.arch_unpinned _).add_pin (batch a P)).shrink ?_
  rw [← Fare.arch_val] at e
  exact e

end BSD.P4.WX

/-! ## Applying batch lemma -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory SharedCat Leg P2 QSlot LegTwist

variable {C : Context} {W V : WX C}
namespace BatchSlot

variable (P : BatchSlot W) {g : Glass C.R}

/-- If paid, leg multiplication is invertible: on representatives at
high twists (`iso`) and thus on the entire slot. -/
lemma leg_iso (paid : P.Paid g) :
    IsIso (increase (P.body g) P.leg) := by
  have h := (P.blank g).pm.toIsSheaf
  have ht (t : W.T) : W.rays.IsSheaf (Sat.translateBack t ⋙ P.body g) := by
    rw [show Sat.translateBack t = (TMap.translate (-t)).functor from
      CategoryTheory.Functor.ext (fun _ => sub_eq_add_neg _ _) (fun _ _ _ => Subsingleton.elim ..)]
    exact h.translate _
  apply (ht _).isIso_of_high h
  have r := (P.blank g).pm.repr_high
  filter_upwards [r, (W.rays.high_shift (-P.leg.val)).eventually r] with d hy hx
  rw [← sub_eq_add_neg] at hx
  obtain ⟨_, ⟨s⟩⟩ := hy
  obtain ⟨_, ⟨u⟩⟩ := hx
  have e := sub_le_self d P.leg.prop
  let f := (Γ (P.body g)).map (homOfLE e)
  let u := RepBy.mk u.symm; let s := RepBy.mk s.symm
  have : IsIso (RepBy.send u s f) := P.iso u s e rfl paid
  change IsIso f
  rw [← RepBy.back_send u s f]
  infer_instance

lemma singleton_pole (j : ∀ x, P.β x) :
    ∃ p : PinPrime W.b.u, P.pole (fun x => {j x}) = p.pole P.a.s := by
  refine ⟨⟨fun x => P.batch.prime x (j x), ?_⟩, ?_⟩
  · refine P.batch.exp_upper.of_le' (fun x => ?_)
    rw [abs_of_nonneg (by positivity)]; exact P.batch.prime_le x _
  · apply Subtype.ext
    ext x y
    rw [P.pole_val, PinBatch.mask, Finset.sum_singleton]
    rfl

lemma paid : P.Paid (.rat _) := by
  obtain ⟨p, e⟩ := P.total.singleton_pole (fun i => i.2)
  unfold Paid; change P.total.pole P.dot = _ at e
  rw [e]
  exact P.total.a.prime_unpinned p

end BatchSlot

lemma Fare.batch_unpinned (a : Fare W.b) (p : PinBatch W.b.u) :
    W.Unpinned (.rat _) a.leg (a.batch p) := by
  refine Unpinned.iff_leg.mpr ?_
  intro w hw i
  let P : BatchSlot W := ⟨a, p, w, hw, i⟩
  exact P.leg_iso P.paid

end BSD.P4.WX

/-! ## Denominator for the pin increase -/

namespace BSD.P4.WX.Fare

open _root_.CategoryTheory CategoryTheory SharedCat Leg P2 QSlot LegTwist _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}

/-- Scale from repaying the Tate step also works in the opposite
role (pin increase on leg slot), multiplying for multiplicities. -/
lemma pin_scale (a : Fare W.b) (p : PinPrime W.b.u)
    (hw : W.Valid w) (i : W.I) (m : ℕ) :
    (a.ok.toll p ^ m).sh.Invertible
      (increase (QSlot (W.XG (.clear _) w) [legCut i (m • a.leg)])
        (pinCut i (p.pole a.s))) := by
  apply scaled_exchange (W.reg_pin _ hw i _)
  have e : legCut i (m • a.leg) = m • (legCut i a.leg : Cut W.T) :=
    Subtype.ext (map_nsmul _ _ _)
  rw [map_pow, e]
  let z := a.ok.toll p
  change ((z.center.onObj.onDiagram.onDiagram)^m).Invertible _
  rw [← map_pow]
  exact scaled_nsmul (a.repaid p hw i) m

lemma pin_const (hb : W.b.Light) (hw : W.Valid w) (i : W.I)
    {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s)
    {A : Cut W.L} (hA : ∀ j, A.val j = m • Leg.band a b)
    {P : Cut W.P}
    (hP : ∀ j, P.val j = s • Pole.atBase (.finite (ratPlace p))) :
    CatCenter.Invertible ((p.val ^ repay p a b s) ^ m : ℕ)
      (increase (QSlot (W.XG (.clear _) w) [legCut i A]) (pinCut i P)) := by
  let t : Fare W.b :=
    ⟨fun _ => a, fun _ => b, ⟨Ctrl.const _ s, fun _ => hs⟩,
      ⟨hb, Lin.const .., Lin.const .., Poly.const W.b.u (s / Real.exp (min a b))⟩, fun _ => hab⟩
  let q := PinPrime.const W.b.u p
  have e : A = m • t.leg :=
    Subtype.ext (ClosedLeg.val_injective (funext hA))
  have f : P = q.pole t.s :=
    Subtype.ext (Ctrl.ext (funext hP))
  have g : t.ok.toll q ^ m = ↑((p.val ^ repay p a b s) ^ m : ℕ) :=
    Subtype.ext (funext fun j => by
      change _ = (((p.val ^ repay p a b s) ^ m : ℕ) : ℤ)
      rw [Nat.cast_pow, Nat.cast_pow]
      rfl)
  rw [e, f]
  have h := t.pin_scale q hw i m
  rwa [g, map_natCast] at h

end BSD.P4.WX.Fare

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
