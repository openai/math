module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.SheafCodes.Base
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.SheafCodes.Tube
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.SheafCodes.Marker

/-!
# The global corner signal of an array of sections
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation

open Coding Carrier

variable {k : Type} [Field k] {d : ℕ}
  (L : Dilation k d) (q : Setup d)

/-- Recover the original horizontal coordinate. -/
abbrev oldX := (L.proj q).rawMap L.δ * L.F.carrierX q.m

lemma reg_oldX : (L.F.HD q.m).Reg (L.oldX q) := by
  have e := (L.reg_δ.pull (L.proj q)).mul (L.F.reg_x.pull (L.F.ι q.m))
  have r : (L.proj q).lineMap L.Δ * (L.F.ι q.m).lineMap L.F.Hx = L.F.HD q.m := by
    rw [proj, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply, ← map_mul,
      ← L.ratio, div_mul_cancel]
  exact r ▸ e

variable {L} {P : Panel k d} {R : P.Path} {j : ℕ}

lemma Eval.oldX (E : L.Eval R) (q : Setup d) :
    (E.travelMap q j).rawMap (L.oldX q) = (R.jetF j).carrierX q.m := by
  rw [Dilation.oldX, map_mul, BFlag.map_carrierX, ← RingHom.comp_apply,
    ← Scheme.Hom.comp_rawMap, proj, BFlag.mapD_ι_assoc, Scheme.Hom.comp_rawMap,
    RingHom.comp_apply, Scheme.Hom.comp_rawMap, RingHom.comp_apply, E.δ,
    map_one, one_mul]

variable (L) {M : (L.F.D q.m).Mod} {ξ : L.B.Line}

def weight (b : BFlag.Mark d) (a r : ℕ) :=
  L.F.marker q b * ((L.oldX q)^a * (L.F.axisD b.1 q.m)^r)

def signalRaw (b : BFlag.Mark d)
    (s : Fin q.m → Fin q.B → L.source q ξ M) (x : L.F.D q.m) : M x :=
  ∑ a, ∑ r, L.weight q b a.val r.val x • s a r x ()

variable {L}

lemma Eval.raw (E : L.Eval R) (hj : 0 < j) (i : Coding.Site d)
    (s : Fin q.m → Fin q.B → L.source q ξ M) :
    Relation q (E.sliceCode q M hj) i (fun a r => E.deliver q M hj ξ (s a r)) ↔
    OnIntersection ((L.proj q).rawMap (E.t ^ j))
      (L.F.axisD (siteMark i).1 q.m ^ q.B) (L.signalRaw q (siteMark i) s) := by
  let b := siteMark i
  let v (y : (R.jetF j).D q.m) : E.slice q M j y :=
    ∑ a, ∑ r,
      ((R.jetF j).carrierX q.m y ^ a.val *
        (R.jetF j).axisD b.1 q.m y ^ r.val) •
        M.unit (E.travelMap q j) y (s a r (E.travelMap q j y) ())
  rw [intersection_cut (E.travelCut q j)]
  refine ((R.node q hj).relation q i _).trans ((R.mark_detect q hj b v).trans ?_)
  have e (y : (R.jetF j).D q.m) :
      M.unit (E.travelMap q j) y (L.signalRaw q (siteMark i) s (E.travelMap q j y)) =
        (R.jetF j).marker q b y • v y := by
    simp only [signalRaw, map_sum, v, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun r _ => ?_))
    erw [LinearMap.map_smulₛₗ]
    rw [← mul_smul]
    have g : (E.travelMap q j).rawMap (L.weight q b a.val r.val) =
        (R.jetF j).marker q b * ((R.jetF j).carrierX q.m ^ a.val *
          (R.jetF j).axisD b.1 q.m ^ r.val) := by
      rw [weight, map_mul, BFlag.map_marker, map_mul, map_pow, map_pow, E.oldX, BFlag.mapD_axisD]
    exact congrArg (· • _) (congrFun g y)
  rw [map_pow, BFlag.mapD_axisD]
  simp only [e]
  rfl

variable (L)

abbrev projK (c : BFlag.Side) := L.F.κι c q.m q.B ≫ L.proj q

lemma kalign (c : BFlag.Side) :
    (L.F.κι c q.m q.B).lineMap (L.F.HD q.m) = 1 := by
  rw [BFlag.HD, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap]
  exact L.F.inc_H

lemma kmoving (c : BFlag.Side) :
    (L.F.κι c q.m q.B).lineMap (L.moving q ξ) = (L.projK q c).lineMap ξ := by
  rw [moving, map_mul, map_pow, kalign, one_pow, one_mul, projK,
    ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap]

def toll := L.Δ ^ (q.m + q.B)

lemma reg_weight (b : BFlag.Mark d) (a r : ℕ) :
    ((L.projK q b.1).lineMap (L.toll q)).Reg
      ((L.F.κι b.1 q.m q.B).rawMap (L.weight q b a r)) := by
  let i := L.F.κι b.1 q.m q.B
  have em : ((L.projK q b.1).lineMap (L.toll q)).Reg (i.rawMap (L.F.marker q b)) := by
    rw [toll, map_pow, BFlag.marker, map_pow, ← RingHom.comp_apply,
      ← Scheme.Hom.comp_rawMap, projK, proj, ← Category.assoc, Scheme.Hom.comp_lineMap,
      MonoidHom.comp_apply, ← L.ratio]
    exact (L.F.inc_reg_mark _ _).pow _
  have e := em.mul ((((L.reg_oldX q).pow a).mul ((L.F.reg_axisD b.1 q.m).pow r)).pull i)
  rw [map_mul, map_pow, map_pow, kalign, one_pow, one_pow, one_mul, mul_one] at e
  rw [weight, map_mul]
  exact e

variable (M ξ) in
abbrev signalMod (c : BFlag.Side) :=
  (M.pb (L.F.κι c q.m q.B)).twist ((L.projK q c).lineMap (L.toll q * ξ))

lemma signal_exists (b : BFlag.Mark d)
    (s : Fin q.m → Fin q.B → L.source q ξ M) :
    ∃ t : (L.signalMod q M ξ b.1).Sections,
      ∀ y, t y () = M.unit (L.F.κι b.1 q.m q.B) y (L.signalRaw q b s _) := by
  let i := L.F.κι b.1 q.m q.B
  let N := (M.pb i).twist ((L.projK q b.1).lineMap ξ)
  let g := (twistMap (M.unit i) (L.kmoving (ξ := ξ) q b.1)).sections
  let H : (N.twist ((L.projK q b.1).lineMap (L.toll q))).Equiv (L.signalMod q M ξ b.1) :=
    (ModSh.twistTwist ..).trans (ModSh.twistCongr _ (map_mul ..).symm)
  let piece (a : Fin q.m) (r : Fin q.B) := H.toHom.sections
    ((N.smulMap _ (L.reg_weight q b a r)).sections (g (s a r)))
  refine ⟨∑ a, ∑ r, piece a r, fun y => ?_⟩

  rw [← ModSh.eval_apply]
  simp only [map_sum, signalRaw]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun r _ => ?_))
  exact ((M.unit i y).map_smulₛₗ _ _).symm

variable {L}

/-- A global corner signal: testing a code relation at any path jet
is exactly testing vanishing of the signal over that base jet. -/
lemma signal (i : Coding.Site d) (s : Fin q.m → Fin q.B → L.source q ξ M) :
    ∃ t : (L.signalMod q M ξ (siteMark i).1).Sections,
      ∀ {P : Panel k d} {R : P.Path} (E : L.Eval R) {j} (hj : 0 < j),
        (Relation q (E.sliceCode q M hj) i (fun a r => E.deliver q M hj ξ (s a r)) ↔
          ∀ y, ∃ w, t y () = (L.projK q (siteMark i).1).rawMap (E.t ^ j) y • w) := by
  obtain ⟨t,e⟩ := L.signal_exists q (siteMark i) s
  refine ⟨t, fun E _ hj => ?_⟩
  rw [Eval.raw, intersection_symm, intersection_cut (L.F.hypK ..), projK,
    ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap]
  simp only [e]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation
