module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra

/-!
# Some linear space properties on the sphere

Reflecting proof; cf. ADS, synthesis, in particular the moment prescriptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Filter

variable [Zoom]

namespace KS2.Axial

variable {E : Type} {f g : KS2 → E}

theorem const (x : E) : Axial (fun _ => x) := fun _ _ => rfl

theorem zero [Zero E] : Axial (0 : KS2 → E) := const 0

theorem add [Add E] (hf : Axial f) (hg : Axial g) : Axial (f + g) := by
  intro _ _
  rw [Pi.add_apply, Pi.add_apply, hf, hg]

theorem neg [Neg E] (hf : Axial f) : Axial (-f) := by
  intro _ _
  rw [Pi.neg_apply, Pi.neg_apply, hf]

theorem sub [Sub E] (hf : Axial f) (hg : Axial g) : Axial (f - g) := by
  intro _ _
  rw [Pi.sub_apply, Pi.sub_apply, hf, hg]

theorem smul {R : Type} [SMul R E] (hf : Axial f) (a : R) : Axial (a • f) := by
  intro _ _
  rw [Pi.smul_apply, Pi.smul_apply, hf]

theorem limit [Prices E] [AddCommGroup E] [PriceGroup E] {s} (hs : Convs s f)
    (h : ∀ᶠ n in atTop, Axial (s n)) : Axial f := by
  intro θ x
  refine eq_of_price fun p => ?_
  obtain ⟨n, hp, hn⟩ := ((hs p).and h).exists
  refine (hp _).sub_symm.sub_trans ?_
  rw [hn]
  exact hp _

end KS2.Axial

namespace Wave

variable {r : ℝ} {f g : KS2 → K}

namespace EvenZ

theorem lifts (hf : EvenZ r f) : Lifts f :=
  hf.reg.lifts.mono (subset_kThick ..)

theorem const (x : K) : EvenZ r (fun _ => x) := ⟨fun _ => rfl, .const _⟩

theorem zero : EvenZ r 0 := const 0

theorem add (hf : EvenZ r f) (hg : EvenZ r g) : EvenZ r (f + g) :=
  ⟨fun x => congrArg₂ (· + ·) (hf.even x) (hg.even x), hf.reg.add hg.reg⟩

theorem neg (hf : EvenZ r f) : EvenZ r (-f) :=
  ⟨fun x => congrArg Neg.neg (hf.even x), hf.reg.neg⟩

theorem sub (hf : EvenZ r f) (hg : EvenZ r g) : EvenZ r (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem smul (hf : EvenZ r f) (a : K) : EvenZ r (a • f) :=
  ⟨fun x => congrArg (a • ·) (hf.even x), .smul (.const _) hf.reg⟩

theorem limit {s} (hs : Convs s f) (h : ∀ᶠ n in atTop, EvenZ r (s n)) : EvenZ r f := by
  constructor
  · intro x
    refine eq_of_price fun p => ?_
    obtain ⟨n, hp, hn⟩ := ((hs p).and h).exists
    refine (hp _).sub_symm.sub_trans ?_
    rw [hn.even]
    exact hp _
  · refine .limit fun p => ?_
    obtain ⟨n, hp, hn⟩ := ((hs p).and h).exists
    exact ⟨s n, hn.reg, fun _ _ => hp _⟩

end EvenZ

namespace EvenZ0

theorem zero : EvenZ0 r 0 :=
  ⟨.zero, integralZ_zero _⟩

theorem add (hf : EvenZ0 r f) (hg : EvenZ0 r g) : EvenZ0 r (f + g) :=
  ⟨hf.toEvenZ.add hg.toEvenZ,
    (integralZ_add ..).trans (by rw [hf.mean_zero, hg.mean_zero, add_zero])⟩

theorem neg (hf : EvenZ0 r f) : EvenZ0 r (-f) :=
  ⟨hf.toEvenZ.neg, (integralZ_neg ..).trans (by rw [hf.mean_zero, neg_zero])⟩

theorem sub (hf : EvenZ0 r f) (hg : EvenZ0 r g) : EvenZ0 r (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem smul (hf : EvenZ0 r f) (a : K) : EvenZ0 r (a • f) :=
  ⟨hf.toEvenZ.smul a, (integralZ_smul ..).trans (by rw [hf.mean_zero, smul_zero])⟩

theorem limit [GenericTheory] [kProb2.Finite] {s}
    (hs : Convs s f) (h : ∀ᶠ n in atTop, EvenZ0 r (s n)) : EvenZ0 r f := by
  have hf := EvenZ.limit hs (h.mono fun _ hx => hx.toEvenZ)
  obtain ⟨q, hq⟩ := exists_price kProb2.mass
  refine ⟨hf, eq_of_price fun p => ?_⟩
  obtain ⟨n, hp, hn⟩ := ((hs (p-q)).and h).exists
  rw [← hn.mean_zero, ← integralZ_sub]
  have hi := price_integralZ_finite (q := p-q) hq (hf.sub hn.toEvenZ).lifts
  rw [add_sub_cancel] at hi
  exact hi (fun x _ => (hp x).sub_symm)

end EvenZ0

namespace MomentVec

variable {m n : MomentVec}

theorem OK.zero : OK r 0 :=
  ⟨fun _ _ => rfl, fun _ => .zero, .const _⟩

theorem OK.add (hm : OK r m) (hn : OK r n) : OK r (m + n) where
  supp k hk := by rw [Pi.add_apply, hm.supp k hk, hn.supp k hk, add_zero]
  evenZ k := (hm.evenZ k).add (hn.evenZ k)
  lifts := hm.lifts.add hn.lifts

theorem OK.neg (hm : OK r m) : OK r (-m) where
  supp k hk := by rw [Pi.neg_apply, hm.supp k hk, neg_zero]
  evenZ k := (hm.evenZ k).neg
  lifts := hm.lifts.neg

theorem OK.sub (hm : OK r m) (hn : OK r n) : OK r (m - n) := by
  rw [sub_eq_add_neg]
  exact hm.add hn.neg

theorem OK.smul (hm : OK r m) (a : K) : OK r (a • m) where
  supp k hk := by rw [Pi.smul_apply, hm.supp k hk, smul_zero]
  evenZ k := (hm.evenZ k).smul a
  lifts := .smul (.const a) hm.lifts

private theorem limit_apply {s} (hs : Convs s m) (k : K) :
    Convs (fun j => s j k) (m k) :=
  fun p => (hs p).mono fun _ hx => hx k

theorem OK.limit [GenericTheory] [kProb2.Finite] {s}
    (hs : Convs s m) (h : ∀ᶠ j in atTop, OK r (s j)) : OK r m where
  supp k hk := by
    refine eq_of_price fun p => ?_
    obtain ⟨j, hp, hj⟩ := ((hs p).and h).exists
    rw [← hj.supp k hk]
    exact (hp k).sub_symm
  evenZ k := .limit (limit_apply hs k) (h.mono fun _ hx => hx.evenZ k)
  lifts := .limit fun p =>
    let ⟨j, hp, hj⟩ := ((hs p).and h).exists
    ⟨_, hj.lifts, fun _ _ => hp _ _⟩

theorem Axial.zero : Axial 0 := fun _ => .zero

theorem Axial.add (hm : Axial m) (hn : Axial n) : Axial (m + n) :=
  fun k => (hm k).add (hn k)

theorem Axial.neg (hm : Axial m) : Axial (-m) :=
  fun k => (hm k).neg

theorem Axial.sub (hm : Axial m) (hn : Axial n) : Axial (m - n) :=
  fun k => (hm k).sub (hn k)

theorem Axial.smul (hm : Axial m) (a : K) : Axial (a • m) :=
  fun k => (hm k).smul a

theorem Axial.limit {s} (hs : Convs s m) (h : ∀ᶠ j in atTop, Axial (s j)) : Axial m :=
  fun k => .limit (limit_apply hs k) (h.mono fun _ hx => hx k)

theorem NoCot.zero : NoCot 0 := rfl

theorem NoCot.add (hm : NoCot m) (hn : NoCot n) : NoCot (m + n) :=
  show m _ + n _ = 0 from by rw [hm, hn, add_zero]

theorem NoCot.neg (hm : NoCot m) : NoCot (-m) :=
  show -m _ = 0 from by rw [hm, neg_zero]

theorem NoCot.sub (hm : NoCot m) (hn : NoCot n) : NoCot (m - n) := by
  rw [sub_eq_add_neg]
  exact hm.add hn.neg

theorem NoCot.smul (hm : NoCot m) (a : K) : NoCot (a • m) :=
  show a • m _ = 0 from by rw [hm, smul_zero]

theorem NoCot.limit {s} (hs : Convs s m) (h : ∀ᶠ j in atTop, NoCot (s j)) : NoCot m := by
  refine eq_of_price fun p => ?_
  obtain ⟨j, hp, hj⟩ := ((hs p).and h).exists
  rw [← hj]
  exact (hp _).sub_symm

theorem trig_zero : trig 0 = 0 := by
  funext k; simp only [trig, Pi.zero_apply, ite_self]

theorem trig_noCot (m : MomentVec) : NoCot (trig m) := by simp [NoCot, trig]

theorem NoCot.trig (hm : NoCot m) : trig m = m := by
  funext k
  unfold MomentVec.trig
  split
  · subst k
    exact hm.symm
  · rfl

theorem OK.trig (hm : OK r m) : OK r (trig m) where
  supp k hk := by simp only [MomentVec.trig, hm.supp k hk, ite_self]
  evenZ k := by
    unfold MomentVec.trig
    split
    · exact .zero
    · exact hm.evenZ k
  lifts := by
    let c : K := cap + 1
    have hc : IntK c := (IntK.floor _).add .one
    have h : LiftsOn (fun z : K × KS2 => min 1 |z.1 - c|) {z | IntK z.1} :=
      .min (.const _) (.abs (.sub (.fst .id) (.const _)))
    refine (h.mul hm.lifts).congr ?_
    rintro ⟨k,n⟩ (hk : IntK k)
    by_cases e : k = c
    · subst k
      simp [c, MomentVec.trig]
    · have d : 1 ≤ |k - c| := by
        rcases lt_or_gt_of_ne e with e|e
        · rw [abs_sub_comm]
          exact le_trans (le_sub_iff_add_le'.mpr (hk.add_one_le hc e)) (le_abs_self _)
        · exact le_trans (le_sub_iff_add_le'.mpr (hc.add_one_le hk e)) (le_abs_self _)
      change k ≠ cap + 1 at e
      simp only [MomentVec.trig, ite_eq_right e, min_eq_left d, one_mul]

theorem trig_add (m n : MomentVec) : trig (m + n) = trig m + trig n := by
  funext k
  simp only [trig, Pi.add_apply]
  split <;> simp

theorem trig_neg (m : MomentVec) : trig (-m) = -trig m := by
  funext k
  simp only [trig, Pi.neg_apply]
  split <;> simp

theorem trig_sub (m n : MomentVec) : trig (m - n) = trig m - trig n := by
  simp only [sub_eq_add_neg, trig_add, trig_neg]

theorem trig_smul (a : K) (m : MomentVec) : trig (a • m) = a • trig m := by
  funext k
  simp only [trig, Pi.smul_apply]
  split <;> simp

theorem price_trig {p : ℝ} (hm : Price p m) : Price p (trig m) := by
  intro k
  unfold trig
  split
  · exact Price.zero
  · exact hm k

theorem arc_trig {x : K → MomentVec} (hx : Arc x) : Arc (fun t => trig (x t)) := by
  intro k
  by_cases h : k = cap + 1
  · simp only [trig, ite_eq_left h]
    exact Arc.const _
  · simp only [trig, ite_eq_right h]
    exact hx k

end MomentVec
end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
