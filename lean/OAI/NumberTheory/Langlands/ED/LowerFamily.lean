module

public import OAI.NumberTheory.Langlands.ED.Stretch
import OAI.NumberTheory.Langlands.ED.Width.WidthPSD
import OAI.NumberTheory.Langlands.AFBasic

/-!
# The lower bound for growth

On every PSD width there is a uniform lower bound for degree over
families whose base is fixed. Indeed one can take finitely many
small square steps from the base to that width; thus the value is a
quotient of boundedly many copies of the base.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Filter Topology ArithmeticIntersections Arith
open scoped Ac ComplexOrder

variable {d : Type} [Fintype d] {D : Set (Width d)}

/-- Propagate forward by small positive steps. -/
theorem Upper.propagate (hd : Upper D) {F : Width d → Prop}
    (step : ∀ (W : Width d) (x : d → GaussRat) (q : ℚ), 0 ≤ q →
      W - q • Width.sq x ∈ D → F W → F (W + q • Width.sq x))
    {W V : Width d} (hw : W ∈ D) (h : F W) (hv : (V - W).Nonneg) :
    F V := by
  let S : AddSubmonoid (Width d) := {
    carrier := {X | X.Nonneg ∧ ∀ W ∈ D, F W → F (W + X)}
    zero_mem' := ⟨Width.nonneg_zero, by simp⟩
    add_mem' := fun hx hy => ⟨hx.1.add hy.1, fun U hu f => by
      rw [← add_assoc]
      exact hy.2 _ (hd.add hu hx.1) (hx.2 U hu f)⟩
  }
  suffices V - W ∈ S by simpa using this.2 W hw h
  apply hv.mem_of_sq_mem
  intro x
  let X := Width.sq x
  have hx : X.Nonneg := Width.nonneg_sq x
  refine ⟨hx, fun U hu f => ?_⟩
  obtain ⟨T,ht,pos⟩ := hd.down hu
  obtain ⟨n,hn,nn⟩ := ((pos.eventually_nsmul_sub X).and (eventually_gt_atTop 0)).exists
  let q := (n : ℚ)⁻¹
  have hq : 0 ≤ q := by unfold q; positivity
  have eq (Z : Width d) : (n : ℚ) • q • Z = Z :=
    smul_inv_smul₀ (by positivity) _
  have back : U - q • X ∈ D := by
    apply hd.up ht
    have p := hn.nonneg.smul hq
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_comm q, eq] at p
    rwa [sub_right_comm]
  have iterate (k : ℕ) : F (U + (k : ℚ) • q • X) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
      refine step _ x q hq ?_ ih
      rw [add_sub_right_comm]
      exact hd.add back ((hx.smul hq).smul (by positivity))
  rw [← eq (Width.sq x)]
  exact iterate n

namespace Scalar

variable [Division] {R : Arith} {s : Scalar R}

omit [Division] in
theorem lower_quotient [R.Coherent] (X : R.B) :
    ∃ c : ℝ, ∀ (Y : R.B) (p : Mor (R.obj X) (R.obj Y)), p.Epic → c ≤ bdeg Y := by
  obtain ⟨k,h⟩ := Coherent.bounded X
  refine ⟨bdeg X - k, fun Y p hp => ?_⟩
  rw [bdeg, bdeg, R.deg_exact ⟨p.ker.incl_monic, p.exact_ker, hp⟩]
  have : R.deg p.ker.obj ≤ k := by
    refine EReal.coe_le_coe_iff.mp (le_trans ?_ (h ((X : R.Bundle).fiber p.ker)))
    unfold Bundle.d
    exact le_iSup₂_of_le p.ker rfl le_rfl
  linarith

variable [PencilExtension.{0}]
variable {A : Diagram d R.B}

namespace Family

/-- Surjection to next width from two copies. -/
theorem surject (ha : s.Family D A) (W : Width d) (x : d → GaussRat) (q : ℚ)
    (hq : 0 ≤ q) (h : W - q • Width.sq x ∈ D) :
    ∃ p : Mor (bip (R.obj (A W)) (R.obj (A W))) (R.obj (A (W + q • Width.sq x))), p.Epic := by
  let U := W - q • Width.sq x
  have hh := (Width.nonneg_sq x).smul hq
  have t := ha.upper.add h hh
  obtain ⟨_,_,_,_,e⟩ := PencilExtension.square.{0} U x q hq
  rw [show W = U + q • Width.sq x from (sub_add_cancel ..).symm]
  exact ⟨_, (e ha.effective ha.pencil h t (ha.upper.add t hh)).epic⟩

/-- Simultaneous generation persists forward. -/
theorem generate {ι : Type} {B : ι → Diagram d R.B}
    (hd : Upper D) (h : ∀ i, s.Family D (B i)) {W V : Width d} (hw : W ∈ D)
    (m : ∃ X, ∀ i, ∃ p : Mor (R.obj X) (R.obj (B i W)), p.Epic) (hv : (V - W).Nonneg) :
    ∃ X, ∀ i, ∃ p : Mor (R.obj X) (R.obj (B i V)), p.Epic := by
  refine hd.propagate (F := fun V => ∃ X, ∀ i, ∃ p : Mor (R.obj X) (R.obj (B i V)), p.Epic)
    ?_ hw m hv
  rintro U x q hq hu ⟨X,k⟩
  refine ⟨bip X X, fun i => ?_⟩
  obtain ⟨_,hp⟩ := k i
  obtain ⟨_,hz⟩ := (h i).surject U x q hq hu
  exact ⟨_, (bip.epic_map hp hp).seq hz⟩

theorem subst {e : Type} [Fintype e] {E : Set (Width e)}
    {L : Matrix e d GaussRat}
    (ha : s.Family D A) (he : Upper E) (m : ∀ W ∈ E, W.pull L ∈ D) :
    s.Family E (A.subst L) :=
  ⟨ha.valid, he, PencilExtension.subst ha.effective ha.pencil he.domain m⟩


theorem rank_state (ha : s.Family D A) (h0 : 0 ∈ D) :
    ConeState (euler brank D A) where
  toRect := ha.isRank.toRect
  nonneg := by
    intro W h
    rw [ha.isRank.eval (ha.upper.up h0 (by simpa using h))]
    exact_mod_cast brank_nonneg (A W)

variable {p : d → Bool}

theorem rank_stretch (ha : s.Family D A) (h0 : 0 ∈ D) (p : d → Bool) :
    LowerGrowth (fun z W => euler brank D A (stretch p z W)) where
  poly := ha.isRank.poly.comp (stretch_poly p)
  rect := ha.isRank.toRect.stretched p
  lower := fun W h => ⟨0, Eventually.of_forall fun n => by
    rw [← Rat.cast_natCast (α := ℂ) n, ← Width.mat_scale]
    exact (ha.rank_state h0).nonneg (h.pull _)⟩

variable [R.Coherent]

theorem degree_stretch (ha : s.Family D A) (h0 : 0 ∈ D) (hp : StretchClosed D p) :
    LowerGrowth (fun z W => euler bdeg D A (stretch p z W)) where
  poly := ha.isDegree.poly.comp (stretch_poly p)
  rect := ha.isDegree.toRect.stretched p
  lower := by
    intro W h
    let B n := A.subst (scaleMark p n)
    have b : ∀ n, s.Family D (B n) := fun n => ha.subst ha.upper (hp n)
    obtain ⟨X,k⟩ := generate ha.upper b h0 ⟨A 0, fun n => by
      change ∃ f : Mor _ (R.obj (A (Width.pull 0 (scaleMark p n)))), f.Epic
      rw [Width.zero_pull]
      exact ⟨_, (IsoA.refl _).hom_epic⟩⟩ (V := W) (by simpa using h)
    obtain ⟨c,t⟩ := lower_quotient X
    refine ⟨c, Eventually.of_forall fun n => ?_⟩
    have hw : W ∈ D := ha.upper.up h0 (by simpa using h)
    rw [← Rat.cast_natCast (α := ℂ) n, ← Width.mat_scale,
      ha.isDegree.eval (hp _ _ hw)]
    obtain ⟨_,f⟩ := k n
    exact_mod_cast t (B n W) _ f

end Family
end Scalar
end OAI.NumberTheory.Langlands.ED
