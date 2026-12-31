module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Glass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Alloy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ReadOp
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shank
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.SingleTrace

/-!
# Uniform operators on digit windows

Internal proof helpers for Digit→Dust compatibility in RAMPA.

## Dosing

Along all rows we consider a scalar `a : HR` *uniformly* realized by a row
array `u : Aqp I` of real scalars: every selector sees it. If `z : HZ` is
any common rounding of `a` at precision Q, then acting on a digit
with the real array operator corresponds to acting on its window representatives
with `z` at denominator `Q`.

Thus to check equivariance of a digitization under this scalar, it suffices
to show that given a representative of the original digit at denominator 1,
its multiple by `z` represents the claimed result at denominator Q.
Here a digit is an output in the etching window on a tableau.

## Single batch row and Dot

We frequently summon data into batched sequences supported at only
one row. Digit can then give a representative also supported there.
By the empty-slot mixing law, the section is consequently fixed by Spin
at the single-row idempotent, and encoding it equivariantly yields
a dotted class.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio

private theorem approx (a : HR) : ∃ z : HZ, QP (z.intReal - Q.intReal * a) := by
  let b := Q.intReal * a
  change ∃ z : HZ, QP (z.intReal - b)
  refine ⟨uf.cls (fun n => ⌊b.rep n⌋), qp_one.of_abs_le ?_⟩
  ultra
  filter_upwards with i
  exact abs_sub_le_iff.mpr
    ⟨(sub_nonpos.mpr (Int.floor_le _)).trans zero_le_one,
      (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩

section Row

variable {I : ℕ → Type} {u : Aqp I}

private theorem round {a : HR} (hu : ∀ p : Selector I, p.eval u.val = a)
    {z : HZ} (hz : QP (z.intReal - Q.intReal * a)) :
    Round Q (fun n _ => z.rep n) u := by
  refine ⟨den_Q, fun p => ?_⟩
  rwa [mul_sub, p.eval_repeat, hu, mul_div_cancel₀ _ (one_pos.trans_le den_Q.one_le).ne']

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {F : Fabric R T} {b : Dust F} {t : T}

private theorem hz_cast (l : b.Lit t) (z : HZ) (v : F.W t) :
    (F.castZ ∅ t (l.light.hz z v)).val = (l.toOK.ball ∅ t).hz z (F.castZ ∅ t v).val :=
  (l.ball_hz_rf z _).symm

private theorem light_coef {φ : Zrows I →+* F.A.End} (r : b.Row φ) (l : b.Lit t)
    {z : HZ} (hz : Round Q (fun n _ => z.rep n) u)
    {v x} (h : l.lightWin.Rep 1 v x) :
    l.lightWin.Rep Q (l.light.hz z v) ((r.coef u).Wmap (add_zero t).le x) := by
  -- In the empty slot, integer operators promote to Dust. Promotion is on all
  -- representatives, so in particular on cycles coming from sections.
  let g := l.good_empty
  rw [← l.cast_empty_iff den_Q g, hz_cast, Fabric.Op.castZ_Wmap_val]
  have H := ((r.select g).promotes hz).diag _ .one (l.cast .one h g)
  rw [mul_one, (r.select g).uniform] at H
  exact H

end Row

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {A : Aura K} {I : Batch}
variable {d : HD I K} {f : ∀ n, I n → Paint K}

theorem uniform_action (h : A.Shines R) (b : A.Alloy) (t : A.Tableau d f)
    {a : HR} {u : Aqp I} (hu : ∀ p : Selector I, p.eval u.val = a)
    {x y}
    (witness : ∀ z : HZ, QP (z.intReal - Q.intReal * a) →
      ∀ v, (h.rubbing I.alloySize t).Rep 1 v x →
        (h.rubbing I.alloySize t).Rep Q (A.T.hz _ z v) y) :
    y = (b.coef I u).Wmap (add_zero d).le x := by
  obtain ⟨z, hz⟩ := approx a
  obtain ⟨v, vx⟩ := (h.rubbing I.alloySize t).exists_rep 1 x
  have vy := witness z hz v vx
  obtain ⟨v, rfl⟩ := (h.readEtch I.alloySize t).surjective v
  apply vy.unique _ den_Q
  have e := (h.etch_change I.alloySize t).hz z v
  change _ = A.T.hz _ z _ at e
  rw [← e, h.rubbing_rep]
  exact light_coef (b.row I) _ (round hu hz) ((h.rubbing_rep _ _).mp vx)

open _root_.Filter

private theorem fixed (h : A.Shines R) (b : A.Alloy) (t : A.Tableau d f)
    {x} (witness : ∃ v, (h.rubbing I.alloySize t).Rep 1 v x ∧
      ∀ᶠ ω in A.T.env, ∀ i ≠ I.first _, (A.T.rep v ω i).val = 0) :
    ((b.sky I).spin.mix I.e).f x.val = x.val := by
  obtain ⟨v, vx, hv⟩ := witness
  obtain ⟨v, rfl⟩ := (h.readEtch I.alloySize t).surjective v
  exact (b.stir I).fixed_light _ .one ((h.rubbing_rep _ _).mp vx) ((h.single ..).mpr hv)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem fixed_dot {P : Type} [Ring P] {F : Fabric P (HD I K)}
    (s : F.Spin) {d' : HD I K} {x : F.W d} (hx : (s.mix I.e).f x.val = x.val)
    (g : F.W d → (F.slot ∅ d').H 1)
    (nat : ∀ p : F.Op F ∅ 0, g (p.Wmap (add_zero d).le x) = (p.diag d').H 1 (g x)) :
    g x ∈ s.dot ∅ d' 1 := by
  let k := s.acts_all I.e fun _ => .e
  erw [s.mem_dot, Studio.Fabric.Spin.act, dite_eq_left ⟨.e, .e⟩]
  have n := nat (k.op ∅)
  rw [k.op_Wmap, show k.Wmap (add_zero d).le x = x from Subtype.ext hx] at n
  exact n.symm

theorem single_dot (h : A.Shines R) (b : A.Alloy) (t : A.Tableau d f)
    {x} (witness : ∃ v, (h.rubbing I.alloySize t).Rep 1 v x ∧
      ∀ᶠ ω in A.T.env, ∀ i ≠ I.first _, (A.T.rep v ω i).val = 0)
    {d' : HD I K} (g : (A.salt I).X.W d → ((A.salt I).X.slot ∅ d').H 1)
    (nat : ∀ p : (A.salt I).X.Op (A.salt I).X ∅ 0,
      g (p.Wmap (add_zero d).le x) = (p.diag d').H 1 (g x)) :
    g x ∈ (b.sky I).spin.dot ∅ d' 1 :=
  fixed_dot _ (fixed h b t witness) g nat

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
