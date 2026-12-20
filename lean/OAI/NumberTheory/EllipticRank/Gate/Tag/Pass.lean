module
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Ink
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Competition
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Wind
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Double

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Theater.Item

variable {A : t.Item} (p : A.Entry r)

abbrev ceiling (p : A.Entry r) := t.room (p.b+t.eps^16)

private lemma hop_blot (f : t.Motor r) (x : t.Ω r → (t.Pair r).Label)
    (i : t.RowLabel r) (z : t.stock.slot) :
    t.block i z ∘ t.pass f _ x =
      if i.2 = 0 then 0 else blot (t.area i z)
        (t.block (i.1,t.prev i.2) z ∘ x) (t.gas f i) := by
  funext u a
  change t.ear _ (i,t.line r z a) _ u = _
  rw [pass_ear]
  split
  · rfl
  · unfold Stage.air
    rw [t.line_cell]
    rfl

private lemma grazes_hop (i c) :
    Grazes (t.site (t.prev i) c) (t.fuelSite i) (t.site i c) t.eps :=
  grazes_slice fun _ hp _ hq hz h => by
    have m := (abs_le.mp (t.hop_range hp hq hz h)).2
    gpay geometry t [m,Sector.nonneg hq]

namespace Entry
variable (h : Hinge p.x)

lemma fog_nn (t : Theater) (r) : 0 ≤ t.fog r := (t.mist_nn r).trans (t.mist_le r)

variable [WAPI] [PrismAPI] (est : Estate t.kit)
include est

/-- Shade the pair: the row schedule has room for translator
contribution. -/
lemma print : A.Manuscript h.start (ceiling p) t.tagTrim
    (t.stretch (t.Pair r) ∘ h.pair.sig) := by
  have m : A.Marked (t.room p.b) t.tagTrim p.x := p.tag
  have l := m.ink est (t.room_end p.le) h.left h.x.live
  have right := m.ink est (t.room_end p.le) h.right h.y.live
  have s (d) : Real.exp (t.room p.b d) ≤ Real.exp (ceiling p d) :=
    Real.exp_le_exp.mpr (by rw [ceiling,t.room_step]; exact le_add_of_nonneg_right (by positivity))
  rintro ⟨⟨(_|_),k⟩,d⟩ z
  · exact (l (k,d) z).draft.mono le_rfl (s d) (fog_nn ..)
  let i := (k,d)
  change A.Draft h.start (t.area i z) (t.tagTrim d)
    (Real.exp (ceiling p d)) _ (t.block i z ∘ h.z.sig)
  rw [h.z_sig, show ∀ y x b, t.block i z ∘ (y + pm b x) =
      (t.block i z ∘ y) + pm b (t.block i z ∘ x) from by
      intros; funext; simp only [Function.comp_apply, Pi.add_apply, pm_apply,map_add]; cases ‹Bool›
      · rw [pm,pm]; rw [map_neg]; rfl
      · rfl,
    hop_blot]
  have cur := (right i z).draft
  split
  · rw [show ∀ b, pm b (0 : t.Ω _ → t.Lane → t.R) = 0 from by intro b; cases b <;> simp [pm],
        add_zero]
    exact cur.mono le_rfl (s d) (fog_nn ..)
  rename_i n
  have prev : (t.prev d).val < d.val := Nat.lt_of_succ_le (t.val_prev d n).le
  have skip : t.tagTrim (t.prev d) + 2*t.eps ≤ t.tagTrim d :=
    (add_le_add le_rfl (by gpay geometry t)).trans (t.tagTrim_skip prev)
  have w := (l (k,t.prev d) z).dye est (y := t.gas h.motor i)
    (fuel_flake (A := t.hopAct (t.S r)) est h.motor () i)
    (h.gear.live.map fun y => y () i) (grazes_hop d _)
  have w := w.mono skip (Real.exp_le_exp.mpr (add_le_add le_rfl
    (show (t.N:ℝ)/2 ≤ (t.N:ℝ)^6 by gpay t))) le_rfl
  have sum := t.room_skip p.b 0 prev
  simp only [zero_add] at sum
  have fee := (zero_add _).le.trans (t.mist_le r)
  cases h.plus
  · exact (cur.add (w.neg h.start.good) h.start.good).mono le_rfl sum fee
  · exact (cur.add w h.start.good).mono le_rfl sum fee

/-- Publish double-shard competitor, apply protection, spin. -/
lemma steady (C : t.Rolling) (hA : A.Initial) (top : p.Top) :
    p.x.Steady (t.I.dust^64) := by
  intro h
  have k := p.step top C hA
  obtain ⟨q,m,c,e⟩ := A.publish h.start est le_rfl t.E_dbl (t.room_end k)
    (h.pair.live.map (t.stretch _)) (p.print h est)
  rw [h.sum_ht] at c
  have v : h.pair.H ≤ _ := (h.start.good.H_mono
    (h.pair.live.map (t.stretch _)) (fun _ _ e => (t.stretch _).injective e)).trans e
  let s : A.Entry r.dbl := ⟨q,_,add_nonneg p.nn (by positivity),k,m⟩
  have ceiling : q.e ≤ p.x.e + t.eps^8 :=
    p.protect top C s (show q.ht ≤ _ by linarith only [c]) le_rfl
  have b : h.pair.H - 2*p.x.e ≤ 2*t.eps^8 + t.eps^16 := by linarith only [ceiling,v]
  exact h.spin.trans ((mul_le_mul_of_nonneg_left b t.arm_pos.le).trans (by
    gpay both t unfold [Stage.arm]))
