module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.OnHook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.KeeperAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Cases
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.Shutter.RedEye

/-! Any shutter family respecting restrictions and crossings
commutes with the trivial label's steps and slot jets. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open CategoryTheory.Langlands
open ArithmeticIntersections Arith JetLaw Shutter Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

structure Tracks {Z : Type} (t : Tape P L) (w : ℝ)
    (s : ∀ I, Z → Shutter (t.S I w).gen) : Prop where
  lit {I J} (z) : J ≤ I → (t.resG I J w).push (s I z).lit ≤ (s J z).lit
  dim {I J} (z) : J ≤ I → (t.resG I J w).push (s I z).dim ≤ (s J z).dim
  track (e : LowBox L) (z) : ∀ᶠ p in cofinite, ∃ z',
    Hooks e w (s e.B z).lit p (s (e.C p) z').lit ∧
    Hooks e w (s e.B z).dim p (s (e.C p) z').dim

variable {w : ℝ} {Z : Type} {s : ∀ I, Z → Shutter (t.S I w).gen}

lemma Tracks.step [LengthComplete R.G] (v : t.Valid) (h : Tracks t w s)
    (I z f) : (s I z).Keeps ((t.trivialLabel Unit).slotK I w f) := by
  have l := Tape.Valid.trivial_label Unit t
  refine l.le_slot v I w f ((s I z).iris.push _) (fun J j u m => ?_)
  have e : (s I z).iris ≫ₐ t.resG I J w = t.resG I J w ≫ₐ (s J z).iris :=
    Sb.project_natural _ _ (Mor.sends_iff_push.mpr (h.lit z j))
      (Mor.sends_iff_push.mpr (h.dim z j))
  have k : (s I z).Keeps ((t.trivialLabel Unit).test I J w u) := by
    unfold Tape.Label.test Keeps castOn
    rw [Mor.push_le_iff,←Mor.seq_pull,e,Mor.seq_pull]
    apply Mor.pull_mono
    simp only [Tape.trivialLabel]
    split <;> simp
  exact (gap_anti_right k _).trans
    ((Mor.gap_push ..).trans (l.slot_candidate v w f j m))

private def enlarge (A : R.Bundle) {X : R.G} (g : Shutter X) :
    Shutter (A.gen ⊗ₒ X) where
  lit := (tLeft A.gen).sub g.lit
  dim := (tLeft A.gen).sub g.dim
  split := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, ←(tLeft_exact _).sub_inf,
      ←(tLeft_exact _).sub_sup]
    simp

variable (A : R.Bundle)

private lemma eye {X : R.G} (g : Shutter X) :
    (enlarge A g).iris = A.gen ◁ₐ g.iris := by
  apply identify _ (f := (tLeft A.gen).map g.iris)
  · rw [←AF.map_seq,twice]
  · rw [←(tLeft_exact _).sub_range,range_iris]
    rfl
  · rw [←(tLeft_exact _).sub_ker,ker_iris]
    rfl

private lemma blanket {X : R.G} (g : Shutter X) (U : A.Cut) :
    (enlarge A g).Keeps ((tRight X).sub U) := by
  rw [Keeps,castOn,eye]
  unfold AF.sub
  rw [←Mor.range_seq]
  have e : U.incl ▷ₐ X ≫ₐ A.gen ◁ₐ g.iris = U.obj ◁ₐ g.iris ≫ₐ U.incl ▷ₐ X := by
    rw [tMap_seq_tMap,tMap_seq_tMap]; simp
  change (_ ≫ₐ _).range ≤ _
  erw [e]
  rw [Mor.range_seq]
  exact Mor.push_le_range ..

open Specialization

private lemma hook_tensor {e : LowBox L} {p} {U : (A.tensor (t.S e.B w)).Cut}
    {V : (A.tensor (t.S (e.C p) w)).Cut}
    (h : (A.obj ◁ₐ t.cross p e.B (e.C p) w (depthLo p e.d) 0).push
        ((P.spec p).spTensor (depthLo p e.d) 0 A _ U) ≤
      (P.spec p).spTensor (depthLo p e.d) 0 A _ V) :
    Hooks (t := t.amplify A) e w U p V := by
  refine le_trans (le_of_eq (Mor.seq_push ..)) ?_
  rw [Mor.seq_push]
  refine le_trans (Mor.push_mono _ h) ?_
  rw [spTensor, ←Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
  exact le_rfl

private lemma tent (v : R.Place) (σ : Specialization v) [σ.Good]
    (a b) (D : R.Bundle) (U : D.Cut) :
    σ.spTensor a b A D ((tLeft A.gen).sub U) =
      (tLeft A.obj).sub (σ.sp a b D U) := by
  rw [spTensor, ←Sb.top_tensor, σ.sp_top_tensor, ←Mor.seq_push]
  simp

private lemma lit_jump {e : LowBox L} {p} [(P.spec p).Good] {U V}
    (h : Hooks (t := t) e w U p V) :
    Hooks (t := t.amplify A) e w ((tLeft A.gen).sub U) p ((tLeft A.gen).sub V) := by
  apply hook_tensor
  rw [tent,tent]
  exact ((A.tensorLeft.exactC.sub_push (t.cross ..) _).symm.trans_le
    (A.tensorLeft.c.sub_mono h))

private lemma larger (h : Tracks t w s)
    (good : ∀ p, (P.spec p).Good) :
    Tracks (t.amplify A) w (fun I z => enlarge A (s I z)) where
  lit z j := by
    rw [Tape.resG_amplify]
    exact ((tLeft_exact A.gen).sub_push (t.resG ..) _).symm.trans_le
      (AF.sub_mono _ (h.lit _ j))
  dim z j := by
    rw [Tape.resG_amplify]
    exact ((tLeft_exact A.gen).sub_push (t.resG ..) _).symm.trans_le
      (AF.sub_mono _ (h.dim _ j))
  track e z := (h.track e z).mono (fun p k => by
    have := good p
    obtain ⟨j,a,b⟩ := k
    exact ⟨j,lit_jump A a,lit_jump A b⟩)

private lemma thin_basis {U : Set (TimeGroup Unit)} (u : U ∈ 𝓝 1) {c : ℝ} (a : 0 < c) :
    ∃ δ > (0 : ℝ), ∀ I : Box L, I.band.len ≤ δ → I.age ≤ δ →
      ∃ z, I.profile.Thin U c z := by
  let f : ℝ → TimeGroup Unit := fun t => (Multiplicative.ofAdd t,1)
  have r : Tendsto f (𝓝 0) (𝓝 (f 0)) := (show Continuous f by unfold f; fun_prop).continuousAt
  obtain ⟨b,d,e⟩ := Metric.eventually_nhds_iff_ball.mp
    (show ∀ᶠ t in 𝓝 0, f t ∈ U from r u)
  refine ⟨min c (b/2), lt_min a (by positivity), fun I l h =>
    ⟨f I.band.lo, ?_, fun x => ?_⟩⟩
  · intro x n
    rw [Function.mem_support,I.profile_apply] at n
    have ⟨low,up⟩ := of_not_not (mt (fun z => ite_eq_right z) n)
    apply e (x.1.toAdd - I.band.lo)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr low)]
    exact ((sub_le_sub_right up _).trans ((le_min_iff.mp l).2)).trans_lt (by linarith)
  · rw [I.profile_apply]
    split
    · exact (le_min_iff.mp h).1
    · exact a.le

open Jet

variable {m : Sample P Unit} {A : R.Bundle}

private lemma prepareTrack (v : t.Valid) (all : t.uses = Set.univ)
    (j : SlotTheorem (t.trivialLabel Unit) m)
    (h : Tracks t w s) {Y} (y : m.Core A Y) :
    OnHook (t.amplify A) w ((A.rank - rk Y) * t.mult)
      (fun I => slotJet (t.trivialLabel Unit) m I w A Y)
      (fun I z => enlarge A (s I z)) := by
  have p p : p ∈ t.uses := by rw [all]; trivial
  have k := larger A h (fun p' => v.places.spec (p p'))
  refine ⟨?_,?_,k.lit,k.dim,?_,k.track,?_⟩
  · intro I
    rw [gap,top_inf_eq,j.rank y,Sb.rk_top]
    change R.rank (_ ⊗ₒ _) - _ = _
    rw [R.rank_tensor]
    change A.rank * (t.S I w).rank - _ = _
    rw [v.rankS]
    ring
  · intro I J e
    rw [Tape.resG_amplify]
    exact (j.restrict y e _).le
  · intro e
    exact Eventually.of_forall fun q => hook_tensor A (j.cross y (p q) (e.cross q) _).le
  · intro ε r
    obtain ⟨U,u,c,d,e⟩ := j.thin y (ε/t.mult) (div_pos r v.mult_pos)
    obtain ⟨δ,g,f⟩ := thin_basis (L := L) u d
    refine ⟨δ,g,fun I z l i => ?_⟩
    obtain ⟨x,q⟩ := f I l i
    have bound := e I w x (a := 0) bot_le le_rfl
    rw [tsub_zero] at bound
    specialize bound q
    simp only [Slot.gr,Slot.den,j.top,j.bottom,AF.sub_bot,AF.sub_top,grCut,
      inf_top_eq,sup_bot_eq,dist_eq_rdist,Box.mass_profile] at bound
    refine ⟨_,blanket A _ (m.act A x Y),bound.trans (le_of_eq ?_)⟩
    rw [mul_right_comm,mul_div_cancel₀ _ v.mult_pos.ne']

variable [EvalRank] [Ambient R] [IsDense R] [GermExactAPI] [HighAPI]

theorem Tracks.kept (v : t.Valid) (all : t.uses = Set.univ)
    (j : SlotTheorem (t.trivialLabel Unit) P.scalarMotion.sample)
    (h : Tracks t w s) (γ : ReturnGerm P) (I z) :
    Qualify.Keeper t I w (s I z).iris where
  step := h.step v I z
  leaf A Y y := by
    rw [←eye]
    by_cases a : 0 < A.rank
    · have g : γ.Good :=
        ⟨_,v.places,Eventually.of_forall fun _ => by rw [all]; trivial⟩
      apply (prepareTrack v all j h y).split _ g I z
      exact TapeMap.valid_amplify t y.choose_spec.1.neutral a v
    · refine le_trans le_top (eq_of_le_of_rk_ge le_top ?_).ge
      rw [Sb.rk_top]
      refine le_trans ?_ (R.rank_nonneg _)
      exact (R.rank_tensor ..).trans_le (mul_nonpos_of_nonpos_of_nonneg
        (not_lt.mp a) (R.rank_nonneg _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
