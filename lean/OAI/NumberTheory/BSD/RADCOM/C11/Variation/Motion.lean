module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Splay
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Pad
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivPull

/-! Transport divergence inequalities along a splay. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

universe u
variable {L : Type u} [RankLat L] {D : Type} [Fintype D]

variable {c : Cell L D} {β : Beta} {e : QEuler D}
variable {N I J : Type} [Fintype N] [Fintype I] [Fintype J]
variable [LinearOrder N] [OrderBot N] [OrderTop N]

set_option linter.unusedSectionVars false

namespace Deck
variable (d : Deck c β) (P : Petition c N I J)

def petition : Petition d.v N I J where
  Y := P.Y.push d.T
  length := P.length
  m := P.m
  B := d.f ∘ P.B
  o i := ⟨(P.o i).rate, (P.o i).pen.map d.f, d.A.adj * (P.o i).twist⟩
  psd := HMat.push_nonneg P.psd _
  path := P.path
  label := ⟨fun n => d.cyl.reg (P.label.reg n), d.cyl.mono.comp P.label.mono,
    by rw [Function.comp_apply, P.label.bot, d.cyl.bot],
    by rw [Function.comp_apply, P.label.top_eq, d.cyl.top]⟩
  offer i := ⟨(P.offer i).nonneg, fun j => d.cyl.reg ((P.offer i).reg j)⟩

def tangent : Loc D →L[ℝ] Loc d.J :=
  LinearMap.toContinuousLinearMap
  { toFun := fun p => (d.T * p.1, p.2)
    map_add' := by intros; simp [QMat.mul_add]
    map_smul' := by intros; simp [QMat.mul_smul] }

lemma tangent_dirs (i) :
    d.tangent (P.dirs β i) = (d.petition P).dirs β i := by
  let x := (P.o i).twist
  change (d.T * (P.Y.mat * x), -β.val⁻¹ * P.Y.quad x) =
    dir β.val⁻¹ (P.Y.push d.T) (d.A.adj * x)
  have h : d.T.adj * (d.A.adj * x) = x := by
    rw [← QMat.mul_assoc, ← QMat.adj_mul, A_tilt, QMat.adj_one, QMat.one_mul]
  simp only [dir, HMat.mat_push, HMat.push_quad, QMat.mul_assoc, h]

variable (x : QCol D)

def shift (p : Loc D) := d.δ^2 • p.1 - x

def step (p : Loc D) : Loc d.J := (d.mix p.1 (d.shift x p), p.2)

def offset : Loc d.J := (-d.δ⁻¹ • (d.S * x), 0)

lemma affine (p) : d.offset x + d.tangent p = d.step x p := by
  ext : 1
  · change -d.δ⁻¹ • (d.S * x) + d.T * p.1 = d.mix p.1 (d.shift x p)
    rw [mix, shift, QMat.mul_sub, QMat.mul_smul, smul_sub, smul_smul, sq,
      inv_mul_cancel_left₀ d.pos.ne', T, tilt, QMat.add_mul, QMat.smul_mul, neg_smul]
    abel
  · exact zero_add _

lemma ct_step : Continuous (d.step x) := by
  rw [← funext (d.affine x)]
  fun_prop

lemma pull [Nontrivial N] {η : Envelope e} (h : d.Fits η) :
    DivBound Set.univ
      (fun p => (d.petition P).current (P.dirs β) (d.step x p))
      (fun p => (d.petition P).global β (d.step x p) -
        η.toll P.psd d.δ p.1 (d.shift x p)) := by
  have bd := ((d.petition P).global_bound d.strong.base d.strong.fit d.dual).pull
    (s := Set.univ) (d.offset x) d.tangent
    ((d.petition P).continuous_current d.strong.base (P.dirs β)).continuousOn
    (fun _ _ => by simp [Petition.current, tangent_dirs]) (by simp)
  simp only [affine] at bd
  refine bd.mono ?_ (fun p _ => sub_le_sub le_rfl (h.toll P.psd p.1 (d.shift x p)))
  exact (((d.petition P).continuous_global d.strong.base β).comp (d.ct_step x) |>.sub
    ((η.ct_toll P.psd).comp ((continuous_const (y := d.δ)).prodMk
      (continuous_fst.prodMk (show Continuous (d.shift x) from by unfold shift; fun_prop)))))
      |>.continuousOn

lemma pObj (p : Pens J L) (t) {U} (hu : c.d.Reg U) :
    (d.v.test (d.petition P).Y).pObj (p.map d.f) t (d.f U) =
    (c.test P.Y).pObj p t U := by
  change (d.v.test (P.Y.push d.T)).pObj _ _ _ = _
  rw [Deg.pObj, Deg.pObj, d.cyl.test_eq hu, proj, d.cyl.len_eq]
  simp only [Pens.loss, Pens.map, Function.comp_apply, ← d.cyl.inf, d.cyl.len_eq]

lemma pen (m : Move N) (U) :
    m.pen (d.petition P).B (d.f U) = (m.pen P.B U).map d.f := by
  ext i <;> cases i <;> rfl

lemma clamp (m : Move N) (U) :
    m.clamp (d.petition P).B (d.f U) = d.f (m.clamp P.B U) := by
  rw [Move.clamp, Move.clamp, d.cyl.sup, d.cyl.inf]
  rfl

end Deck

namespace Splay
variable (s : Splay c β e) (P : Petition c N I J) (x : QCol D)

section
variable {α : Type} {l : Filter α} {n : α → ℕ} {w : α → Loc D} {p : Loc D}
variable (hn : Tendsto n l atTop) (hw : Tendsto w l (𝓝 p))
include hn hw

local notation "dd" i:max => s.d (n i)
local notation "Q" i:max => Deck.petition (dd i) P
local notation "jump" i:max => Deck.step (dd i) x (w i)

lemma limShift :
    Tendsto (fun i => (dd i).shift x (w i)) l (𝓝 (-x)) := by
  simpa using! (((s.lim.comp hn).pow 2).smul hw.fst_nhds).sub_const x

lemma limP {K : Type} [Fintype K] {pen : Pens K L} (hp : c.Safe pen) :
    Tendsto (fun i => ((dd i).v.h (jump i).1).P (pen.map (dd i).f) (jump i).2)
      l (𝓝 ((c.h p.1).P pen p.2)) :=
  s.horizontal hp hn hw.fst_nhds (s.limShift x hn hw) hw.snd_nhds

lemma limPay {U} (hu : c.d.Reg U) :
    Tendsto (fun i => (Q i).pay ((dd i).f U) (jump i)) l (𝓝 (P.pay U p)) :=
  s.limP x hn hw (pen := .single P.length U) ⟨(Pens.single_nonneg _ U).mpr P.path.pos.le, fun _ => hu⟩

lemma limPen (j) {U} (hu : c.d.Reg U) :
    Tendsto (fun i => ((dd i).v.h (jump i).1).P
      ((P.m j).pen (Q i).B ((dd i).f U)) (jump i).2)
      l (𝓝 ((c.h p.1).P ((P.m j).pen P.B U) p.2)) := by
  simp_rw [Deck.pen]
  exact s.limP x hn hw
    ⟨(Pens.push_nonneg (Pens.mk (P.m j).rest P.B) _ U).mpr
      ⟨(P.path.ok j).nonneg, (P.path.ok j).pos.le⟩,
     by rintro (i|i); exact P.label.reg _; exact hu⟩

lemma limDeltaAt (j) {U} (hu : c.d.Reg U) :
    Tendsto (fun i => deltaAt (dd i).v.h (Q i).B (P.m j) ((dd i).f U) (jump i))
      l (𝓝 (deltaAt c.h P.B (P.m j) U p)) :=
  (s.limPen P x hn hw j hu).sub (s.limPen P x hn hw j (P.label.reg (P.m j).lo))

lemma limDelta (j) :
    Tendsto (fun i => delta (dd i).v.h (Q i).B ((Q i).m j) (jump i))
      l (𝓝 (delta c.h P.B (P.m j) p)) :=
  s.limDeltaAt P x hn hw j (U := P.B (P.m j).hi) (P.label.reg (P.m j).hi)

lemma limCurrent :
    Tendsto (fun i => (Q i).current (P.dirs β) (jump i))
      l (𝓝 (P.current (P.dirs β) p)) :=
  tendsto_finsetSum _ (fun j _ => (s.limDelta P x hn hw j).smul_const (P.dirs β j))

lemma limClamp (j) {U} (hu : c.d.Reg U) :
    Tendsto (fun i => deltaAt (dd i).v.h (Q i).B (P.m j)
      ((P.m j).clamp (Q i).B ((dd i).f U)) (jump i))
      l (𝓝 (deltaAt c.h P.B (P.m j) ((P.m j).clamp P.B U) p)) := by
  simp_rw [Deck.clamp]
  have hb := s.strong.base.ebase
  apply s.limDeltaAt P x hn hw
  exact hb.sup (P.label.reg _) (hb.inf (P.label.reg _) hu)

lemma limGain (j) :
    Tendsto (fun i => gain (dd i).v.h (Q i).B ((Q i).m j) ((Q i).o j) (jump i))
      l (𝓝 (gain c.h P.B (P.m j) (P.o j) p)) :=
  ((s.limDelta P x hn hw j).const_mul (P.o j).rate).sub (tendsto_finsetSum _ fun k _ =>
    ((s.limDelta P x hn hw j).sub
      (s.limClamp P x hn hw j (U := (P.o j).pen.tgt k) ((P.offer j).reg k))).const_mul
      ((P.o j).pen.w k))

omit hw in
lemma limCost (j) :
    Tendsto (fun i => cost ((dd i).v.test (Q i).Y) (Q i).B ((Q i).m j) ((Q i).o j))
      l (𝓝 (cost (c.test P.Y) P.B (P.m j) (P.o j))) := by
  change Tendsto (fun i => (P.m j).mass * (_ -
    ((dd i).v.test (Q i).Y).pObj ((P.o j).pen.map (dd i).f) (P.o j).rate
      ((dd i).f (P.B (P.m j).lo)))) _ _
  simp_rw [Deck.pObj _ _ _ _ (P.label.reg _)]
  have hp : c.Safe (P.o j).pen := ⟨(P.offer j).nonneg, (P.offer j).reg⟩
  exact (((s.vertical P.psd hp (P.o j).rate).comp hn).sub_const _).const_mul _

omit hw in
lemma limCap : Tendsto (fun i => (Q i).cap β) l (𝓝 (P.cap β)) := by
  change Tendsto (fun i => β.val⁻¹ * (P.Y.push (dd i).T).tr) _ _
  simp_rw [Deck.trace]
  simpa using! ((((s.lim.comp hn).pow 2).const_add 1).mul_const P.Y.tr).const_mul β.val⁻¹

lemma limGlobal :
    Tendsto (fun i => (Q i).global β (jump i)) l (𝓝 (P.global β p)) := by
  unfold Petition.global Petition.price
  refine (tendsto_finsetSum _ fun j _ =>
    (s.limCost P hn j).sub (s.limGain P x hn hw j)).add ((s.limCap P hn).mul ?_)
  have hb := s.limPay P x hn hw s.strong.base.ebase.bot
  have ht := s.limPay P x hn hw s.strong.base.ebase.top
  simp_rw [show ∀ i, (dd i).f ⊥ = ⊥ from fun _ => Deck.cyl _ |>.bot] at hb
  simp_rw [show ∀ i, (dd i).f ⊤ = ⊤ from fun _ => Deck.cyl _ |>.top] at ht
  simp_rw [show ∀ i, total (dd i).W = total L from fun _ => Deck.cyl _ |>.total_eq]
  exact (hb.add ht).sub (hw.snd_nhds.mul_const (total L))

lemma limToll :
    Tendsto (fun i => s.η.toll P.psd (dd i).δ (w i).1 ((dd i).shift x (w i)))
      l (𝓝 (s.η.toll P.psd 0 p.1 (-x))) := by
  have a := (s.lim.comp hn).prodMk_nhds (hw.fst_nhds.prodMk_nhds (s.limShift x hn hw))
  have b := ((s.η.ct_toll P.psd).tendsto (0,p.1,-x)).comp a
  exact b

end

variable [Nontrivial N]

lemma relaxed :
    DivBound Set.univ (P.current (P.dirs β))
      (fun p => P.global β p - s.η.toll P.psd 0 p.1 (-x)) := by
  refine DivBound.of_tendsto (l := atTop)
    (Eventually.of_forall fun n => (s.d n).pull P x (s.fits n)) (fun p _ => ?_) (fun p _ => ?_)
  · rw [nhdsWithin_univ]
    exact s.limCurrent P x (p := p) tendsto_fst tendsto_snd
  · rw [nhdsWithin_univ]
    exact (s.limGlobal P x (p := p) tendsto_fst tendsto_snd).sub
      (s.limToll P x tendsto_fst tendsto_snd)

include s

lemma bound :
    DivBound Set.univ (P.current (P.dirs β)) (fun p => P.global β p - P.toll e p) := by
  have hc : Continuous (fun p => P.global β p - P.toll e p) :=
    (P.continuous_global s.strong.base _).sub (P.continuous_toll _)
  refine DivBound.of_local_add (P.continuous_current s.strong.base _).continuousOn
    hc.continuousOn ?_
  intro p _ ε hε
  have hd := s.relaxed P p.1
  have ho := isOpen_lt (continuousOn_univ.mp hd.cost) (hc.add (continuous_const (y := ε)))
  refine ⟨_, ho.mem_nhds ?_, (hd.restrict (Set.subset_univ _)).mono
    (hc.add continuous_const).continuousOn (fun _ h => le_of_lt h)⟩
  change P.global β p - s.η.toll P.psd 0 p.1 (-p.1) < P.global β p - P.toll e p + ε
  rw [s.η.toll_zero, Petition.toll]
  exact lt_add_of_pos_right _ hε

lemma basic :
    DivBound (region β.val⁻¹ P.length) (P.current (P.dirs β))
      (fun p => P.price p - P.toll e p) :=
  ((s.bound P).restrict (Set.subset_univ _)).congr (fun _ _ => rfl)
    (fun _ hp => congrArg₂ (· - ·) (P.global_eq s.strong.base s.strong.fit hp) rfl)

public theorem dual : c.Dual β e := by
  intro Y hy N I J _ _ _ _ _ _ _ a m B o hm hb ho
  exact s.basic (⟨Y,a,m,B,o,hy,hm,hb,ho⟩ : Petition c N I J)

end Splay
end OAI.NumberTheory.BSD.RADCOM.Variation
