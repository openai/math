module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.SoftHard
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Mesh
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C08.Section.FocusTr
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Focus
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Early
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.Pressure.Hard
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap

/-!
# Extremal optimizers are codes

Bridge from sections and pressure scaling to optimizer transport, first
for capacity. Use focus inequalities to verify a cancellation criterion:
given tolerance, approximate a cylinder on the optimizer with a core,
at every translate simultaneously. Then return to the soft-hard mesh
to get cancellation also in the soft case.
-/

namespace OAI.NumberTheory.BSD.RADCOM.CoreAction
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G} {R : Rotor W G}
  {A : W.C.Ob} {X : W.G.Cut}

section Hard
variable {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut} {t w : ℝ}

/-- Last hypothesis of `Rotor.orbit_of_cancellation`. -/
def Cancels (Φ : CoreAction W G) (A : W.C.Ob) (x : Z G → W.G.Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : W.C.Ob) (K B : W.G.Cut),
    Φ.Core S K ∧ Φ.Core (S * A) B ∧ len K < W.r S ∧
    ∀ z, dist (W.cyl S A (Φ.tr S K z) (x z)) (Φ.tr (S * A) B z)
      ≤ ε * (W.r S - len K)

variable [W.Core]

private lemma bot_opt (n : W.Neutral A) (hp : p.Nonneg) (hw : w ≤ 0) :
    ((W.D A).restrict (· ≤ X)).POpt p w ⊥ := by
  have g := n.bundle.good.restrict_le X
  rw [g.popt_iff, g.pObj_bot]
  refine ⟨g.bot, fun Y r => ?_⟩
  have y := n.le (show W.Reg A Y from r.1)
  rw [Deg.pObj_restrict, Deg.pObj, Coh.D_deg]
  have l := mul_nonpos_of_nonpos_of_nonneg hw Y.len_nonneg
  linarith [hp.loss_nonneg Y]

/-- To get code closure for both extremal optimizers, it suffices
to prove cancellation at positive differentiability widths. -/
lemma Core.code_of_cancel [R.ActionRules] (hx : R.action.Core A X) (hp : p.Nonneg)
    (hc : ∀ i, R.action.Core A (p.tgt i))
    (cancel : ∀ w : ℝ, 0 < w → DifferentiableAt ℝ (((W.D A).restrict (· ≤ X)).P p) w →
      ∀ x : Z G → W.G.Cut,
      (∀ z, ((W.D A).restrict (· ≤ R.action.tr A X z)).POpt
        (R.action.trPens A p z) (z.R*w) (x z)) →
      R.action.Cancels A x)
    (t : ℝ) :
    R.action.Code A (((W.D A).restrict (· ≤ X)).PHi p t) ∧
    R.action.Code A (((W.D A).restrict (· ≤ X)).PLo p t) := by
  have n := hx.neutral
  have g := n.bundle.good
  have s := (g.restrict_le X).closedLaw
  suffices d : ∀ w, DifferentiableAt ℝ (((W.D A).restrict (· ≤ X)).P p) w →
      R.action.Core A (((W.D A).restrict (· ≤ X)).PHi p w) by
    obtain ⟨h, l⟩ := s.popt_mem hp _ (R.action.isClosed_core A) d t
    exact ⟨⟨h, (s.PHi_reg hp t).1⟩, ⟨l, (s.PLo_reg hp t).1⟩⟩
  intro w hd
  rcases le_or_gt w 0 with hw|hw
  · rw [s.popt_unique hp hd (s.PHi_opt hp w) (bot_opt n hp hw)]
    exact n.core_bot _

  let x (z) := ((W.D A).restrict (· ≤ R.action.tr A X z)).PHi
    (R.action.trPens A p z) (z.R*w)
  suffices o : R.action.Orbit A x by
    simpa only [x, hx.tr_one, R.action.trPens_one hc, Z.R_one, one_mul] using o.core 1
  have pz (z) : (R.action.trPens A p z).Nonneg :=
    fun i => mul_nonneg z.R_pos.le (hp i)
  have opt (z) : ((W.D A).restrict (· ≤ R.action.tr A X z)).POpt
      (R.action.trPens A p z) (z.R*w) (x z) :=
    (g.restrict_le _).closedLaw.PHi_opt (pz z) _
  have reg (z) : W.Reg A (x z) := (opt z).reg.1
  apply Rotor.orbit_of_cancellation n (fun z => (reg z).visible) _ (cancel w hw hd x opt)
  apply n.cheap_of_deg (Eventually.of_forall reg)
  have tz : Tendsto (fun z : Z G => -(z.R*w*W.r A)) Z.early (𝓝 0) := by
    simpa using ((Z.tendsto_R_early (G := G)).mul_const w |>.mul_const (W.r A)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tz tendsto_const_nhds ?_
    (fun z => n.le (reg z))
  intro z
  have l : len (x z) ≤ W.r A := len_mono (reg z).le
  have h := ((g.restrict_le _).P_nonneg _ _).trans (opt z).eq.ge
  rw [Deg.pObj_restrict, Deg.pObj, Coh.D_deg] at h
  have zp := z.R_pos
  linear_combination h + z.R*w*l + (pz z).loss_nonneg (x z)

private lemma two_small {a b : ℝ} (h : a < b) (M N : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ σ : ℝ, 0 < σ →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ σ ∧ a + ε*M + N*η ≤ b := by
  have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have s : Tendsto (fun x => a + N*x) (𝓝[>] 0) (𝓝 a) := by
    simpa using (t.const_mul N).const_add a
  obtain ⟨η, hη, e⟩ := (pos.and (s.eventually (gt_mem_nhds h))).exists
  refine ⟨η, hη, fun σ hσ => ?_⟩
  have l : Tendsto (fun x => a + x*M + N*η) (𝓝[>] 0) (𝓝 (a + N*η)) := by
    simpa using ((t.mul_const M).const_add a).add_const (N*η)
  exact (pos.and ((t.eventually (ge_mem_nhds hσ)).and (l.eventually (ge_mem_nhds e)))).exists

variable [C08.CoreTheory] [C08.SectionTheory] [TensorPressureTheory]
  [W.Scaled] [R.Law] [R.HasTapes] [R.action.PScaling]

/-- Hard optimizer: spectator is a tape of the optimizer's width. The
cylinder base of small colength is the focused kernel; the approximating core is
the join of its cylinder with sections on X. `GoodFocus.compare` gives
the comparison at any translate. -/
private lemma hard_cancel (hx : R.action.Code A X)
    (hw : 0 < w) (hd : DifferentiableAt ℝ (W.cap A X) w)
    (H : Z G → W.G.Cut)
    (opt : ∀ z, ((W.D A).restrict (· ≤ R.action.tr A X z)).POpt Pens.empty (z.R*w) (H z)) :
    R.action.Cancels A H := by
  intro δ hδ
  have n := hx.core.neutral
  obtain ⟨T, u, rfl, a⟩ := Rotor.HasTapes.exists_tape (R := R) w hw.le
  have hT : T.Normal R := ⟨u, a⟩
  let C := W.cap A X T.width
  obtain ⟨t, ht, d⟩ := exists_small_second_diff hd hδ
  have l (b) : Tendsto (fun N => (W.D A).P (.single N X) b) atTop (𝓝 (W.cap A X b)) :=
    n.bundle.good.tendsto_P_single X b
  obtain ⟨N, hN, e⟩ := ((eventually_ge_atTop 0).and
    ((((l (T.width+t)).add (l (T.width-t))).sub_const (2*C)).eventually (gt_mem_nhds d))).exists
  change (W.D A).P (.single N X) (T.width+t) +
    (W.D A).P (.single N X) (T.width-t) - 2*C < t*δ at e
  obtain ⟨η, hη, k⟩ := two_small e (C + (5 + T.width) * W.r A) N
  obtain ⟨σ, hσ, leak⟩ := (u.pass_Γ hx.core).leak η hη
  obtain ⟨ε, hε, leσ, small⟩ := k σ hσ
  obtain ⟨F, f⟩ := hT.exists_focus hw 1 ε hε

  have y := u.clear_Γ hx.core
  have lenY : len (T.Γ R A X) = C := by rw [u.len_Γ hx.core, a, one_mul]
  have yc := y.core R.action
  have ker := u.core F
  have top := n.core_full R.action
  have colen : W.r T.obj - len (T.ker F) = F.mass := by
    rw [f.len_kernel hT, hT.rank_eq]; ring
  refine ⟨_, _, _, ker, yc.sup (ker.mul top),
    sub_pos.mp (colen.symm ▸ f.mass_pos), fun z => ?_⟩
  rw [yc.tr_sup (ker.mul top), ker.tr_mul top, n.tr_full R.action,
    y.tr R.action, u.tr_ker, colen]
  have g := f.tr_one u z
  have zp := z.R_pos
  have c : W.deg A (H z) + z.R*T.width*len (H z) = z.R*C := by
    have v := (opt z).eq
    rw [Deg.pObj_restrict, Deg.pObj_empty, Deg.P_empty] at v
    exact v.trans (hx.core.cap_tr z _)
  have leak' := leak (g.thin.mono leσ)
  rw [a, one_mul] at leak'
  have cmp := g.compare hT n (hx.tr z).reg.le (opt z).reg.1 (opt z).reg.2 y lenY c leak'
    (mul_nonneg zp.le hN) (z.R*t)

  have scale (b) :
      (W.D A).P (.single (z.R*N) (R.action.tr A X z)) (z.R*b) =
        z.R * (W.D A).P (.single N X) b :=
    n.P_tr R.action (p := Pens.single N X) (fun _ => hN) (fun _ => hx) z b
  rw [Profile.mass_rt, ← mul_add, ← mul_sub, scale, scale] at cmp
  refine le_of_mul_le_mul_left (cmp.trans ?_) (mul_pos zp ht)
  have m := f.mass_pos
  linear_combination F.mass*z.R*small

lemma Code.hard_ends (hx : R.action.Code A X) (t : ℝ) :
    R.action.Code A (((W.D A).restrict (· ≤ X)).PHi Pens.empty t) ∧
    R.action.Code A (((W.D A).restrict (· ≤ X)).PLo Pens.empty t) := by
  refine hx.core.code_of_cancel Pens.empty_nonneg (fun i => isEmptyElim i) ?_ t
  intro w hw hd H opt
  have e : ((W.D A).restrict (· ≤ X)).P Pens.empty = W.cap A X :=
    funext fun _ => Deg.P_empty _ _
  rw [e] at hd
  simp only [trPens_empty] at opt
  exact hard_cancel hx hw hd H opt

end Hard

section Soft
variable [W.Core] {ι : Type} [Fintype ι] {p : Pens ι W.G.Cut} {t w : ℝ}

/-- Right spectator version (zero cylinder base, rank one). -/
lemma cancels_of_right [Φ.Basic] (n : W.Neutral A)
    {x : Z G → W.G.Cut} (hx : ∀ z, x z ≤ (W.η.ob A).full)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (S : W.C.Ob) (V : W.G.Cut), W.Neutral S ∧ W.r S = 1 ∧
      Φ.Core (A * S) V ∧ ∀ z, dist (x z * (W.η.ob S).full) (Φ.tr (A*S) V z) ≤ δ) :
    Φ.Cancels A x := by
  intro δ hδ
  obtain ⟨S, V, s, r, c, d⟩ := h δ hδ
  have f := (W.isom_swap n.bundle s.bundle).toIntegral
  refine ⟨S, ⊥, _, s.core_bot Φ, c.map f (s.mul n), by simp [r], fun z => ?_⟩
  rw [s.tr_bot Φ, Coh.cyl_bot_left, c.tr_map f (s.mul n), r,
    show len (⊥ : W.G.Cut) = 0 by simp, sub_zero, mul_one,
    ← Ob.map_swap_mul (hx z) le_rfl]
  exact (Arr.dist_map_le ..).trans (d z)

/-- Comparison of a lifted soft optimizer and a hard optimizer. -/
lemma MeshApprox.compare [Φ.PScaling] (hx : Φ.Code A X) (hp : p.Nonneg)
    (hc : ∀ i, Φ.Code A (p.tgt i)) {ε : ℝ} {S D}
    (m : Φ.MeshApprox A X p {w, w+t, w-t} ε S D)
    (ht : 0 < t) {z : Z G} {Y V : W.G.Cut}
    (y : ((W.D A).restrict (· ≤ Φ.tr A X z)).POpt (Φ.trPens A p z) (z.R*w) Y)
    (v : ((W.D (A*S)).restrict (· ≤ Φ.tr (A*S) D z)).POpt Pens.empty (z.R*w) V) :
    let f := ((W.D A).restrict (· ≤ X)).P p
    t * dist (Y * (W.η.ob S).full) V ≤ f (w+t) + f (w-t) - 2*f w + ε*(4+t) := by
  intro f
  obtain ⟨U, u, l, du, o⟩ := m.lift z (t := w) (by simp) y.reg.1 y.reg.2
  have a : (W.D A).pObj (Φ.trPens A p z) (z.R*w) Y = z.R * f w := by
    rw [← show _ = z.R * f w from hx.P_tr_le hp hc z w]
    exact y.eq
  rw [a] at o

  let B := (W.D (A*S)).restrict (· ≤ Φ.tr (A*S) D z)
  have g : B.Good := m.code.core.neutral.bundle.good.restrict_le _
  have err (s) (hs : s ∈ ({w, w+t, w-t} : Finset ℝ)) :
      |B.P Pens.empty (z.R*s) - z.R*f s| ≤ z.R*ε := by
    rw [Deg.P_empty, ← show _ = z.R*f s from hx.P_tr_le hp hc z s]
    exact m.approx z hs
  have ew := (abs_le.mp (err w (by simp))).1
  have ep := (abs_le.mp (err (w+t) (by simp))).2
  have em := (abs_le.mp (err (w-t) (by simp))).2
  have reg : B.Reg U := ⟨u, l⟩
  have sort := g.closedLaw.d1_le_P Pens.empty_nonneg reg v.reg (z.R*w) (z.R*t)
  rw [← mul_add, ← mul_sub, v.eq, Deg.pObj_empty] at sort
  change z.R*t*dist U V ≤ _ - (W.deg (A*S) U + _ + _) at sort
  have tri : dist (Y * (W.η.ob S).full) V ≤ ε + dist U V :=
    (dist_triangle ..).trans (add_le_add_left ((dist_comm _ _).le.trans du) _)
  have zp := z.R_pos
  refine le_of_mul_le_mul_left ?_ zp
  linear_combination o + ew + ep + em + sort + z.R*t*tri

variable [C08.CoreTheory] [C08.SectionTheory] [TensorPressureTheory]
  [C09.SoftHard.Service.{0}] [W.Scaled] [R.Law] [R.HasTapes] [R.action.PScaling]

/-- Soft optimizer: spectator is the mesh product; approximating core
is the hard optimizer in its constraint domain. -/
lemma Code.soft_lower (hx : R.action.Code A X) (hp : p.Nonneg)
    (hc : ∀ i, R.action.Code A (p.tgt i)) (s : ℝ) :
    R.action.Code A (((W.D A).restrict (· ≤ X)).PLo p s) := by
  refine (hx.core.code_of_cancel hp (fun i => (hc i).core) ?_ s).2
  intro w _ hd x opt
  have reg (z) : W.Reg A (x z) := (opt z).reg.1
  refine cancels_of_right hx.core.neutral (fun z => (reg z).le) (fun δ hδ => ?_)
  obtain ⟨t, ht, d⟩ := exists_small_second_diff hd hδ
  obtain ⟨_, _, k⟩ := two_small d (4+t) 0
  obtain ⟨ε, hε, _, e⟩ := k 1 one_pos
  rw [zero_mul, add_zero] at e
  obtain ⟨S, D, m⟩ := hx.exists_mesh hp hc {w, w+t, w-t} hε
  have v := (m.code.hard_ends w).1
  have s := m.code.core.neutral.bundle.good
  refine ⟨_, _, m.neutral, m.rank, v.core, fun z => le_of_mul_le_mul_left ?_ ht⟩
  have a := (m.code.popt_tr_le Pens.empty_nonneg (by simp) v z w).mpr
    ((s.restrict_le D).closedLaw.PHi_opt Pens.empty_nonneg w)
  rw [trPens_empty] at a
  exact (m.compare hx hp hc ht (opt z) a).trans e

open Set

lemma Code.interval_ends {a b} (ha : R.action.Code A a) (hb : R.action.Code A b)
    (l : a ≤ b) (hp : p.Nonneg) (hc : ∀ i, R.action.Code A (p.tgt i)) (s : ℝ) :
    R.action.Code A (((W.D A).restrict (· ∈ Icc a b)).PHi p s) ∧
    R.action.Code A (((W.D A).restrict (· ∈ Icc a b)).PLo p s) := by
  let D := (W.D A).restrict (· ≤ b)
  have e : (W.D A).restrict (· ∈ Icc a b) = D.restrict (a ≤ ·) := by
    ext
    · exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    · rfl
  rw [e]
  have g : D.ClosedLaw := (ha.core.neutral.bundle.good.restrict_le b).closedLaw
  have ne : ∃ x, D.Reg x ∧ a ≤ x := ⟨a, ⟨ha.reg, l⟩, le_rfl⟩
  have i := g.restrict_ge ne
  have cl := R.action.isClosed_core A
  have lower (t : ℝ) : R.action.Core A ((D.restrict (a ≤ ·)).PLo p t) := by
    apply cl.mem_of_tendsto (g.tendsto_PLo_push hp ne t)
    filter_upwards [eventually_ge_atTop 0] with w hw
    refine (hb.soft_lower (hp.push hw a) ?_ _).core
    rw [Pens.tgt_push]
    exact fun | .inl j => hc j | .inr _ => ha
  refine ⟨⟨?_, (i.PHi_reg hp s).1.1⟩, lower s, (i.PLo_reg hp s).1.1⟩
  exact cl.mem_of_tendsto
    (i.popt_right hp tendsto_id (Eventually.of_forall (i.PLo_opt hp))) (Eventually.of_forall lower)

end Soft
end OAI.NumberTheory.BSD.RADCOM.CoreAction

namespace OAI.NumberTheory.BSD.RADCOM.C08

public theorem optimizerTheory [TensorPressureTheory] [CoreTheory] [SectionTheory]
    [C09.SoftHard.Service.{0}] : OptimizerTheory where
  optimal R := by
    intro _ _
    let := CoreAction.mesh_scaling R
    exact { ends := fun ha hb l _ _ hp hc t => ha.interval_ends hb l hp hc t }

end OAI.NumberTheory.BSD.RADCOM.C08
