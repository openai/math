module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrefixAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
public import OAI.NumberTheory.Langlands.Prior
public import OAI.NumberTheory.Langlands.BlochKato.TP.Descent
public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.BlochKato.TP.KnobDepthAPI.DepthAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Guarding
public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeLaw
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TotalZero
import OAI.NumberTheory.Langlands.BlochKato.TP.GentleOps
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Split against a pin; native one-seam H¹ vanishing
-/

noncomputable section

/-!
## From trace-depth guard to a lattice inclusion

If W is lower to full depth d everywhere that a torsion obstruction is
supported and the obstruction Done at d, W misses the obstruction.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof

open ArithmeticIntersections Arith TraceKit
open scoped Ac

variable {R : Arith} {X Y : R.C} {v : R.Place} (e : v.Eval)

variable [R.PrefixKit]

private lemma trace_bundle' (X : R.C) [hx : IsBundle X] (d) :
    e.trace X d = R.rk X * max d 0 :=
  trace_bundle e ⟨X, _, IsoA.refl _, hx⟩ d

private lemma lower_pull [IsBundle X] (A B : Sb X) [IsBundle A.obj] [IsBundle A.quot]
    {d} (h : e.Lower B d) :
    e.Lower (A.incl.pull B) d := by
  let f := A.incl ≫ₐ B.proj
  have hk : A ≤ (B.proj ≫ₐ f.range.proj).ker := by
    rw [Mor.ker_seq, Sb.ker_proj, ← Mor.push_le_iff]
    simp [f, Mor.range_seq]
  have hep : (A.desc _ hk).Epic := by
    apply Mor.Epic.of_seq (f := A.proj)
    rw [Sb.proj_desc]
    exact B.proj_epic.seq (Sb.proj_epic _)
  have l := trace_short e f.range.short d
  have l' := trace_le_of_epic e hep d
  have hf : f.ker = A.incl.pull B := by simp [f, Mor.ker_seq]
  rw [show e.trace B.quot d = _ from h,
    ← trace_iso e f.quotKerIsoRange, hf, trace_bundle'] at l
  rw [trace_bundle' e A.quot, R.rk_quot] at l'
  apply le_antisymm (trace_le_of_epic e (Sb.proj_epic _) _)
  rw [trace_bundle']
  linarith only [l, l']

private lemma lower_push (f : Mor X Y) (A : Sb X) {d} (h : e.Lower A d) :
    e.Lower (f.push A) d := by
  let r := v.reduce 0 d
  have eq (Z) (B : Sb Z) :
      e.trace (r.sub B).obj (width 0 d) = e.trace Z d - e.trace B.quot d := by
    rw [trace_eq_len e ((v.killed_reduce ..).of_monic (r.sub B).incl_monic)]
    simpa only [sub_zero] using PrefixKit.len_reduce_sub e 0 d B
  let S := r.sub A
  let g := S.incl ≫ₐ r.map f
  have l := trace_le_of_epic e g.factor_epic (width 0 d)
  have hr : g.range = r.sub (f.push A) := by
    rw [(v.reduce_rightExact 0 d).sub_push]
    simp [g, S, r, Mor.range_seq]
  rw [hr, eq, eq] at l
  apply le_antisymm (trace_le_of_epic e (Sb.proj_epic _) _)
  linarith only [l, show e.trace A.quot d = _ from h]

private lemma loss_vanish (A : Sb X) {d} (hd : e.Done X d)
    (h : e.Lower A d) : e.loss A.obj = 0 := by
  have l := e.trace_le_loss A.quot d
  rw [show e.trace A.quot d = _ from h] at l
  apply nonpos_iff_eq_zero.mp
  rw [← ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (e.trace X d)) ENNReal.ofReal_ne_top,
    zero_add]
  calc
    _ ≤ e.loss A.obj + e.loss A.quot := by gcongr
    _ = _ := by rw [← loss_short e A.short, hd.loss]

/-- The split implication. A is the old kernel, S the sum of two refined
kernels. B is an auxiliary vanishing condition paying for this split. -/
public theorem guard_price [R.TotalOnKit] [IsBundle X]
    {ι : Type} (p : ι → R.Place) (hp : Pairwise fun i j ↦ (p i).Coprime (p j))
    (A B S : Sb X) [IsBundle A.quot]
    (ht : IsTorsion (S.proj.push A).obj)
    (hr : residual p (S.proj.push A).obj = 0)
    (cover : ∀ i (e : (p i).Eval), ∃ d, e.Lower B d ∧ e.Done (S.proj.push A).obj d) :
    A ⊓ B ≤ S := by
  let f := A.incl ≫ₐ S.proj
  have eq : S.proj.push A = f.range := by simp [f, Mor.range_seq]
  rw [eq] at ht hr cover
  let W := f.factor.push (A.incl.pull B)
  have vanish (i) : (p i).total W.obj = 0 := by
    rw [Place.total_zero_iff]
    intro e
    obtain ⟨d, hd, hd'⟩ := cover i e
    have hw : e.Lower W d := lower_push e _ _ (lower_pull e A B hd)
    rw [Place.Eval.Done, loss_vanish e W hd' hw]
    exact bot_le
  have bot : W = ⊥ := by
    apply R.eq_bot_of_deg_eq_zero
    have h := TotalKit.isBoundedSize_residual hp
    have hr' : residual p W.obj = 0 := by
      linarith only [h.add W.short, hr, h.nonneg W.quot, h.nonneg W.obj]
    simpa [Arith.residual, vanish] using hr'
  have l : S.proj.push (A ⊓ B) = ⊥ := by
    have h : f.range.incl.push W = ⊥ := by rw [bot, Mor.push_bot]
    dsimp only [W] at h
    rw [← Mor.seq_push, Mor.factor_incl] at h
    simpa only [f, Mor.seq_push, Mor.push_pull, Sb.range_incl, inf_comm] using h
  simpa using (Mor.push_le_iff.mp l.le)

end OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof

/-!
## Deterministic peeling lemma for PC4

A quantity g on profiles. Given the step inequality for modification
under disjoint supports (see `peel`), `g F ≤ g N` by interpolating along
the grid `S(t) = t N ⊔ F`. The error of a step is controlled by a tent's
mass, and *telescopes* against the potential `φ(t) = C * mass (S(t+δ) - S(t))`.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Roof

open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {q : LieQuotient K} {F : Profile K} {r : ℝ}

private lemma tent {a b h : ℝ} (hh : 0 ≤ h) :
    let s := max a b
    let s' := max (a + h) b
    let i := max (s' - s) 0
    let j := max (max (a + h + h) b - s') 0
    let t := a + max (j - i) 0
    s + i = s' ∧ i ≤ j ∧ t ≤ s ∧ min (max (s - t) 0) i = 0 := by
  grind

private def s (P : Roof R q F r) (t : ℝ≥0) : Profile K := t • P.N ⊔ F

private def inc (P : Roof R q F r) (t δ : ℝ≥0) : Profile K :=
  P.s (t + δ) - P.s t

variable (P : Roof R q F r) (g : Profile K → ℝ) (C : ℝ)

private lemma s_step
    (step : ∀ (t : ℝ≥0), t ≤ 1 → ∀ (D H I : Profile K),
      t • P.N ≤ D → P.Safe D 10 → P.Safe H 10 → P.Safe I 10 → H ⊓ I = 0 →
      g (D + H) ≤ g (D + H + I) + C * (D.mass - (t • P.N).mass))
    {t δ : ℝ≥0} (h : t + δ ≤ 1) :
    g (P.s t) + C * (P.inc t δ).mass ≤
      g (P.s (t + δ)) + C * (P.inc (t + δ) δ).mass := by
  let i := P.inc t δ
  let j := P.inc (t + δ) δ
  let d := t • P.N + (j - i)
  have main (x) :
      P.s t x + i x = P.s (t + δ) x ∧ i x ≤ j x ∧ d x ≤ P.s t x ∧
        min (max (P.s t x - d x) 0) (i x) = 0 := by
    simp only [i, j, d, inc, s, add_smul, Profile.sup_apply, Profile.add_apply, Profile.sub_apply]
    exact tent ((δ • P.N).nonneg x)
  have hi : P.s t + i = P.s (t + δ) := by
    ext x; exact (main x).1
  have hij : i ≤ j := fun x ↦ (main x).2.1
  have hd : d + (P.s t - d) = P.s t := by
    rw [add_comm, Profile.sub_add_eq_sup, sup_eq_left]
    exact fun x ↦ (main x).2.2.1
  have ht : t ≤ 1 := le_self_add.trans h
  have a := P.smul P.roof ht
  have a' := P.smul P.roof h
  have u : P.Safe (P.s t) 1 := P.sup a P.self
  have v : P.Safe (P.s (t + δ)) 1 := P.sup a' P.self
  have w : P.Safe (P.s (t + δ + δ)) 2 := by
    rw [s, add_smul]
    exact P.sup (P.add a' (P.smul P.roof (le_add_self.trans h))) P.self
  have si : P.Safe i 2 := P.sub v u
  have sj : P.Safe j 3 := P.sub w v
  have sd : P.Safe d 6 := P.add a (P.sub sj si)
  have hs := step t ht d (P.s t - d) i
    (fun x ↦ le_add_of_nonneg_right ((j - i).nonneg x))
    (P.increase sd (by decide))
    (P.increase (P.sub u sd) (by decide))
    (P.increase si (by decide))
    (by ext x; exact (main x).2.2.2)
  rw [hd, hi] at hs
  dsimp only [d] at hs
  rw [Profile.mass_add, Profile.mass_sub_of_le hij] at hs
  linarith only [hs]

public theorem peel (hC : 0 ≤ C)
    (step : ∀ (t : ℝ≥0), t ≤ 1 → ∀ (D H I : Profile K),
      t • P.N ≤ D → P.Safe D 10 → P.Safe H 10 → P.Safe I 10 → H ⊓ I = 0 →
      g (D + H) ≤ g (D + H + I) + C * (D.mass - (t • P.N).mass)) :
    g F ≤ g P.N := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (C * P.N.mass / ε)
  have npos : (0 : ℝ) < n :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg hC (Profile.mass_nonneg _)) hε.le) hn
  let δ : ℝ≥0 := (n : ℝ≥0)⁻¹
  have hd : (n : ℝ≥0) * δ = 1 := mul_inv_cancel₀ (by exact_mod_cast npos.ne')
  have grid (k : ℕ) (hk : k ≤ n) :
      g F ≤ g (P.s (k * δ)) + C * (P.inc (k * δ) δ).mass := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      have h : P.s 0 = F := by
        rw [s, zero_smul, sup_eq_right]
        exact F.nonneg
      rw [h]
      exact le_add_of_nonneg_right (mul_nonneg hC (Profile.mass_nonneg _))
    | succ k ih =>
      apply (ih (by omega)).trans
      have h : (k.succ : ℝ≥0) * δ ≤ 1 := by
        rw [← hd]; gcongr
      rw [Nat.cast_succ, add_mul, one_mul] at h ⊢
      exact P.s_step g C step h
  apply (grid n le_rfl).trans
  have hone : P.s 1 = P.N := by
    rw [s, one_smul, sup_eq_left.mpr P.le]
  have he : P.s (1 + δ) = P.N + δ • P.N := by
    rw [s, add_smul, one_smul, sup_eq_left]
    exact P.le.trans (fun x ↦ le_add_of_nonneg_right ((δ • P.N).nonneg x))
  rw [hd, inc, he, hone, Profile.mass_sub_of_le _, Profile.mass_add, add_sub_cancel_left,
    Profile.mass_smul]
  · gcongr
    dsimp only [δ]
    push_cast
    rw [mul_left_comm, ← div_eq_inv_mul, div_le_iff₀ npos]
    linarith only [(div_lt_iff₀ hε).mp hn]
  · exact fun x ↦ le_add_of_nonneg_right ((δ • P.N).nonneg x)

public theorem euler_lipschitz {u v : ℝ} (hu : 0 ≤ u)
    {A D : Profile K} {a d}
    (ha : P.Safe A a) (ha' : a ≤ 100) (hd : P.Safe D d) (hd' : d ≤ 100)
    (hle : A ≤ D) :
    ((u - A.mass) * (v - A.moment) - R.energy A) -
      ((u - D.mass) * (v - D.moment) - R.energy D) ≤
    ((u + 1) * P.C + v) * (D.mass - A.mass) := by
  have hν := Profile.moment_le_moment hle
  have h := P.variation ha ha' hd hd' hle
  have hE : R.energy D - R.energy A ≤ P.C * (D.mass - A.mass) := by
    linarith only [h, hν, le_abs_self (R.energy D - R.energy A)]
  have hm : D.moment - A.moment ≤ P.C * (D.mass - A.mass) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans h
  have hp : A.mass * A.moment ≤ D.mass * D.moment :=
    mul_le_mul (Profile.mass_le_mass hle) hν A.moment_nonneg D.mass_nonneg
  linarith only [hE, mul_le_mul_of_nonneg_left hm hu, hp]

end OAI.NumberTheory.Langlands.BlochKato.TP.Roof

/-! ## Native split and peeling -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof
open ArithmeticIntersections FundamentalCurve Arith Tower
open scoped NNReal

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]

variable (T) in
public structure Dial [HaveLevelContact] : Prop where
  read (p : Pin) (i : Option Nat.Primes) (e : (B.compact i).Eval) :
    p.asEval e = p ((Level.full : T.Level).compactPt i e).asPlacePt.pinPoint
  orbit {q : LieQuotient T.K} {p : Pin} (hp : p.Fits q)
      (i : Option Nat.Primes) (e : (B.compact i).Eval) (a : TimeGroup T.K) :
    p.asDate (TimeGroup.map q.proj a • (Level.lie q).compactPt i e) =
      p (a • ((Level.full : T.Level).compactPt i e).asPlacePt).pinPoint

variable [HaveContactGuard] [KnobDepthAPI] [HaveGuardDescent]
  [B.R.PrefixKit] [B.R.TotalOnKit]
  {R : Rates T.K} (D : Dial T) (τ : Tariffs R)
  {q : LieQuotient T.K}

include D τ in
public lemma split_kernel (X : Deck q) {P F G : Profile T.K} {Y : Pin}
    (hp : GentleAt q P) (hf : GentleAt q F) (hg : GentleAt q G)
    (hdis : F ⊓ G = 0) (hy : 0 ≤ Y) (pay : Seal F G Y)
    (hw : (P + F + G).mass < X.w) :
    X.ink P ⊓ X.blank Y ≤ X.ink (P + F) ⊔ X.ink (P + G) := by
  have reg {H} (h : GentleAt q H) : X.label.RegularLsc (drop q H) :=
    ⟨(τ.firm X h).regular, (h.onLevel.continuous_drop.mpr h.continuous).lowerSemicontinuous⟩
  have braid : X.label.BraidOK X.w (drop q P) (drop q F) (drop q G) := by
    refine ⟨reg hp, reg hf, reg hg, ?_, ?_⟩
    · rw [← hf.onLevel.drop_inf hg.onLevel, hdis, drop_zero]
    · rw [add_right_comm, ← hp.onLevel.drop_add hf.onLevel,
        ← (hp.add hf).onLevel.drop_add hg.onLevel,
        ((hp.add hf).add hg).onLevel.mass_drop]
      exact hw
  have safe := (HaveContactGuard.guard X.valid braid).1
  have price :
      X.label.guardCost X.w (drop q P) (drop q F) (drop q G) =
      ((X.ink (P + F) ⊔ X.ink (P + G)).proj.push (X.ink P)).obj := by
    unfold Deck.ink Deck.ker
    rw [hp.onLevel.drop_add hf.onLevel, hp.onLevel.drop_add hg.onLevel]
    rfl
  rw [price] at safe
  have : IsBundle (X.ink P).quot := X.source.bundle_sat_quot _
  refine guard_price B.compact (HaveCompact.coprime B) _ _ _ safe.torsion safe.residual ?_
  intro i e
  refine ⟨_, KnobDepthAPI.lower T X.source Y hy i e, ?_⟩
  rw [D.read]
  let x := ((Level.full : T.Level).compactPt i e).asPlacePt
  obtain ⟨U, hc, hu⟩ := (HaveGuardDescent.descend q).cap
    _ _ (pay x) hf.continuous hg.continuous hf.onLevel.drop_apply hg.onLevel.drop_apply
  apply safe.done i e hc (hy _)
  rw [Level.contact_eq_contactOn]
  exact hu

variable [MasterAPI] {f : Profile T.K} {r : ℝ} (P : Roof R q f r)
  (X : Deck q) (hr : 0 ≤ r) (hx : r < X.w)

section
omit [KnobDepthAPI] [HaveGuardDescent] [B.R.PrefixKit] [B.R.TotalOnKit]
include τ hr hx

private lemma cold {w} (hw : r / 2 < w)
    {s : ℝ≥0} (hs : s ≤ 1) :
    afterimage w (X.ink (s • P.N)) ≤ 0 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨U, V, hi, ⟨hu, um, un, ue⟩, hv, vm, vn, ve⟩ :=
    P.tiny hs (ε / 2) (by positivity)
  rw [← hi]
  have tu := τ.ticket X hu (by linarith)
  have tv := τ.ticket X hv (by linarith)
  apply (X.fade_inf hu.onLevel hv.onLevel
    ((Profile.mass_sup_le_add U V).trans (by linarith))
    tu.rational tv.rational _).trans
  have lu := tu.fade_le
    (hu.onLevel.continuous_drop.mpr hu.continuous).lowerSemicontinuous
    (show U.moment ≤ w by linarith)
  have lv := tv.fade_le
    (hv.onLevel.continuous_drop.mpr hv.continuous).lowerSemicontinuous
    (show V.moment ≤ w by linarith)
  linarith only [lu, lv, ue, ve]

private lemma warm {w} (hw : r / 2 < w)
    {s : ℝ≥0} (hs : s ≤ 1) {A} (ha : P.Safe A 10) (hle : s • P.N ≤ A) :
    afterimage w (X.ink A) ≤
      ((X.w + 1) * P.C + w) * (A.mass - (s • P.N).mass) := by
  have hu := P.smul P.roof hs
  have hm : A.mass < X.w := lt_of_le_of_lt (P.mass ha (by decide)) (by linarith)
  have ta := τ.ticket X (P.gentleAt ha) hm
  have tu := τ.ticket X (P.gentleAt hu) ((Profile.mass_le_mass hle).trans_lt hm)
  have hx' := hr.trans hx.le
  have cap : B.R.capacity w (X.ink A).obj ≤
      B.R.capacity w (X.ink (s • P.N)).obj := by
    apply B.R.capacity_mono
    have h := X.ink_sup hx' tu.level ta.level tu.rational ta.rational
    rw [sup_eq_right.mpr hle] at h
    exact inf_eq_right.mp h.symm
  apply le_trans _ (P.euler_lipschitz hx' hu (by decide) ha (by decide) hle)
  rw [← tu.chi, ← ta.chi]
  exact sub_le_sub (cap.trans (sub_nonpos.mp (cold τ P X hr hx hw hs))) le_rfl

end

omit [KnobDepthAPI] [HaveGuardDescent] [B.R.PrefixKit] [B.R.TotalOnKit] [MasterAPI]
  [HaveContactGuard] [B.Valid] [T.Valid] in
public lemma split_sup (A : Profile T.K) {H I : Profile T.K} (h : H ⊓ I = 0) :
    (A + H) ⊔ (A + I) = A + H + I := by
  ext x
  have hx := congrArg (fun f : Profile T.K ↦ f x) h
  change min (H x) (I x) = 0 at hx
  change max (A x + H x) (A x + I x) = A x + H x + I x
  grind

include D τ P hr hx in
private lemma clear (b : BlankLaw T) {v} (hv : r < v) :
    afterimage v (X.ink f) ≤ 0 := by
  have hw : r / 2 < v - Pin.width P.Y := by linarith [P.width]
  have hx' := hr.trans hx.le
  have hcold : afterimage v (X.ink P.N) ≤ 0 := by
    simpa only [one_smul] using cold τ P X hr hx (show r / 2 < v by linarith)
      (show (1 : ℝ≥0) ≤ 1 from le_rfl)
  apply le_trans _ hcold
  apply P.peel (fun a ↦ afterimage v (X.ink a))
    ((X.w + 1) * P.C + (v - Pin.width P.Y))
    (add_nonneg (mul_nonneg (by linarith) P.C_nonneg) (by linarith))
  intro t ht A H I hle a h i hdis
  have ga := P.gentleAt a
  have gh := P.gentleAt h
  have gi := P.gentleAt i
  have ra := τ.rational X hx' ga
  have split := split_kernel D τ X ga gh gi hdis P.Y_nonneg
    (P.seals h (by decide) i (by decide) hdis)
    ((P.mass (P.add (P.add a h) i) (by decide)).trans_lt (by linarith))
  have fiber : X.source.fiber (X.ink A ⊓ X.blank P.Y) = X.ker A := by
    rw [Bundle.fiber_inf, b.fiber X P.Y_nonneg, inf_top_eq]
    exact ra.fiber_sat
  have step := X.fade_step hx' (ga.add gh).onLevel (ga.add gi).onLevel ga.onLevel
    (fun x ↦ le_add_of_nonneg_right (H.nonneg x)) (fun x ↦ le_add_of_nonneg_right (I.nonneg x))
    (τ.rational X hx' (ga.add gh)) (τ.rational X hx' (ga.add gi))
    _ split fiber v
  rw [split_sup A hdis, b.fade X P.Y_nonneg ra] at step
  exact step.trans (add_le_add le_rfl (warm τ P X hr hx hw ht a hle))

include D τ in
public theorem light (e : T.EdgeCosts R) (b : BlankLaw T) : LampLaw R where
  toTariffs := τ
  mass {_ _ _} h := by
    obtain ⟨p⟩ := e.roof h
    linarith only [h.nonneg, p.mass p.self (by decide)]
  light {_} x {_ _ _} h hx hv := by
    obtain ⟨p⟩ := e.roof h
    exact le_antisymm (clear D τ p x h.nonneg hx b hv) (afterimage.nonneg ..)

end OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof
