module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Stages
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Round
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Lim
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor

/-!
# Compactness for splitting

In an unrestricted limit with diagonal, solve both problems.
Bring back by fixed-parameter returns.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Round
open Sheet MeasureTheory Coh OAI.NumberTheory.HeckeWeil.AR Filter TopologicalSpace
open Sheet.Map.UPLink
open scoped Topology

section

variable {U : Ultrafilter ℕ} {W V : Coh} [W.Core] [V.Core]

private lemma clear_mul {A B : W.C.Ob} {x y} (h : W.Clear A x) (k : W.Clear B y) :
    W.Clear (A*B) (x*y) :=
  ⟨h.reg.mul k.reg, h.neutral.mul k.neutral, by rw [h.reg.deg_mul k.reg, h.eq, k.eq]; simp⟩

private lemma clear_cyl {P B : W.C.Ob} (p : W.Neutral P) (b : W.Neutral B) {y}
    (hy : W.Clear (P*B) y) : W.Clear (P*B*B) (gcyl B P B y) := by
  have t := clear_mul b.clear_full hy
  rw [← mul_assoc] at t
  exact t.map ((W.isom_swap b.bundle p.bundle).toIntegral.mul (W.integral_id b.bundle))
    ((p.mul b).mul b)

/-! ## Descent -/

variable [UPTheory] {L : Limit U (fun _ => W) V}

omit [W.Core] [V.Core] in
private lemma cost_limit (p a b : L.BLink) {x y : ℕ → W.G.Cut} {x' y' : V.G.Cut}
    (hx : (p.g * a.g).Cut x x') (hy : (p.g * b.g).Cut y y') :
    Tendsto (fun n ↦ cost (p.src n) (a.src n) (x n) (b.src n) (y n)) U
      (𝓝 (cost p.tgt a.tgt x' b.tgt y')) := by
  have l := hx.mul (Cut.full b.g)
  have m := (Cut.full a.g).mul hy
  rw [← mul_assoc] at m
  have r := ((Arr.swap a.g p.g).mul (Arr.id b.g)).map m
  unfold cost gcyl gen
  rw [p.eta_tgt, a.eta_tgt, b.eta_tgt]
  refine (l.dist r).congr' ?_
  filter_upwards [p.eta_src, a.eta_src, b.eta_src] with n h k e
  rw [h,k,e]
  rfl

private lemma clear_limit (a : L.BLink) {y : ℕ → W.G.Cut} (h : ∀ n, W.Clear (a.src n) (y n)) :
    ∃ y', V.Clear a.tgt y' ∧ a.g.Cut y y' := by
  have c := a.cut_self (.of_forall fun n ↦ (h n).reg.toHost)
  obtain ⟨r, d⟩ := a.relax.lower c (.of_forall fun n ↦ (h n).reg)
    (tendsto_const_nhds.congr fun n ↦ (h n).eq.symm)
  exact ⟨_, Reg.clear_of_nonneg r (a.neutral (.of_forall fun n ↦ (h n).neutral)) d, c⟩

private lemma spec_limit (b : L.BLink) (h : ∀ n, Spectator (b.src n)) : Spectator b.tgt :=
  ⟨b.neutral (.of_forall fun n ↦ (h n).neutral),
   tendsto_nhds_unique b.r (tendsto_const_nhds.congr fun n ↦ (h n).rank.symm)⟩

private lemma descLimits [FreeUl U] [W.Scaled] (D : L.Const) (ret : Returns D.toStrong) :
    DescLimits W where
  mul := Neutral.mul
  clear_bot := Neutral.clear_bot
  clear_inf_sup _ h k := ⟨h.inf k, h.sup k⟩
  right _ a h := clear_mul h a.clear_full
  cyl a b := clear_cyl a b
  scale h := by
    obtain ⟨S, _, _, n, -, r, -⟩ := Scaled.exists_scale (W := W) _ h
    exact ⟨S, n, r⟩
  limit {P A x} hp ha hx B y h k := by
    have adm : Adm U (fun _ ↦ W) B := .of_neutral (.of_forall fun n ↦ (h n).neutral)
      ⟨1, .of_forall fun n ↦ (h n).rank.le⟩
    let p := D.blink hp.bundle
    let a := D.blink ha.bundle
    let b := L.bLink adm
    have xx := D.const_cut hx.split_le_mul
    rw [D.link_mul] at xx
    obtain ⟨z, t, yy⟩ := clear_limit (p*b) k
    obtain ⟨C, w, hc, hw, l, e⟩ := desc D.toStrong ret hx ⟨b.tgt, z, spec_limit b h, t, rfl, rfl⟩
    refine ⟨_, _, hc, hw, U, inferInstance, FreeUl.le_atTop U, ?_, ?_⟩
    · rw [l]; exact yy.len
    · rw [e]; exact cost_limit p a b xx yy

/-! ## Duels -/

private structure Align (a : L.BLink) (A : ℕ → W.C.Ob) (A' : V.C.Ob) : Prop where
  src : a.src = A
  tgt : a.tgt = A'
  neutral : V.Neutral A'

variable {a b : L.BLink} {A B : ℕ → W.C.Ob} {A' B' : V.C.Ob}

omit [W.Core] [V.Core] in
private lemma Align.s (h : Align a A A') :
    ∀ᶠ n in U, a.g.src n = gen (A n) := by
  rw [← h.src]; exact a.eta_src.mono fun _ e ↦ e.symm

omit [W.Core] [V.Core] in
private lemma Align.t (h : Align a A A') : a.g.tgt = gen A' := by
  rw [← h.tgt]; exact a.eta_tgt.symm

private lemma unit_align (L : Limit U (fun _ ↦ W) V) (h : ∀ n, W.Bundle (A n))
    (l : Tendsto (fun n ↦ W.slope (A n)) U (𝓝 1)) :
    ∃ a : L.BLink, ∃ A', Align a A A' ∧ V.slope A' = 1 := by
  let a := L.bLink ⟨.of_forall h, .of_tendsto l⟩
  have e := tendsto_nhds_unique a.slope l
  refine ⟨a, a.tgt, ⟨rfl, rfl, ?_⟩, e⟩
  rw [Neutral, a.bundle_tgt.semi_iff, e]
  simp [SLaw.lower_iff, SLaw.upper_iff]

variable {G : Type} [MeasurableSpace G] [TopologicalSpace G] [MetrizableSpace G]
  [CompactSpace G] [BorelSpace G]

omit [W.Core] in
private lemma label_limit (a : L.BLink) (ha : V.Neutral a.tgt)
    {X : ℕ → W.G.Ob} {Y : V.G.Ob} (e : Y = gen a.tgt)
    {M : ∀ n, Label (X n).End G} (h : ∀ n, (M n).IntegralOn (a.src n)) :
    ∃ N : Label Y.End G, N.IntegralOn a.tgt ∧ a.g.Lim M N := by
  have eq : Y = a.g.tgt := e.trans a.eta_tgt
  clear e
  subst Y
  obtain ⟨N, l⟩ := a.g.exists_lim_compact (a.eta_src.mono fun n g ↦ ((h n).obj.trans g).symm) M
  have clear (s) (hs : ContinuitySet N.law s) : V.Clear a.tgt (N.cut s) :=
    (a.integral a (l.proj hs) (.of_forall fun n ↦ (h n).proj s)).clear_im ha ha
  exact ⟨_, .of_clear_generator ha a.eta_tgt.symm (ContinuitySet.generate N.law).symm
    (fun _ hs ↦ ⟨clear _ hs, clear _ (ContinuitySet.compl hs)⟩), l⟩

private lemma edge_limit (ha : Align a A A') (hb : Align b B B')
    {M : ∀ n, Label (gen (A n) * gen (B n)).End G}
    (h : ∀ n, (M n).IntegralOn (A n * B n)) :
    ∃ N : Label (gen A' * gen B').End G, N.IntegralOn (A'*B') ∧ (a.g*b.g).Lim M N := by
  obtain ⟨rfl, rfl, n⟩ := ha
  obtain ⟨rfl, rfl, k⟩ := hb
  exact label_limit (a*b) (n.mul k) (gen_mul _ _).symm h

variable [Group G] [ContinuousMul G] [StandardBorelSpace G]
  {o : Root W G} {p : Root V G}

private lemma shore (hp : p.Valid) (ha : Align a (fun _ ↦ o.A) p.A)
    (z : (a.g*a.g).Lim (fun _ ↦ o.Z) p.Z)
    (s : ℕ → Shore o) (h : ∀ n, (s n).Valid)
    (l : Tendsto (fun n ↦ W.slope (s n).B) U (𝓝 1)) :
    ∃ b : L.BLink, ∃ t : Shore p, t.Valid ∧ V.slope t.B = 1 ∧
      Align b (fun n ↦ (s n).B) t.B ∧ (a.g*b.g).Lim (fun n ↦ (s n).U) t.U := by
  obtain ⟨b, B, hb, e⟩ := unit_align L (fun n ↦ (h n).bundle) l
  obtain ⟨M, i, g⟩ := edge_limit ha hb (fun n ↦ (h n).integral)
  exact ⟨b, ⟨B, M⟩, ⟨hp, hb.neutral.bundle, i,
    z.triangle g g ha.s ha.t ha.s ha.t hb.s hb.t (.of_forall fun n ↦ (h n).triangle)⟩, e, hb, g⟩

omit [UPTheory] [TopologicalSpace G] [MetrizableSpace G] [CompactSpace G] [BorelSpace G]
  [ContinuousMul G] [StandardBorelSpace G] in
private lemma nonzero {d : Duel p} (h : d.Valid) (l : V.slope d.l.B = 1)
    (r : V.slope d.r.B = 1) : p.game.law d ≠ 0 := by
  intro e
  have q : d.V.law = 0 := congrArg FiniteMeasure.toMeasure e
  have t := d.V.len_proj MeasurableSet.univ
  rw [← Label.len_cut, Label.cut_univ, q, measureReal_zero] at t
  change (gen d.l.B * gen d.r.B).rk = 0 at t
  rw [Ob.rk_mul] at t
  change V.r _ * V.r _ = 0 at t
  rw [← h.left.bundle.slope_mass, ← h.right.bundle.slope_mass, l, r, SLaw.mass_one,
    mul_one] at t
  exact one_ne_zero t

private lemma duel_limit (hp : p.Valid) (ha : Align a (fun _ ↦ o.A) p.A)
    (z : (a.g*a.g).Lim (fun _ ↦ o.Z) p.Z)
    (w : ℕ → Duel o) (h : ∀ n, (w n).Valid)
    (l : Tendsto (fun n ↦ W.slope (w n).l.B) U (𝓝 1))
    (r : Tendsto (fun n ↦ W.slope (w n).r.B) U (𝓝 1)) :
    ∃ μ, Success p μ ∧ Tendsto (fun n ↦ o.game.prob (w n)) U (𝓝 μ) := by
  obtain ⟨b, s, hs, es, hb, g⟩ := shore hp ha z _ (fun n ↦ (h n).left) l
  obtain ⟨c, t, ht, et, hc, k⟩ := shore hp ha z _ (fun n ↦ (h n).right) r
  obtain ⟨M, i, f⟩ := edge_limit hb hc (fun n ↦ (h n).integral)
  let d : Duel p := ⟨s, t, M⟩
  have hd : d.Valid := ⟨hs, ht, i, g.triangle f k ha.s ha.t hb.s hb.t hc.s hc.t
    (.of_forall fun n ↦ (h n).triangle)⟩
  have lim : Tendsto (fun n ↦ o.game.law (w n)) U (𝓝 (p.game.law d)) :=
    WeakLimit.tendsto f.weakLimit
  exact ⟨_, ⟨d, hd, es, et, rfl⟩, FiniteMeasure.tendsto_normalize_of_tendsto lim
    (nonzero hd es et)⟩

private lemma get [FreeUl U] [W.Scaled] (D : L.Const) (ret : Returns D.toStrong) :
    Compactness W where
  desc := descLimits D ret
  duel {G} _ _ _ _ _ _ _ {o} w h l r := by
    let := metrizableSpaceMetric G
    have : PolishSpace G := inferInstance
    have ho := (h 0).left.root
    obtain ⟨p, hp, e, back⟩ := duel ret ho
    let b := D.blink ho.neutral.bundle
    have ha : Align b (fun _ ↦ o.A) p.A := ⟨rfl, e.left, hp.neutral⟩
    have z : (b.g*b.g).Lim (fun _ ↦ o.Z) p.Z := by
      refine Lim.mk' fun s _ ↦ ?_
      have g := D.const_arr (o.Z.on_proj s)
      rw [D.link_mul, e.proj] at g
      exact g
    have le := FreeUl.le_atTop U
    obtain ⟨μ, ok, lim⟩ := duel_limit hp ha z w h (l.mono_left le) (r.mono_left le)
    obtain ⟨d, hd, el, er, rfl⟩ := back μ ok
    exact ⟨d, hd, el, er, U, inferInstance, le, lim⟩

end

public theorem compactTheory [UPTheory] [Limit.Theory.{0}] [Limit.DiagTheory.{0}]
    [ReturnTheory.{0}] : CompactTheory where
  compact W _ _ _ _ _ := by
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
    obtain ⟨V, _, ⟨L⟩⟩ := Limit.Theory.exists_limit U (fun _ ↦ W)
    exact get L.const (ReturnTheory.returns _ _)

end OAI.NumberTheory.BSD.RADCOM.Split.Round
