module

public import OAI.NumberTheory.BSD.C08.Persist.EMap
public import OAI.NumberTheory.BSD.C08.Persist.KernelMap
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Kernel
public import OAI.NumberTheory.BSD.C03.Strong.Place
public import OAI.NumberTheory.BSD.Cat.ScaleDefs
public import OAI.NumberTheory.BSD.C08.Diag.Def
public import OAI.NumberTheory.BSD.C04.LocalEval.Pull
public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Amp
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.C03.Strong.Pressure
import OAI.NumberTheory.BSD.C03.Place.Link
import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {e : V.EMap V'} {F : AC.Map A A'} {c : ℝ}
variable {B : A.Bundle} {B' : A'.Bundle}

namespace PlaceEnv.EMap

/-- Conditions under which core cuts persist. -/
structure Persists (e : V.EMap V') (F : AC.Map A A') (c : ℝ) : Prop where
  compat : e.Compat F c
  place (p) : F.PlaceLink (V.place p) (V'.place p)
  vol : F.G.Scales c
  degree : F.Degree c 0
  neutral {B : A.Bundle} {B' : A'.Bundle} (l : F.Link B B') : B.Neutral → B'.Neutral

/-- Pull a sample back to the old category. -/
@[implicit_reducible] def sample (e : V.EMap V') (s : V'.Sample) : V.Sample :=
  ⟨s.n, s.p, e.pull s.p s.e⟩

namespace Pres

variable (h : e.Pres) {r : V.Sample → ℝ} {n : ℝ}
include h

theorem share (ht : V.Tame r n) :
    V'.share (r ∘ e.sample) n = V.share r n := by
  funext p
  unfold PlaceEnv.share
  have hr := (ht.int p).aestronglyMeasurable
  rw [← (h p).map_eq] at hr ⊢
  rw [integral_map (e.meas p).aemeasurable hr]
  rfl

theorem tame (ht : V.Tame r n) :
    V'.Tame (r ∘ e.sample) n :=
  ⟨fun p => ((h p).integrable_comp (ht.int p).aestronglyMeasurable).mpr (ht.int p),
    (h.share ht).symm ▸ ht.summable⟩

theorem total (ht : V.Tame r n) :
    V'.total (r ∘ e.sample) n = V.total r n := by
  unfold PlaceEnv.total
  rw [h.share ht]

end Pres

end PlaceEnv.EMap

variable {R : Rot V G}

/-- Pull back a germ along the evaluation map. -/
@[implicit_reducible] def Rot.Germ.pull (g : (R.map e).Germ) (h : e.Pres) : R.Germ where
  u := g.u.map e.sample
  θ := g.θ
  pu := g.pu
  tends := tendsto_map'_iff.mpr g.tends
  good r hr ht hz := tendsto_map'_iff.mpr <|
    g.good (r ∘ e.sample) (fun _ => hr _) (ht.mono fun _ => h.tame)
      (hz.congr' <| ht.mono fun _ htn => (h.total htn).symm)

namespace PlaceEnv.EMap.Persists

variable (h : e.Persists F c)
include h

theorem nonneg : 0 ≤ c := h.vol.nonneg

theorem pres : e.Pres := h.compat.pres

variable (l : F.Link B B')

include l in
theorem rank : B'.rank = c * B.rank :=
  l.fiber.vol_of_scales h.vol

theorem len (X : B.Cut) : HeckeWeil.AR.len (l.fiber.cut X) = c * HeckeWeil.AR.len X :=
  l.fiber.len_cut_of_scales h.vol X

theorem price {X : B.Cut} (hx : B.Good X) :
    B'.price (l.fiber.cut X) = c * B.price X := by
  rw [l.price_degree h.degree hx, zero_mul, add_zero]

theorem le_deg {X : B.Cut} {b : ℝ} (hb : (b : WithBot ℝ) ≤ B.deg X) :
    ((c * b : ℝ) : WithBot ℝ) ≤ B'.deg (l.fiber.cut X) := by
  have hx := (B.deg_ne_bot X).mp ((WithBot.bot_lt_coe _).trans_le hb).ne'
  rw [B.deg_eq hx, WithBot.coe_le_coe] at hb
  rw [B'.deg_eq (l.good hx), WithBot.coe_le_coe, h.price l hx]
  exact mul_le_mul_of_nonneg_left hb h.nonneg

theorem dist_cut (X Y : B.Cut) :
    dist (l.fiber.cut X) (l.fiber.cut Y) = c * dist X Y := by
  simp only [dist_eq_d1, d1, gap_eq, ← l.fiber.cut_inf, h.len l, mul_add, mul_sub]

theorem continuous_cut : Continuous l.fiber.cut :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, h.nonneg⟩)
    (fun X Y => (h.dist_cut l X Y).le)).continuous

theorem visible {X : B.Cut} (hx : B.Visible X) : B'.Visible (l.fiber.cut X) :=
  hx.extend (B'.closed_visible.preimage (h.continuous_cut l))
    (fun _ hy => (l.good hy).visible)

theorem cheap {f : ℝ → B.Cut} (hf : B.Cheap f) : B'.Cheap (fun t => l.fiber.cut (f t)) :=
  hf.map l.fiber.cut h.nonneg (fun X Y => (h.dist_cut l X Y).le)
    (fun _ hx => ⟨l.good hx, (h.price l hx).ge⟩)

/-! ## Links at samples -/

variable (s : V'.Sample)

/-- Reduction-cut map for a single sample. -/
abbrev link (b : ℝ) :
    F.C.Link ((V.place (e.sample s).p).R (b * (e.sample s).delta) B)
      ((V'.place s.p).R (b * s.delta) B') :=
  l.red (h.place s.p).bare (b * s.delta)

theorem cut_red (b : ℝ) (X : B.Cut) :
    (h.link l s b).cut ((e.sample s).red B b X) =
      s.red B' b (l.fiber.cut X) :=
  (h.place s.p).spec _ l rfl

theorem gap (b : ℝ) (x y : (e.sample s).Cut B b) :
    s.gap B' b ((h.link l s b).cut x) ((h.link l s b).cut y) =
      c * (e.sample s).gap B b x y := by
  unfold Sample.gap
  rw [h.compat.gap s.p s.e ((V.place s.p).isLocal_R _ _), mul_div_assoc]
  rfl

theorem d1 (b : ℝ) (x y : (e.sample s).Cut B b) :
    s.d1 B' b ((h.link l s b).cut x) ((h.link l s b).cut y) =
      c * (e.sample s).d1 B b x y := by
  unfold Sample.d1
  rw [h.compat.d1 s.p s.e ((V.place s.p).isLocal_R _ _), mul_div_assoc]
  rfl

theorem cut_proj {a b : ℝ} (hab : a ≤ b) (x : (e.sample s).Cut B b) :
    (h.link l s a).cut ((e.sample s).proj B hab x) =
      s.proj B' hab ((h.link l s b).cut x) := by
  have h' := mul_le_mul_of_nonneg_right hab s.delta_pos.le
  have r := h.place s.p
  have t : (h.link l s b).relHom (h.link l s a)
      ((V.place s.p).shorter h' _) ((V'.place s.p).shorter h' _) :=
    (r.bare.proj _ l.obj).cancel_right ((V'.place s.p).proj_surjective _ _)
      (r.bare.proj _ l.obj)
  exact t.map ((h.link l s b).rel_cut x)

end PlaceEnv.EMap.Persists

/-! ## Persistence of core -/

namespace Rot

variable {f : Z G → B.Cut} {X : B.Cut}

theorem Matches.persist (hf : R.Matches B f) (h : e.Persists F c) (l : F.Link B B') :
    (R.map e).Matches B' (fun z => l.fiber.cut (f z)) := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, c * δ ≤ ε := by
    rcases h.nonneg.eq_or_lt with hc|hc
    · exact ⟨1, zero_lt_one, by rw [← hc, zero_mul]; exact hε.le⟩
    · exact ⟨_, div_pos hε hc, (mul_div_cancel₀ ε hc.ne').le⟩
  obtain ⟨d, hd, hd'⟩ := hf δ hδ
  refine ⟨d, hd, fun g z b hb hbz => ?_⟩
  refine (eventually_map.mp (hd' (g.pull h.pres) z b hb hbz)).mono (fun s hs => ?_)
  rw [← h.cut_red l s, ← h.cut_red l s, h.d1]
  refine (mul_le_mul_of_nonneg_left hs h.nonneg).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hδε hb.le

theorem CoreFamily.persist (hf : R.CoreFamily B f) (h : e.Persists F c) (l : F.Link B B') :
    (R.map e).CoreFamily B' (fun z => l.fiber.cut (f z)) where
  neutral := h.neutral l hf.neutral
  visible z := h.visible l (hf.visible z)
  continuous := (h.continuous_cut l).comp hf.continuous
  cheap u := h.cheap l (hf.cheap u)
  aligns := hf.aligns.persist h l

theorem Core.persist (hx : R.Core B X) (h : e.Persists F c) (l : F.Link B B') :
    (R.map e).Core B' (l.fiber.cut X) :=
  ⟨_, hx.family.persist h l, by rw [tr_one]⟩

theorem Code.persist (hx : R.Code B X) (h : e.Persists F c) (l : F.Link B B') :
    (R.map e).Code B' (l.fiber.cut X) :=
  ⟨l.good hx.good, hx.core.persist h l⟩

theorem Core.persist_tr [CoreAPI] [R.EqDist] (hx : R.Core B X)
    (h : e.Persists F c) (l : F.Link B B') (z) :
    (R.map e).tr B' (l.fiber.cut X) z = l.fiber.cut (R.tr B X z) := by
  have := R.eqDist_map h.pres
  simpa only [tr_one] using (hx.family.persist h l).tr_eq z

end Rot

/-! ## Persistence of kernels -/

variable {T : Kernel A G} {T' : Kernel A' G}

namespace Kernel

theorem Focus.persist {f : Profile G} {z : Z G} {ε : ℝ} (hf : T.Focus f z ε)
    (h : e.Persists F c) (l : F.KLink T T') (hρ : T'.rho = c * T.rho) :
    T'.Focus f z ε :=
  { hf with
    cost := fun {w} hw => by
      rw [hρ, mul_assoc, ← mul_neg, ← l.cut_K]
      exact h.le_deg (l.tape w) (hf.cost hw) }

theorem Base.persist (hT : T.Base) (h : e.Persists F c) (hc : 0 < c)
    (l : F.KLink T T') (hρ : T'.rho = c * T.rho) :
    T'.Base where
  rho_pos := hρ.symm ▸ mul_pos hc hT.rho_pos
  neutral w := h.neutral (l.tape w) (hT.neutral w)
  rank w := by rw [h.rank (l.tape w), hT.rank, hρ, mul_assoc]
  rank_K w P := by rw [← l.cut_K, h.len, hT.rank_K, hρ, mul_assoc]
  K_sup w P Q := by rw [← l.cut_K, hT.K_sup, AddFun.Link.cut_inf, l.cut_K, l.cut_K]
  visible_K w P := by
    rw [← l.cut_K]
    exact h.visible (l.tape w) (hT.visible_K w P)
  focus z ε hε :=
    let ⟨f, hf⟩ := hT.focus z ε hε
    ⟨f, hf.persist h l hρ⟩

theorem crossGap_persist (h : e.Persists F c) (l : F.KLink T T') (w : ℝ)
    {a b : ℝ} (hab : a ≤ b) (P Q S : Profile G) (s : V'.Sample) (z : Z G) :
    T'.crossGap w hab P Q S s z = c * T.crossGap w hab P Q S (e.sample s) z := by
  unfold crossGap
  rw [← h.gap (l.tape w), h.cut_proj]
  simp only [AddFun.Link.cut_inf, h.cut_red, l.cut_K]

theorem Good.persist (hT : T.Good R) (h : e.Persists F c) (hc : 0 < c)
    (l : F.KLink T T') (hρ : T'.rho = c * T.rho) :
    T'.Good (R.map e) where
  toBase := hT.toBase.persist h hc l hρ
  eqDist := hT.eqDist.map h.pres
  cheap w P := by
    simp_rw [← l.cut_K]
    exact h.cheap (l.tape w) (hT.cheap w P)
  seed g w hw b d hd hdb x y a t u ha ht hu hxy hshort hfit hb hc' U hm hbd hband := by
    have hz := hT.seed (g.pull h.pres) w hw b d hd hdb x y a t u ha ht hu hxy hshort
      hfit hb hc' U hm hbd hband
    simp_rw [crossGap_persist h l]
    rw [← mul_zero c]
    exact (tendsto_map'_iff.mp hz).const_mul c

theorem Good.map (hT : T.Good R) (h : e.Persists F c) (hc : 0 < c) :
    (T.map F c).Good (R.map e) :=
  hT.persist h hc (F.kRoot T c) rfl

end Kernel

theorem Rot.rich_map (R : Rot V G) [R.Rich] (h : e.Persists F c) (hc : 0 < c) :
    (R.map e).Rich :=
  let ⟨_, hT⟩ := Rot.Rich.kernel (R := R)
  (hT.map h hc).rich

end OAI.NumberTheory.BSD

/-! ## Persistence through strong maps -/

namespace OAI.NumberTheory.BSD.PlaceEnv

variable {A A' : AC} [A.Tensor] [A'.Tensor] {pr : Set Nat.Primes}
variable (V : PlaceEnv A pr) (V' : PlaceEnv A' pr) (F : AC.Map A A')

@[simp] theorem eMap_id : V.eMap V (.id A) = EMap.id V := by
  apply EMap.ext
  funext p
  exact AC.BarePlace.pullEval_id _

variable [AC.BarePlace.EvalGap] [AC.BarePlace.PullEvalGap]
variable [F.G.Vol] [F.C.Monoidal] [F.PresDegree]

theorem compat_eMap (h : ∀ p, F.BarePlaceLink (V.place p) (V'.place p)) :
    (V.eMap V' F).Compat F 1 where
  pres p := (h p).preserving_pullEval
  local_obj p X hx := (h p).isLocal (F.C.root X) hx
  wt_obj p ω X _ := ((h p).wt_pullEval_obj ω X).symm.trans (one_mul _).symm

theorem persists_eMap [F.PresTilt] (h : ∀ p, F.PlaceLink (V.place p) (V'.place p)) :
    (V.eMap V' F).Persists F 1 where
  compat := V.compat_eMap V' F (fun p => (h p).bare)
  place := h
  vol := F.G.scales_one
  degree := F.degree
  neutral {_ _} l := l.neutral_iff.mpr

theorem eMap_comp {A'' : AC} [A''.Tensor] (V'' : PlaceEnv A'' pr) (F' : AC.Map A' A'')
    [F'.G.Vol] [F'.C.Monoidal] [F'.PresDegree]
    (h : ∀ p, F.BarePlaceLink (V.place p) (V'.place p))
    (h' : ∀ p, F'.BarePlaceLink (V'.place p) (V''.place p)) :
    V.eMap V'' (F'.comp F) = (V'.eMap V'' F').comp (V.eMap V' F) := by
  apply EMap.ext
  funext p
  exact (h p).pullEval_comp (h' p)

end OAI.NumberTheory.BSD.PlaceEnv

/-! ## Persistence through amplification -/

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {G : PhaseGroup}

namespace AC.Bundle

@[implicit_reducible] def tensRightKLink (N : A.Bundle) (T : Kernel A G) :
    N.tensRight.KLink T (T.rten N) where
  tape w := N.tensRightLink (T.tape w)
  K w P := by
    rw [tensRightLink_fiber, Kernel.rten_K, ← Obj.tensRight_cut]
    exact AddFun.root_cut _ _

end AC.Bundle

variable [AC.BarePlace.EvalGap]

namespace PlaceEnv.EMap

theorem compat_tensRight (V : PlaceEnv A pr) (N : A.Bundle) :
    (id V).Compat N.tensRight N.rank where
  pres := pres_id _
  local_obj _ _ hx := hx.tens _
  wt_obj _ ω _ hx := (ω.midLaw.bundle hx N).trans (mul_comm ..)

theorem persists_tensRight [A.Ntensor] (V : PlaceEnv A pr) {N : A.Bundle} (hN : N.Neutral) :
    (id V).Persists N.tensRight N.rank where
  compat := compat_tensRight V N
  place p := (V.place p).placeLink_tensRight N
  vol := N.tensRight_scales
  degree := hN.mass_zero ▸ N.tensRight_degree
  neutral {B} {_} l hB := (hB.tens hN).iso ((N.tensRightLink B).change l)

end PlaceEnv.EMap

theorem Kernel.Good.rten [A.Ntensor] {V : PlaceEnv A pr} {R : Rot V G} {T : Kernel A G}
    (h : T.Good R) {N : A.Bundle} (hN : N.Neutral) (hp : 0 < N.rank) :
    (T.rten N).Good R :=
  h.persist (PlaceEnv.EMap.persists_tensRight V hN) hp (N.tensRightKLink T) rfl

end OAI.NumberTheory.BSD

/-! ## Cost persistence -/

namespace OAI.NumberTheory.BSD

private theorem inf_cut {C D : Stage} [C.Full] [D.Full]
    {F : AddFun C D} [F.Vol] [F.LExact] {X : C.Obj} {x : D.Obj} (l : F.Link X x)
    {ι : Sort*} (U : ι → X.Cut) : l.cut (⨅ i, U i) = ⨅ i, l.cut (U i) := by
  have h : Isometry l.cut := by
    refine Isometry.of_dist_eq fun _ _ => ?_
    rw [dist_eq_d1, dist_eq_d1, d1, d1, l.gap_cut, l.gap_cut]
  exact map_iInf_of_continuous h.continuous l.cut_top l.cut_inf U

variable {A A' : AC} [A.Tensor] [A'.Tensor] {F : AC.Map A A'}
variable [F.G.Monoidal] [F.G.Vol]
variable {G : PhaseGroup} {T S : Kernel A G} {T' S' : Kernel A' G}

namespace AC.Map.KLink

variable (l : F.KLink T T') (m : F.KLink S S') (w v : ℝ) (P : Profile G)

theorem cut_diag :
    ((l.tape w).fiber.tens (m.tape v).fiber).cut (T.diag w S v P) = T'.diag w S' v P := by
  simp_rw [Kernel.diag, inf_cut, AddFun.Link.cut_cross, cut_K]

include l m in
theorem len_diag : len (T'.diag w S' v P) = len (T.diag w S v P) := by
  rw [← cut_diag l m, AddFun.Link.len_cut]

include l in
theorem cost (hρ : T'.rho = T.rho) : T'.cost = T.cost := by
  apply Cost.ext
  funext P w v
  simp only [Kernel.cost, l.len_diag l, hρ]

end AC.Map.KLink

theorem Kernel.map_cost (T : Kernel A G) (F : AC.Map A A') [F.G.Monoidal] [F.G.Vol] :
    (T.map F 1).cost = T.cost :=
  (F.kRoot T 1).cost (one_mul _)

end OAI.NumberTheory.BSD
