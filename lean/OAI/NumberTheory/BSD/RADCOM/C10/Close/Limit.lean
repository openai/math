module
public import OAI.NumberTheory.BSD.RADCOM.C10.Close.Cover
public import OAI.NumberTheory.BSD.RADCOM.C10.Close.Environment
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Inking
import OAI.NumberTheory.BSD.RADCOM.C10.Close.Seal
import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Pressure
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift

/-!
# Taking limits of cursor quadratures

Exact scalar laws and ticket at the limit, given limit hypotheses
for the words. The ticket argument uses both scales of the cursor:
after fixing a cost price, find one program where that lower bound
is attained at arbitrarily fine quadratures. Its *uniform* ticket
therefore suffices. This gives a good cover.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet Diag Filter Topology

namespace Close

variable [UPTheory]
  {κ : Type} {U : Ultrafilter κ}
  {I : Type 1} {A : Ultrafilter (I × ℕ)}
  {W V D E : Coh} [W.Here] [V.Here] [D.Here] [E.Here]
  {F : W.Strong V}
  {L : Joint U V D}
  {K : Joint A D E}
  {L' : Joint (fubiniOn A (fun _ => U) Prod.mk) V E}
  {s : Kit}
  {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
  {Ψ : s.N.Map E.G} [Ψ.PP] [Ψ.Sym]
  {ext : Φ.Link → Pack F L}
  {ext' : Ψ.Link → Pack F L'}
  {ν : Coh.Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) K L'}

open Cfg OAI.NumberTheory.HeckeWeil.AR MeasureTheory
variable {C : Type}

variable [Preorder I] {G : QGroup} {ρ : CoreAction W G} {N : Rig F L ρ}
  {Ω : Samples} {p : Portfolio s Ω I}

@[expose] public section

/-- Batch at each program. -/
structure Schedule (ext : Φ.Link → Pack F L) (N : Rig F L ρ) (p : Portfolio s Ω I) where
  batch (i : I) : Batch ext N (p.prog i)

variable (B : Schedule ext N p)

abbrev Schedule.row (q : I × ℕ) := (B.batch q.1).row q.2

/-- Take restriction of translation sequences for each slot. -/
def cutCfg (c : C → Cfg G ((I × ℕ) × κ)) (q : I × ℕ) (i : C) : Cfg G κ :=
  (c i).comp (Prod.mk q)

/-- At one word, a link through which all limiting bundles, packs
and evaluations are obtained at once. -/
structure LetterLimit (ν : Coh.Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) K L')
    (B : Schedule ext N p) (R : Cover G p ext')
    (C : Type) [Fintype C]
    {y : Ψ.Link} (w : CoeffWire Φ K.g y) (l : K.g.UPLink) : Prop where
  nl : (ext w.row).NL
  pass (c : C → Cfg G _) :
    K.Pass (fun q => (B.row q).r.letterObj (cutCfg c q) (ext w.row)) l
      (R.r.letterObj c (ext' y))
  flat (c : C → Cfg G _) :
    Pack.Flat ν (fun q => (B.row q).r.letterPack (cutCfg c q) (ext w.row)) l
      (R.pack c y)
  eval (i) (T : (p.prog i).Tpl C y.src) :
    l.Cut (fun q => (B.row q).eval.atWord C w.row (p.later T q.1))
      (R.eval i y T)

end


variable [Fintype C]

omit [Preorder I] [UPTheory] in
open scoped Quaternion in
theorem probe_limit (c : C → Cfg G ((I × ℕ) × κ)) :
    Tendsto (fun q => probe U (cutCfg c q)) A
      (𝓝 (probe (fubiniOn A (fun _ => U) Prod.mk) c)) := by
  let column : (C → ℍ) →ₗ[ℝ] QCol C :=
    ⟨⟨fun v => .ofMatrix (.of fun i _ => v i), fun _ _ => QMat.ext fun _ _ => rfl⟩,
      fun _ _ => QMat.ext fun _ _ => rfl⟩
  let ua := fubiniOn A (fun _ => U) Prod.mk
  refine (column.continuous_of_finiteDimensional.tendsto (fun i => (c i).value ua)).comp
    (f := fun q i => (cutCfg c q i).value U)
    (tendsto_pi_nhds.mpr fun i => ?_)
  refine (closed_nhds_basis _).tendsto_right_iff.mpr fun s hs => ?_
  filter_upwards [fubiniOn.eventually.mp ((Cfg.tendsto ua (c i)).eventually hs.1)] with q hq
  exact hs.2.mem_of_tendsto (Cfg.tendsto U (cutCfg c q i))
    (hq.mono fun _ h => by simpa [cutCfg] using! h)

namespace Schedule
omit [D.Here]
variable (B : Schedule ext N p)

theorem law (q) : (B.row q).Law ext N := (B.batch q.1).law q.2

abbrev quad (C : Type) [Fintype C] (q) := (B.row q).quad.pi C

theorem quad_lim {Z : Type*} [TopologicalSpace Z]
    {X : Type*} {q : X → I × ℕ} {l : Filter X}
    (hq : Tendsto (fun x => (q x).2) l atTop)
    {z : X → Z} {x : Z} (hz : Tendsto z l (𝓝 x))
    {f : Z → (C → Ω) → ℝ} (hf : Continuous (Function.uncurry f)) :
    Tendsto (fun n => (B.quad C (q n)).avg (f (z n))) l
      (𝓝 (∫ ω, f x ω ∂(Ω.power C).μ)) :=
  Quad.tendsto_avg (tendsto_one_div_add_atTop_nhds_zero_nat.comp hq)
    (fun n => ((B.batch _).mesh _).pi (by positivity) C) hz hf

theorem const_lim {X : Type*} {q : X → I × ℕ} {l : Filter X}
    (hq : Tendsto (fun x => (q x).2) l atTop)
    {f : (C → Ω) → ℝ} (hf : Continuous f) :
    Tendsto (fun n => (B.quad C (q n)).avg f) l (𝓝 (∫ ω, f ω ∂(Ω.power C).μ)) :=
  B.quad_lim hq (tendsto_const_nhds (x := ())) (f := fun _ => f)
    (hf.comp continuous_snd)

end Schedule

def travel (p : Portfolio s Ω I) {i j} (h : i ≤ j) (C : Type) [Fintype C] (Y) :
    ((p.prog i).allStage C Y).Ext ((p.prog j).allStage C Y) :=
  (p.step h).ext (.refl C) Y

omit [UPTheory] in
theorem later {i j : I} (h : i ≤ j) {Y} :
    (fun T => p.later T j) = (travel p h C Y).lift :=
  funext (p.later_of_le h)

namespace LetterLimit
variable {B : Schedule ext N p} {R : Cover G p ext'}
  {y : Ψ.Link} {w : CoeffWire Φ K.g y} {l : K.g.UPLink}
  {J : Type} [Fintype J]
  (h : LetterLimit ν B R C w l) (a : Cursor A)

omit [Ψ.PP] [Ψ.Sym]
include h

section
omit [D.Here] [E.Here]

include a in
theorem rank [Nonempty C] [s.Law] (i) (T : (p.prog i).Tpl C y.src) :
    len (R.eval i y T) = ((p.prog i).allStage C y.src).ρ 0 T := by
  rw [← Stage.integral_runρ]
  refine tendsto_nhds_unique_of_eventuallyEq (h.eval i T).len
    (B.const_lim (q := id) a.refine (Stage.continuous_runρ ..)) ?_
  filter_upwards [a.advance.eventually (eventually_ge_atTop i)] with q hi
  rw [congrFun (later hi) T]
  exact ((B.law q).len ..).trans <| congrArg (B.quad C q).avg
    ((travel p hi C y.src).runρ_lift T)

theorem tendsto_pressure (c : C → Cfg G ((I × ℕ) × κ))
    {b : (I × ℕ) → Pens J D.G.Cut} {b' : Pens J E.G.Cut}
    (hb : Pens.Pass A l.Cut b b') (t : ℝ) :
    Tendsto (fun q => ((B.row q).δ ext (cutCfg c q) w.row).P (b q) t)
      A (𝓝 ((R.δ c y).P b' t)) :=
  let r : K.BLink := ⟨_, _, _, h.pass c⟩
  r.relaxed.tendsto_P hb tendsto_const_nhds

omit h in
def targets (w : CoeffWire Φ K.g y) (B : Schedule ext N p)
    {i} (b : Pens J ((p.prog i).Tpl C y.src)) (q : I × ℕ) :=
  (b.map (fun T => p.later T q.1)).map ((B.row q).eval.atWord C w.row)

omit [Fintype J] in
theorem pass_targets (i) (b : Pens J ((p.prog i).Tpl C y.src)) :
    Pens.Pass A l.Cut (targets w B b) (b.map (R.eval i y)) :=
  ⟨fun _ => tendsto_const_nhds, fun _ => h.eval ..⟩

include a in
theorem pressure [s.Law] [Nonempty C] (i) (c : C → Cfg G ((I × ℕ) × κ))
    {b : Pens J ((p.prog i).Tpl C y.src)} (hb : b.Nonneg) (t : ℝ) :
    (R.δ c y).P (b.map (R.eval i y)) t =
      ((p.prog i).allStage C y.src).W 0 (probe (fubiniOn A (fun _ => U) Prod.mk) c) b t := by
  rw [← Stage.integral_runW]
  refine tendsto_nhds_unique_of_eventuallyEq (h.tendsto_pressure c (h.pass_targets i b) t)
    (B.quad_lim (q := id) (f := fun x => ((p.prog i).allStage C y.src).runW x b t)
      a.refine (probe_limit c)
      (Stage.continuous_runW (S := (p.prog i).allStage C y.src) (p := b) hb t)) ?_
  filter_upwards [a.advance.eventually (eventually_ge_atTop i)] with q hi
  rw [targets, later hi]
  exact ((B.law q).pressure _ _ (show (b.map (travel p hi C y.src).lift).Nonneg from hb)
    t).trans <| congrArg (B.quad C q).avg ((travel p hi C y.src).runW_lift _ hb t)

theorem tendsto_clamped (c : C → Cfg G ((I × ℕ) × κ))
    {b : (I × ℕ) → Pens J D.G.Cut} {b' : Pens J E.G.Cut}
    (hb : Pens.Pass A l.Cut b b') (t m : ℝ) {u v} (hu : l.Cut u v) :
    Tendsto (fun q => ((B.row q).δ ext (cutCfg c q) w.row).clamped (b q) t (u q) (u q) m)
      A (𝓝 ((R.δ c y).clamped b' t v v m)) :=
  (h.tendsto_pressure c
    ((hb.push tendsto_const_nhds hu).push tendsto_const_nhds hu) _).sub (hu.len.const_mul m)

theorem tendsto_due (x : QCol C)
    {b : (I × ℕ) → Pens J D.G.Cut} {b' : Pens J E.G.Cut}
    (hb : Pens.Pass A l.Cut b b') (t m : ℝ) {u v} (hu : l.Cut u v) :
    Tendsto (fun q => dueReplay ((B.row q).δ ext (allH x) w.row)
        ((B.row q).δ ext (allV x) w.row) (b q) t m (u q))
      A (𝓝 (dueReplay (R.δ (allH x) y) (R.δ (allV x) y) b' t m v)) :=
  ((h.tendsto_clamped (allH x) hb t m hu).add
    (h.tendsto_clamped (allV x) hb t m hu)).sub
    (((h.tendsto_pressure (allV x) hb _).add
      (h.tendsto_pressure (allV x) hb _)).div_const _)

end

variable [FreeUl A] [FreeUl U] [FreeUl (fubiniOn A (fun _ => U) Prod.mk)]
  [Pack.Theory.{0}] [Pack.Theory.{1}] [FlatTheory.{1,0,1}]

include a
omit [Pack.Theory.{0}] in
theorem price [Nonempty C] (i) {x : QCol C} {T d}
    (ht : ((p.prog i).allStage C y.src).Bare 0 T x d) :
    (R.pack (allH x) y).Price (R.eval i y T) d := by
  refine (R.pack (allH x) y).closed_price.mem_of_tendsto
    ((tendsto_const_nhds (x := R.eval i y T)).prodMk_nhds
      (tendsto_id'.mpr (nhdsWithin_le_nhds (a := d) (s := Set.Iio d)))) ?_
  filter_upwards [self_mem_nhdsWithin] with d' hd'
  obtain ⟨f,hf,hh,hg⟩ := ht.obtain_hit hd'
  exact ((h.flat (allH x)).price (h.eval i T)
    ((a.advance.eventually (eventually_ge_atTop i)).mono fun q hi => by
      rw [congrFun (later hi) T]
      exact (B.law q).price w.row (fun ω => (hh ω).lift (travel p hi C y.src)))
    (B.const_lim (q := id) a.refine hf)).mono hg.le

omit [FreeUl (fubiniOn A (fun _ => U) Prod.mk)] [Pack.Theory.{1}] in
theorem ticket [s.Law] [Nonempty C] (i) (x : QCol C)
    {b : Pens J ((p.prog i).Tpl C y.src)} {t m v ε}
    (hb : b.Nonneg) (hm : 0 < m) (ht : m < t)
    (hv : (R.pack (C := C) 0 y).Wit v) (hε : 0 < ε) :
    ∃ S, ∃ e : ((p.prog i).allStage C y.src).Ext S,
      ∃ T, dueReplay (R.δ (allH x) y) (R.δ (allV x) y)
        (b.map (R.eval i y)) t m v - ε ≤
        S.payment x (b.map e.lift) t m T := by
  obtain ⟨u,hu,huw⟩ := ((h.flat 0).nl_wit_iff
    (.of_forall fun q => nl_blank (B.law q).valid h.nl)).mp hv
  have hd := h.tendsto_due x (h.pass_targets i b) t m hu
  obtain ⟨j,hij,hj⟩ := a.focus i
    (huw.and (hd.eventually (lt_mem_nhds (sub_lt_self _ hε))))
  -- j fixed. Carry b along, then buy the ticket.
  let e := travel p hij C y.src
  let b' := b.map e.lift
  have hb' : b'.Nonneg := hb
  obtain ⟨S,f,T,hT⟩ := (B.batch j).ticket w.row x hb' hm ht
  have he : b.map (e.trans f).lift = b'.map f.lift := by
    unfold b'
    rw [Pens.map_map]
    exact congrArg b.map (funext (e.trans_lift f))
  have hb'' : (b'.map f.lift).Nonneg := hb'
  refine ⟨S,e.trans f,T,?_⟩
  rw [he, ← S.integral_runPay x hb'' hm.le]
  -- The ticket's integrand no longer varies with the quadrature.
  refine ge_of_tendsto_of_frequently
    (B.const_lim (q := Prod.mk j) tendsto_id
      (S.continuous_runPay x hb'' hm.le t T)) (hj.mono fun k hk => ?_)
  refine hk.2.le.trans ?_
  rw [targets, later hij]
  exact hT k _ hk.1

end LetterLimit

variable [FreeUl A] [FreeUl U] [FreeUl (fubiniOn A (fun _ => U) Prod.mk)]
  [Pack.Theory.{0}] [Pack.Theory.{1}] [FlatTheory.{1,0,1}]

public theorem Cover.good [s.Law] (a : Cursor A) (hp : p.Law)
    (he : ExtLaw ext') (R : Cover G p ext')
    (hr : R.recd.Coherent R.M)
    (hv : R.r.Valid R.M) (hm : R.M.rk = 1)
    (hh : (R.r.H 0).Same R.r.blank)
    (hz : ∀ z, R.r.V 0 z = R.r.blank.tgt)
    (hn : ∀ c, E.Neutral (R.r.obj c))
    {B : Schedule ext N p}
    (hl : ∀ (J : Type) [Fintype J] [Nonempty J] (y : Ψ.Link),
      ∃ (w : CoeffWire Φ K.g y) (l : K.g.UPLink), LetterLimit ν B R J w l) :
    R.Good where
  extLaw := he
  port := hp
  coherent := hr
  valid := hv
  rk := hm
  H_zero := hh
  V_zero := hz
  neutral := hn
  len {J} _ _ i y := by
    obtain ⟨_,_,h⟩ := hl J y; exact h.rank a i
  pressure {J} _ _ i y := by
    obtain ⟨_,_,h⟩ := hl J y; exact fun c => h.pressure a i c
  price {J} _ _ i y := by
    obtain ⟨_,_,h⟩ := hl J y; exact h.price a i
  ticket {J} _ _ i y := by
    obtain ⟨_,_,h⟩ := hl J y; exact fun x => h.ticket a i x

end Close

end OAI.NumberTheory.BSD.RADCOM.C10
