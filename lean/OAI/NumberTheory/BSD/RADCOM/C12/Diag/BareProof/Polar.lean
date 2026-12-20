module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Laws
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Witness
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sum
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box

/-!
# Ready families: elementary closure properties

Proof uses a double polar against the Bare predicate; works
directly in noncommuting monoids of actual objects.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.BareProof
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here] {G : QGroup}
  {F : W.Strong V} {L : Joint U V D} {Φ : CoreAction W G}
variable {P : Pack F L} {c : ι → ℝ} {B : ZSeq G ι → D.C.Ob}
namespace Polar

variable [ChartTheory] [Φ.Optimal] [Pack.Family F L]
  [SlideOps F L Φ] [Bare.Laws F L Φ] [Bare.Closure F L Φ]
variable {Q R : Pack F L} {d : ι → ℝ} {C : ZSeq G ι → D.C.Ob}

variable (Φ) in
/-- Blank asset as a seed (also zero with any shift). -/
lemma blankSeed (p : P.NL)
    (hc : ∀ i (r : ℝ), (W.place none).shift (r * c i) (P.n i) = P.n i) :
    ∃ s, Seed.Shows s Φ c P (fun _ => P.tgt) := by
  let s : Seed F L G := ⟨(fun _ i => (W.η.ob (P.n i)).full), fun _ => P.b⟩
  refine ⟨s, ⟨p, fun _ => P.bundle, fun _ => rfl⟩, ⟨?_,?_⟩, ?_, fun _ => rfl, ?_⟩
  · exact fun _ => P.ae.mono fun _ h => h.1.clear_full.code Φ
  · exact fun _ => P.ae.mono fun _ h => h.1.clear_full.tr Φ _
  · intro z
    filter_upwards [p.eq] with i e
    simp only [s, Seed.terms, rotated, Seed.sub, pre_full, hc]
    exact e
  · intro z
    rw [Pack.base, P.b.eta_tgt]
    refine (Sheet.Map.UPLink.Arr.id P.g).congr ?_
    filter_upwards [P.b.eta_src, P.ae] with i e h
    simp only [s, Seed.incl, Ob.incl_full, F.g.arr_idT]
    exact congrArg Ob.id (e.symm.trans h.2)

variable (M : Rig F L Φ)

/-- Right polar for M. -/
structure Compat (c : ι → ℝ) (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop where
  bare : Bare Φ c P B
  pair : ∀ {d Q C}, M.Ready d Q C → Bare Φ (d+c) (Q*P) (C*B)

/-- Right polar for Compat. -/
def Polar : System F L G :=
  fun c P B => ∀ ⦃d Q C⦄, Compat M d Q C → Bare Φ (d+c) (Q*P) (C*B)

lemma unit : Compat M 0 1 1 := by
  obtain ⟨s, h⟩ := blankSeed (c := 0) (P := (1 : Pack F L)) Φ .one
    (fun _ _ => by rw [Pi.zero_apply, mul_zero, Place.shift_zero])
  exact ⟨h.bare, fun k => by simpa using k.bare⟩

variable {M}

lemma contains (a : M.Ready c P B) : Polar M c P B := by
  intro d Q C b
  rw [add_comm]
  refine (b.pair a).of_isom (b.bare.nl.mul a.nl) (Pack.Isom.swap P Q) ?_
  intro z
  rw [← a.eta z, ← b.bare.eta z]
  exact D.chart_monoidal.swap (a.bundle z) (b.bare.bundle z)

lemma compat_left (a : M.Ready c P B) (b : Compat M d Q C) :
    Compat M (c+d) (P*Q) (B*C) := by
  refine ⟨b.pair a, ?_⟩
  intro _ _ _ r
  rw [← add_assoc, ← mul_assoc, ← mul_assoc]
  exact b.pair (r.mul a)

lemma compat_right (a : Compat M c P B) (b : Polar M d Q C) :
    Compat M (c+d) (P*Q) (B*C) := by
  refine ⟨b a, ?_⟩
  intro _ _ _ r
  rw [← add_assoc, ← mul_assoc, ← mul_assoc]
  exact b (compat_left r a)

lemma maximal (h : Polar M c P B) : M.Ready c P B := by
  have good : Admissible Φ (Polar M) := by
    refine ⟨fun a => by simpa using a (unit M), ?_⟩
    intro _ _ _ _ _ _ a b _ _ _ r
    rw [← add_assoc, ← mul_assoc, ← mul_assoc]
    exact b (compat_right r a)
  exact Rig.ready_of_mem (M.maximal.2 good
    (fun _ _ _ a => contains (Rig.ready_of_mem a)) c P B h)

variable (M) in
lemma seeded {s} (h : Seed.Shows s Φ c P B) : M.Ready c P B :=
  maximal fun _ _ _ b => b.bare.mul_seed h

variable (M) in
lemma blank (p : P.NL) : M.Ready 0 P (fun _ => P.tgt) :=
  seeded M (blankSeed (c := 0) Φ p (by simp)).choose_spec

theorem rigLaws : Rig.Laws F L Φ where
  ready M {_ _ _ _} h := seeded M h
  blank M {_} p := blank M p
  zero M c := seeded M (blankSeed (c := c) (P := 0) Φ .zero (by simp)).choose_spec
  one M := blank (P := 1) M .one

lemma plus (a : M.Ready c P B) (b : M.Ready c Q C) :
    M.Ready c (P+Q) (fun z => B z ⊞ C z) := by
  apply maximal
  intro _ R _ r
  refine ((contains a r).plus (contains b r)).of_isom
    (r.bare.nl.mul (a.nl.plus b.nl)) (Pack.Isom.mulPlus R P Q).inv ?_
  intro z
  rw [← a.eta z, ← b.eta z, ← r.bare.eta z]
  exact (D.chart_monoidal.isom_mulPlus D.chart_law D.chart_law D.chart_law
    (r.bare.bundle z) (a.bundle z) (b.bundle z)).inv D.chart_law

variable {f : D.G.Arr}

lemma tight (a : Bare Φ c P B) (z) {X Y} (t : D.chart.Tight X Y f) :
    D.chart.Tight (B z * X) (B z * Y) (P.base.id * f) := by
  rw [← a.eta z]
  exact D.chart_monoidal.tight D.chart_law D.chart_law D.chart_law
    (D.chart_law.isom_id (a.bundle z)).toTight t

lemma of_mono (a : M.Ready c P B) (q : Q.NL) (g : Q.Graph P f) (m : f.Mono)
    (t : ∀ z, D.chart.Tight (C z) (B z) f) : M.Ready c Q C := by
  apply maximal
  intro _ R _ r
  exact (contains a r).of_mono (r.bare.nl.mul q) ((Pack.Graph.id R).mul g)
    (.mul (Pack.Isom.id R).iso.mono m) (fun z => tight r.bare z (t z))

lemma of_epi (a : M.Ready c P B) (q : Q.NL) (g : P.Graph Q f) (m : f.Epi)
    (t : ∀ z, D.chart.Tight (B z) (C z) f) : M.Ready c Q C := by
  apply maximal
  intro _ R _ r
  exact (contains a r).of_epi (r.bare.nl.mul q) ((Pack.Graph.id R).mul g)
    (.mul (Pack.Isom.id R).iso.epi m) (fun z => tight r.bare z (t z))

lemma move (a : M.Ready c P B) {t : ℝ} (ht : Tendsto (d-c) U (𝓝 t)) :
    M.Ready d P (fun z => (D.place none).shift ((z.lim U).R * t) (B z)) := by
  apply maximal
  intro e R E r
  have lim : Tendsto (e+d-(e+c)) U (𝓝 t) := by
    rwa [add_sub_add_left_eq_sub]
  simpa only [Pi.mul_apply, Place.mul_shift] using! (contains a r).move lim

lemma of_isom (a : M.Ready c P B) (q : Q.NL) (e : P.Isom Q f)
    (t : ∀ z, D.chart.Isom (B z) (C z) f) : M.Ready c Q C :=
  of_epi a q e.graph e.iso.epi fun z => (t z).toTight

lemma same (a : M.Ready c P B) (q : Q.NL) (e : P.Same Q) : M.Ready c Q B :=
  of_isom a q e.isom fun z => by
    rw [← a.eta z]
    exact D.chart_law.isom_id (a.bundle z)

lemma sliced (a : M.Ready c P B) (q : Q.NL) {s} (slice : P.Sliced s Q)
    (t : ∀ z, D.chart.Sliced (B z) s (C z)) : M.Ready c Q C := by
  have ok := slice.ok
  obtain ⟨R, i, p, n⟩ := ok.exists_tight
  choose E e d using fun z => (t z).tight
  have b : M.Ready c R E := of_mono a (n a.nl) i.graph slice.valid.mono e
  have k := of_epi b (ok.nl a.nl) p.graph slice.valid.epi d
  exact same k q (ok.sliced.unique slice)

/-! ### Stacks, via factoring the sum of constituent projections -/

def Factors (M : Rig F L Φ) (c : ι → ℝ) (P : Pack F L)
    (B : ZSeq G ι → D.C.Ob) (f : D.G.Arr) : Prop :=
  ∃ Q C g h, M.Ready c Q C ∧ P.Graph Q g ∧ Q.Graph P h ∧
    (∀ z, D.chart.Integral (B z) (C z) g) ∧
    (∀ z, D.chart.Integral (C z) (B z) h) ∧ f = h ⊚ g

variable [Rig.Laws F L Φ]

namespace Factors

variable (M c) in
lemma zero (a : Placed P B) : Factors M c P B (P.base.zero P.base) := by
  have b := M.zero c
  refine ⟨_, _, _, _, b, Pack.Graph.zero .., Pack.Graph.zero .., fun z => ?_, fun z => ?_, ?_⟩
  · rw [← a.eta z, ← b.eta z]
    exact D.chart_law.integral_zero (a.bundle z) (b.bundle z)
  · rw [← a.eta z, ← b.eta z]
    exact D.chart_law.integral_zero (b.bundle z) (a.bundle z)
  · rw [Arr.comp_zero]; rfl

lemma add {g} (a : Factors M c P B f) (b : Factors M c P B g) :
    Factors M c P B (f+g) := by
  obtain ⟨_,_,_,_,q,u,v,x,y,rfl⟩ := a
  obtain ⟨_,_,_,_,r,u',v',x',y',rfl⟩ := b
  exact ⟨_,_,_,_,plus q r,u.pair u',v.copair v',
    fun z => (x z).pair D.chart_law (x' z),
    fun z => (y z).copair D.chart_law (y' z),
    (Arr.copair_pair (u.on.tgt.trans v.on.src.symm) (u'.on.tgt.trans v'.on.src.symm)).symm⟩

lemma ready (a : Placed P B) (h : Factors M c P B P.base.id) : M.Ready c P B := by
  obtain ⟨_,_,g,k,q,u,_,x,y,e⟩ := h
  refine of_mono q a.nl u (Arr.mono_of_left_inv (g := k) ?_) (fun z => ?_)
  · rw [u.on.src, ← e]
  · apply (x z).tight_section D.chart_law (y z)
    rw [shell_eta, a.eta, ← e]

end Factors

lemma stable {I : Type} [Finite I] {P : I → Pack F L} {B : I → _} {t}
    (a : ∀ i, M.Ready c (P i) (B i)) (q : Q.NL) (g : Pack.Stable t P Q)
    (h : ∀ z, D.Stable t (fun i => B i z) (C z)) :
    M.Ready c Q C := by
  classical
  let := Fintype.ofFinite I
  have p : Placed Q C := ⟨q, fun z => (h z).bundle, fun z => (h z).eta.trans g.total.symm⟩
  refine Factors.ready p ?_
  rw [g.total, ← t.sum_inc_pr, Ob.sumAll_eq]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Ob.sum_empty, ← g.total]
    exact Factors.zero _ _ p
  | @insert i s hi ih =>
    rw [Ob.sum_insert hi ((t.inc_on i).comp (t.pr_on i))]
    exact Factors.add ⟨_,_,_,_,a i,g.pr i,g.inc i,
      fun z => D.chart_integral.mpr ((h z).pr i),
      fun z => D.chart_integral.mpr ((h z).inc i),rfl⟩ ih

lemma total {I : Type} [Finite I] {P : I → Pack F L} {B : I → _}
    (a : ∀ i, M.Ready c (P i) (B i)) (t : D.G.Stack I)
    (e : ∀ i, (P i).base = t.part i) :
    M.Ready c (Pack.total t P) (fun z => D.total t (fun i => B i z)) :=
  stable a (Pack.nl_total t e (fun i => (a i).nl)) (Pack.stable_total t e)
    (fun z => D.stable_total t (fun i =>
      ⟨(a i).bundle z, ((a i).eta z).trans (e i)⟩))

theorem readyLaws (M : Rig F L Φ) : Rig.Ready.Laws M where
  plus := plus
  same := same
  of_mono := of_mono
  of_epi := of_epi
  of_isom := of_isom
  transport {P _ _ _} a e i :=
    of_isom a (a.nl.transport e i) (P.isom_transport e i)
      fun z => D.chart_full.move (a.bundle z) (e.trans (a.eta z).symm) i
  move a h := move a h
  shift a r := move a (tendsto_const_nhds.congr fun _ => (add_sub_cancel_left ..).symm)
  congr {_ c _ d} a e := by
    have l : Tendsto (d-c) U (𝓝 0) := tendsto_const_nhds.congr'
      (e.mono fun _ h => (sub_eq_zero.mpr h.symm).symm)
    simpa using move a l
  pre a hx rx :=
    of_mono a (a.nl.pre hx) hx.incl.graph (Ob.mono_incl ..) fun z => by
      rw [← a.eta z]; exact D.chart_full.incl (a.reg hx rx z)
  post a hx rx :=
    of_epi a (a.nl.post hx) hx.proj.graph (Ob.epi_proj ..) fun z => by
      rw [← a.eta z]; exact D.chart_full.proj (a.reg hx rx z)
  sliced a q p := sliced a q p
  slice a p t :=
    sliced a (p.nl a.nl) p.sliced fun z =>
      D.chart_full.slice D.chart_law
        ⟨p.valid, p.host.trans (a.eta z).symm,
          a.reg p.lo t.lo z, a.reg p.hi t.hi z⟩
  stable := stable
  total := total
  amp a p e := total (fun _ => a) p.stack fun i => e.trans (p.part i).symm

end Polar

omit [UPTheory] in
public theorem bareTheory [ChartTheory] [Pack.Theory.{u}] [SlideTheory.{u}] :
    BareTheory.{u} where
  pack := inferInstance
  slide := inferInstance
  family F _ L _ Φ _ := by
    have : Bare.Laws F L Φ := laws
    have : Bare.Closure F L Φ := closure
    have : Rig.Laws F L Φ := Polar.rigLaws
    exact ⟨witnessLaws, inferInstance, inferInstance, inferInstance, Polar.readyLaws⟩

end OAI.NumberTheory.BSD.RADCOM.Diag.BareProof
