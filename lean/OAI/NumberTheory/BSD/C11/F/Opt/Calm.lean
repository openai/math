module

public import OAI.NumberTheory.BSD.C11.F.Opt.GradePrice
public import OAI.NumberTheory.BSD.C11.C.Lift.Interface
public import OAI.NumberTheory.BSD.C12.Amp.VB
public import OAI.NumberTheory.BSD.AG.Pos.Defs
import OAI.NumberTheory.BSD.C06.LexCut.Closure
import OAI.NumberTheory.BSD.C12.Amp.Subquot
import OAI.NumberTheory.BSD.AG.Pos.GeneratedTheta
import OAI.NumberTheory.BSD.C11.C.Lift.RepPi
import OAI.NumberTheory.BSD.C09.Chart.Pi
import OAI.NumberTheory.BSD.C11.F.Built.Chart

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage AG C11 AuxGeom
open scoped AuxFast

/-! ## Geometry -/

namespace C11.Double

variable {ι : Type} [Fintype ι]

lemma generated_line_of (u : ι → ZI) : (line (.of u)).Generated := by
  rw [line_of, θ, ← Line.nsmul_pull]
  exact (Curve.generated_two auxCurve).pull _

lemma col_difference (a : Fin 2 → ℤ) (L : Double ι) :
    ∃ M N : Double ι, (line (col a M)).Generated ∧ (line (col a N)).Generated ∧ L = M - N := by
  have h0 : (line (col a (0 : Double ι))).Generated := by
    rw [map_zero, map_zero]; exact .zero
  induction L using FreeAbelianGroup.induction_on with
  | zero =>
    exact ⟨0,0,h0,h0,(sub_self _).symm⟩
  | of u =>
    refine ⟨.of u,0,?_,h0,(sub_zero _).symm⟩
    rw [col_of]
    exact generated_line_of _
  | neg x ih =>
    obtain ⟨M,N,hM,hN,he⟩ := ih
    exact ⟨N,M,hN,hM,by rw [he, neg_sub]⟩
  | add x y hx hy =>
    obtain ⟨M,N,hM,hN,rfl⟩ := hx
    obtain ⟨M',N',hM',hN',rfl⟩ := hy
    refine ⟨M+M',N+N',?_,?_,by abel⟩
    · rw [map_add, map_add]; exact hM.add hM'
    · rw [map_add, map_add]; exact hN.add hN'

end C11.Double

namespace AG.VB

variable {X : Space} {V W : VB X}

private lemma Covers.embed_copies (I : Type) [Fintype I] [DecidableEq I] (h : Covers V W) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
      (f : VB.pi (fun _ : I => V) ⟶ᵥ VB.pi (fun _ : K => W)), f.Inj := by
  classical
  obtain ⟨J,fin,g,hg⟩ := h
  cases nonempty_fintype J
  refine ⟨I × J, inferInstance, inferInstance, Hom.pi fun ij => (g ij.2).comp (proj _ ij.1), ?_⟩
  intro p x y e
  obtain ⟨j,hj⟩ := hg p
  refine (piFiber _ p).injective (funext fun i => hj.injective ?_)
  exact congrArg (fun z => piFiber _ p z (i,j)) e

end AG.VB

variable {ι : Type} [Fintype ι] {β : Set.Ioc (0 : ℝ) 1}
    {G : Stage} [G.Full] {P : Palette G}

namespace LexMod.Rep.QValid

variable {S : LexChart} {R : P.Domain} {F : LexMod S G}
    {D : QChart ι R.palette} {A : F.Rep R} (h : A.QValid D)
include h

lemma d_top_pi {I : Type} [Fintype I] [DecidableEq I] (U : I → VB S.X) :
    (D.d (A.on (VB.pi U)).expr).d ⊤ = ∑ i, (D.d (A.on (U i)).expr).d ⊤ := by
  apply QHerm.ext_eval
  intro z
  rw [← QHerm.inner_rankOne, ← QHerm.inner_rankOne, sum_inner]
  have hs := ((h.scalar _ (QHerm.rankOne_nonneg z)).isPi U).d_cutPi (fun i => Degree.reg_top _)
  rw [Obj.Cut.pi_top, map_top] at hs
  exact hs

open scoped RealInnerProductSpace

lemma halo {Y : QHerm ι} (hy : 0 ≤ Y)
    (hc : ∀ (I : Type) [Fintype I] [DecidableEq I],
      (D.d (A.on (VB.pi (fun _ : I => Line.vb 0))).expr).Level β)
    {M N : Line S.X} (hM : M.Generated) (hN : N.Generated)
    (hz : ⟪(D.d (A.sec (M-N)).expr).d ⊤, Y⟫ = 0)
    (hzN : ⟪(D.d (A.sec (-N)).expr).d ⊤, Y⟫ = 0) :
    (D.d (A.sec (M-N)).expr).Halo β Y := by
  have m := hM.covers (-N).vb
  rw [VB.line_twist, neg_add_eq_sub] at m
  have n := hN.covers (-N).vb
  rw [VB.line_twist, neg_add_cancel] at n
  obtain ⟨I, fi, di, p, hp⟩ := m.quot
  obtain ⟨J, fj, dj, i, hi⟩ := n.embed_copies I
  refine QChart.halo_of_strictEpi (fun z => (h z).strictEpi_hom hp) ?_ hz
  refine QChart.halo_of_satMono (fun z => (h z).satMono_hom hi) ((hc J).halo hy) ?_
  rw [h.d_top_pi, sum_inner]
  exact Finset.sum_eq_zero (fun _ _ => hzN)

end LexMod.Rep.QValid

/-! ## Intervals of families

A convenient abstraction of family embedding via a regular
inclusion, regular quotient or composition thereof.
-/

namespace LexMod.Rep

variable {S : LexChart} {D : QChart ι P}
    {F F' F'' : LexMod S G}

structure Interval (D : QChart ι P)
    (A : F.Rep D.domain) (B : F'.Rep D.domain) (g : F'.Cut → F.Cut) : Prop where
  obj (U) : ∃ f, (D.wd (B.obj U)).AsStep (D.wd (A.obj U)) f ∧
    ∀ X, (g X).obj U = f (X.obj U)
  onto {Y} (hb : g ⊥ ≤ Y) (ht : Y ≤ g ⊤) : ∃ X, g X = Y

namespace Interval

variable {A : F.Rep D.domain} {B : F'.Rep D.domain} {C : F''.Rep D.domain}
    {g : F'.Cut → F.Cut} (h : Interval D A B g)
include h

lemma le_iff {X Y} : g X ≤ g Y ↔ X ≤ Y := by
  refine forall_congr' fun U => ?_
  obtain ⟨f, hf, e⟩ := h.obj U
  rw [e, e, (hf.scalar le_rfl).le_iff]

lemma mono : Monotone g := fun _ _ => h.le_iff.mpr

lemma trans {j : F''.Cut → F'.Cut} (k : Interval D B C j) :
    Interval D A C (g ∘ j) where
  obj U := by
    obtain ⟨f, hf, e⟩ := h.obj U
    obtain ⟨f', hf', e'⟩ := k.obj U
    exact ⟨f ∘ f', hf'.trans hf, fun X => (e _).trans (congrArg f (e' X))⟩
  onto hb ht := by
    obtain ⟨X, rfl⟩ := h.onto ((h.mono bot_le).trans hb) (ht.trans (h.mono le_top))
    obtain ⟨Z, rfl⟩ := k.onto (h.le_iff.mp hb) (h.le_iff.mp ht)
    exact ⟨Z, rfl⟩

lemma reg (U) (X) : (A.obj U).Reg ((g X).obj U) ↔ (B.obj U).Reg (X.obj U) := by
  obtain ⟨f, hf, e⟩ := h.obj U
  rw [e]
  exact hf.reg _

lemma d (U) {X} (hr : (B.obj U).Reg (X.obj U)) :
    (D.wd (A.obj U)).d ((g X).obj U) =
    (D.wd (A.obj U)).d ((g ⊥).obj U) + (D.wd (B.obj U)).d (X.obj U) := by
  obtain ⟨f, hf, e⟩ := h.obj U
  rw [e,e]
  exact hf.d hr

lemma level [Paints.GradeTheory] {U} (hl : (D.wd (A.obj U)).Level β)
    (hb : (D.wd (A.obj U)).d ((g ⊥).obj U) = 0)
    (ht : (D.wd (A.obj U)).d ((g ⊤).obj U) = 0) :
    (D.wd (B.obj U)).Level β := by
  obtain ⟨f, hf, e⟩ := h.obj U
  rw [e] at hb ht
  exact hf.level hl hb ht

end Interval

variable (A : F.Rep D.domain) (X : F.Cut)

lemma interval_sub (hr : A.Reg X) :
    Interval D A (A.sub X hr) (X.incl.mapInj X.incl_injective) where
  obj U := by
    refine ⟨(X.incl.app U).map, .of_probe (fun z => ?_), fun _ => rfl⟩
    rw [QChart.probe_wd, QChart.probe_wd]
    exact (satMono_incl A X (D.domain_probe z).ge hr U).asStep
  onto {Y} _ ht := ⟨X.incl.comap Y, by
    rw [Hom.mapInj_top] at ht
    rw [Hom.mapInj_comap, inf_eq_right.mpr ht]⟩

lemma interval_quot (hr : A.Reg X) (he : X.Exact) :
    Interval D A (A.quot X hr he) (X.projStrict he).comap where
  obj U := by
    refine ⟨((X.projStrict he).app U).comap, .of_probe (fun z => ?_), fun _ => rfl⟩
    rw [QChart.probe_wd, QChart.probe_wd]
    exact (strictEpi_proj A X (D.domain_probe z).ge hr he U).asStep
  onto {Y} hb _ := ⟨_, ((X.projStrict he).comap_map Y).trans (sup_eq_right.mpr hb)⟩

end LexMod.Rep

namespace C11

/-! ## The conditions -/

variable {F F' : LexMod (powChart (ι × Fin 2)) G}

structure Calm (β : Set.Ioc (0 : ℝ) 1) (D : QChart (ι × Fin 2) P)
    (A : F.Rep D.domain) : Prop where
  lines : (powChart (ι × Fin 2)).X.HasLines
  tv : TransverseRep D.win A
  closed : D.Closed
  level : (D.wd A.base).Level β
  copies (I : Type) [Fintype I] [DecidableEq I] :
    (D.wd (A.on (VB.pi (fun _ : I => Line.vb 0)))).Level β

lemma FValid.calm [Paints.GradeTheory] {Y : G.Obj} {D : QColumn (ι × Fin 2) Y}
    {A : F.Rep D.domain} (h : FValid β D A)
    (hl : (powChart (ι × Fin 2)).X.HasLines) : Calm β D.chart A := by
  refine ⟨hl, h.tv, h.pale.closed, ?_, h.level_copies⟩
  obtain ⟨e,he⟩ := h.base_iso
  apply QChart.level_of_isom he
  rw [D.win_d, D.wd_port]
  exact ⟨h.pale.closed _,h.pale.neutral _, h.pale.ei _⟩

variable {D : QChart (ι × Fin 2) P} {A : F.Rep D.domain}
    {B : F'.Rep D.domain}

namespace Calm

variable (h : Calm β D A)
include h

lemma valid : A.QValid D.win := h.tv.valid

lemma exact : F.Exact := h.tv.exact

open Double
open scoped RealInnerProductSpace

lemma halo {Y : QHerm (ι × Fin 2)} (hy : 0 ≤ Y) (a : Fin 2 → ℤ)
    (hz : ∀ L, ⟪(D.wd (A.sec (line (col a L)))).d ⊤, Y⟫ = 0)
    (L : Double ι) :
    (D.wd (A.sec (line (col a L)))).Halo β Y := by
  obtain ⟨M,N,hM,hN,rfl⟩ := L.col_difference a
  rw [map_sub, map_sub]
  refine h.valid.halo hy h.copies hM hN ?_ ?_
  · rw [← map_sub, ← map_sub]
    exact hz _
  · rw [← map_neg, ← map_neg]
    exact hz _

variable [Nonempty ι] [TransverseLift]

open LexMod

/-- Trivial evaluations of an invariant flat have degree zero. -/
lemma d_copies_zero {X : F.Cut} (hr : A.Reg X) (hx : (D.wd A.base).d X.base = 0)
    (I : Type) [Fintype I] [DecidableEq I] :
    let V := VB.pi (fun _ : I => Line.vb (X := (powChart (ι × Fin 2)).X) 0)
    (D.wd (A.on V)).d (X.on V) = 0 := by
  intro V
  have he W : (D.win.d ((A.sub X hr).on W).expr).d ⊤ = (D.wd (A.on W)).d (X.on W) :=
    A.qd_sub X le_rfl hr _
  rw [← he, (h.tv.cuts.sub X hr).valid.d_top_pi]
  exact Finset.sum_eq_zero fun _ _ => (he _).trans hx

lemma interval [Paints.GradeTheory] {g : F'.Cut → F.Cut}
    (i : Rep.Interval D A B g) (k : TransverseRep D.win B)
    (hb : (D.wd A.base).d (g ⊥).base = 0) (ht : (D.wd A.base).d (g ⊤).base = 0) :
    Calm β D B := by
  have hrb : A.Reg (g ⊥) := fun U => (i.reg U ⊥).mpr (B.reg_bot U)
  have hrt : A.Reg (g ⊤) := fun U => (i.reg U ⊤).mpr (B.reg_top U)
  exact ⟨h.lines,k,h.closed,i.level h.level hb ht,fun I _ _ =>
    i.level (h.copies I) (h.d_copies_zero hrb hb I) (h.d_copies_zero hrt ht I)⟩

end Calm

open LexMod
variable [Nonempty ι] [TransverseLift]

lemma TransverseRep.exists_interval (h : TransverseRep D.win A)
    {X Y : F.Cut} (hle : X ≤ Y) (hx : A.Reg X) (hy : A.Reg Y) :
    ∃ (F' : LexMod (powChart (ι × Fin 2)) G) (B : F'.Rep D.domain)
      (g : F'.Cut → F.Cut), TransverseRep D.win B ∧
      Rep.Interval D A B g ∧ g ⊥ = X ∧ g ⊤ = Y := by
  let Z := Y.incl.comap X
  have hz : (A.sub Y hy).Reg Z := (Rep.reg_comap_incl hy hle).mpr hx
  have k := h.cuts.sub Y hy
  have he : Z.Exact := (k.cuts.sub Z hz).exact
  refine ⟨_,_,_,k.cuts.quot Z hz he,
    (A.interval_sub Y hy).trans ((A.sub Y hy).interval_quot Z hz he),?_,?_⟩
  · have b : (Z.projStrict he).comap ⊥ = Y.incl.comap X :=
      Cut.ext fun U => (Z.obj U).ker_proj
    rw [Function.comp_apply, b, Hom.mapInj_comap, Cut.range_incl, inf_eq_right.mpr hle]
  · rw [Function.comp_apply, Hom.comap_top, Hom.mapInj_top, Cut.range_incl]

end C11
end OAI.NumberTheory.BSD
