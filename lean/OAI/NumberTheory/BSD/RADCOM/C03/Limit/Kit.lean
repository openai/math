module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Relax
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.AdmOps
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LinkCone
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# The relaxation chart on admissible bundles
-/
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Core] {G : Sheet} [G.Length] [G.Tensor]
variable (g : (UP U (fun i => (W i).G)).Map G) [g.PP] [g.Sym]

/-- Relaxed chart over g, package. -/
public structure Kit where
  S : Shell G
  c : Chart S ℝ
  P : S.Box S S
  I : S.F
  L : S.Links (fun i => (W i).shell) g
  rel : c.Relax (fun i => (W i).chart) L
  closed : c.Closed
  fr {A a l} : L A a l →
    Deg.FullRelax U (fun i => ((W i).η.ob (a i)).full) (S.η A).full l.Cut
      (fun i => (W i).D (a i)) (c.D A)
  adm {A a l} : L A a l → Adm U W a
  has {a} : Adm U W a → ∀ l, (∀ᶠ i in U, (W i).η.ob (a i) = l.src i) → ∃ A, L A a l
  unit : L I 1 1
  mul {A a l B b m} : L A a l → L B b m → L (P.box A B) (a*b) (l*m)

namespace Raw

@[ext] structure Frame where
  a : ∀ i, (W i).C.Ob
  l : g.UPLink
  adm : Adm U W a
  eta : ∀ᶠ i in U, (W i).η.ob (a i) = l.src i

omit [g.PP] [g.Sym] [G.Length] [G.Tensor] in
instance : Small.{1} (Frame g) := by
  refine small_of_injective (f := fun x : Frame g => (x.a, x.l.src, x.l.iso)) ?_
  intro x y e
  simp only [Prod.mk.injEq] at e
  exact Frame.ext e.1 (Map.UPLink.ext e.2.1 e.2.2)

variable {g}

def Frame.one : Frame g :=
  ⟨1, 1, Adm.one .., .of_forall fun i => (W i).η.ob_one⟩

def Frame.plus (x y : Frame g) : Frame g :=
  ⟨_, x.l.plus y.l, x.adm.plus y.adm, by
    filter_upwards [x.eta, y.eta] with i xi yi
    rw [(W i).η.ob_plusT, xi, yi]
    rfl⟩

def Frame.mul (x y : Frame g) : Frame g :=
  ⟨_, x.l * y.l, x.adm.mul y.adm, by
    filter_upwards [x.eta, y.eta] with i xi yi
    rw [Pi.mul_apply, (W i).η.ob_mulT, xi, yi]
    rfl⟩

variable (g)

abbrev E := (equivShrink.{1} (Frame g)).symm

def S : Shell G where
  F := Shrink (Frame g)
  Ok _ := True
  η x := (E g x).l.tgt
  plus x y := (E g).symm ((E g x).plus (E g y))
  ok_plus _ _ := trivial
  eta_plus _ _ := by rw [Equiv.apply_symm_apply]; rfl

def P : (S g).Box (S g) (S g) where
  box x y := (E g).symm ((E g x).mul (E g y))
  ok _ _ := trivial
  eta_box _ _ := by
    change (E g ((E g).symm _)).l.tgt = _
    rw [Equiv.apply_symm_apply]
    rfl

def c : Chart (S g) ℝ where
  D x := Deg.relax U (E g x).l.Cut (fun i => (W i).D ((E g x).a i))

def L : (S g).Links (fun i => (W i).shell) g :=
  fun x a l => (E g x).a = a ∧ (E g x).l = l

omit [G.Length] [G.Tensor] [g.PP] [g.Sym] in
theorem enc (x : Frame g) : L g ((E g).symm x) x.a x.l := by
  rw [L, Equiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩

variable [G.Ranked] [FreeUl U] [g.LengthPreserving]

omit [G.Tensor] [g.Sym] in
theorem fr {x a l} (h : L g x a l) :
    Deg.FullRelax U (fun i => ((W i).η.ob (a i)).full) ((S g).η x).full l.Cut
      (fun i => (W i).D (a i)) ((c g).D x) := by
  obtain ⟨rfl, rfl⟩ := h
  exact Deg.fullRelax_relax
    ((E g x).l.valCone.congr_host ((E g x).eta.mono fun _ h => congrArg _ h.symm))
    ((E g x).adm.bundle.mono fun _ h => h.fullOn) (E g x).adm.ui

def kit [ChartTheory] : Kit g where
  S := S g
  c := c g
  P := P g
  I := (E g).symm Frame.one
  L := L g
  rel := {
    ok _ := trivial
    ev {x} := by rintro _ _ ⟨rfl, rfl⟩; exact (E g x).adm.bundle
    src {x} := by rintro _ _ ⟨rfl, rfl⟩; exact (E g x).eta.mono fun _ hi => hi.symm
    tgt h := congrArg _ h.2.symm
    exists_link _ := ⟨_, _, rfl, rfl⟩
    plus {x _ _ y _ _} := by
      rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      exact enc g ((E g x).plus (E g y))
    laws := .of_forall fun i => chart_law (W i)
    ok_of_reg _ := trivial
    relax h := (fr g h).relax
    recover_bot h := (fr g h).recover_bot
    recover_full h := (fr g h).recover_top }
  closed _ _ := (fr g ⟨rfl, rfl⟩).tgt.toGood
  fr := fr g
  adm {x} := by rintro _ _ ⟨rfl, rfl⟩; exact (E g x).adm
  has h l e := ⟨_, enc g ⟨_, l, h, e⟩⟩
  unit := enc g Frame.one
  mul {x _ _ y _ _} := by
    rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact enc g ((E g x).mul (E g y))

end Raw

public theorem kit [G.Ranked] [FreeUl U] [g.LengthPreserving] [ChartTheory] :
    Nonempty (Kit g) :=
  ⟨Raw.kit g⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
