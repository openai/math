module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Lens
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Restrict
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Reach
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Local scene for spectrum

A single frame with a robust evaluation at an operator point on
the two columns. Testing occurs in a full family of charts for all
phases and PSD tests, coherently quaternionic.

The family will be required **centered** for many purposes; this
condition persists on invariant-flat subquotients.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open AG C11EC Energy

variable {C : Sheet} [C.Ab] [C.Length] [C.Linear KB]

structure Scene [C.Complete] (S : Shell C) (β : Beta) (I : Type) [Fintype I] [DecidableEq I] where
  c : Chart S ((I → UQuat) → β.Form (I × Fin 2))
  sh : S.Shapes
  setup q : Setup (c.phase q) sh
  coherent {A x} : c.Reg A x → Plane.Coherent (c.deg A x)
  W : C.Ob
  op : Op W (mp (I × Fin 2))
  splitter : op.Splitter
  base : S.F
  robust (q) {X} : 0 ≤ X → op.Robust ((c.phase q).test X) sh base
  purity (q y) {u : I → BVec} :
    (∀ i, IsCoprime (u i 0) (u i 1)) →
    (∀ i, ∑ j, (u i j : ℝ) * y (i,j) = 0) →
    op.Pure ((c.phase q).test (β.sq y)) base (splitter.edge u)

variable [C.Complete]
namespace Scene

variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable (D : Scene S β I)

def Centered : Prop := ∀ q, Strong (D.c.phase q) D.base

abbrev test (q) (X) := (D.c.phase q).test X

abbrev lens (l : Lens I) (z) := D.test (probePhase l.x) (l.test β z)
abbrev col (x) (z) := D.test (probePhase x) (β.sq (probeVec x z))

variable {K M : C.Cut}

structure Invariant (K) : Prop where
  reg : D.c.Reg D.base K
  stable : D.op.Stable K

structure Flat (K) : Prop extends D.Invariant K where
  zero : D.c.deg D.base K = 0

theorem good (q) {X} (h : 0 ≤ X) : D.op.Good (D.test q X) D.sh D.base :=
  (D.robust q h).good

theorem ok : S.Ok D.base := (D.good 1 le_rfl).ok
theorem eta : S.η D.base = D.W := (D.good 1 le_rfl).eta

theorem law (q) {X} (h : 0 ≤ X) : (D.test q X).Law := (D.setup q).law.test h

theorem strict : D.sh.Strict := (D.setup 1).strict

theorem invariant_full : D.Invariant D.W.full :=
  ⟨D.eta ▸ (D.setup 1).law.full D.ok, D.op.stable_full⟩

theorem flat_bot : D.Flat ⊥ where
  reg := (D.setup 1).law.bot D.ok
  stable := D.op.stable_bot
  zero := funext fun q => (D.setup q).law.deg_bot D.ok

def sub (h : D.Invariant K) : Scene S β I where
  c := D.c
  sh := D.sh
  setup := D.setup
  coherent := D.coherent
  W := D.W.sub K
  op := D.op.sub h.stable
  splitter := D.splitter
  base := D.sh.sub D.base K
  robust q _ g := (D.robust q g).sub h.reg h.stable
  purity q y _ p g := by
    exact (D.purity q y p g).sub (D.robust q (β.sq_nonneg y)) h.reg h.stable

def quot (h : D.Invariant K) : Scene S β I where
  c := D.c
  sh := D.sh
  setup := D.setup
  coherent := D.coherent
  W := D.W.quot K
  op := D.op.quot h.stable
  splitter := D.splitter
  base := D.sh.quot D.base K
  robust q _ g := (D.robust q g).quot h.reg h.stable
  purity q y _ p g := by
    exact (D.purity q y p g).quot (D.robust q (β.sq_nonneg y)) h.reg h.stable

variable {D} {X : β.Form (I × Fin 2)}

theorem Invariant.le (h : D.Invariant K) : K ≤ D.W.full :=
  D.eta ▸ (D.setup 1).law.le h.reg

theorem Invariant.sub (h : D.Invariant K) (q) (hX : 0 ≤ X) :
    (D.test q X).Tight (D.sub h).base D.base (D.W.incl K) := by
  rw [← D.eta]; exact ((D.setup q).full hX).incl h.reg

theorem Invariant.quot (h : D.Invariant K) (q) (hX : 0 ≤ X) :
    (D.test q X).Tight D.base (D.quot h).base (D.W.proj K) := by
  rw [← D.eta]; exact ((D.setup q).full hX).proj h.reg

theorem Flat.test (h : D.Flat K) (q) (X) : (D.test q X).deg D.base K = 0 := by
  rw [Chart.deg_test, Chart.deg_phase, h.zero, Pi.zero_apply, map_zero]

namespace Centered
variable (h : D.Centered)
include h

theorem total : D.c.d D.base = 0 := funext fun q => (h q).total

theorem nonpos (r : D.c.Reg D.base K) : D.c.deg D.base K ≤ 0 :=
  fun q => (h q).nonpos r

theorem full : D.Flat D.W.full :=
  ⟨D.invariant_full, D.eta ▸ h.total⟩

theorem test_nonpos (q) (hX : 0 ≤ X) (r : D.c.Reg D.base K) :
    (D.test q X).deg D.base K ≤ 0 :=
  (Form.monotone_dot hX (h.nonpos r q)).trans_eq (map_zero _)

theorem flat (q) (hX : X.PD) (hk : D.Invariant K) (e : 0 ≤ (D.test q X).deg D.base K) :
    D.Flat K :=
  ⟨hk, (D.coherent hk.reg).zero_of_phase (h.nonpos hk.reg)
    (hX.eq_of_le_of_dot (h.nonpos hk.reg q) (by rw [map_zero]; exact e))⟩

theorem sub [StrongTheory] (hk : D.Flat K) : (D.sub hk.toInvariant).Centered :=
  fun q => (StrongTheory.sub (D.setup q) (h q) hk.reg (congrFun hk.zero q)).1

theorem quot [StrongTheory] (hk : D.Flat K) : (D.quot hk.toInvariant).Centered :=
  fun q => (StrongTheory.sub (D.setup q) (h q) hk.reg (congrFun hk.zero q)).2

private theorem lattice (hk : D.Flat K) (hm : D.Flat M) :
    D.Flat (K ⊓ M) ∧ D.Flat (K ⊔ M) := by
  have l := D.law 1 Form.pd_one.nonneg
  have i : D.Invariant (K ⊓ M) := ⟨l.inf hk.reg hm.reg, hk.stable.inf hm.stable⟩
  have s : D.Invariant (K ⊔ M) := ⟨l.sup hk.reg hm.reg, hk.stable.sup hm.stable⟩
  have n := l.supermod hk.reg hm.reg
  rw [hk.test, hm.test, add_zero] at n
  exact ⟨h.flat 1 Form.pd_one i
      (n.trans (add_le_of_nonpos_right (h.test_nonpos _ Form.pd_one.nonneg s.reg))),
    h.flat 1 Form.pd_one s
      (n.trans (add_le_of_nonpos_left (h.test_nonpos _ Form.pd_one.nonneg i.reg)))⟩

theorem inf (hk : D.Flat K) (hm : D.Flat M) : D.Flat (K ⊓ M) :=
  (h.lattice hk hm).1

theorem sup (hk : D.Flat K) (hm : D.Flat M) : D.Flat (K ⊔ M) :=
  (h.lattice hk hm).2

theorem closed : IsClosed {K | D.Flat K} := by
  have eq : {K | D.Flat K} =
      {K | D.c.Reg D.base K ∧ 0 ≤ (D.test 1 1).deg D.base K} ∩ {K | D.op.Stable K} :=
    Set.ext fun _ =>
      ⟨fun g => ⟨⟨g.reg, (g.test _ _).ge⟩, g.stable⟩,
       fun ⟨⟨r,e⟩,s⟩ => h.flat 1 Form.pd_one ⟨r,s⟩ e⟩
  rw [eq]
  apply IsClosed.inter
  · exact ((D.setup 1).closed Form.pd_one D.ok).closed.preimage
      (continuous_id.prodMk (continuous_const (y := (0:ℝ))))
  · unfold Op.Stable
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (Sheet.Arr.continuous_map _) continuous_id

end Centered

variable (D)

def line (L : Line (mp (I × Fin 2))) : S.F :=
  D.op.objL D.sh D.base L (D.op.lframe L)

theorem eta_line (L) : S.η (D.line L) = D.W :=
  Op.eta_objL D.strict

theorem ok_line (L) : S.Ok (D.line L) :=
  (D.good 1 le_rfl).ok_objL (D.op.lframe_spec L)

theorem reg_line (L) : D.c.Reg (D.line L) K ↔ D.c.Reg D.base K :=
  (D.robust 1 le_rfl).reg_twist_iff (D.op.lframe_spec _)

variable {D}

theorem Invariant.sub_line (h : D.Invariant K) (q) (hX : 0 ≤ X) (L) :
    (D.test q X).Tight ((D.sub h).line L) (D.line L) (D.W.incl K) :=
  (D.robust q hX).tight_sub_twist h.reg h.stable (D.op.lframe_spec _)

theorem Invariant.quot_line (h : D.Invariant K) (q) (hX : 0 ≤ X) (L) :
    (D.test q X).Tight (D.line L) ((D.quot h).line L) (D.W.proj K) :=
  (D.robust q hX).tight_quot_twist h.reg h.stable (D.op.lframe_spec _)

end Scene
end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
