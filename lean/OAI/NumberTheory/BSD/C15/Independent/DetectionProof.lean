module

public import OAI.NumberTheory.BSD.C15.Independent.Detection
public import OAI.NumberTheory.BSD.C15.Independent.Ladder
public import OAI.NumberTheory.BSD.AG.Metric.SupAPI
import OAI.NumberTheory.BSD.C15.Pencil.Section
import OAI.NumberTheory.BSD.C06.Lex.WidthAct

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C15.Independent
open Mixed Horiz Lit AG PK RankCircuits.EC ShaFiniteness Stage Obj HeckeWeil.AR

/-! ## Kit -/

section
variable [EncodeAPI] [stage.GradeAPI] [PureAPI]
variable {X : Case} {S : ArithSys} (F : Bank X S)

public theorem short_sheet {s t r : Shape} {d : Width} {a b : MarkVal}
    (h : s.Diff t d) (h' : t.Diff r d) (hs : s.Good)
    (ha : a ∈ marks X.E d) (hb : b ∈ marks X.E d) (hn : NoBase a b) :
    ((F.act s t a).obj.prod (F.act s t b).obj).Short
      ((-(F.act t r b).obj).desc (F.act t r a).obj) := by
  rw [← h'.inc_eq, ← h.inc_eq]
  have hh := LexMod.Good.short_pencil (F.good hs) h.width h.width ha hb hn
  rw [LexMod.act_neg] at hh
  cases s
  unfold Shape.inc
  rw [F.act_mk, F.act_mk, F.act_mk, F.act_mk]
  exact hh

variable [MulAPI]

/-- The kit, also used in the final independence proof. -/
@[expose] public def kit : Kit X.E S.coord where
  obj := F.obj
  act := F.act
  mul := F.mul
  short h h' := short_sheet F h.toDiff h'.toDiff
  plucked h ha := F.mulLaw.pluck h ha
  integral h hf := F.mulLaw.integral h hf
  comp h h' hf hg := F.mulLaw.comp h h' hf.choose_spec.1 hg.choose_spec.1
  add h hf hg := F.mulLaw.add h hf.choose_spec.1 hg.choose_spec.1
  congr h hf he := F.mulLaw.congr h hf.choose_spec.1 he

end

/-! ## Coordinate pencils -/

variable [OKAPI] [MarkAPI] [ToSAPI] [ToSSupAPI] [ToSDefinedAPI]

private theorem pencil_factor (E : Geo) (c : Weier) {i : Axis}
    (hi : i.color = .E) (hd : i.div = true) {r : ℚ} (hr : 0 < r) :
    Factor E (r • c.weight i)
      (power (c.pencil E i 0) r) (power (c.pencil E i 1) r) (charge E (r*c.degree)) := by
  rw [Weier.weight, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, c.pencil_zero]
  exact factor_axis hi hd hr (mul_comm ..) (by
    cases c
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩)

variable [SupOrdAPI]

private theorem Kit.pencil_detect
    {E : Geo} {A : AC} [A.Tensor] {currency : A.Coord ⊤} (F : Kit E currency)
    {P : A.Point} {q : Option Nat.Primes} (hp : F.Regular P q)
    (hq : ∀ p, q = some p → E.Good p)
    {t s : Shape} (c : Weier) {i} {r : ℚ} (hi : i ∈ s.z) (hr : 0 < r)
    (h : t.Step s (r • c.weight i)) (hg : (s.dec ((5*r) • c.weight i)).Good) :
    ⨅ j, (F.mulAt P t s (power (c.pencil E i j) r)).dker = ⊥ := by
  have ok j : OKAt E q (r • c.weight i) (power (c.pencil E i j) r) := by
    refine okAt_power (c.weight_raw _) (c.pencil_mem ..) hr.le (fun hn w hw => ?_)
    cases q with
    | none => exact (hn rfl).elim
    | some _ => exact c.supOrd_pencil_le_one _ _ _ _ hw (hq _ rfl)
  have fact := pencil_factor E c (h.right.unif_z.1 hi) (h.right.unif_z.2 hi) hr
  rw [mul_smul] at hg
  apply bot_unique
  refine le_trans ?_ (F.detect hp h hg (ok 0) (ok 1) ?_ fact)
  · exact le_inf (iInf_le _ 0) (iInf_le _ 1)
  · intro hn w hw
    cases q with
    | none => exact (hn rfl).elim
    | some _ => exact charge_good (hq _ rfl) hw _

variable [EncodeAPI] [stage.GradeAPI] [PureAPI] [MulAPI] [TestAPI]

public theorem detection : DetectionAPI where
  detect F _ _ _ _ hp hq c :=
    Kit.pencil_detect (kit F) (fun _ _ _ _ h => F.mul_regular hp h) hq c

end OAI.NumberTheory.BSD.C15.Independent
