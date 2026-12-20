module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Display
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Limited
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Chart

/-!
# Vertical charts satisfy the word laws
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

private abbrev arr (A B : (L.W I).Col) :=
  (L.pick A).Arrow (L.pick B)

private theorem limited (m : I → L.Mode) :
    Chart.Limited (L.quat.probe (L.coord m))
      (E.D.ampChart (L.W I) (L.realize.wordObj m)) L.arr where
  larger := (L.valid.form_word m).ampChart_law
  full := L.full
  law_degree A := (L.quad_weak A (L.coord m)).toLaw
  reg h := L.reg h m
  deg h := L.degree h m
  integral_larger {A B f} hf := by
    apply (L.valid.form_word m).ampChart_integral.mpr
    change E.D.Integral (L.realize.ampObj A m) (L.realize.ampObj B m) f
    rw [(L.frame A).obj, (L.frame B).obj]
    exact (Coh.chart_integral _).mp
      ((L.frame A).live.integral (L.frame B).live (L.at_configs m) hf _)
  map {A B} := (L.frame A).live.map (L.frame B).live
  comap {A B} := (L.frame A).live.comap (L.frame B).live
  id A := (L.frame A).on.id
  zero A B := (L.frame A).on.zero (L.frame B).on
  add := Pr.Arrow.add
  comp := Pr.Arrow.comp
  inc A := (L.frame A).table.inc_of (L.frame _).table
  pr A := (L.frame A).table.pr_to (L.frame _).table

variable {A B : (L.W I).Col}

private theorem arr_of {p q f} (h : L.Frame p A) (k : L.Frame q B) (hf : p.Arrow q f) :
    L.arr A B f := by
  have s := (k.table.id (L.frame B).table).comp (hf.comp ((L.frame A).table.id h.table))
  rw [Arr.comp_id (hf.on.src.trans h.on.obj), Arr.id_comp (hf.on.tgt.trans k.on.obj)] at s
  exact s

theorem integral {p q f} (h : L.Frame p A) (k : L.Frame q B) (hf : p.Arrow q f) (x) :
    (L.quat.probe x).Integral A B f :=
  (L.limited (L.hm x)).integral (L.arr_of h k hf)

theorem scalars (T : Type*) [Field T] [E.N.Linear T] [E.D.G.Linear T]
    [E.D.G.Compatible T] [E.Φ.Linear T] : L.quat.words.Scalars T :=
  fun x A _ a =>
    L.integral (L.frame A) (L.frame A) ((L.frame A).on.sca a) (combine x)

private theorem rename (m : I → L.Mode) (e : J ≃ I) (B : (L.W J).Col) :
    (L.quadD (B.rename e) (L.coord m)).Same (L.quadD B (L.coord (m ∘ e))) := by
  have h := (L.frame B).rename e
  have r {u} : (L.vd (B.rename e)).Reg u ↔ (L.vd B).Reg u :=
    h.reg.trans ((L.frame B).live.reg_rename (renameCoord e L.C)
      (L.sub_rename e) (L.sub_rename e.symm))
  refine ⟨fun _ => r, fun hu => ?_⟩
  refine (L.degree hu m).trans (Eq.trans ?_ (L.degree (r.mp hu) _).symm)
  rw [Realize.horizontal, L.valid.ampObj_rename]; rfl

private theorem boxed (m : I → L.Mode) (e : J ⊕ K ≃ I) :
    (L.quat.probe (L.coord (m ∘ e ∘ Sum.inl))).Boxed (L.quat.probe (L.coord (m ∘ e ∘ Sum.inr)))
      (L.quat.probe (L.coord m)) (L.X.wordBox e) := by
  refine (L.limited m).boxed (L.limited _) (L.limited _) ?_ ?_ ?_
  · exact (L.valid.form_word _).ampChart_boxed (L.valid.form_word _)
      (L.X.wordSplit_on e) (L.X.wordSplit_iso e) (L.valid.wordObj_split m e)
  · intro A B u v hu hv
    exact ((L.frame A).mix (L.frame B) e).reg.mpr
      ((L.frame A).live.reg_mix (L.frame B).live _ (L.sub_left e) (L.sub_right e) hu hv)
  · intro A B A' B' f g hf hg
    exact L.arr_of ((L.frame A).mix (L.frame B) e) ((L.frame A').mix (L.frame B') e)
      (Pr.Arrow.mix hf hg _)

theorem law : L.quat.words.Law where
  law p := (L.limited (fun i => .H (p i))).law
  columns p := (L.limited (fun i => .H (p i))).columns
  reg _ _ _ _ := Iff.rfl
  rename' e p A _ := L.rename (fun i => .H (p i)) e A
  boxed' e p _ := L.boxed (fun i => .H (p i)) e

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
