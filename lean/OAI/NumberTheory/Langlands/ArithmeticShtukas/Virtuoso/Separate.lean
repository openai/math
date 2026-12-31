module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maestro
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Rung
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Loud
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Line
import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.AF.AFProdSb
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# The pod separates patches
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open FundamentalCurve Cyc
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
  {d : Donor T.K} {n : ℕ} {X Y : B.R.N}

local notation "S" => T.atLevel d.joined
local notation "H" => T.atLevel (d.rung n)

local notation "go" => WireSys.RightAct.act (T.atLevelAct (d.rung n))

private theorem hear (hf : RungFaithful d) {g h}
    (hg : g ∈ d.good) (hh : h ∈ d.good)
    (pg : d.chi g ∈ patch d.p n) (ph : d.chi h ∈ patch d.p n)
    (hne : d.chi g ≠ d.chi h) : go (1,g⁻¹) ≠ go (1,h⁻¹) := by
  intro he
  have hr : g⁻¹ * h ∈ d.rung n := by
    apply hf n _ (d.good.mul_mem (d.good.inv_mem hg) hh)
    intro X x hx
    have e : go (1,g⁻¹ * h) ⟨x,hx⟩ = ⟨x,hx⟩ := by
      erw [show ((1,g⁻¹ * h) : T.Z) = (1,g⁻¹) * (1,h) from Prod.ext (one_mul _).symm rfl,
        WireSys.RightAct.act_mul_app, he, ← WireSys.RightAct.act_mul_app,
        show ((1,h⁻¹) : T.Z) * (1,h) = 1 from Prod.ext (one_mul _) (inv_mul_cancel _),
        WireSys.RightAct.act_one_app]
    exact congrArg (H).incl.app e
  have he' : trunc d.p n (d.chi (g⁻¹ * h)) = 1 := hr.2
  rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at he'
  exact hne (patch_bij.injOn pg ph he')

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {A : Cloud} {G : TFun B.R.N A.N} {F : TFun A.N (FB C)}
  {f : Cantata d (G.seq F)} {k : Cantata.Fingered f}

local notation "P" => Pod.Gens.pod (Cantata.guitar f k)
variable [Subsingleton (Eval C)] [A.Central] [Wires.ExtensionKit.{0,0}]
  (L : Low.Dock A F)

include L

private theorem table_diff {x : (S).sys.pred (bip X Y)} {u}
    (hu : Cantata.Table f x u) (z w : Pt d.p) {t : ℝ} (ht : 0 < t) :
    gap (f.cut z.val t x) (f.cut w.val t x) ≤
      A.W.crk t (A.W.wire.map (u z) - A.W.wire.map (u w)) := by
  rw [← hu z, ← hu w, AF.graphSb_eq, AF.graphSb_eq, ← A.W.wire.map_sub, crk_passive L ht,
    F.map_sub, (win t).map_sub, ← Mor.dist_eq, ← Mor.gap_graph]
  exact Mor.gap_push _ _ _

variable {s}
variable (c : Chorus d s f) (tr : UniversalTransverse T.D.sub.sys.mass)
variable (hf : RungFaithful d)

include c tr hf

private theorem pair {g h}
    (hg : g ∈ d.good) (hh : h ∈ d.good)
    (pg : d.chi g ∈ patch d.p n) (ph : d.chi h ∈ patch d.p n)
    (hne : d.chi g ≠ d.chi h)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) (R : ℝ) :
    ∃ (U : A.N) (m : Pt d.p → A.W.Mat U U), (P).At n m ∧
      0 < A.W.rank U ∧
      ∀ z : Pt d.p, v z.val ≤ R →
        (t - ε) * A.W.rank U ≤ A.W.crk t
          (m ((chart d.p).rot (d.chi g) z) - m ((chart d.p).rot (d.chi h) z)) := by
  have : T.D.sub.sys.Independent := s.independent
  obtain ⟨b,hb⟩ := coda (rung_tr tr) (hear hf hg hh pg ph hne)
  have hz : gap (go (1,g⁻¹) b.rel) (go (1,h⁻¹) b.rel) = (H).sys.mass b.Y := by
    rw [gap, hb, (H).sys.rk_bot, sub_zero, WireSys.Emb.rk_app, b.rk_rel]
  let r := (t - ε) * (H).sys.mass b.Y / t
  have hr : r < (H).sys.mass b.Y := by
    unfold r
    rw [div_lt_iff₀ ht, mul_comm _ t]
    exact mul_lt_mul_of_pos_right (sub_lt_self _ he) b.pos
  obtain ⟨a,ha⟩ := loud c (climb b.rel) hg hh (r := r)
    (by rw [← climb_act, ← climb_act, WireSys.Emb.gap_app, hz]; exact hr) ht R
  obtain ⟨u,hu,hu'⟩ := primitive L (k := k) (b.chord.emb (go a))
  rw [climb_act] at hu
  have eq : A.W.rank (G b.Y) = (H).sys.mass b.Y :=
    (song_rank L f b.Y).trans (climb.mass_eq _).symm
  refine ⟨_, _, hu', by rw [eq]; exact b.pos, fun z hz => ?_⟩
  rw [eq, ← div_mul_cancel₀ ((t - ε) * _) ht.ne']
  exact (ha z.val z.property hz).trans
    (table_diff L hu ((chart d.p).rot (d.chi g) z) ((chart d.p).rot (d.chi h) z) ht)

theorem separates : (P).Separates := by
  intro n g h pg ph hne t ε _ R ht he _
  obtain ⟨g,hg,rfl⟩ := k.lifts g
  obtain ⟨h,hh,rfl⟩ := k.lifts h
  obtain ⟨U,m,hp,pos,hm⟩ := pair L c tr hf (k := k) hg hh pg ph hne ht he R
  exact ⟨_,_,_,hp,pos,rfl,fun z _ => hm z⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
