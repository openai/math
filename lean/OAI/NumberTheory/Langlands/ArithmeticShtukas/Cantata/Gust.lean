module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata.Virtuoso
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Wind
import OAI.NumberTheory.Langlands.WireSys.ActAverage
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Producing Wind from Virtuoso
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open FundamentalCurve

namespace Cantata

open CategoryTheory.Langlands

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K] {d : Donor T.K}
local notation "J" => T.atLevel d.joined

@[reducible] private def action (T : Tower B) : T.D.sub.sys.RightAct T.K :=
  T.D.action.comp (MonoidHom.inr _ _)

private lemma rung (ha : (action T).IsContinuous) {X} (x : T.D.sub.sys.pred X)
    (hx : (J).mem x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ g ∈ d.rung n, dist ((action T).act g x) x < ε := by
  have o := isOpen_lt ((ha x).dist (continuous_const (y := x)))
    (continuous_const (y := ε))
  have h : Antitone (fun n => (d.rung n : Set T.K)) := fun _ _ k => d.rung_anti k
  suffices ∃ n, (d.rung n : Set T.K) ⊆ {g | dist ((action T).act g x) x < ε} from
    this.imp (fun _ h g => h (a := g))
  apply exists_subset_nhds_of_compactSpace h.directed_ge d.rung_closed
  rw [mem_nhdsSet_iff_forall]
  intro g hg
  have e : (action T).act g x = x := (T.mem_atLevel.mp hx) g
    (by rw [d.joined_eq, Subgroup.mem_iInf]; exact Set.mem_iInter.mp hg)
  apply o.mem_nhds
  show dist _ _ < ε
  rw [e, dist_self]; exact hε

variable [T.D.sub.sys.Complete]

theorem approx_rung (h : T.D.action.IsContinuous) {X} (x : (J).sys.pred X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n y, (T.atLevel (d.rung n)).mem ((J).incl y) ∧ dist x y ≤ ε := by
  have ha : (action T).IsContinuous := fun _ z =>
    (h z).comp (continuous_const.prodMk continuous_id')
  obtain ⟨n, hn⟩ := rung ha ((J).incl x) ((J).incl_mem x) hε
  obtain ⟨y, hy, e⟩ := ha.exists_fixed_subgroup _ (d.rung_closed n).isCompact
    (fun g hg => (hn g hg).le)
  exact ⟨n, ⟨y, T.atLevel_anti (d.joined_rung _) hy⟩, hy, e⟩

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew]
variable {A : Cloud} [A.Central] (R : Showroom.Stage A) (G : TFun B.R.N A.N)
variable {f : Cantata d (G.seq R.F)}
variable {L : Low.Dock A R.F}
variable {I : Type} {V : UFrame I}
variable {S : Slots A (chart d.p) V} {P : Pod A (chart d.p)}

open Display

theorem Virtuoso.wind (v : f.Virtuoso L)
    (fit : ∀ {t : ℝ} (ht : 0 < t) {X} (u : R.Cut t X), R.door.Pair ht u (L.cut ht u))
    (act : T.D.action.IsContinuous)
    (hp : P = (f.guitar v.toFingered).pod)
    (thin : ∀ {X Y : A.N} {m : _ → A.W.Mat X Y}, P.At 0 m → S.GoodThin m) :
    f.Wind R G P S (fun x => (T.atLevel d.good).mem ((J).incl x)) := by
  subst P
  constructor
  · intro X x t ht ε hε
    obtain ⟨n, y, hy, e⟩ := approx_rung act x (div_pos hε ht)
    obtain ⟨m, p, s⟩ := v.split n y hy
    refine ⟨m, ⟨⟨n, p⟩, fun z => (s z).1⟩, fun z => ?_⟩
    unfold Film.billow Sail.sail
    rw [(fit ht _).cut, (s z).2 t ht, (fit ht _).dist (fit ht _)]
    refine ((genRedMono t _).rdist_le (f.view z.val x) (f.view z.val y)).trans ?_
    erw [genRedMono_scale, max_eq_left ht.le]
    change t * dist (f.view z.val x) (f.view z.val y) ≤ ε
    rw [(f.view z.val).dist_app]
    exact (le_div_iff₀' ht).mp e
  · intro X x hx
    obtain ⟨m, p, s⟩ := v.split 0 x (by simpa only [d.rung_zero])
    exact ⟨m, ⟨⟨_, p⟩, fun z => (s z).1⟩, thin p,
      fun ht => funext fun z => (fit ht _).cut.trans ((s z).2 _ ht).symm⟩

end Cantata
end OAI.NumberTheory.Langlands.ArithmeticShtukas
