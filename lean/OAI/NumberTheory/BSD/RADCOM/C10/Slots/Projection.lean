module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.MakeBatch
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.CollageTask
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Inking
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Camera
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Film
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Chart
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.PressureStack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.EchelonMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Link
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Making a batch

Assemble pixels from a panel. The only less direct step is
transporting the ticket inequality from pixels to the whole word
row. For this we pass through echelon in an **external** link,
so each target obtained in a pixel meets the requirements for the
ticket inequality.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR Cfg

variable [Coh.ChartTheory] {ι : Type} [Fintype ι]

namespace StackPay

variable {D : Coh} [D.Here] {I : Type} [Fintype I]
    {s : D.G.Stack I} {a b : I → D.C.Ob} {A B : D.C.Ob}
    {p : Pens ι (I → D.G.Cut)}

theorem pressure (ha : D.Stable s a A) (hp : p.Nonneg) (w : ℝ) :
    (D.D A).P (p.map s.box) w = ∑ i, (D.D (a i)).P (p.map (· i)) w :=
  ((D.chart_stable).mpr ha).P_box D.chart_law
    (fun i => (ha.part i).bundle.good.feasible) hp w

variable {q : D.G.Cut} {X : I → D.G.Cut} {m : ℝ}

theorem clamped (ha : D.Stable s a A) (hp : p.Nonneg)
    (hq : q ≤ s.total.full) (hx : ∀ i, X i ≤ (s.part i).full)
    (he : s.echelon q = s.box X) (w) (hm : 0 ≤ m) :
    (D.D A).clamped (p.map s.box) w q q m ≤
      ∑ i, (D.D (a i)).clamped (p.map (· i)) w (X i) (X i) m := by
  have hec : (p.map s.box).map s.echelon = p.map s.box := by
    rw [Pens.map_map]
    exact congrArg (p.map) (funext fun u => (s.split_box u).echelon_eq)
  unfold Deg.clamped
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← s.len_echelon hq, he, s.len_box hx]
  refine sub_le_sub_right ?_ _
  have hi := ((D.chart_stable).mpr ha).P_echelon D.chart_law ha.bundle.good.feasible
    (((hp.map s.box).push hm q).push hm q) (w+m)
  rw [Pens.map_push, Pens.map_push, hec, he, ← Pens.map_push, ← Pens.map_push] at hi
  rw [D.chart_D, pressure ha ((hp.push hm X).push hm X)] at hi
  simpa only [Pens.map_push] using hi

theorem due (ha : D.Stable s a A) (hb : D.Stable s b B) (hp : p.Nonneg)
    (hq : q ≤ s.total.full) (hx : ∀ i, X i ≤ (s.part i).full)
    (he : s.echelon q = s.box X) (w) (hm : 0 ≤ m) :
    dueReplay (D.D A) (D.D B) (p.map s.box) w m q ≤
      ∑ i, dueReplay (D.D (a i)) (D.D (b i)) (p.map (· i)) w m (X i) := by
  unfold dueReplay
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_add_distrib, pressure hb hp, pressure hb hp]
  exact sub_le_sub_right (add_le_add (clamped ha hp hq hx he w hm)
    (clamped hb hp hq hx he w hm)) _

end StackPay

variable {κ : Type} [UPTheory] {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Here] [D.Here] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
    {ext : Φ.Link → Pack F L} {N : Rig F L ρ}
    {Ω : Samples} {g : Prog s Ω} {t : Telescope g.geo} {C : Type} [Fintype C]

variable [FreeUl U] [Pack.Theory.{0}]

omit [Coh.ChartTheory] in
/-- Echelon pieces are external. Use a total auxiliary external
link to pull back along the whole stack. -/
theorem pieces (lens : Lens ext N)
    {I : Type} [Fintype I] {t : D.G.Stack I} {p : I → Φ.Link} {Q : Pack F L}
    (h : Pack.Stable t (ext ∘ p) Q)
    {q} (hq : Q.Wit q) :
    q ≤ t.total.full ∧
    ∃ u : I → s.N.Cut, (∀ i, u i ≤ (p i).src.full) ∧
      (∀ i, (p i).cut (u i) ≤ (t.part i).full) ∧
      t.echelon q = t.box (fun i => (p i).cut (u i)) := by
  have ht i : (p i).tgt = t.part i := (lens.exterior.base _).symm.trans (h.part i)
  let u := stack (fun i => (p i).src)
  let w := u.link t p
  have hw : Map.LinkedStack u t p w := u.linkedStack t p (fun _ => rfl) ht
  have hs : Pack.Stable t (ext ∘ p) (ext w) :=
    { total := (lens.exterior.base w).trans hw.tgt
      part := h.part
      inc i := hw.arr_inc i ▸ lens.exterior.graph _ _ (hw.inc_on i)
      pr i := hw.arr_pr i ▸ lens.exterior.graph _ _ (hw.pr_on i) }
  obtain ⟨X,hX,rfl⟩ := (lens.out w _).mp ((h.unique hs).wit hq)
  have hpr i : w.arr w (u.proj i) = t.proj i := by
    rw [Stack.proj, w.arr_comp _ _ (hw.pr_on i) (hw.inc_on i), hw.arr_inc, hw.arr_pr]
    rfl
  have hX' : X ≤ u.total.full := hw.src ▸ hX
  refine ⟨hw.tgt ▸ w.cut_le_full X,
    fun i => (u.pr i).map (u.echelon X), ?_, ?_, ?_⟩
  · intro i
    rw [hw.part_src]
    wt
  · intro i
    rw [← ht]
    exact (p i).cut_le_full _
  · rw [← w.cut_echelon hw.src hpr, ← hw.cut_box,
      (u.split_echelon hX').box_eq]

namespace Panel
variable {lens : Lens ext N} {y : Φ.Link} {z : Magazine g C y} {b : Row G F L Φ g}
    (pnl : Panel lens t b z)
    (film : lens.Films t C z.link (g.wt C) (g.wt_pos C))

omit [Coh.ChartTheory] in
theorem exterior :
    Pack.Stable pnl.stack (ext ∘ (fun i => (pnl.pix i).e * z.link))
      (b.r.letterPack (C := C) 0 (ext y)) :=
  (pnl.packed 0).congr (fun i => ((pnl.blank i).mul (.refl _)).trans
    (lens.exterior.mul _ _).symm) (.refl _)

def cuts (T : g.Tpl C y.src) := fun i => (pnl.pix i).yield z.link T

omit [Coh.ChartTheory] [FreeUl U] [Pack.Theory] [Fintype ι] [D.Here] in
theorem cut_eval (p : Pens ι (g.Tpl C y.src)) :
    p.map (b.eval.atWord C y) = (p.map pnl.cuts).map pnl.stack.box := by
  rw [Pens.map_map]
  exact congrArg _ (funext pnl.eval)

omit [Coh.ChartTheory] [FreeUl U] [Pack.Theory] [D.Here] in
theorem avg (f : (C → Ω) → ℝ) :
    (b.quad.pi C).avg f =
      ∑ i, (pnl.pix i).mass (g.wt C) * f (pnl.pix i).sample :=
  Finset.sum_congr rfl fun i _ => by rw [pnl.mass,pnl.sample]

include pnl film

omit [Coh.ChartTheory] in
theorem length (T : g.Tpl C y.src) :
    len (b.eval.atWord C y T) = (b.quad.pi C).avg ((g.allStage C y.src).runρ T) := by
  have hh i : (pnl.pix i).yield z.link T ≤ (pnl.stack.part i).full := by
    have e : (ext ((pnl.pix i).e * z.link)).base = pnl.stack.part i := pnl.exterior.part i
    rw [← e, lens.exterior.base]
    exact film.host (pnl.lit i) T
  rw [pnl.eval, pnl.stack.len_box hh, pnl.avg]
  exact Finset.sum_congr rfl fun i _ => film.len (pnl.lit i) T

omit [Coh.ChartTheory] in
theorem price {x : QCol C} {T} {f : (C → Ω) → ℝ}
    (h : ∀ ω, (g.allStage C y.src).hit x T ω (f ω)) :
    (b.r.letterPack (allH x) (ext y)).Price (b.eval.atWord C y T) ((b.quad.pi C).avg f) := by
  rw [pnl.eval, pnl.avg]
  exact (pnl.packed (allH x)).price_box fun i => film.price (pnl.lit i) (h _)

omit [FreeUl U] [Pack.Theory] in
theorem pressure (c : C → Cfg G κ) {p : Pens ι (g.Tpl C y.src)} (hp : p.Nonneg) (w) :
    (b.δ ext c y).P (p.map (b.eval.atWord C y)) w =
      (b.quad.pi C).avg ((g.allStage C y.src).runW (probe U c) p w) := by
  rw [pnl.cut_eval, Row.δ, StackPay.pressure (pnl.stable c) (hp.map pnl.cuts), pnl.avg]
  exact Finset.sum_congr rfl fun i _ => film.pressure (pnl.lit i) hp c w

end Panel

variable [TensorPressureTheory] [s.PPRank] [Φ.Total] [Φ.LengthPreserving]
    {lens : Lens ext N}

theorem Camera.batch (cam : Camera lens g) : Nonempty (Batch ext N g) := by
  have films (C : Type) [Fintype C] (y : Φ.Link) :=
    lens.films (fun l => (lens.exterior.nl l).neutral) cam.scope C y (g.wt C) (g.wt_pos C)
  refine ⟨⟨cam.row, cam.mesh, ?_, ?_⟩⟩
  · intro k
    have l := cam.law k
    refine ⟨l.valid,l.rk,l.H_zero,l.V_zero,l.ready,l.neutral,l.natural,?_,?_,?_⟩
    · intro C _ _ y
      obtain ⟨z,hz⟩ := cam.panel C y
      obtain ⟨pnl⟩ := hz k
      exact pnl.length (films _ _)
    · intro C _ _ y c _ _ _ hp
      obtain ⟨z,hz⟩ := cam.panel C y
      obtain ⟨pnl⟩ := hz k
      exact pnl.pressure (films _ _) c hp
    · intro C _ _ y x T f h
      obtain ⟨z,hz⟩ := cam.panel C y
      obtain ⟨pnl⟩ := hz k
      exact pnl.price (films _ _) h
  · intro C _ _ y x _ _ p w m hp hm hmw
    obtain ⟨z,hz⟩ := cam.panel C y
    obtain ⟨R,e,T,hT⟩ := (films C z.link).ticket x hp hm hmw
    refine ⟨R,e,T,?_⟩
    intro k q b hw
    obtain ⟨pnl⟩ := hz k
    obtain ⟨hq,u,hu,hx,he⟩ := pieces lens pnl.exterior hw
    dsimp only [b]
    rw [pnl.cut_eval, pnl.avg]
    exact (StackPay.due (pnl.stable (allH x)) (pnl.stable (allV x))
      (hp.map _) hq hx he w hm.le).trans
      (Finset.sum_le_sum fun i _ => hT (pnl.lit i) _ (hu i))

end OAI.NumberTheory.BSD.RADCOM.C10
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Diag

public theorem makeBatch
    [BareTheory.{0}] [Inking] [HasCollages]
    [Coh.ChartTheory] [TensorPressureTheory] : MakeBatch where
  make lens _ g := by
    obtain ⟨cam⟩ := lens.camera g
    exact cam.batch

end OAI.NumberTheory.BSD.RADCOM.C10
