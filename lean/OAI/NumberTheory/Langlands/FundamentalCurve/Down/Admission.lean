module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Roll
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.CamBasic
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Price
import OAI.NumberTheory.Langlands.Meter.Pull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-! Label lift, pricing and Factory bound. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full] [T.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}

variable [Division] [TorsionData] [Code.Phases] {s : Scalar T}
variable {M : ModeAlg} {X : Spindle.Clear U R}
    {k : Cabinet D M X} {ρ : TimeGroup H → M.Mat}
    {c : Compass (amber U R X)}
    {Λ : Type} [MeasurableSpace Λ] {a : Atlas M Λ X}
variable {N J : Type} [Fintype N] [Nonempty N] [Fintype J]
    {i : Atlas.Index N}
    {t : Preset D X M i.w}
    {B : Spindle.Clear U R} {j : Mor B (i.w.eval X)}
    {e : Set (Ward M Λ N)} {μ : J ↪ N}

variable {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M i.w)}
    {g : AF G (Clear U R)} {X₀ : G} {x₀ : S.M X₀} {o : Lens g X₀ (i.w.eval X)}
    {ink : Pigment G} {ink' : Pigment (Raw U R)}
    {d : Display r S D X g}

variable {oc : On j (a.atIndex i) e} {z : Iris i S g B Λ J}
    {A : Diagram J T.B} {u : z.Spots r A}

open Track

namespace Concert
variable (h : Concert p s c k ρ oc μ d x₀ o ink ink' z)
  (ht : t.Offer k ρ)
include h ht


variable {Y : Type} [MeasurableSpace Y] {y : Ward M Λ N → Y}

theorem label {Q} {x : r.Spot Q B} (hy : Measurable y)
    (hx : r.Exposed p t.root j x) :
    ∃ n, r.Projects (extract oc hy) x n ∧ Spec.Clear n := by
  let P := r.trace.point x
  have tight : (amber U R).toAF.Scales 1 := (amberTrace U R).scales
  let M := (extract oc hy).push (tight.rankHom _)
  have hr := h.exposed_reads ht hx
  have lift (E) (hE : MeasurableSet E) :
      ∃ f : Mor Q Q, P (T.gen.map f).range = M.cell E := by
    obtain ⟨f,hf⟩ := (h.plays ht).lift hr hr _ ((h.good 0 (y ⁻¹' E)).all _)
    refine ⟨f, ?_⟩
    rw [Meter.cell_push,extract,Meter.cell_map _ hE,
      ← h.cell, ← Meter.proj_range]
    change (cam x).lens.cut _ = (amber U R).sub _
    rw [Lens.cut_range (cam x).lens _ r.tight.exact,
      Lens.cut_range z.center _ h.tight.exact,
      tight.exact.sub_range,← hf]
    rfl
  have pos : 0 < P.scale := by
    change 0 < (1 : ℝ) * 1
    norm_num
  have cell (E) (hE : MeasurableSet E) : M.cell E ∈ Set.range P := by
    obtain ⟨f,hf⟩ := lift E hE
    exact ⟨_, hf⟩
  obtain ⟨n,hn⟩ := Meter.exists_push pos cell
  have eq (E) : P (n.cell E) = M.cell E := by rw [← hn,Meter.cell_push]
  refine ⟨n,?_,?_⟩
  · intro E
    change P _ = _
    rw [eq,Meter.cell_push]
    rfl
  · intro E hE
    obtain ⟨f,hf⟩ := lift E hE
    have nn := h.neutral ht hx
    exact nn.clear_of_neutral (nn.obj.range nn.obj (T.obj.map f)) (by
      erw [Bundle.fiber_range]
      exact P.injective pos (hf.trans (eq E).symm))


private theorem revenue [PencilExtension.{0}]
    (fam : s.Family Set.univ A) (hr : z.Render d t u)
    (hy : Measurable y)
    {n : Spec.Label (A 0) Y} (proj : r.Projects (extract oc hy) (z.base u) n) :
    A.Paints n ∧ ∀ E, MeasurableSet E → ∀ W,
      bdeg (A.slice n E W) =
        S.d t.hit (z.table.m W) ((z.n W).cell (y ⁻¹' E)) := by
  choose f hf using fun E W =>
    (h.plays ht).lift (hr.reads W) (hr.reads W) _ ((h.good W (y ⁻¹' E)).all _)
  have nat (E) : A.Natural A Set.univ (f E) := by
    intro W V _ _ a
    apply (cam (u W)).send_injective (cam (u V)) r.tight
    rw [Cam.send_seq _ (cam (u V)),Cam.send_seq _ (cam (u W)),hf,hf,hr.arr,
      plain_send,plain_send, ← AF.map_seq, ← AF.map_seq, h.nat _ trivial trivial,
      AF.map_seq, AF.map_seq]
  have plus (E) (hE : MeasurableSet E) (W) : f Eᶜ W + f E W = aid _ := by
    apply (cam (u W)).send_injective (cam (u W)) r.tight
    rw [Cam.send_add,hf,hf,Cam.send_aid,Set.preimage_compl,
      Meter.proj_compl _ (hy hE), ← AF.map_add, ← Lens.send_add,sub_add_cancel,
      Lens.send_aid,AF.map_aid]
  have cut (E W) : (cam (u W)).lens.cut (T.gen.map (f E W)).range =
      (amber U R).sub ((plainLens g _).cut ((z.n W).cell (y ⁻¹' E))) := by
    rw [← Meter.proj_range,Lens.cut_range (plainLens g _) _ h.tight.exact,
      (amber_exact U R).sub_range,Lens.cut_range (cam (u W)).lens _ r.tight.exact,
      ← hf]
    rfl
  have ran (E) (hE : MeasurableSet E) : (T.gen.map (f E 0)).range = n.cell E := by
    apply (cam (z.base u)).cut_injective r.tight
    have eq : (cam (z.base u)).lens.cut (n.cell E) = _ := proj E
    rw [eq,extract,Meter.cell_map _ hE,← h.cell]
    change (cam (focus (u 0) z.center)).lens.cut _ = _
    rw [cut_focus,cut,← (amber_exact U R).sub_push]
    simp [Lens.cut,plainLens]
  have gen (E) (hE : MeasurableSet E) : T.gen.map (f E 0) = n.proj E := by
    refine (Meter.proj_eq_of_range n hE _ (ran E hE).le ?_).symm
    suffices aid _ - T.gen.map (f E 0) = T.gen.map (f Eᶜ 0) from
      le_of_eq ((congrArg Mor.range this).trans (ran _ hE.compl))
    rw [eq_sub_of_add_eq (plus E hE 0),AF.map_sub,AF.map_aid]
  have paint : A.Paints n := fun E hE =>
    ⟨_, .of_gen fam.determined hE (nat E) (gen E hE)⟩
  refine ⟨paint, fun E hE W => EReal.coe_eq_coe_iff.mp ?_⟩
  rw [← paint.d_cell fam W hE,paint.width_cell fam W hE,
    paint.proj_eq fam.determined hE (nat E) (gen E hE)]
  exact (h.plays ht).degree (hr.reads W) _ _ (cut E W)

theorem price [PencilExtension.{0}] [Division.Laws]
    {q} (v : View r p s c i t j μ A q) (hy : Measurable y) :
    ∃ n, r.Projects (extract oc hy) q n ∧ A.Paints n ∧ Priced a i t μ e y A n := by
  obtain ⟨u,hr,rfl⟩ := h.render ht v
  obtain ⟨n,proj,-⟩ := h.label ht hy v.exposed
  have fam := v.horiz.family h.valid
  obtain ⟨paint,deg⟩ := h.revenue ht fam hr hy proj
  refine ⟨n,proj,paint,?_⟩
  intro k hit x E hE
  have dia := paint.price_diag fam hE (fun j => x j)
  rw [show GaussRat.toComplex ∘ (fun j => (x j : GaussRat)) =
      fun j => (x j : ℂ) by ext j; simp,
    rank (z.base u),deg E hE,deg E hE,show t.hit = _ from hit] at dia
  have d₀ := h.due k x 0 (hy hE)
  have d₁ := h.due k x 1 (hy hE)
  rw [show Spec.theta 0 x = 0 from zero_smul ..] at d₀
  rw [show Spec.theta 1 x = Width.sq _ from one_smul ..] at d₁
  simp at d₀ d₁
  rw [d₀,d₁,sub_zero,mul_comm] at dia
  exact mul_left_cancel₀ h.pos.ne' dia

end Concert

/-- One word closes given a Concert for every selection. -/
theorem factory [PencilExtension.{0}] [Division.Laws] (ht : t.Offer k ρ)
    (all : ∀ {J : Type} [Fintype J] (μ : J ↪ N),
      ∃ z, Concert p s c k ρ oc μ d x₀ o ink ink' z) :
    Factory r p s c k ρ a i oc t := by
  obtain ⟨_,h⟩ := all (.refl _)
  refine { neutral := h.neutral ht
           idle := h.idle ht
           unique := h.unique ht
           label := h.label ht
           seats := ?_
           price := ?_
           glint := ?_ }
  · intro J _ μ
    obtain ⟨_,h⟩ := all μ
    exact h.seats ht
  · intro J _ μ A u v Y _ y hy
    obtain ⟨_,h⟩ := all μ
    exact h.price ht v hy
  · intro J _ μ A u v t' A' u' v'
    obtain ⟨_,h⟩ := all μ
    exact h.glint ht v v'

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
