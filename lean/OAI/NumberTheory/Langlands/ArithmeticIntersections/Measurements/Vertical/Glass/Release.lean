module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Fit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Memory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Legal

/-!
Releasing dependence of gate entries (in the chart) on labels.
The released tag includes a label. Multiplying by a record of a suitable key
allows one to go back without price increase.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {M : Osc p L} {r : L → L → Prop} {cost : ℝ}

/-- Tag format swap. -/
theorem turn [Helpers] (c : LocalScene p N) {A B : Bundle c.s} {T U : Tag N}
    {f : Entries (QpBar p) L A B (T ⊗ₜₛ U)} (h : Valid c.budget A B (T ⊗ₜₛ U) f) :
    Valid c.budget A B (U ⊗ₜₛ T) (fun l t ↦ f l (t.2,t.1)) ∧
    c.reader.read A B (U ⊗ₜₛ T) (fun l t ↦ f l (t.2,t.1)) =
    c.reader.read A B (T ⊗ₜₛ U) f := by
  exact Helpers.iso c.readerLaw h (.refl _) (.refl _) (Equiv.prodComm ..)
    (fun _ _ _ ↦ and_comm) (fun _ ↦ add_comm _ _)
    (fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ rfl)

private abbrev free (M : Osc p L) (G : Gate s p L) : Gate s p L where
  time := G.time
  src := G.src
  dst := G.dst
  I := L × G.I
  score t := G.score t.2
  val l t i y x := M.fromChart G.time l (chartVal M G t.1 t.2 i y x)

private theorem entry (hm : M.Valid) (G : Gate s p L) (l t i y x) :
    chartVal M (free M G) l t i y x = chartVal M G t.1 t.2 i y x :=
  hm.lower.chart_from _

private theorem freed {G : Gate s p L} {f : Frame s} (hm : M.Valid)
    (hg : Fit M G f r cost) :
    Fit M (free M G) f (fun _ _ ↦ True) cost := by
  refine ⟨⟨hg.1.src,hg.1.dst,hg.1.grade,?_,?_⟩,?_,?_⟩
  · filter_upwards [hg.1.here] with i hi l t y x
    change Uses (chartVal M (free M G) l t i y x) _
    rw [entry hm]
    exact hi t.1 t.2 y x
  · rw [← tame_chartRange_iff hm]
    apply ((tame_chartRange_iff hm).mpr hg.1.tame).subset
    rintro i _ ⟨l,t,y,x,rfl⟩
    exact ⟨_,_,_,_,entry hm G l t i y x⟩
  · rw [← fitsChart_iff hm]
    intro c hc
    filter_upwards [(fitsChart_iff hm ..).mpr hg.2.1 c hc] with i hi l t y x
    rw [entry hm]
    exact hi t.1 t.2 y x
  · exact Eventually.of_forall fun _ l l' _ t y x ↦ by rw [entry hm, entry hm]

variable [Helpers] {c : LocalScene p N} {A : State c.D.data L}

private theorem choose_tag
    {I : Type} [Finite I] (u : ℝ) (k : L → L) (a : I → ℝ)
    (h : c.D.record (0,u) k ≤ A) {B D : Bundle c.s} {T : Tag N}
    {f : Entries (QpBar p) L B D (T ⊗ₜₛ .single (0,u) (fun i : L × I ↦ a i.2))}
    {g : Entries (QpBar p) L B D (T ⊗ₜₛ .single (0,u) a)}
    (hf : Valid c.budget B D (T ⊗ₜₛ .single (0,u) (fun i : L × I ↦ a i.2)) f)
    (hg : Valid c.budget B D (T ⊗ₜₛ .single (0,u) a) g)
    (eq : ∀ l t i, ∀ᶠ n in c.s.U, ∀ y x, g l (t,i) n y x = f l (t,k l,i) n y x) :
    A.val * c.reader.read B D (T ⊗ₜₛ .single (0,u) a) g ≤
    A.val * c.reader.read B D (T ⊗ₜₛ .single (0,u) (fun i : L × I ↦ a i.2)) f := by
  classical
  let m (l : L) (_ : c.s.ι) (i : I) (j : L × I) : QpBar p := if (l,i) = j then 1 else 0
  have adm l i j : c.budget.adm (fun n ↦ {m l n i j}) := by
    refine c.budget.adm_mono c.budget.adm_bool (Eventually.of_forall fun n ↦ ?_)
    rintro _ rfl
    dsimp only [m]
    split <;> simp
  have le d (hd : 0 < d) l i j :
      ∀ᶠ n in c.s.U, c.budget.le n (m l n i j) (d + a j.2 - a i) := by
    refine Eventually.of_forall fun n ↦ ?_
    dsimp only [m]
    split
    · subst j
      simpa using c.budget.le_mono (c.budget.le_one n) hd.le
    · exact c.budget.le_zero ..
  have b := Helpers.control c.readerLaw (0,u) k (fun j : L × I ↦ a j.2) a _
    (turn c hf).1 m adm 0 le (fun l t ↦ g l (t.2,t.1)) (fun l i t ↦ by
      filter_upwards [eq l t i] with n hn y x
      rw [finsum_eq_single _ (k l,i)]
      · simp [m,hn]
      · intro j hj
        simp [m,hj.symm])
  rw [EReal.coe_zero,Probe.shift_zero,c.reader_record,(turn c hg).2,(turn c hf).2] at b
  have w := mul_le_mul_right b A.val
  rwa [erase h,erase h] at w

variable [Process] {G : Gate c.s p L} {T : Stamp c.s p N L}

/-- Reduce pricing with controlled gate to pricing with released gate. -/
theorem release (d : Penalty) (hm : M.Valid) (ht : T.Legal M)
    (hg : Fit M G c.frame r cost) (ha : Keeps c A G.time r) :
    ∃ H : Gate c.s p L, H.time = G.time ∧ Fit M H c.frame (fun _ _ ↦ True) cost ∧
      A.val * c.frame.dampGate c.reader M d T G ≤ A.val * c.frame.dampGate c.reader M d T H := by
  obtain ⟨k,kr,kh⟩ := ha
  refine ⟨free M G,rfl,freed hm hg,?_⟩
  simp only [Frame.dampGate,Probe.mul_iSup]
  refine iSup_mono fun q ↦ choose_tag G.time k G.score kh
    (Process.validGate _ d q hm ht (freed hm hg).1)
    (Process.validGate _ d q hm ht hg.1) ?_
  intro l t i
  filter_upwards [hg.2.2] with n hn y x
  have e : (free M G).val l (k l,i) n y.2 x.2 = G.val l i n y.2 x.2 := by
    change M.fromChart _ _ (chartVal M G (k l) i n y.2 x.2) = _
    rw [hn _ _ (kr l)]
    exact hm.lower.from_chart _
  exact congrArg (fun P ↦ c.frame.kernel M q l n y.1.1 x.1.1
    (T.tile l t n y.1.2 x.1.2 * P)) e.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
