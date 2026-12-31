module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.PoolPixels
public import OAI.NumberTheory.Langlands.EN.Pixels.PixelsFiber

/-!
# Representatives at every time for evaluated states

In fact, if the representative at time one is given, the evaluated
family is uniquely determined.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Pool.Smooth

open EN MeasureTheory Filter Topology

variable {K L : LabelKit} {R : Grid K L} {G : Geo L} {A B : Lab K}
    {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] {μ : Measure Ω} {H : Ω → Geo L}
    {P : Pool R G} {E : PixelAmbient G μ H} (h : P.Smooth E) (ω : Ω)

theorem exists_report (x : State (h.pixels.fiber ω) A) :
    ∃ f, R.Consistent (G := H ω) (A := A) f ∧
      f 1 = repeated (h.pixels.embed ω x) := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (h.pixels.dense_eval ω A x)
  choose z hz he using hw
  have hl : Tendsto (fun n => E.image (P.rep (z n) 1) ω) atTop
      (𝓝 (repeated (h.pixels.embed ω x))) := by
    refine (show Tendsto (fun n => repeated (h.pixels.embed ω (w n))) atTop _ from
      ((h.pixels.embed ω).isometry A).continuous.continuousAt.tendsto.comp ht).congr ?_
    intro n
    rw [← he n, h.pixels.embed_eval _ (hz n), h.image_eq]
  obtain ⟨f,hf,he⟩ := Grid.consistent_complete (fun n => h.consistent (hz n) ω) hl.cauchySeq
  exact ⟨f,hf,tendsto_nhds_unique (he 1) hl⟩

/-- The lift. -/
noncomputable def report (x : State (h.pixels.fiber ω) A) : ∀ t, State (H ω) (R.part t A) :=
  (h.exists_report ω x).choose

theorem report_consistent (x : State (h.pixels.fiber ω) A) :
    R.Consistent (h.report ω x) :=
  (h.exists_report ω x).choose_spec.1

theorem report_one (x : State (h.pixels.fiber ω) A) :
    h.report ω x 1 = repeated (h.pixels.embed ω x) :=
  (h.exists_report ω x).choose_spec.2

theorem report_eq {x : State (h.pixels.fiber ω) A} {f}
    (hf : R.Consistent f) (he : repeated (h.pixels.embed ω x) = f 1) :
    h.report ω x = f :=
  (h.report_consistent _ _).eq hf ((h.report_one _ _).trans he)

theorem report_eval {x : State P.geo A} (hx : h.pixels.Reg x) (t) :
    h.report ω (h.pixels.eval ω x) t = E.image (P.rep x t) ω :=
  congrFun (h.report_eq ω (h.consistent hx ω)
    (by rw [h.pixels.embed_eval ω hx, h.image_eq])) t

theorem dist_report_sq (x y : State (h.pixels.fiber ω) A) (t) :
    dist (h.report ω x t) (h.report ω y t) ^ 2 = t.val * dist x y ^ 2 := by
  rw [(h.report_consistent ω x).dist_sq (h.report_consistent ω y),
    report_one, report_one, dist_repeated, Geo.Embed.dist_eq]

theorem report_zero (A) (t) :
    h.report ω (0 : State (h.pixels.fiber ω) A) t = 0 :=
  congrFun (h.report_eq ω (R.consistent_zero A) rfl) t

theorem report_push (e : Lab.Gate A B) (x) (t) :
    h.report ω (push e x) t = push ((R.part t).gate e) (h.report ω x t) :=
  congrFun (h.report_eq ω (R.consistent_push (h.report_consistent ω x) e)
    (by rw [report_one]; rfl)) t

theorem report_tens (x : State (h.pixels.fiber ω) A) (y : State (h.pixels.fiber ω) B) (t) :
    h.report ω (x ⊗ₑ y) t =
      push ((R.part t).mul A B) (h.report ω x t ⊗ₑ h.report ω y t) :=
  congrFun (h.report_eq ω ((R.consistent_tens_iff ..).mpr
    ⟨h.report_consistent ω x, h.report_consistent ω y⟩)
    (by rw [report_one, report_one]; rfl)) t

theorem report_warm (x : State (h.pixels.fiber ω) A) (s t) :
    h.report ω (warm x s) t = warm (h.report ω x t) s :=
  congrFun (h.report_eq ω (R.consistent_warm (h.report_consistent ω x) s)
    (by rw [report_one]; rfl)) t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Pool.Smooth
