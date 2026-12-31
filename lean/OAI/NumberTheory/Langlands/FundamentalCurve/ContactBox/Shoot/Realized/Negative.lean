module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Lift
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Viewer
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Double
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Negative.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ContactEdgeTheorem
public import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Arithmetic negative: simultaneous slits in the actual ultraproduct
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Realized

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Backdrop] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)

variable {m} {I : Type} [Fintype I] {e : ℕ → I → Sector m.μ} {U : UFrame ℕ} {E : Engine m.site}
    (r : m.Realized e U E)
    {C : Type} [Fintype C] (w : Shape I) (v : Magazine C)
    [U.CI]

/-- Exact sector reduced ultraproduct in normalized rank.
(The Roll API lets us pick a model without depending on its implementation.) -/
def screen (_ : m.Realized e U E) (w : Shape I) (v : Magazine C) :
    Stage.Negative U (fun n => m.stands ⟨w,v,e n⟩) :=
  (HasRoll.exists_roll U (fun n => (m.stands ⟨w,v,e n⟩).L) (fun _ => 1) 1
    (fun _ => one_pos)
    (fun n => tint_zero (A := L.unary.pred (m.reel.room (⟨w,v,e n⟩))))
    (fun _ => by rw [one_mul]; exact tint_one _ (m.valid.room _))).some

def copy : (E.stage w v).Extension (r.screen w v).wall :=
  ((r.raw w v).extension (r.screen w v).cast.limit (E.small w v)).some

variable (T₀ : Tray L.K I)

def rack : Rack T₀ w :=
  ⟨(r.screen w T₀.v).wall, (r.copy w T₀.v).basic (E.basic ..)⟩

def boxes : Vitrine E T₀ where
  rack w := r.rack w T₀
  via w := by
    refine .make (E.small _ _) ⟨(r.copy w T₀.v).map,(r.copy w T₀.v).rank,?_⟩
    intro g
    have h : g.byPad (Function.Embedding.refl _) T₀.idRoute.g 1 = g := by
      cases g <;> simp [Seed.byPad,Tray.idRoute]
    rw [h]; exact (r.copy w T₀.v).lit g
  ray w {_ _} ne := (r.screen w T₀.v).showCut (fun _ => m.blaze _ ne)
  shine w {_ _} ne := by
    have := independent (L := L)
    exact (r.screen w T₀.v).stripe (fun n => m.blaze_stripe _ (fun i => (r.zoom i).active n) _)
  toll w {_ _} ne _ h :=
    tendsto_nhds_unique ((r.screen w T₀.v).cast.rank _)
      ((Zoom.blaze r.zoom w T₀.v ne h).mono_left r.fine)
  hop {u w} D a _ ne := (r.screen u T₀.v).hop (r.screen w T₀.v)
    (fun n => m.hopAt (e n) D a _ (fun i => (r.zoom i).active n) ne)
    (w.pos D.i)

/-- Film of enlarged stages (arithmetic conditioning).
Thus applies `Viewer.pad_slit`, `Viewer.pad_axis` etc. -/
def viewer {ι : Type} (V : UFrame ι) [V.CI] (t : ι → Tray L.K I) :
    Viewer E V t where
  boxes n := r.boxes (t n)
  film _ := Film.get ..

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Realized
