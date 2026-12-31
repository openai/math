module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Chimes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sprig
public import OAI.NumberTheory.Langlands.Rack.MarkGeo
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bloom
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Oar

/-! Sprigs + light for moving through-columns suffice for all chimes. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open CategoryTheory.Langlands
open BLine Cyc FB Filter FundamentalCurve Hum Rack Row
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] {L : T.Lock}
variable [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
variable {p : ℕ} [Fact p.Prime] {g : TFun B.R.N (FB C)}
variable (r : Recording L (g.seq (genT C)).wireSys p)
variable (W : Set (BLine (K p)) → Gens (system C) (K p) → Prop)

def Day : Prop :=
  ∀ {Y} (hy : Active (g Y)) (b : L.unary.Flag Y) lo hi, Pipe lo hi b.toScore →
    ∃ bg : K p → ℝ → system C hy.row, Lit W bg ∧
      ∀ z : Pt p, Flaring (bg z.val) ((r.swing z).flag b)

variable {r W}

lemma Day.chimes [MarkGeoAPI.{0,0}] (h : r.Day W) (s : HasSprigs L)
    (act : ∀ X, 0 < (g.seq (genT C)).wireSys.mass X → Active (g X)) :
    r.Chimes W := by
  intro X ha x ε he

  have mass (Y) : (L.prod Bool).mass Y = (g.seq (genT C)).wireSys.mass Y :=
    ((L.axis false).mass_eq Y).symm.trans (r.still.mass_eq Y)
  have pos : 0 < (L.prod Bool).mass X := by rw [mass, ← oar_mass g ha]; exact ha.row.dim_pos
  obtain ⟨Q, Y, pq, py, f, lo, hi, v, a, b, j, hj⟩ := s pos x ε he
  rw [mass] at pq py
  have hy := act Y py
  let sa : hy.row.Burst := r.still.flag a
  obtain ⟨bg, hb, hbg⟩ := h hy b _ _ hj.pipe
  obtain ⟨χ, hx⟩ := oar g ha (act Q pq) hy f lo hi v ε ((Lit.flare sa).sup hb)
  refine ⟨χ, ?_, ?_⟩
  · intro n d hd
    exact hx _ _ _ _ (hj.drop r hd) ((Flaring.refl sa).sup (hbg (lagPt p n)))
  · filter_upwards [hj.bloom r] with z hz
    exact hx _ _ _ _ hz ((Flaring.refl sa).sup (hbg z))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
