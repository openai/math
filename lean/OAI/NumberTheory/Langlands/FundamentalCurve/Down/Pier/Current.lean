module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens.Reduction
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Sounding
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Flag

/-! Transport Ward meters between words, in presence of yaw and Studio comparison. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Gram Var Spindle
open scoped Ac

namespace Pier

variable {C D : Ac.{0}} [Abel C] [Abel D]
    {F : AF C D} {X : C} {Y : D} (x : Lens F X Y) (h : F.Exact)
include h

theorem reel_cut (b : Bool) (P) :
    reel b ((x.plus x).cut P) = x.cut (reel b P) := by
  cases b <;> simp only [reel]
  · rw [Lens.cut_push (x.plus x) _ h, Lens.send_fst]
  · rw [Lens.cut_pull x (x.plus x) h, Lens.send_inr]

theorem lo_cut (r b) :
    (x.plus x).cut (lo r b) = lo (x.send x r) b := by
  cases b <;> simp [lo,x.cut_graph _ h]

theorem hi_cut (r b) :
    (x.plus x).cut (hi r b) = hi (x.send x r) b := by
  cases b <;> simp [hi,x.cut_graph _ h]

end Pier

variable {M : ModeAlg} {Λ : Type} [MeasurableSpace Λ]
    {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
    {X : C} {w v : Tree}

namespace Pier

/-- A transport on threshold cuts: preserves the column fees on padded
knobs, and creates no new peaks there. -/
structure Tracks (s : Studio M X) (y : Yaw X)
    {F : AF C C} (z : Lens F (w.eval X) (v.eval X))
    (e : w.pos ↪ v.pos) : Prop where
  tight : TightAF F
  yaw (x) : x ≠ 0 → z.send z (y.y w (draw x)) = y.y v (draw (pad e x))
  reg {P} : s.reg w col P → s.reg v col ((z.plus z).cut P)
  fee {P} : s.reg w col P → ∀ k,
    (aim (pad e k)).degree s col ((z.plus z).cut P) = (aim k).degree s col P

def Surfs (s : Studio M X) (y : Yaw X) (e : w.pos ↪ v.pos) : Prop :=
  ∀ x : w.pos → ℤ, x ≠ 0 → s.reg w col (y.y w (draw x)).graph →
    ∀ b k r c,
      (∀ P ∈ bay s (y.y w (draw x)) b, net ((aim k).degree s col) r P ≤ c) →
      ∀ P ∈ bay s (y.y v (draw (pad e x))) b, net ((aim (pad e k)).degree s col) r P ≤ c

variable {s : Studio M X} {y : Yaw X}
    {F : AF C C} {z : Lens F (w.eval X) (v.eval X)}
    {e : w.pos ↪ v.pos} (h : Tracks s y z e)

include h

theorem Tracks.move {x} (hx : x ≠ 0) {b P}
    (hp : P ∈ bay s (y.y w (draw x)) b) :
    (z.plus z).cut P ∈ bay s (y.y v (draw (pad e x))) b := by
  rw [← h.yaw x hx]
  refine ⟨h.reg hp.1, ?_, ?_⟩
  · rw [← lo_cut z h.tight.exact]; exact Lens.cut_mono _ hp.2.1
  · rw [← hi_cut z h.tight.exact]; exact Lens.cut_mono _ hp.2.2


omit h in
theorem pad_ne (e : w.pos ↪ v.pos) {x : w.pos → ℤ} (hx : x ≠ 0) :
    pad e x ≠ 0 :=
  fun g => hx (funext fun i => (pad_apply e x i).symm.trans (congrFun g (e i)))

variable {m : Meter (Sb (w.eval X)) (Ward M Λ w.pos)}
    {n : Meter (Sb (v.eval X)) (Ward M Λ v.pos)}
    (hm : Sounding s y m) (hn : Sounding s y n)
    (j : Surfs s y e)
include hm hn j

theorem Tracks.flag {x : w.pos → ℤ} (hx : x ≠ 0) (b k t) :
    z.cut (m.cell (Ward.flag b k x t)) =
      n.cell (Ward.pull e ⁻¹' Ward.flag b k x t) := by
  obtain ⟨P,p,pm⟩ := hm.flag x hx b k t
  obtain ⟨Q,q,qn⟩ := hn.flag _ (pad_ne e hx) b (pad e k) t
  have eq := p.same q _ (h.move hx p.mem) (h.tight.cut_rk _ _)
    (h.fee p.mem.1 k) (j x hx (hm.graph x hx) b k)
  change _ = n.cell (Ward.flag b (pad e k) (pad e x) t)
  rw [pm,qn,← eq,reel_cut z h.tight.exact]

theorem Tracks.cell
    (record : ∀ E, MeasurableSet E →
      n.cell (Ward.pull e ⁻¹' (Prod.fst ⁻¹' E)) = z.cut (m.cell (Prod.fst ⁻¹' E)))
    {U} (hu : MeasurableSet U) :
    n.cell (Ward.pull e ⁻¹' U) = z.cut (m.cell U) := by
  have eq : n.map _ (Ward.meas_pull e) = z.transfer h.tight m := by
    apply Ward.unique_meter
    · intro E he
      rw [Meter.cell_map _ (measurable_fst he)]
      exact record E he
    intro x hx b k t
    rw [Meter.cell_map _ (Ward.meas_flag ..)]
    exact (h.flag hm hn j hx b k t).symm
  simpa only [Meter.cell_map _ hu,Lens.transfer_cell] using congrArg (fun r => r.cell U) eq

omit h hm hn j in
theorem surfs_of_back (e : w.pos ≃ v.pos)
    {G : AF C C} {i : Lens G (v.eval X) (w.eval X)}
    (h : Tracks s y i e.symm.toEmbedding) :
    Surfs s y e.toEmbedding := by
  intro x hx _ b k r c f P hp
  have g := h.move (pad_ne e.toEmbedding hx) hp
  have q := h.fee hp.1 (pad e.toEmbedding k)
  have id : e.toEmbedding.trans e.symm.toEmbedding = .refl _ := by
    ext; apply e.symm_apply_apply
  rw [pad_pad,id,pad_id] at g q
  specialize f _ g
  rw [net,q,h.tight.cut_rk] at f
  exact f

end Pier
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
