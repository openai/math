module
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Farm
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Wheel
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Rig
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Terms
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Lanes
import OAI.NumberTheory.BSD.RADCOM.C05.Post.PP
import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

open Energy Orchard OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet} {W : World T C} {v : Dims kindBlocks} {G : Grove C v}
variable [C.Tensor] [C.Length]
variable {F : Farm W G} {i : G.Tree W} {b : kindBlocks} {R : ℝ}

namespace Rig

variable {g : Rig F i b R} {c : Shot v b}
variable {U : G.Terms W}

/-- Synchronization statistic: mass in the send image. -/
def stat (g : Rig F i b R) (c : Shot v b) (U : G.Terms W) : ℝ :=
  (g.tgt c).mass g.s (g.kit.send ⊤ ⊓ U).val

theorem lift (g : Rig F i b R) (hu : (G.orchard W).Fresh i U) :
    Term W g.s G.carrier U.val :=
  Term.mono hu g.above

theorem fresh_send {j : G.Tree W} (ej : j.axes = g.s) (hu : (G.orchard W).Fresh i U) :
    (G.orchard W).Fresh j (g.kit.send U) := by
  rw [G.fresh_iff, ej]
  exact g.kit.term_send g.mem_s (g.lift hu)

theorem fresh_read {j : G.Tree W} (ej : j.axes = g.s) (hu : (G.orchard W).Fresh i U) (k) :
    (G.orchard W).Fresh j (g.kit.read k U) := by
  rw [G.fresh_iff, ej]
  exact g.kit.term_read k g.mem_s (g.lift hu)

variable [HMat.RegionTheory]

theorem Reached.valid {X B} (h : g.Reached X B) (hx : 0 ≤ X) :
    W.Valid g.s B.A ∧ 0 < B.μ :=
  let v := Stage.To.valid h (F.weather_valid i hx)
  ⟨v.border.A, v.pos⟩

theorem Pair.tgt_pos (h : g.Pair c) : 0 < (g.tgt c).μ :=
  (h.tgt.valid h.range.tgt.1).2

variable [C.Linear KB] [W.Good]
variable [T.Laws] [C.Ranked] [C.Ab]
  [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
variable [Appending]

theorem Reached.w {X B} (h : g.Reached X B) (hx : 0 ≤ X) (a) :
    F.shift.w X a = B.mass g.s ((G.carrier.lane a).full W) :=
  (F.w_eq i hx a).trans <|
    ((F.lane i a).term.mass_stable F.ok.sub (F.weather_valid i hx) h).symm

namespace Pair

theorem active (h : g.Pair c) : g.w.Active W g.s G.carrier (g.src c).A (g.tgt c).A := by
  have vs := h.src.valid h.range.src.1
  refine ⟨g.mem_s, g.carrier, vs.1, h.width, ?_, ?_⟩
  · intro a
    apply lane_pos vs.2
    rw [← h.src.w h.range.src.1]
    exact F.w_pos h.range.src a
  · intro a
    apply (mul_le_mul_iff_right₀ h.tgt_pos).mp
    rw [← mul_assoc, mul_comm _ (g.w.N : ℝ), h.ratio, mul_assoc,
      ← lane_mass, ← lane_mass, ← h.src.w h.range.src.1, ← h.tgt.w h.range.tgt.1]
    exact h.range.test a

theorem send_mass (h : g.Pair c) (hu : (G.orchard W).Fresh i U) :
    (g.tgt c).mass g.s (g.kit.send U).val = c.L * F.shift.r c.src i U := by
  rw [Border.mass, g.kit.send_len h.active, ← mul_assoc,
    mul_comm _ (g.w.N : ℝ), h.ratio, mul_assoc]
  exact congrArg (c.L * ·)
    (Appending.mass_stable F.ok.sub (F.weather_valid i h.range.src.1) h.src hu)

theorem send_inf (h : g.Pair c) (hu : (G.orchard W).Fresh i U) :
    (g.tgt c).mass g.s (U ⊓ g.kit.send U).val =
      (g.tgt c).mass g.s (g.kit.send U).val :=
  congrArg (fun K => (g.tgt c).μ * len K) (inf_eq_right.mpr (g.kit.send_le h.active (g.lift hu)))

theorem stat_top (h : g.Pair c) :
    g.stat c ⊤ = c.L * F.shift.r c.src i ⊤ := by
  rw [stat, inf_top_eq]
  exact h.send_mass (F.setup.fresh_top i)

theorem lower (h : g.Pair c) (hu : (G.orchard W).Fresh i U) :
    c.L * F.shift.r c.src i U ≤ g.stat c U := by
  rw [← h.send_mass hu, stat, Border.mass, Border.mass]
  refine mul_le_mul_of_nonneg_left (len_mono ?_) h.tgt_pos.le
  exact le_inf (g.kit.mono (le_top (a := U)) _ _ _) (g.kit.send_le h.active (g.lift hu))

theorem upper (h : g.Pair c) (U : G.Terms W) :
    ∃ k, g.stat c U ≤ c.L * (g.src c).mass g.s (g.kit.read k U).val := by
  obtain ⟨k, hk⟩ := g.kit.read_len h.active U
  refine ⟨k, (mul_le_mul_of_nonneg_left hk h.tgt_pos.le).trans_eq ?_⟩
  rw [← mul_assoc, mul_comm _ (g.w.N : ℝ), h.ratio, mul_assoc, Border.mass]

end Pair

/-- Reading at a split center above the stage. -/
theorem read_split {j : G.Tree W} (le : i ≤ j) (ej : j.axes = g.s)
    {t} (hp : 0 < t) (hd : t ≤ g.w.d) (ea : j.border.A = i.border.A + t • g.w.axis)
    (hu : (G.orchard W).Fresh i U) (k) :
    (G.orchard W).r j (g.kit.read k U) = (G.orchard W).r i U ∧
    (G.orchard W).r j (U ⊓ g.kit.read k U) = (G.orchard W).r i U := by
  have pos a : 0 < ((G.carrier.lane a).X W i.axes ∅ i.border.A).rk := by
    have p := F.w_pos F.zero_dom a
    rw [F.w_eq i le_rfl, F.weather_zero] at p
    exact lane_pos (F.stage i).pos p
  have e : (g.kit.read k U).val j.axes ∅ j.border.A = U.val j.axes ∅ j.border.A := by
    rw [ej]
    exact g.kit.split g.pool g.fresh (F.stage i).border.A pos hp hd ea hu k
  have stable := Appending.mass_stable F.ok.sub (F.stage i) (Grove.le_iff.mp le) hu
  let f := fun K : C.Cut => j.border.μ * len K
  exact ⟨(congrArg f e).trans stable,
    (congrArg f (inf_eq_left.mpr e.ge)).trans stable⟩

theorem sync (g : Rig F i b R) : F.shift.Sync R i g.stat where
  top h := (g.pair h).stat_top
  lower h := (g.pair h).lower
  target {c₀ c} a h₀ h ex eu eL := by
    obtain ⟨j, le, ej, m⟩ := g.target h₀.le h₀.lt a
    refine ⟨j, g.kit.send ⊤, le, fresh_send ej (F.setup.fresh_top i), ?_⟩
    intro U _
    refine ⟨?_, (m c h.tgt.1 eu eL _).symm⟩
    rw [← F.r_zero, ← ex]
    exact (m c₀ h₀.tgt.1 (by simp [ex]) (by simp [ex]) _).symm
  source {c} a _ h pos lt eu eL {U} hu := by
    obtain ⟨j, le, ej, ⟨_, hp, hd, ea⟩, m⟩ := g.source h.src.1 pos lt eu eL
    obtain ⟨k, hk⟩ := (g.pair h).upper U
    obtain ⟨e₁, e₂⟩ := read_split le ej hp hd ea hu k
    exact ⟨j, g.kit.read k U, le, fresh_read ej hu k, e₁, e₂, by rwa [m]⟩

theorem transport (F : Farm W G) (kits : ∀ w : Wheel, Nonempty (w.Kit W G.carrier)) :
    F.shift.Transport := by
  intro b u L _ lt i U hu
  obtain ⟨g⟩ := nonempty F kits i b ‖u‖
  obtain ⟨j, le, ej, m⟩ := g.target (u := u) le_rfl lt 0
  refine ⟨j, g.kit.send U, le, fresh_send ej hu, ?_⟩
  intro c h eu eL
  have pair := g.pair ⟨h, by rw [eu]⟩
  simp only [m c h.tgt.1 (by simp [eu]) (by simp [eL])]
  exact ⟨by rw [pair.send_mass hu, eL], pair.send_inf hu⟩

end Rig

variable [HMat.RegionTheory]
variable [C.Linear KB] [W.Good]
variable [T.Laws] [C.Ranked] [C.Ab]
  [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
variable [Appending]
variable [Variation]

public theorem orchard_good (h : G.OK W)
    (kits : ∀ w : Wheel, Nonempty (w.Kit W G.carrier)) :
    (G.orchard W).Good := by
  obtain ⟨F⟩ := Farm.nonempty h
  refine ⟨F.shift, F.setup, F.terms, F.lanes, Rig.transport F kits, ?_⟩
  intro R i b
  obtain ⟨g⟩ := Rig.nonempty F kits i b R
  exact ⟨g.stat, g.sync⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
