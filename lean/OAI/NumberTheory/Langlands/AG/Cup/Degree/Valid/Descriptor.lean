module

public import OAI.NumberTheory.Langlands.AG.Cup.Probe
public import OAI.NumberTheory.Langlands.AG.Cup.API
import OAI.NumberTheory.Langlands.AG.Cup.TallyBuild
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.Cup.Use

/-!
# Descriptor on small support

If the stage already maps to a space of base dimension, intersection
may be computed in one go using Chern classes on the stage (charted
space), pushing and evaluating mass.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup
open Space GD Probe

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y : Space k} {G : GD O} {H : GD X} {I : GD Y} {f : X ⟶ O}
variable {d m n : ℤ}
variable [API k] [ChartDimAPI k] [ECyAPI k]
  [CycleAPI k] [FlatAPI k] [EulerAPI k] [CarrierAPI k] [ChernAPI k]
variable {B : Space k} {i : B ⟶ O} {μ : Degree G d}

namespace Degree.Valid

omit [API k] in
private lemma formula_aux (φ : Probe B)
    (weigh : ∀ {X : Space k} {H : GD X} {f : X ⟶ O},
      Stage G H f → DimLE X d → (a : X ⟶ B) → a ≫ i = f →
      ∀ z : ECy X d, μ.cup.app H f [] z = φ d (ECy.push a z))
    {ls : List H.lineR} {z : ECy X n} {r : ℝ} (t : Tally μ H f ls z r) :
    ∀ a : X ⟶ B, a ≫ i = f → PQPProper a → hits (Probe.pull a φ) ls n z = r := by
  induction t with
  | base ticket _ z =>
    intro a ea _
    rw [weigh ticket.toStage ticket.dim a ea, hits]
    rfl
  | zero => intros; rw [map_zero]
  | add _ _ ih ih' =>
    intro a ea ha
    rw [map_add,ih a ea ha,ih' a ea ha]
  | firstZero => intros; rw [hits,map_zero]; rfl
  | first u _ _ _ ih ih' =>
    intro a ea ha
    rw [← ih a ea ha,← ih' a ea ha,hits,hits,hits,map_add,map_smul]
    rfl
  | @push X Y n H I f j ls ticket _ hj F _ z _ t ih =>
    intro a ea ha
    have hp := PQPProper.of_closedImm t.ticket.charted ticket.charted hj
    specialize ih (j ≫ a) (by rw [Category.assoc,ea]) (hp.comp ha)
    rw [pull_comp ha hp, ← pull_hits hp F] at ih
    exact ih
  | @cut X Y m n H I f j ls D ticket _ hm hj hD F _ z _ t ih =>
    intro a ea ha
    have hp := PQPProper.of_closedImm t.ticket.charted ticket.charted hj
    specialize ih (j ≫ a) (by rw [Category.assoc,ea]) (hp.comp ha)
    rw [pull_comp ha hp, ← pull_hits hp F] at ih
    have hw := ECy.cap_graph ticket.charted t.ticket.charted hp.rep t.ticket.dim
      (α := eulerAt D.s j) (by
        rw [show m - n = (↑(1 : ℕ) : ℤ) by omega]
        exact eulerAt_degree D.L.isLine D.s hj.carries hD.ge) z
    rw [hits, hit_cut ticket.charted t.ticket.charted hj D hD.ge hm _ hw]
    exact ih

lemma formula (h : μ.Valid) (hi : Thin G d i)
    (hx : Stage G H f) (hxd : DimLE X n) (a : X ⟶ B) (ea : a ≫ i = f)
    {ls : List H.lineR} (hl : ∀ x ∈ ls, x ∈ port H) (hn : n = d + ls.length)
    (z : ECy X n) :
    μ.cup.app H f ls z =
      hits (Probe.pull a (single (μ.mass i))) ls n z :=
  (formula_aux (single (μ.mass i)) (by
    intros _ _ _ t hd b eb w
    rw [single_eq]
    exact h.laws.nil h t hd hi b eb w) (h.tally ⟨hx,hxd,hn,hl⟩ z) a ea
    (proper_of_factor hx.proper (ChartDimAPI.mono (ChartDimAPI.closed_immersion hi.closed)) ea)).symm

lemma descriptor (h : μ.Valid) (hi : Thin G d i)
    (hx : Stage G H f) (hxd : DimLE X n) (a : X ⟶ B) (ea : a ≫ i = f)
    (ls : List (ELine H)) (hl : ∀ L ∈ ls, RealCoeff.of L.cls ∈ port H)
    (hn : n = d + ls.length) (z : ECy X n) :
    μ.cup.app H f (ls.map (fun L => RealCoeff.of L.cls)) z =
      μ.mass i (ECy.push a (ECy.cap (ls.map (fun L => c1 L.val)).prod d z)) := by
  rw [formula h hi hx hxd a ea _ (by rw [List.length_map, ← hn]),
    hits_ELine hx.charted _ _ hn]
  · change single (μ.mass i) d (ECy.push a _) = _
    rw [single_eq]
  · intro x h
    obtain ⟨L,hL,rfl⟩ := List.mem_map.mp h
    exact hl L hL

/-- Formula on arbitrary stage when the mass is given by a Chow functional. -/
lemma of_probe (h : μ.Valid) (φ : Probe O)
    (he : ∀ {Y : Space k} {i : Y ⟶ O}, Thin G d i →
      ∀ z : ECy Y d, μ.mass i z = φ d (ECy.push i z))
    (hx : Stage G H f) (hxd : DimLE X n)
    {ls : List H.lineR} (hl : ∀ x ∈ ls, x ∈ port H) (hn : n = d + ls.length)
    (z : ECy X n) :
    μ.cup.app H f ls z = hits (Probe.pull f φ) ls n z := by
  refine (formula_aux φ ?_ (h.tally ⟨hx,hxd,hn,hl⟩ z) f (Category.comp_id f) hx.proper).symm
  rintro Y I g t hd b eb w
  rw [Category.comp_id] at eb; subst b
  obtain ⟨Z,i,hi,_,a,ea⟩ := Stage.thin_image h.charted t hd
  have ha := proper_of_factor t.proper
    (ChartDimAPI.mono (ChartDimAPI.closed_immersion hi.closed)) ea
  rw [h.laws.nil h t hd hi a ea, he hi, ← ECy.push_comp ha
    (.of_closedImm hi.charted h.charted hi.closed), ea]

end Degree.Valid
end Cup
end OAI.NumberTheory.Langlands.AG
