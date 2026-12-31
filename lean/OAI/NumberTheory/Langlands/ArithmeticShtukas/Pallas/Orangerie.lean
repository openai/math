module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Promenade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.WingLane.Wing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
import OAI.NumberTheory.Langlands.LatticeModifications.Gather
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Tree.Author.Charter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Stocks
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.JogKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Author.Charter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Author.Ripe

/-!
# Authorship in both cases
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections

open LatticeModifications _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {I : Type} (W : Pallas g) (U : UFrame I)

namespace Pallas

open Hall Tender Grove

section

variable [VelocityKit.{0}] [HasDonors g W.T.K]
  {W U}
  (hS : g.S₀ ⊆ S)
  {τ : Hall.Fold W.T s.Axis} (wing : WingLane W S s τ)
  {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {N : ℕ}

include hS

private lemma price (N : ℕ) :
    (W.grove S s τ).farm N = (fun X =>
      (spin W S s τ _ (pick_good (s := s) hS N)
        (Road.pickN g W.T.K s S 1 N).pre X).tender) :=
  farm_plant hS _ N

private lemma site : (W.grove S s τ).OnSite := by
  intro N X Y w e
  rw [price hS]
  refine warehouse_local _ _ _ _ (fun _ => rfl) (fun _ a ha => ?_) (fun _ _ _ => rfl)
  exact congrArg (g.clock.shift _) (e a ha)

include wing

private lemma pitch_crop (hx : g.Variegated s U x) (hn : Room g U x N) :
    ∃ (e : Excursion g W.T.K s I) (hd : e.d.p ∉ g.S₀) (hs : e.d.p ∉ S), ∃ r,
      Lane W U e hd hs (.id (W.parquet S s)) x r ∧
      (W.grove S s τ).crop N x = hike r := by
  have h := hn.eligible (K := W.T.K) hx S 1
  refine ⟨_,_,_,_,wing.lane _ (pick_good hS N) h.ok.prime x h,?_⟩
  unfold Tree.crop
  rw [price hS]
  rfl

omit hS [VelocityKit] [HasDonors g W.T.K] in
private lemma crossing : Crossing S s W U x :=
  fun e hd hs h => ⟨_,wing.lane e hd hs x h⟩

variable [HaveKinematics] [ScopeAPI W.T] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Picard W.T.K] [W.ConcertLaw]
  (edge : ∀ {I : Type} (U : UFrame I), g.EdgeLaw S U.f)
  (guide : Camp.Guide g.setup W.bg W.good)
  (inc : ∀ d : Donor W.T.K, ∀ hd : d.p ∉ g.S₀,
    (W.o d hd).Income (W.scope d hd))
  (strong : ∀ w, (W.bg.lib g.setup).Strong w)
include edge guide inc strong

private lemma authorG : (W.grove S s τ).Author s where
  site := site hS
  refines hx hn hm := by
    obtain ⟨_,_,_,_,h,p⟩ := pitch_crop hS wing hx hn
    obtain ⟨_,_,_,_,h',p'⟩ := pitch_crop hS wing hx hm
    rw [p,p']
    exact h.span hS (edge _) guide (crossing wing) h'
  ripe hx hn := by
    obtain ⟨_,_,_,_,h,p⟩ := pitch_crop hS wing hx hn
    rw [p]
    exact ⟨h.rich hS (edge _) guide,
      supple_hike (inc _ _) strong h.works h.climate (h.eligible.skyline_fits _)⟩

end

variable [VelocityKit.{0}]
    (ready : W.TreesTrue)
    (inc : ∀ d : Donor W.T.K, ∀ hd : d.p ∉ g.S₀,
    (W.o d hd).Income (W.scope d hd))
    (strong : ∀ w, (W.bg.lib g.setup).Strong w)
include ready inc strong

private lemma authorR : W.tree.Author where
  toLocated := ready.located
  fertile := ready.fertile
  supple hx w k := by
    obtain ⟨_,fit,c⟩ := (ready.located.fitting hx w).limit
    exact supple_actual (inc _ k) strong c fit

variable [HaveKinematics] [ScopeAPI W.T] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Picard W.T.K] [W.ConcertLaw]
    [HasDonors g W.T.K] [Author.JogKit]
    (echo : ∀ d : Donor W.T.K, ∀ hd : d.p ∉ g.S₀, (W.o d hd).choir.Echo)
    (guide : Camp.Guide g.setup W.bg W.good)
    (edge : ∀ S, g.S₀ ⊆ S → ∀ {I : Type} (U : UFrame I), g.EdgeLaw S U.f)
    (wing : ∀ S, g.S₀ ⊆ S → ∀ s τ, WingLane W S s τ)
include echo guide edge wing

theorem promenade : W.Promenade where
  rb := (authorR W ready inc strong).charter (fun i => echo _ i.2)
  rripe hx := (authorR W ready inc strong).ripe hx
  rpass := by
    intro I U c hc x A z b
    exact (ready.located.matches_port hc x).pass_iff_wins
  gb := by
    intro S hS s τ
    exact (authorG hS (wing _ hS _ τ) (edge _ hS) guide inc strong).charter
  gripe := by
    intro S hS s τ I U x hx
    exact (authorG hS (wing _ hS _ τ) (edge _ hS) guide inc strong).purse_ripe hx
  gpass := by
    intro S hS s τ I U e hd hs x r h A z rate b
    have hx := h.variegated
    have k := wing S hS _ τ
    obtain ⟨N,hn⟩ := exists_room hx
    rw [(authorG hS k (edge _ hS) guide inc strong).pass hx hn rate]
    obtain ⟨_,_,_,_,h',p⟩ := pitch_crop hS k hx hn
    rw [p]
    exact ⟨h'.span hS (edge _ hS _) guide (crossing k) h _ _ rate b,
      h.span hS (edge _ hS _) guide (crossing k) h' _ _ rate b⟩
  give := by
    intro S hS s τ I U T _ _ e hd hs μ x r h A z rate b
    have hx := h.variegated
    have k := wing S hS _ τ
    obtain ⟨N,hn⟩ := exists_room hx
    rw [(authorG hS k (edge _ hS) guide inc strong).pass hx hn rate]
    obtain ⟨_,_,_,_,h',p⟩ := pitch_crop hS k hx hn
    rw [p]
    exact h.give hS (edge _ hS _) guide (crossing k) h' rate b

end Pallas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
