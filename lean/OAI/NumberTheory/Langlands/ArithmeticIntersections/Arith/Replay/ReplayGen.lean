module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay.ReplayFilter
public import OAI.NumberTheory.Langlands.Stalks.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ALim.FactorG
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.AFExact

/-!
# Descend the wide generic functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay

open scoped Ac Topology Swing
open Filter Stalks

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {R : I → Arith}
  {T L W D : Arith} {s : Map T L} {s' : Map W D}


namespace Pull

variable (u : ALim U R s) (v : ALim (pool U V) (raws R J) s')
  (p : Pull u.closed v.closed)

local notation "Λ" => stream U V


theorem exactG : p.g.Exact := by
  have fin : (act Λ (gSub U R).inclT).Faithful :=
    Stalks.faithful fun _ => (gSub U R).incl_faithful
  intro X Y Z f g h
  apply fin.of_map_shortExact
  apply p.g_eq.symm.short
  apply exact_point _ h
  intro σ X Y Z f g h
  exact (ShortExactA.pi_iff ..).mpr fun i => (ShortExactA.pi_iff ..).mp
    ((gSub _ _).incl_exact h) (atSec σ i)

theorem rank_lim (X) {r}
    (h : Tendsto (fun x => (raws R J x).rank (X.1 x)) (pool U V).f (𝓝 r)) :
    ∀ᶠ σ in Λ, L.rank (u.g (p.g X σ)) = r := by
  filter_upwards [passes_lim h, p.g_eq.iso_ae X] with σ h ⟨e⟩
  refine tendsto_nhds_unique (u.rank _) <| h.congr' (.of_forall fun i => ?_)
  exact ((R i).rank_iso ((Ac.eval _ i).iso e)).symm

end Pull

variable {u : ALim U R s} {v : ALim (pool U V) (raws R J) s'}

local notation "Λ" => stream U V

variable (u v) in
structure Tape extends Pull u.closed v.closed where
  δ : TFun D.G (Fixed Λ L.G)
  geo : Isometric δ.toAF
  over : g ⋙ₜ act Λ u.g ≋ₜ v.g ⋙ₜ δ

theorem tape_exists [Serre.Available.{0}] : Nonempty (Tape u v) := by
  obtain ⟨p⟩ := pull_exists u.closed v.closed
  let k := p.g ⋙ₜ act Λ u.g
  have hk : k.Exact := by
    intro _ _ _ _ _ h
    exact exact_map (fun _ => u.exact) (p.exactG u v h)
  obtain ⟨δ,hδ,e⟩ := v.factorG k hk (fun X hx => G.eq.mpr <|
    (p.rank_lim u v X hx).mono fun σ h => by
      change IsZeroA (u.g (p.g X σ))
      by_contra hz
      exact (L.rank_pos hz).ne' h)
  change Swing _ _ at e
  refine ⟨⟨p,δ,⟨hδ,fun Y => ?_⟩,e⟩⟩
  obtain ⟨X,⟨i⟩⟩ := v.eso Y
  filter_upwards [p.rank_lim u v X (v.rank X), e.iso_ae X, iso_ae (δ.iso i)] with σ h ⟨a⟩ ⟨b⟩
  exact ((L.rank_iso (a.trans b)).symm.trans h).trans (D.rank_iso i)

namespace Tape

variable (p : Tape u v)

abbrev pb := p.b ⋙ₜ act Λ u.b

abbrev wideG := s'.gT ⋙ₜ p.δ

theorem wide_geo : Isometric p.wideG.toAF where
  exact := by intro _ _ _ _ _ h; exact p.geo.exact (s'.exactG h)
  length P := (p.geo.length _).mono fun _ h => h.trans (s'.rank_eq P)

private theorem limit_square (l : ALim U R s) :
    l.b ⋙ₜ T.genT ⋙ₜ s.gT ≋ₜ l.closed.genT ⋙ₜ l.g := by
  rw [← TFun.seq_assoc]; exact ⟨l.fiber⟩

theorem pb_square :
    p.pb ⋙ₜ act Λ (T.genT ⋙ₜ s.gT) ≋ₜ v.b ⋙ₜ W.genT ⋙ₜ p.wideG := by
  unfold pb wideG
  rw [TFun.seq_assoc, act_seq]
  refine (((limit_square u).act Λ).pre _).trans ?_
  rw [← act_seq, ← TFun.seq_assoc]
  refine (p.square.symm.post _).trans ?_
  rw [TFun.seq_assoc]
  refine (p.over.pre _).trans ?_
  rw [← TFun.seq_assoc, ← TFun.seq_assoc W.genT, ← TFun.seq_assoc v.b]
  exact (limit_square v).symm.post _

end Tape

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay
