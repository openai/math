module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated.ColorSector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Clustered.Clusters
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Valid.ClusterProject

/-!
# Unramified crossing compatibility
-/


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated

open scoped Ac
open Arith

variable {R : Arith}

open ETape Filter


variable {s : Spindle R} {A : Palettes R} {S : Set GField} {r u w : ℝ}
variable {F K : GField} {B C : Box 0.54}

local notation "col" => s.color A.P r


public class ProjKit : Prop where
  ep {R : Arith} [GroupingKit R] {v w : R.Place}
    (h : w.SectorOf v) (a b X) : (v.partOut w a b X).Epic
  detect {R : Arith} [GroupingKit R] {v : R.Place} {ι : Type} {w : ι → R.Place}
    (h : v.Groups w) {a b X} (U : Sb (v.reduce a b X))
    (t : ∀ i, (v.partOut (w i) a b X).push U = ⊤) : U = ⊤
  incidence {R : Arith} [GroupingKit R] {v w : R.Place} (h : w.SectorOf v) {e : v.Eval}
    (p : e.Picks w) {a b X} {U V : Sb (v.reduce a b X)}
    (k : (v.partOut w a b X).push U ≤ (v.partOut w a b X).push V) :
    e.len (U ⊔ V).obj = e.len V.obj

variable [Price.ApertureTheory] [GroupingKit R] [ProjKit] (h : s.Seated A S r)
  (hf : F ∈ S) (hc : (s.color A.P r F).Valid)
include h hf hc

public lemma clustered : (col F).Clustered (A F) where
  spans v B w _ _ Z _ := h.span_sector hf v Z
  sends le k := h.send_sector hf _ hc le k
  unramified p f un compat := by
    have g := h.good.prime hf p
    constructor
    · intro B w a b Z _
      apply ProjKit.detect g.1
      intro i
      rw [Mor.push_sup, Color.spCell, Color.spCell, g.2 i, g.2 i]
      refine h.span_sector hf i Z (fun x hx y hy => ?_)
      have hu := un i i.property
      rw [← i.val.card_inertia ℚ, Subgroup.card_eq_one] at hu
      rw [hu, Subgroup.mem_bot] at hy
      rwa [hy, mul_one]
    intro j B C w a b Z e k
    dsimp only
    obtain ⟨i,pick,_⟩ := g.1.unique_pick e
    rw [compat i i.property e pick]
    apply ProjKit.incidence (g.1.sector i) pick
    obtain ⟨q,ne⟩ := exists_ne p
    let u := A.P.place p
    let v := (A F).place i
    let τ : AT (u.reduce a b) (v.reduce a b) :=
      ⟨u.partOut v a b, fun ψ => (wr_seq_wl ψ _).trans (wl_seq_wr ψ _).symm⟩
    have hv := h.away hf i (show q ≠ i.val.p by rwa [i.property])
    have send := h.send_unram hf i hc (un i i.property)
      (show Cross i.val.p j B C a b by rwa [i.property]) Z
    have : (A.P.spec p).Good := h.tape.places.spec trivial
    exact hc.scalar_project w h.tape ne hv τ (ProjKit.ep (g.1.sector i) a b) k send

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated
