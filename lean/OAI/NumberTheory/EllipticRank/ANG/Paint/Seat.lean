module

public import OAI.NumberTheory.EllipticRank.ANG.Paint.Wash
public import OAI.NumberTheory.EllipticRank.ANG.Perm
public import OAI.NumberTheory.RankCircuits.DeskTheory.Traffic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

open Spectrum

section
variable {E : LEX.Env}

lemma spot_carries (tr : E.kit.Traffic) {p : E.Spot} {c : E.Chart} (m : p ∈ c) :
    (E.kit.box p.st).Carries id c.gallery (p.sym ∘ c.emb) := by
  rw [show p.sym ∘ c.emb = c.ctx.sym ⟨p,m⟩ from funext (Chart.emb_at m)]
  exact tr.inlet p.st.ready _ (Kit.rig_zero_inlet c.ctx ⟨p,m⟩)

lemma seat_carries (tr : E.kit.Traffic) {d : Station E.C A} (s : E.Seat d) :
    ∀ᶠ c in E.charts, (E.kit.box d).Carries id c.gallery (s.sym ∘ c.emb) := by
  filter_upwards [(LEX.Env.Chart.sound_roots {s.root}).charts] with c m
  have a : Spot.root s.root ∈ c := m (by simp)
  exact (tr.inlet d.ready s.root.st.ready s.iso.inlet).trans ((spot_carries tr a).comp s.read)

end

variable {d : Station E.C B}

lemma Clear.seat [WAPI] [IsGalois ℚ E.K] (tr : E.kit.Traffic) (z : E.lex.Seat d)
    {T : SKU E.K A} {r s : ℝ} {x : B → A → ℤ}
    (h : Hue E.a d k x)
    (j : Lit E.a k T r (E.kit.box d) x)
    (b : Fits T s x) :
    Clear k T r s (x ∘ z.sym) where
  typed := h.seat z
  lit := (seat_carries (E := E.lex) tr z).mono fun _ m => j.carry (m.comp x)
  fits _ := b _

lemma Flake.seat (tr : E.kit.Traffic) (z : E.lex.Seat d)
    {y : B → ℤ}
    (h : Hue E.a d k y)
    (j : Haze E.a k (E.kit.box d) y)
    (b : ANG.fits y 1) :
    Flake k (y ∘ z.sym) where
  typed := h.seat z
  haze := (seat_carries (E := E.lex) tr z).mono fun _ m => j.carry (m.comp y)
  fits _ := b _

end OAI.NumberTheory.EllipticRank.ANG
