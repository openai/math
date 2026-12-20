module

public import OAI.NumberTheory.BSD.C12.Recover.Prime
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
import OAI.NumberTheory.BSD.C12.Recover.SeriesProof
import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.C12.BLex.XPTensorTwo
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

/-!
# From a precise event to displays

A display consists of honest rank-one families on the unary
space with window-like bounds. It remains only to put them
on the ordinary axes. Produce displays from the precise events,
with a hypothesis on decorating unary slices up to a neutral
spectator of the required size.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C12.Recover
open AG C11 AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} {a : ℕ}

public structure Display (s : D.Screen I) (c : Core s.B.G a) (v : Roster a) (ε : ℝ) where
  gen (p : Program) : s.Full c.S p.f
  line (p : Program) (z) : ((gen p).eval z).IsLine s.k
  slopes (p : Program) (z) (j : Col a) (k : ℤ) :
    let B := ((gen p).eval z).sec (k • c.axis j)
    let q := p.q s.u z
    let m := k * ‖v j ⬝ᵣ q‖^2
    let δ := ε * |(k : ℝ)| * ‖q‖^2
    B.SlopesLE (m + δ) ∧ B.SlopesGE (m - δ)
  pair (p p' : Program) (z z') :
    ∃ H : BLex c.T s.B,
      Nonempty (BLex.XP₂ c.p c.q ((gen p).eval z) ((gen p').eval z') H) ∧
      ∀ j j' : Col a,
        |(H.sec (c.axis₂ j j')).mass - ‖v j ⬝ᵣ p.q s.u z + v j' ⬝ᵣ p'.q s.u z'‖^2| ≤
          ε * (‖p.q s.u z‖ + ‖p'.q s.u z'‖)^2

namespace Realization
variable {s : D.Screen I} (r : Realization s a) [DiagramAPI]

/-- Input on decorating the event up to spectator. -/
@[expose] public def CanDress : Prop :=
  ∀ (u : Set (Snapshot a)) (_ : 0 < r.c.snap.mass.real u) (p : Program),
    ∃ L : s.Full r.c.S p.f,
      ∀ z, ∃ B : s.B.Bundle, B.Neutral ∧ B.rank = (r.c.snap.mass.real u)⁻¹ ∧
        Nonempty ((L.eval z).Iso (((r.primed ⟨p,z⟩).act.event u).toBLex.tensRight B))

private abbrev piece (u : Set (Snapshot a)) (i : Probe I G) :=
  ((r.primed i).act.event u).toBLex

lemma linear_piece (u : Set (Snapshot a)) (i : Probe I G) :
    (r.piece u i).IsLinear s.k :=
  have h := (r.primed i).act
  .of_gen (r.linear.of_injective (r.c.F.projector _ u).sliceIncl
    (fun V => (h.event_embeds u V).injective))

variable {u : Set (Snapshot a)} {i : Probe I G} {B : s.B.Bundle}
  {v : Roster a} {ε : ℝ} {d : r.c.Admissible}

private lemma line (hu : 0 < r.c.snap.mass.real u)
    (hb : B.Neutral) (hr : B.rank = (r.c.snap.mass.real u)⁻¹)
    {F : BLex r.c.S s.B} (hf : F.Exact)
    (e : F.Iso ((r.piece u i).tensRight B)) :
    F.IsLine s.k where
  exact := hf
  linear := e.symm.over.isLinear ((r.linear_piece u i).tensRight B)
  rank := by
    have hm : (r.piece u i).base.rank = r.c.snap.mass.real u :=
      (r.primed i).act.event_base_rank u
    rw [e.base.rank_eq]
    change ((r.piece u i).base ⊗ᵦ B).rank = 1
    rw [Bundle.rank_tens, hr, hm, mul_inv_cancel₀ hu.ne']
  neutral := e.base.neutral_iff.mpr (((r.primed i).event u).neutral.tens hb)

private lemma bounds {F : BLex r.c.S s.B}
    (e : F.Iso ((r.piece u i).tensRight B)) (hb : B.Neutral)
    {L : Line r.c.S.X} {x y : ℝ}
    (h : ((r.piece u i).sec L).SlopesLE x ∧ ((r.piece u i).sec L).SlopesGE y) :
    (F.sec L).SlopesLE x ∧ (F.sec L).SlopesGE y := by
  have t := e.app (.ofVB L.vb)
  rw [← add_zero x, ← add_zero y]
  exact ⟨t.slopesLE_iff.mpr (h.1.tens hb.slopesLE), t.slopesGE_iff.mpr (h.2.tens hb.slopesGE)⟩

private lemma pair_bound
    (hu : (r.series d).Precise v ε u)
    {F F' : BLex r.c.S s.B} {i' : Probe I G} {B' : s.B.Bundle}
    (hb : B.Neutral) (hr : B.rank = (r.c.snap.mass.real u)⁻¹)
    (hb' : B'.Neutral) (hr' : B'.rank = (r.c.snap.mass.real u)⁻¹)
    (e : F.Iso ((r.piece u i).tensRight B))
    (e' : F'.Iso ((r.piece u i').tensRight B')) :
    ∃ H : BLex r.c.T s.B,
      Nonempty (BLex.XP₂ r.c.p r.c.q F F' H) ∧
      ∀ j j' : Col a,
        |(H.sec (r.c.axis₂ j j')).mass - ‖v j ⬝ᵣ i.q s.u + v j' ⬝ᵣ i'.q s.u‖^2| ≤
          ε * (‖i.q s.u‖ + ‖i'.q s.u‖)^2 := by
  let H := ((r.series d).event₂ i i' u u).toBLex
  obtain ⟨f⟩ := r.event_xp d i i' hu.measurable hu.measurable
  refine ⟨H.tensRight (B ⊗ᵦ B'), ⟨(f.tensRight B B').congr e.symm e'.symm (.refl _)⟩, ?_⟩
  intro j j'
  have hm := (hb.tens hb').1.trans (zero_mul _)
  change |(H.sec (r.c.axis₂ j j') ⊗ᵦ (B ⊗ᵦ B')).mass - _| ≤ _
  rw [Bundle.mass_tens, hm, mul_zero, add_zero, Bundle.rank_tens, hr, hr',
    ← mul_inv, ← div_eq_mul_inv]
  exact hu.binary i i' j j'

public lemma displays [Curve.CubeAPI]
    (d : r.c.Admissible) (h : r.CanDress) :
    ∃ v : Roster a, LinearIndependent ℝ v ∧
      ∀ ε, 0 < ε → Nonempty (Display s r.c v ε) := by
  obtain ⟨v,hv,m⟩ := (r.series d).exists_precise
  refine ⟨v,hv, fun ε hε => ?_⟩
  obtain ⟨u,hu⟩ := m ε hε
  choose L hL using h u hu.pos
  refine ⟨⟨L, ?_, ?_, ?_⟩⟩
  · intro p z
    obtain ⟨_,hb,hr,⟨e⟩⟩ := hL p z
    exact r.line (i := ⟨p,z⟩) hu.pos hb hr ((L p).eval_exact z) e
  · intro p z j k
    obtain ⟨_,hb,_,⟨e⟩⟩ := hL p z
    exact r.bounds (i := ⟨p,z⟩) (u := u) e hb (hu.unary ⟨p,z⟩ j k)
  · intro p q z w
    obtain ⟨_,hb,hr,⟨e⟩⟩ := hL p z
    obtain ⟨_,hb',hr',⟨e'⟩⟩ := hL q w
    exact r.pair_bound (i := ⟨p,z⟩) (i' := ⟨q,w⟩) hu hb hr hb' hr' e e'

end Realization
end OAI.NumberTheory.BSD.C12.Recover
