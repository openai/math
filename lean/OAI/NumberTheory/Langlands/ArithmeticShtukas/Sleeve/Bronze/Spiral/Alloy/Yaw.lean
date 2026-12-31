module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Cargo.Jumper.Bobbin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Pontoon.PontoonWave

/-!
# Applying the jaw clearance to build dispatch stops
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

namespace Alloy

open Supply PIT DG Probe

variable {a : b.Spiral} {p : b.Socket} (r : a.Alloy p)

namespace Cargo

variable {r} {c : r.Cargo a.w} (j : ∀ u, c.Jumper u)

abbrev nozzle : a.Nozzle p where
  DX := r.DX
  DY := r.DY
  moon := r.moon
  L := c.pontoon.L
  fuse u := (j u).fuse

open Filter

variable [Shuttle.TicketLaw]

lemma stop (R) (brake : ∀ v post, ((j a.t).bobbin v post).BrakeTwo R) :
    (nozzle j).lift.Stop a.s R := by
  rintro ⟨v, n⟩
  have hn : n = 0 := Subsingleton.elim _ _
  subst n
  intro post ε pos
  refine (brake (v, 0) post ε pos).mono ?_
  intro d h _ Z i e k f B g tri
  change Bracket (b.Y.corePrice a.w) (p.Y.fee a.w) _ _
  rw [p.payY]
  obtain ⟨⟨l, ⟨ml, mx⟩, pl⟩, ⟨n, ⟨nl, nx⟩, pn⟩⟩ := h Z i e k f B g tri
  exact ⟨⟨l, le_trans (by norm_num) ml, mx.trans (by norm_num), pl⟩,
    ⟨n, le_trans (by norm_num) nl, nx.trans (by norm_num), pn⟩⟩

lemma enamel : (nozzle j).lift.Enamel a.s where
  matte := r.DX.matte a.w a.t
  gloss := c.pontoon.gloss
  stop k := by
    obtain ⟨R, high, brake⟩ := p.live.guard a.τ a.gas.attend (a.aperture p) k
    have eq : (U.brew (line A)).W.rank R = (U.brew A).W.rank R :=
      tendsto_nhds_unique (U.tendsto_brew_rank (line A) R) (U.tendsto_brew_rank A R)
    refine ⟨R, eq.symm ▸ high, stop j R fun v post => ?_⟩
    exact brake r.cool.clear (r.tape v post) (fun w => r.pulls w v post)
      a.w _ _ ((j a.t).valid v post)

lemma full [FundingAPI] : (nozzle j).Full where
  satellite := r.satellite _
  carries := r.carries
  board := c.pontoon.board
  enamel := enamel j
  seeded h := by
    refine ⟨c.pontoon.cabin.exact.comp h.swings.exact, fun u e => c.pontoon.wave r.DY h u ?_⟩
    exact (lt_add_of_pos_right _ (mul_pos (a.ready p).bar (a.aperture p))).trans_le
      (le_trans a.gas.high e)

end Cargo

include r in
lemma vented [Shuttle.TicketLaw] [FundingAPI] : a.Vented p :=
  let c := (r.cargo a.w).some
  let j u := (c.jumper u).some
  ⟨r.showAt a.w, _, Cargo.full j⟩
