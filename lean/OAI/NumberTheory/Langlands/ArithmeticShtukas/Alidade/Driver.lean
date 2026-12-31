module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Daystar
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Glint.Crosshair
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Bank
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Reflection
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# The WT salary driver
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade

open FieldSetup Wall Paygrade
open AG AG.Space Cyclic
open Film.Fountain

variable [Serre.Available.{0}] {D : Depot L}
variable [BM (Space Q.scope.ground.k)] [Biv (Space Q.scope.ground.k)]
variable [Good (pt Q.scope.ground.k)]
variable [MarkActionLaws d.p Q.scope.ground.k g.n g.setup.Emb]
variable [Crossing d.p Q.scope.ground.k g.n g.setup.Emb]
variable [WTProgram (Q.scope.roster Unit)]
variable {s : Sunset Q.scope} {roots : g.setup.Emb → Fin g.n → ℂˣ}


variable [WTBasicAPI (Q.scope.roster Unit)]
variable {border : Legend.Patch Q.scope}
    {r : Q.RHitch R}
    {Ξ : Galaxy g K}
    (hd : d.p ∉ g.S₀) (turns : States Q.scope roots)
    (put : (Ξ.orbit d hd).V →ₗ[ℂ] turns.orbit.V)

section
variable (b : s.Tables) (r) (f : Q.film.Fountain D)

private def lampwick (m : Multiplier) : Candle D R Ξ d hd where
  wage v l X x i := LinearMap.pi fun M => beam b r f turns v l m X x.shape i M ∘ₗ put

variable {b r f}
    {a : Ticket Q.scope → Q.film.Tariff D} {m : Multiplier} {n : ℕ}

private theorem steady (h : Glint b border r f a m n) : (lampwick r hd turns put b f m).Steady n where
  charge w z := h.charge turns w (put z)
  off w w' z := funext fun M => DFunLike.congr_fun (h.off turns w w' M) (put z)
  rise w w' le z := funext fun M => DFunLike.congr_fun (h.rise turns w w' le M).symm (put z)
  turn w w' rot z := funext fun M => DFunLike.congr_fun (h.turn turns w w' rot M) (put z)
  through w w' wl wr mid wall le le' _ _ e z :=
    DFunLike.congr_fun (h.through turns w w' wl wr mid wall le le' e) (put z)

end

theorem Daystar.provides
    {q : Fuel} {o : Seal.Mode}
    {b : s.Tables}
    {f : Q.film.Fountain (bareDepot L o)} {a : Ticket Q.scope → Q.film.Tariff (bareDepot L o)}
    [Morning] (h : Daystar b border f a) (hr : Primed r q)
    (hours : Hours (bareDepot L o) R q) (annual : f.Annual border) :
    Provides hd r turns put a := by
  have glint m n : Glint b border r f a m n :=
    ⟨h,hr.crew hours.law m,Morning.rise hr hours annual m n⟩
  refine ⟨fun m _ => lampwick r hd turns put b f m, fun m n => steady hd turns put (glint m n),?_⟩
  intro lamp lit cap p k n x i show' e m Y view _ z v ret
  let l := g.d.highFold k
  let X := g.clock.shift (l.lag d.p) ∘ Y
  have mem : Visit.high d k ∈ p.visits := by
    apply List.mem_cons.mpr
    rcases show'.visit with ⟨a,b⟩|mem
    · exact .inl (by rw [a,b]; rfl)
    · exact .inr mem
  have w : Aim d l l X p R n x i := by
    apply aim e mem
    refine fun z hz => .of_forall fun j => ?_
    change x.colors j z = g.clock.shift _ (Y z)
    rw [← view j z hz]
    exact (g.clock.shift_fold ..).symm
  rw [lit.pays w, cap]
  exact funext ((glint m n).reflect w show'.restores (funext fun _ => g.clock.fold_shift ..) ret)

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
