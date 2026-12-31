module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll.Prospect
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Parade.ProxyMove
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SalaryThrough

/-!
# Prospectus survives changes of banners

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {x y z : Lander g K s H} {v : H → Vista g K}
    {p : Spark g}

namespace Payroll

variable {C C' : Camp M v} {q : Fuel} {t : Tempo V}
    {n : ℕ} {a b : Palette g.clock V} {i j : R.Pad V}
    {z₀ : H → g.d.Leg → ℝ}

variable {Ξ : Galaxy g K} {o : Payroll D R Ξ}
    {c : H → Multiplier} {m : H → Ξ.Table}

open _root_.CategoryTheory

variable (d : R.Daytrip D q) (sec : C.Secure) (hi : C.Banner R t n a i)
include d sec hi

lemma Prospect.horizontal {u} (h : o.Prospect M v c m t a i u) (f : o.Horizontal) :
    ∀ᶠ k in X.f, Ξ.Horizontal (m k) := by
  obtain ⟨w, _, hw⟩ := h
  refine ((sec.salary hi).and hw).mono fun k hk donor hd away ha => ?_
  rw [hk.2 donor, hk.2 away]
  exact congrFun (f (d.plain hk.1) (c k) donor hd away ha) (w k)

variable [Theme.GrowLaw] [Lab.BookLaw] [Price.InitialAPI] (ci : X.CI)
include ci

lemma prospect_exists (o : Payroll D R Ξ) (c : H → Multiplier) (u) :
    ∃ m, o.Prospect M v c m t a i u := by
  obtain ⟨w, pw⟩ := (sec.parade d ci).proxy_exists hi u
  exact ⟨fun k donor hd => (LinearMap.proj (w k)).comp
    (o.pay (v k) (c k) (M.patch a k) (M.post R i k) donor hd), w, pw,
    .of_forall fun _ _ _ _ => rfl⟩


lemma Prospect.through {u} (h : o.Prospect M v c m t a i u) (f : o.Fair)
    (hj : C.Banner R t n b j) :
    o.Prospect M v c m t b j ((R.through D C.grounds n a b i j).h.obj u) := by
  obtain ⟨w, pw, hw⟩ := h
  refine ⟨_, (sec.parade d ci).proxy_through hi hj pw, ?_⟩
  filter_upwards [sec.salary hi, sec.salary hj, hw] with k e g eq donor hd A
  rw [eq]
  exact congrFun (f.through d.toDrive e g (c k) donor hd A).symm (w k)

end Payroll
end OAI.NumberTheory.Langlands.ArithmeticShtukas
