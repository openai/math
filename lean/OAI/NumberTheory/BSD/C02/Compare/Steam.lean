module

public import OAI.NumberTheory.BSD.C02.Compare.Average
public import OAI.NumberTheory.BSD.C02.Chime.Outcome
public import OAI.NumberTheory.BSD.C02.LA.Scale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal

open RankCircuits Filter

variable {B : Bench}

abbrev Raw (v : B.V) : Type 1 :=
  (i : Time) × Rot.Hot v.val.1 i.t

/-- PF system with any choices of unit-rescaled prices. -/
structure Stock (B : Bench) where
  pf : Rot.PF B.F
  price (v : B.V) (l : Gear) (x : Raw v) :
    HeckeWeil.T.Price Arena2 (B.tariff v l x.1)
  ok (v : B.V) (l : Gear) (x : Raw v) :
    B.Calibrated v l x.1 x.2.rate (price v l x)

namespace Stock
variable (S : Stock B)

theorem exists_pf [Convert] (P : Rot.PF B.F) : ∃ S : Stock B, S.pf = P := by
  choose f h using fun v l (x : Raw v) => B.exists_calibrated v l x.1 x.2.rate
  exact ⟨⟨P, f, h⟩, rfl⟩

def thermal (v : B.V) (t : ℕ+) : Mean (Rot.Hot v.val.1 t) :=
  (S.pf.fin t v).map (S.pf.hot t v)

def rawMean (v : B.V) : Mean (Raw v) :=
  (Mean.ofUltra timeUF).bindSigma (fun i => S.thermal v i.t)

theorem mass_preimage (v : B.V) (a : Set Time) :
    (S.rawMean v).mass (Sigma.fst ⁻¹' a) = (Mean.ofUltra timeUF).mass a := by
  classical
  rw [Mean.mass, rawMean, Mean.bindSigma_avg, Mean.mass]
  exact congrArg _ (funext fun i => (S.thermal v i.t).const (a.indicator (fun _ => 1) i))

theorem projects (v : B.V) (s : (S.rawMean v).support) :
    s.val.map Sigma.fst = timeUF := by
  classical
  apply Ultrafilter.eq_of_le
  intro a ha
  by_contra h
  have h' : aᶜ ∈ s.val.map Sigma.fst := Ultrafilter.compl_mem_iff_notMem.mpr h
  have k := s.prop (Sigma.fst ⁻¹' aᶜ) h'
  rw [mass_preimage, Mean.mass_ofUltra, ite_eq_right] at k
  · exact lt_irrefl _ k
  · exact fun hc => (Ultrafilter.compl_mem_iff_notMem.mp hc) ha

@[implicit_reducible] def run : Run B where
  sample v := (S.rawMean v).support
  idx v := Raw v
  time _ := Sigma.fst
  mean v := (S.rawMean v).supportMean
  filter _ s := s.val
  map_eq := S.projects
  price := S.price

theorem honest : S.run.Honest :=
  fun v l i => ⟨i.2, S.ok v l i⟩

end Stock

variable {v : B.V}

def RBdd (f : Raw v → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in timeF, ∀ P, |f ⟨i,P⟩| ≤ C

def observe (m : Bell.Market v.val.1) (f : Raw v → ℝ) (n t : ℕ+) : ℝ :=
  (m.mean t).avg fun P => f ⟨⟨n,t⟩,P⟩

def reading (m : Bell.Market v.val.1) (f : Raw v → ℝ) (n : ℕ+) : ℝ :=
  limUnder divF (observe m f n)

namespace Stock
variable (S : Stock B)

abbrev bazaar (v : B.V) := S.pf.market v (S.pf.whole v)

def see (f : Raw v → ℝ) (s : S.run.sample v) : ℝ :=
  limUnder (S.run.filter v s).toFilter f

end Stock
end OAI.NumberTheory.BSD.C02.Rehearsal
