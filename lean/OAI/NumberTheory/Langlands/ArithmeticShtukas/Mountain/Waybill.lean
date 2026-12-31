module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Ride
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Furnace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Portage
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Season
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Bank
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.SeasonDensity
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Headwind

/-!
# Waybill

Merchant transport through rides and trots.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Cache Sweep Probe Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {T : Theme I} {T' : Theme J} {c : Crew K T} {d : Crew K T'}
    {m : T.Records} {n : T'.Records} [Serre.Available.{0}]
    {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
    {π : (W.bind R).Reindex V}
    {t : Twin} {o : Thermo t}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} [MintLaw]
    {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {g : Bids (Worth.Mask S) c U m}
    {a : Terms (Worth.Mask S) E} {b : ℝ} {r : Meter}

lemma Thermo.Trot.tax {v : Road c U m d V n} {q}
    (h : o.Trot S v g q)
    (priced : a.domain ⊆ {τ | τ.Priced S})
    {x y} (p : Merchant o d V n q a b x y) :
    Merchant o c U m g a b (v.tax x) (v.tax y) :=
  p.tax h.x h.y (fun _ m => h.walk _ (priced m))

variable [DG.RoofLaw] [PricingAPI]

namespace Thermo.Ride

variable {v : Voyage c U m d π n} {q : RowBids (Worth.Mask S) d π n}
    (h : o.Ride S v g q)
    (rows : ∀ᶠ i in W.f, o.Afloat S (d.pull (π.piece i)) (R i)
      (n.pull (π.piece i)) (q i) r)
include h rows

lemma portage : o.Portage v {τ | τ.Priced S} g q := by
  obtain ⟨_,p⟩ := (S.headwind_priced 0).exists
  obtain ⟨_,e⟩ := rows.exists
  have z := (e _ p).alpine.ready
  exact
    { x := ⟨h.x, z.x, rows.mono (fun _ t => ⟨_,(t _ p).alpine.fx⟩)⟩
      y := ⟨h.y, z.y, rows.mono (fun _ t => ⟨_,(t _ p).alpine.fy⟩)⟩
      arrives := h.arrives _ Set.Subset.rfl }

lemma waybill [BurnLaw] [BUP.Law] [BareLaw] [EnlargeLaw]
    {x : RowAward d π n t.fx E} {y : RowAward d π n t.fy E}
    (rad : ∀ᶠ i in W.f, Radiant (d.pull (π.piece i)).years (R i) (n.pull (π.piece i)) t.fy)
    (ok : r.OK) (dim : o.d = S.clock.totalDim) (exp : r.g ≤ S.summerGrid.g)
    (grid : a.grid = S.summerGrid) (priced : a.domain ⊆ {τ | τ.Priced S})
    (u : ∀ᶠ i in W.f, Merchant o _ _ _ (q i) a b (x i) (y i)) :
    Merchant o c U m g a b (v.bill x) (v.bill y) := by
  apply (h.portage rows).bill (r' := r) priced u
  rw [grid]
  exact (rows.and rad).mono fun _ e => e.1.kiln e.2 ok dim exp priced

end Thermo.Ride

open MGL

lemma Merchant.summer [BurnLaw] {p : Nat.Primes} {l : S.Scope p} [HaveLocale]
    {A : Set (AutoSpace S.n F)} {D : Set (Offset S.n F)}
    {x y} (mch : Merchant o c U m g (l.season A D) b x y)
    (h : o.Afloat S c U m g r) (rad : Radiant c.years U m t.fy)
    (ok : r.OK) (dim : o.d = S.clock.totalDim) (exp : r.g ≤ S.summerGrid.g) :
    Merchant o c U m g (l.summer A D) b x y :=
  .upgrade (raw := (l.season A D).light) (B := l.bank) mch
    (h.kiln rad ok dim exp (fun _ e => e.1)) rfl (l.summer_density A D)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
