module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.CoarseReturns
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Proximity
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SupplyCost
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ComparisonSample
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SheetBound

/-!
# Returns from the beams
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Period

theorem voyage :
    ∀ᵂ M, UnitWindow → LargeWindow →
      ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {A : InternalSystem}, ReadyArea A →
      ∀ {π : ★ (A.i → i.α)} {j : ★ A.X.patch} {r : Chart i} {x : Space i},
        ☆(InArea A.X π j r x) → RootPay (.low u) r →
      ∀ E : ★ (IntermediateField ℚ ℂ), ☆(FiniteDimensional ℚ E) →
        Subpower u ☆(Module.finrank ℚ E : ℝ) →
        ∃ D : ★ (RootModel i.α A.X), ☆(E ≤ D.Y.E) ∧ Returns A u π j r x D := by
  eventually M =>
  intro unit beam i hi u hu A ready π j r x zone cost E fd sub
  have good := ready.good
  obtain ⟨q,hq,D,le,ticket⟩ := ‡boarding hi hu ready zone cost E fd sub
  have al : ☆(D.Aligned π j r x) := by transfer [ticket]; exact ticket.aligned
  have q1 : 1 ≤ q := by transfer [ticket]; exact ticket.one_le
  refine ⟨D,le,al,‡pontoon unit hi hu ready zone cost hq ticket,?_⟩
  intro px cap n
  have param : Pays (.poly u) (r.params x) := by
    intro a
    obtain ⟨b,e⟩ : ∃ b, atIdx (r.params x) a = atIdx x b := by transfer; exact ⟨_,rfl⟩
    exact e ▸ px b
  obtain ⟨B,hB,-,ref,-⟩ := ‡reflection hi hu px
  have gl := strongPoly hu
  have g := gl.wide
  obtain ⟨d,hd,d1,lay⟩ := ‡lay gl hi ready.safe zone
    (‡RootPay.step (soundLow hu) low_poly cost) px
  have d0 := zero_le_one.trans d1
  have bud := g.standard (‡LimitedSize.bud ready.size)
  have deep := g.add (g.add
    (g.add hd (gl.mul bud (g.add hd (g.ofNat 2)) (by transfer; positivity))) g.one) hd
  obtain ⟨k,η,L,H,ρ,hk,bound,hη,stη,long,pos,saving,reach⟩ :=
    beam hu (‡StdArity.params hi r) cap.free param
      (g.max (Poly.self.pow hu.nonneg n hu) (g.max hB deep)) hq q1
  obtain ⟨un,p⟩ := max_le_iff.mp bound
  obtain ⟨b,w⟩ := max_le_iff.mp (p.trans (by simpa using long 1))
  obtain ⟨S,supply,reg,close⟩ : ∃ S : ★ (Set D.Y.Mark),
      ☆(Supply D.Y D.cc S (finePrice k η)) ∧ ☆(S ⊆ D.region π j r x) ∧
      ☆(∀ m ∈ S, D.close π j x ⬡(sExp (-L)) m) := by
    transfer [good,d0,ticket,lay,w,pos,reach,hk.nonneg,saving]
    obtain ⟨_,sheet,maps⟩ := lay
    exact ⟨_,ticket.fine good d0 sheet maps (by simpa using w) pos reach ‹_› saving,
      Set.inter_subset_left,fun _ hm => hm.2⟩
  refine ⟨k,η,sExp (-L),S,un,hk,hη,stη,
    fun a => RealAPI.exp_le_exp.mpr (neg_le_neg (long a)),supply,reg,close,?_⟩
  obtain ⟨p,tiny⟩ := ‡captures hi (strongTiny hu) x
  have inc := ‡inclusion hi hu cap tiny
  intro m hm
  refine ‡Captures.twin hi hu tiny ?_ (ref _ ?_)
  · transfer [al,inc]
    exact inc (al.lands m)
  · transfer [b,hm,close]
    exact (close m hm).1.trans (Real.exp_le_exp.mpr (neg_le_neg b))

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
