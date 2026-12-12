module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.PolynomialLift
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Growth
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SheetBound

/-!
# Horizontal graph: test disks
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Period

noncomputable abbrev SpaceMap.val [M : World] {i k : Ix} (b : SpaceMap i k)
    (x : Space i) : Space k := ☆(b x)

theorem glide_tests :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {A : InternalSystem}, ReadyArea A →
      ∀ {π : ★ (A.i → i.α)} {j : ★ A.X.patch} {r : Chart i} {x : Space i},
        ☆(InArea A.X π j r x) → RootPay (.low u) r →
      ∀ {S : Region i}, ☆(S = area A.X π j r x) →
      ∀ {v : ★ (A.X.n → ℂ)}, Poly u ☆‖v‖ →
      ∀ {b : SpaceMap i (LiftIndex i A)}, ☆(b = horizontal A.X π j v) →
        SampleInput u S b →
      ∀ {T : Region (LiftIndex i A)}, ☆(T = b '' S) →
      ∀ {z : Space (LiftIndex i A)}, ☆(z = b x) → Pays (.poly u) z →
        ∃ o : Flow (LiftIndex i A) ☆(r.σ), Tests u T z o := by
  eventually M =>
  have := ‡book
  intro i hi u hu A ready π j r x zone cost S es v hv b eb input T et z ez pz
  have good := ready.good
  have inj : ☆(Function.Injective π) := by transfer [zone]; exact zone.inj
  have poly := ‡RootPay.step (soundLow hu) low_poly cost
  have px : Pays (.poly u) x := by
    intro a
    obtain ⟨k,e⟩ : ∃ k, atIdx x a = atIdx z k := by
      transfer [ez,eb]; rw [ez,eb]; exact ⟨Sum.inl a,rfl⟩
    exact e ▸ pz k
  have gl := strongPoly hu
  obtain ⟨d,hd,d1,h⟩ := ‡lay gl hi ready.safe zone poly px
  obtain ⟨g,sheet,maps⟩ :
      ∃ g : ★ ((r.σ → ℂ) → i.α → ℂ), ☆(r.Sheet x d g) ∧
        ☆(Set.MapsTo g (r.globe x d) (area A.X π j r x)) := by
    transfer [h]; exact h
  obtain ⟨o,oe⟩ : ∃ o : Flow (LiftIndex i A) ☆(r.σ), ☆(o = r.graphLift A.X π j v x d g) := by
    transfer; exact ⟨_,rfl⟩
  obtain ⟨pf,pv⟩ := ‡graphLift_pay (strongLow hu) hi ready.size inj cost oe
  refine ⟨o,?_,?_,pf,pv,?_⟩
  · transfer [good,zone,sheet,maps,oe,et,ez,eb,es]
    rw [oe,et,ez,eb,es]
    exact sheet.graphLift_good v zone good maps
  · have budget := gl.mul (gl.wide.standard (‡LimitedSize.bud ready.size))
      (gl.wide.add hd (gl.wide.ofNat 2)) (by transfer; positivity)
    refine ⟨_,gl.wide.add hd (gl.wide.add (gl.wide.add
      (gl.wide.standard (‡LimitedSize.rank ready.size)) budget) hv),?_⟩
    transfer [good,sheet,maps,oe,d1]
    rw [oe]
    simpa using sheet.graphLift_bound good (zero_le_one.trans d1) maps v
  · intro t ht pt
    obtain ⟨y,mem,base,e,p⟩ :
        ∃ y : Space i, ☆(y ∈ S) ∧ ☆(y ∈ r.base) ∧
          o.g t = b.val y ∧ ☆(r.param y = t + r.param x) := by
      transfer [oe,sheet,maps,ht,es,eb]
      rw [oe] at ht
      rw [es,eb,oe]
      have m := maps (Root.shift_mem ht)
      exact ⟨_,m,area_mem m,rfl,sheet.right (Root.shift_mem ht)⟩
    rw [e]
    refine input u le_rfl y mem (‡pays_solution hi gl poly base (fun a => ?_))
    obtain ⟨k,e'⟩ : ∃ k, atIdx (r.params y) a = atIdx t a + atIdx x k := by
      transfer [p]; exact ⟨_,congrFun p a⟩
    exact e' ▸ (pt a).add (px k) gl.toSound

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
