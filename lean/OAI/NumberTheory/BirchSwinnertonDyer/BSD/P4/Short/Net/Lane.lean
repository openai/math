module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Stencil


@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {s : Audience N}

structure Lane (o : Ends I) (S : Cut (OTb b.bump I))
    (H L r : Duration b.bump) (T F D : N.Weft I) (X : Focus s) : Prop where
  more : L = H+r
  small : Small (rate₀ b) L.val
  tidy : X.Tidy
  shift : UpBy T F (iarch o.y H)
  residual (i) : D i = T i + i.pin (iarch o.y L).val - i.pin S.val
  snag : X.Snag o S L

variable {K : Type} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R}
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {A : Walls α K} {B : Walls α I} {w : N.Fabric I}
    {o : Ends I} {S : Cut (OTb b.bump I)} {H L r : Duration b.bump}
    {T F D : N.Weft I} {X : Focus s}

namespace Lane
variable (c : Lane o S H L r T F D X)


include c

lemma enter {V} (k : V ⊆ o.set) :
    (X.mark o.x).Fits V [S] :=
  c.snag.fits.mono k

omit c in
lemma leave : (c : Lane o S H L r T F D X) → ∀ {V}, (k : V ⊆ o.set) →
    (X.mark o.x).Fits V [iarch o.y L] :=
  fun _ _ k => (X.duo o.ne L).mono k

/-- Goal of extension.
An arrow from the S-slot at T to wires at F, in the mist (repeating
by the given tier), compatible with restriction and global extension,
and readable from [S,X] to [P,X] using P = marker L. -/
def Opens (h : Ready C B w) (t : Tier N Φ A B) (k : w.keys ⊆ o.set) : Prop :=
  ∃ f : t.station w T [S] ⟶ t.station w F [],
    f ≫ t.tap w F [S] = t.hop w c.shift.ride ∧
      t.tap w T [S] ≫ f = t.hop w c.shift.ride ∧
      (h.port t (c.enter k) T).Reads (h.scope t (c.leave k) F) f

end Lane
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
