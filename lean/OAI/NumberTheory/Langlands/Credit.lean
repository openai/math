module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Altitude
public import OAI.NumberTheory.Langlands.Buy

/-!
# Height-independent wages

At a good stationary island and steady station, we can read off
the wage of any eligible script. These figures are (a) uniform in
bounds and (b) compatible with all bare movements.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BUP
open _root_.Filter DG
variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
lemma take_ae_eq (K : BUP U C) {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {p q : ∀ i, (C i).Obj → G} (e : ∀ᶠ i in U.f, p i = q i) :
    K.take p = K.take q := by
  unfold take
  apply congrArg Classical.epsilon
  funext r
  refine propext (and_congr_right (fun _ => forall_congr' fun X => ?_))
  exact tendsto_congr' (e.mono fun _ h => congrFun h _)
end OAI.NumberTheory.Langlands.BUP

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
variable {z : Island l y} {Y : Bay M Q z} {μ : Mist l y t} {c k : Cabin}

namespace Bay

/-- Everything one needs for the inner moves at z. -/
structure Safe (Y : Bay M Q z) (μ : Mist l y t) (T : Rail M f) (n : ℕ) : Prop
    extends Y.Valid μ T n, Climbs μ f z where
  oxygen : Oxygen t hp s l y f

open scoped Classical in
def level (μ : Mist l y t) (f : Face) (z : Island l y) (c : Cabin) (d : Deck U)
    (r : (steady z c I).Forms t) : I → ℝ :=
  if h : ∃ H, (steady z c I).TallPort μ f d r H then h.choose else 0

abbrev stand (Y : Bay M Q z) (μ : Mist l y t)
    (c : Cabin) (d : Deck U) (r : (steady z c I).Forms t) :=
  Y.stall U c r (level μ f z c d r) d


def credit (Y : Bay M Q z) (μ : Mist l y t)
    (c : Cabin) (d : Deck U) (r : (steady z c I).Forms t) (α : (steady z c I).Reads) :=
  (Y.stand μ c d r α).wage

namespace Safe

variable (a : Y.Safe μ T n) {d d' : Deck U}
include a

lemma cert {r H} (h : (steady z c I).TallPort μ f d r H) (α) :
    (Y.stall U c r H d α).Certified n :=
  (a.honest h).certified α

lemma level_tall {r} (h : (steady z c I).Port t f d r) :
    (steady z c I).TallPort μ f d r (level μ f z c d r) := by
  have e := Calm.tall a.oxygen a.calm h
  rw [level,dite_eq_left e]
  exact e.choose_spec

lemma certified {r} (h : (steady z c I).Port t f d r) (α) :
    (Y.stand μ c d r α).Certified n :=
  a.cert (a.level_tall h) α

variable [OfficeLaw] [BookLaw]
    {w} (hw : Q.dir.Eligible w)
include hw

lemma charge {r} (h : (steady z c I).Port t f d r) (α) :
    IsCharge (C := ((M.stop f z U c r).v α).C.triCat) (Y.credit μ c d r α w) :=
  (a.certified h α).charge hw

variable [Price.InitialAPI] [SealLaw]

lemma wage_le {r H K} (h : (steady z c I).TallPort μ f d r H)
    (k : (steady z c I).TallPort μ f d r K) (le : H ≤ K) (α) :
    (Y.stall U c r H d α).wage w = (Y.stall U c r K d α).wage w := by
  obtain ⟨W,roll⟩ := a.wheel
  have u := a.cert h α
  have v := a.cert k α
  exact (u.charge hw).collect_id.symm.trans (W.collect v u (roll.height h k le u v).2 hw)

lemma wage_eq {r H K} (h : (steady z c I).TallPort μ f d r H)
    (k : (steady z c I).TallPort μ f d r K) (α) :
    (Y.stall U c r H d α).wage w = (Y.stall U c r K d α).wage w :=
  let b := h.lower (h.high.min k.high) (fun _ => min_le_left ..)
  (a.wage_le hw b h (fun _ => min_le_left ..) α).symm.trans
    (a.wage_le hw b k (fun _ => min_le_right ..) α)

lemma wage {r H} (h : (steady z c I).TallPort μ f d r H) (α) :
    (Y.stall U c r H d α).wage w = Y.credit μ c d r α w :=
  a.wage_eq hw h (a.level_tall h.toPort) α

lemma hop_credit {r r'} (h : (steady z c I).Incl t f d r d' r') (α) :
    (T.hop U _ r r' α).collect 1 (Y.credit μ c d' r' α w) = Y.credit μ c d r α w := by
  obtain ⟨_,l,k⟩ := Calm.common a.oxygen a.calm h.src h.tgt h.sub
  rw [← a.wage hw k, ← a.wage hw l]
  obtain ⟨W,roll⟩ := a.wheel
  have u := a.cert l α
  have v := a.cert k α
  exact W.collect u v (roll.hop h l k u v).1 hw

lemma recore_credit {r r'} (h : (steady z c I).Port t f d r)
    (b : (steady z k I).Port t f d r') {ρ : k.Reindex c}
    (e : M.paint (steady z c I) ρ r = r') {α β} (rel : Policy.Recore ρ α β) :
    (M.recore U (steady z c I) f ρ r r' α β).collect 1 (Y.credit μ k d r' β w) =
      Y.credit μ c d r α w := by
  obtain ⟨_,l,b'⟩ := Calm.common a.oxygen a.calm h b (by rfl)
  rw [← a.wage hw b', ← a.wage hw l]
  exact (a.recore l b' e rel).collect (a.cert l _) (a.cert b' _) hw

lemma replay_credit {r} {p : V.Reindex U} {d' : Deck V}
    {H} (l : (steady z c I).TallPort μ f d r H)
    (b' : (steady z c J).TallPort μ f d' ((steady z c I).form r p) (H ∘ p))
    (s : d.Sync p d') {α β} (rel : Policy.Replay p α β) :
    (Y.replay p c r α β).collect 1 ((Y.stall V c _ (H ∘ p) d' β).wage w) =
      Y.credit μ c d r α w := by
  rw [← a.wage hw l]
  exact ((a.replay l b' s).spoke _ _ rel).collect (a.cert l _) (a.cert b' _) hw


lemma sample_credit {d : Deck (U.bindConst V)} {di : I → Deck V} {r}
    (h : (steady z c _).Choir t f d di r)
    {H} (l : (steady z c _).TallPort μ f d r H)
    (k : ∀ᶠ i in U.f,
      (steady z c J).TallPort μ f (di i) ((steady z c _).form r (rowIn J i)) (H ∘ rowIn J i))
    (α) :
    (T.scan U V _ r α).collect 1
      (pool U (M.booths f V (steady z c _) r α) fun i =>
        Y.credit μ c (di i) ((steady z c _).form r (rowIn J i)) (α.pre (rowIn J i)) w)
        = (Y.stall _ c r H d α).wage w := by
  have e : ∀ᶠ i in U.f, (Y.row V c r H di α i).Certified n :=
    k.mono fun _ p => a.cert p _
  rw [← (a.spray h l k).collect h.ci (a.cert l α) e hw]
  congr 1
  exact (Catalog.family U _).bup.take_ae_eq (k.mono fun _ p => (a.wage hw p _).symm)

end Safe
end Bay
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
