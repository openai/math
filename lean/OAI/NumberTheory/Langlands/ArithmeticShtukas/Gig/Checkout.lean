module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well

/-!
# Price-dial angle booking

Angle schedule ready to buy approval at the dial. Independent of any
campaign.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Theme Oasis Filter Anchor

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}

structure Checkout (D : Daylight S) (g : Dial l a)
    (d : Deck U) (f : Face) (s : I → Schedule S.clock)
    (b : U.Branch V)
    (T : J → Terrain l fun _ => a)
    (t : Terrain l fun _ => a) (q : ℝ) : Prop where
  approval : g.Approval D V T t
  slack (i) : g.σ < g.w i
  subset : g.pair.face ⊆ f
  pos : 0 < q
  cordial : Cordial d f s b T q

namespace Checkout

variable {D : Daylight S} {g : Dial l a}
  {d : Deck U} {f : Face} {s : I → Schedule S.clock}
  {b : U.Branch V} {T : J → Terrain l fun _ => a}
  {t : Terrain l fun _ => a} {q : ℝ}

lemma pass (h : Checkout D g d f s b T t q)
    (u : d.Under f) (c : d.Covers g.pair.face) :
    g.Pass D (proceed d b) T t :=
  ⟨h.approval,((proceed_sync u.valid b).covers_iff _).mp c,
   f,proceed_under u b,h.cordial.season,h.cordial.cards⟩

lemma totalDim (h : Checkout D g d f s b T t q) :
    0 < S.clock.totalDim :=
  let h' := h.approval.good
  letI := h'.panels
  Finset.sum_pos (fun k _ => h'.dim k) Finset.univ_nonempty

end Checkout

/-- Login rule at an actual chamber. -/
def Login {r : Script} (ask : Terrain l (fun _ => a) → r.Request) : Prop :=
  ∀ {I : Type} {U : UFrame I} {d : Deck U} {f : Face} {T},
    d.Under f → Terrain.Season U f T →
    (∀ c ∈ d, Terrain.Season.In f T c.tempo.regime.lo) →
    Agenda.Can (Patch.agenda (S := r.theme I) (ask ∘ T)) d

lemma Checkout.licence [GrowLaw] {D : Daylight S}
    {g : Dial l a} {d : Deck U} {f : Face} {s : I → Schedule S.clock}
    {b : U.Branch V} {T : J → Terrain l fun _ => a}
    {t : Terrain l fun _ => a} {q : ℝ}
    (h : Checkout D g d f s b T t q)
    {r : Script} {ask : Terrain l (fun _ => a) → r.Request}
    (login : Login ask)
    (u : d.Under f) (c : d.Covers g.pair.face)
    {X : Theme I} {A : X.Patch} {m : X.Records} (ok : A.OK d m) :
    ∃ n, (∀ j, m.tray (b.base j) = n.tray j) ∧
      Well.Licensed ⟨proceed d b,T,t,n⟩ D ask g := by
  obtain ⟨n,v,e⟩ := retains ok u (login (proceed_under u b) h.cordial.season h.cordial.cards)
  exact ⟨n,e,h.pass u c,v⟩

lemma proceed_epoch {d : Deck U} {f : Face} (u : d.Under f) (b : U.Branch V) :
    (proceed d b).epoch = b.playback.up d.epoch := by
  have z := proceed_sync u.valid b
  have p : d.first.play b.playback ∈ proceed d b :=
    (Deck.mem_play _).mpr ⟨_,u.valid.first_mem u.nonempty,rfl⟩
  have e := z.right.names p
    (z.right.first_mem ((proceed_under u b).nonempty))
    (z.first u.nonempty).name
  unfold Deck.epoch
  rw [← e]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
