module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Cordial
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSunrise
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Feeds
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.EmissionGather
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivered

/-!
# Embarking

The boarding square on an arbitrary root deck and a sample of it.
Packages availability of the mission lift and pricing through every
protected subface, for the rolled deck. Used on the era width legs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Theme Emission Filter
open scoped Ac

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {X : Theme I} {Y : Theme J}
variable {x : Years K X} {y : Years K Y} {b : U.Branch V}

structure Embark (k : Shift x b y) (B : Y.Patch)
    (d : Deck U) (m : X.Records) (n : Y.Records) : Prop where
  ok : B.OK (proceed d b) n
  links : k.Links m n

variable {k : Shift x b y} {A : X.Patch} {B : Y.Patch}
variable {d : Deck U} {β : TempoBand U} {γ : TempoBand V}
variable {p : x.Buttons} {q : y.Buttons}
variable {F : Face} {r : Face → ℝ}
variable {m : X.Records} {n : Y.Records}

lemma embark [CableKit] (i : k.Ignited p q)
    (t : k.Lets β γ A B F r) (u : β.Over d F) (ok : A.OK d m) :
    ∃ n, Embark k B d m n := by
  obtain ⟨n,h,e⟩ := i.stable.board (proceed_sync u.valid b) (t.passage u) ok
  exact ⟨n,h,e⟩

omit [Serre.Available] in
lemma proceed_over (roll : ∀ t, β.time t → γ.time (t.roll b))
    (u : β.Over d F) : γ.Over (proceed d b) F where
  toUnder := proceed_under u.toUnder b
  all := by
    intro a ha
    obtain ⟨_,hh,rfl⟩ := (Deck.mem_play _).mp ha
    exact roll _ (u.all _ hh)

lemma Embark.rate (e : Embark k B d m n)
    (t : k.Lets β γ A B F r) (roll : ∀ t, β.time t → γ.time (t.roll b))
    (u : β.Over d F) (ok : A.OK d m) {g : Face} (ne : g.Nonempty) (c : d.Covers g) :
    m.Rate b.reindex n g (r g) :=
  t.rate u (proceed_over roll u) (proceed_sync u.valid b) ok e.ok ne c


lemma Embark.pieces (emb : Embark k B d m n)
    {L : Type} {W : UFrame L} {I' J' : L → Type}
    {U' : ∀ h, UFrame (I' h)} {V' : ∀ h, UFrame (J' h)}
    {f : (W.bind U').Reindex U} {e : (W.bind V').Reindex V}
    {b' : ∀ h, (U' h).Branch (V' h)}
    {k' : ∀ h, Shift (x.pull (f.piece h)) (b' h) (y.pull (e.piece h))}
    {d' : ∀ h, Deck (U' h)}
    (feed : ∀ᶠ h in W.f, k.Feeds (f.piece h) (e.piece h) (k' h))
    (sy : ∀ᶠ h in W.f, d.Sync (f.piece h) (d' h)) :
    ∀ᶠ h in W.f, Embark (k' h) (B.pull (e.piece h)) (d' h)
      (m.pull (f.piece h)) (n.pull (e.piece h)) := by
  have sy' := (feed.and sy).mono fun _ z => proceed_bridges z.1.bridges z.2
  filter_upwards [(Patch.ok_sample e sy').mp emb.ok, emb.links.pieces feed] with h t z
  exact ⟨t,z⟩

lemma Embark.air (e : Embark k B d m n)
    {s : ℕ → ℕ} (i : k.Ignited p q)
    (t : k.Lets β γ A B F r) (roll : ∀ t, β.time t → γ.time (t.roll b))
    (sx : x.Sunrise β p s A F) (sy : y.Sunrise γ q s B F)
    (u : β.Over d F) (ok : A.OK d m) {g : Face} (ne : g.Nonempty) (c : d.Covers g) :
    k.Air p q s g m n (r g) :=
  ⟨i,(sx.age u ok ne c).grown,
    (sy.age (proceed_over roll u) e.ok ne (((proceed_sync u.valid b).covers_iff g).mp c)).grown,
    e.links,e.rate t roll u ok ne c⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
