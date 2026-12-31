module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Stable

/-!
# A single terrain visit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open CategoryTheory.Langlands

open LatticeModifications Slot FieldSetup Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

local notation "T" => Terrain l (fun _ => a)

abbrev lot (t : T) (A : Badges) (z : Badge → ℕ) : Lot S :=
  ⟨A,Badge.chip,Terrain.lens z,t.sched,⊤⟩

lemma dose (t : T) (A : Badges) (z : Badge → ℕ) :
    (lot t A z).dose = (A.withZoom z).mass := by
  simp [Lot.dose, Schedule.weight, Sigils.mass_withZoom]

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

/-- Capture cost target in units of word mass. -/
def Capture (D : Vox R p C) (w : Sigils) (t : T) (n : ℕ) (b : ℝ)
    (x : Sb (gen C (D.parcel S w))) : Prop :=
  ∀ P : t.poses w.forget, t.Allows w n P → gap (D.rect t w P) x ≤ b * w.mass

variable {A : Badges} {j : ℕ} {z : Badge → ℕ}

lemma capture_iff (ha : A.slots = {j}) (D : Vox R p C) (t : T) (n : ℕ) (b : ℝ)
    (x : Sb (gen C (D.parcel S (A.withZoom z)))) :
    Capture D (A.withZoom z) t n b x ↔
      Ordinary.Pass ((lot t A z).tests D (t.venue.quake j) n) (b*(A.withZoom z).mass) x := by
  let ts (_ : Unit) := t
  let zs (_ : Unit) := z
  let r := Terrain.land ts t zs
  change _ ↔ Ordinary.Pass ((visit r A ⊤ ()).tests D ((r.v ()).quake j) n) _ x
  rw [tests_visit _ _ _ _ _ j ha, Capture, Badges.forget_withZoom]
  constructor
  · rintro h _ ⟨P,hp,rfl⟩
    exact h P ((Terrain.land_allows ..).mp hp)
  · intro h P hp
    exact h (r.cut D ⊤ A () P) ⟨P,(Terrain.land_allows ..).mpr hp, rfl⟩

variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {r : Roster R p} {D : Vox R p C} {d : Diary p C}

open Scope.Quake

lemma capture_zero {t : ℤ → T} {n : ℕ} {b ε : ℝ}
    (ok : UnaryOK r l a (lot (t 0) A z) n ε)
    (ha : A.slots = {j}) (ht : ∀ k, (t k).sched = (t 0).sched)
    (eng : Engine a (fun k => (t k).venue.tag j) 0) (adm : r.admits D d)
    {x : ℤ → Sb (gen C (D.parcel S (A.withZoom z)))} (mat : Matin d x)
    (far : ∃ᶠ k in atTop, Capture D (A.withZoom z) (t k) n b (x k)) :
    Capture D (A.withZoom z) (t 0) n (b + ε) (x 0) := by
  have u := ok D d adm x mat _ _ eng
  rw [dose] at u
  rw [capture_iff ha, add_mul]
  refine Unary.pass u (far.mono fun k hk => ?_)
  rw [capture_iff ha] at hk
  unfold lot at hk
  rw [ht k] at hk
  exact hk

variable {I : Type} {U : UFrame I} {ζ : I → Badge → ℕ}
  {f : Supply.Face} {groundSite : Terrain l (fun _ => a)}

omit [GenericKit] in
lemma stable {t : I → T} (ct : Terrain.Climate U f t groundSite) (on : Terrain.On U f A ζ) :
    Stable p U a (fun i => lot (t i) A (ζ i)) :=
  stable_visit (ct.valid on) (fun _ _ => rfl) (fun _ => ⊤)


lemma EraCapture (supply : Slot.Supply.{0} r l a) (adm : r.admits D d)
    (ha : A.slots = {j}) (on : Terrain.On U f A ζ)
    (t : I → ℤ → T) (near : Terrain.Climate U f (fun i => t i 0) groundSite)
    (sched : ∀ i k, (t i k).sched = (t i 0).sched)
    (eng : ∀ᶠ i in U.f, Nonempty (Engine a (fun k => (t i k).venue.tag j) 0))
    (x : ∀ i, ℤ → Sb (gen C (D.parcel S (A.withZoom (ζ i)))))
    (mat : ∀ᶠ i in U.f, Matin d (x i))
    (n : ℕ) (far : ∀ b > 0, ∀ᶠ i in U.f, ∃ᶠ k in atTop,
      Capture D (A.withZoom (ζ i)) (t i k) n b (x i k))
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ i in U.f, Capture D (A.withZoom (ζ i)) (t i 0) n b (x i 0) := by
  filter_upwards [eng,mat,far _ (half_pos hb),
    supply.unary U (stable near on) n _ (half_pos hb)] with i e m h ok
  simpa using capture_zero ok ha (sched i) e.some adm m h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
