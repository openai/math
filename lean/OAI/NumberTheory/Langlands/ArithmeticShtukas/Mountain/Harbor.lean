module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.Lodge
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw

/-!
# Relocation of the booking homes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open _root_.CategoryTheory LatticeModifications Supply Emission Filter
open scoped Ac
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J}
  {x : Years K S} {y : Years K T} {m : S.Records} {n : T.Records} {g : Face}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}

/-- A map preserves the beam homes. -/
def Harbor {g : Face} (x : Years K S) (U : UFrame I) (m : S.Records)
    (y : Years K T) (V : UFrame J) (n : T.Records)
    (f : (x.venue U .direct g m).C ⟶ (y.venue V .direct g n).C) : Prop :=
  ∀ (b : Beam g) {s} {A}, A ∈ b.home x U m s → f.obj A ∈ b.home y V n s

def Bay {g : Face} (x : Years K S) (U : UFrame I) (m : S.Records)
    (y : Years K T) (π : (W.bind R).Reindex V) (n : T.Records)
    (f : (x.venue U .direct g m).C ⟶ ((bareDepot K .direct).crowd y π g n).book.C) : Prop :=
  let c := ((bareDepot K .direct).crowd y π g n).bup
  ∀ (b : Beam g) {s} {A}, A ∈ b.home x U m s →
    ∃ z : c.pre.Obj, Nonempty (f.obj A ≅ c.ob z) ∧
      ∀ᶠ i in W.f, z.1 i ∈ b.home (y.pull (π.piece i)) (R i) (n.pull (π.piece i)) s

class HarborLaw : Prop where
  air [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
      {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
      {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
      {p q s g m n r} :
    k.Air p q s g m n r → Harbor (g := g) x U m y V n ((bareDepot K .direct).emit k g m n)
  incl [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
      {p s g m n r} :
    x.Incl U p s g m n r → Harbor (g := g) x U m x U n ((bareDepot K .direct).incl U x g m n)
  back [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
      {p s d e g m n r}
      {f : (x.venue U .direct g n).C ⟶ (x.venue U .direct g m).C} :
    x.Incl U p s g m n r → x.Age U p s d g m → x.Age U p s e g n → d ⊆ e →
    (∃ u ∈ d, ∀ v ∈ e, v.tempo ≤ u.tempo) →
    (bareDepot K .direct).incl U x g m n ≫ f = 𝟙 _ → Harbor x U n x U m f
  scan [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
      {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
      {π : (W.bind R).Reindex U} {p s g m} :
    x.Choir π p s g m → Bay (g := g) x U m x π m ((bareDepot K .direct).scan x π g m)

variable {I' : Type} {S' : Theme I'} {U' : UFrame I'} {x' : Years K S'} {m' : S'.Records}

lemma Harbor.trans {f f'}
    (a : Harbor (g := g) x U m x' U' m' f)
    (a' : Harbor (g := g) x' U' m' y V n f') :
    Harbor x U m y V n (f ≫ f') := by
  intro b s A h
  have hf := a' b (a b h)
  exact Beam.home_iso ((DG.DMap.hComp f f').app A).symm hf

lemma Harbor.trans_bay {π : (W.bind R).Reindex V} {f f'}
    (a : Harbor (g := g) x U m x' U' m' f)
    (a' : Bay (g := g) x' U' m' y π n f') :
    Bay x U m y π n (f ≫ f') := by
  intro b s A h
  obtain ⟨z,⟨e⟩,hz⟩ := a' b (a b h)
  exact ⟨z,⟨(DG.DMap.hComp f f').app A ≪≫ e⟩,hz⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
