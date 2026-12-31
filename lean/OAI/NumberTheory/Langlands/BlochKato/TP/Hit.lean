module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wind
public import OAI.NumberTheory.Langlands.MotionPoint
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.GeoFrobenius

/-!
# Positive wind along displacement stabilizers

API for the coefficient match: on both carriers, **arithmetic**
Frobenius wind has the common wind data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable {p : ℕ} [Fact p.Prime]

namespace Wind

abbrev place (q : Nat.Primes) := FinPlace.ratEquiv.symm q

/-- Hit on a Lie quotient, at winding number j. -/
def Hit (l : LieQuotient K) (q : Nat.Primes) (j : ℕ) (z : TimeGroup K) : Prop :=
  TimeGroup.scale z = (q.val : ℝ)^j ∧
  ∃ y : PlacePt K, y.rational = (place q).toPlace ∧
    ∃ u ∈ y.D, TimeGroup.map l.proj u = TimeGroup.map l.proj z

theorem Hit.mono {l L : LieQuotient K} (h : l ≤ L) {q j z} :
    Hit L q j z → Hit l q j z := by
  rintro ⟨s, y, r, u, d, e⟩
  refine ⟨s, y, r, u, d, ?_⟩
  apply Prod.ext
  · exact (congrArg Prod.fst e :)
  · have : L.proj u.2 = L.proj z.2 := congrArg Prod.snd e
    show l.proj u.2 = l.proj z.2
    simpa using congrArg (LieQuotient.projOfLE h) this

theorem closed_hit (l : LieQuotient K) (q : Nat.Primes) (j : ℕ) :
    IsClosed {z | Hit l q j z} := by
  let Y := placeFiber K (.id ℚ) (place q).toPlace
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_placeFiber ..)
  let Z := TimeGroup K × Y × K
  let y : Z → PlacePt K := fun x ↦ x.2.1.val
  let u : Z → TimeGroup K := fun x ↦ (x.1.1, x.2.2)
  let W : Set Z := {x | u x • y x = y x ∧
    TimeGroup.map l.proj (u x) = TimeGroup.map l.proj x.1}
  have eq : {z | Hit l q j z} = {z | TimeGroup.scale z = (q.val : ℝ)^j} ∩ Prod.fst '' W := by
    ext z
    constructor
    · rintro ⟨h, t, ht, v, hv, e⟩
      refine ⟨h, (z, ⟨t, ht⟩, v.2), ?_, rfl⟩
      have eu : u (z, ⟨t, ht⟩, v.2) = v := Prod.ext (congrArg Prod.fst e.symm :) rfl
      unfold W
      rw [Set.mem_ofPred, eu]
      exact ⟨hv, e⟩
    · rintro ⟨h, x, ⟨a, b⟩, rfl⟩
      exact ⟨h, y x, x.2.1.property, u x, a, b⟩
  rw [eq]
  apply (isClosed_eq (by fun_prop) continuous_const).inter
  apply isClosedMap_fst_of_compactSpace
  unfold W u y Z
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))

end Wind

def Rotor.Unram {J : Type} [DecidableEq J]
    (R : Rotor K p J) (v : FinPlace ℚ) : Prop :=
  ∀ g ∈ AbsGal.inertia v.Comp, R.P (v.loc.galMap g) = 1

namespace Wind

variable {D I : Type} [Fintype D] [DecidableEq D] [DecidableEq I]

structure Blow (W : Wind I) (R : Rotor K p (D × I)) (l : LieQuotient K)
    (S : Finset Nat.Primes) : Prop where
  lesser : R.Lesser l
  fair : ∀ q ∉ S, W.Fair q
  xAt : ∀ q ∉ S, W.XAt R q (Hit l q)
  pAt : ∀ q ∉ S, ∀ g, W.PAt R q (g * (place q).aFrob * g⁻¹)
  unram : ∀ q ∉ S, R.Unram (place q)

variable {W : Wind I} {R : Rotor K p (D × I)} {l : LieQuotient K} {S : Finset Nat.Primes}

theorem Blow.mono (h : Blow W R l S) {l'} (le : l ≤ l') {S'} (sub : S ⊆ S') :
    Blow W R l' S' where
  lesser := h.lesser.mono le
  fair q hq := h.fair q (mt (@sub q) hq)
  xAt q hq :=
    let h' := h.xAt q (mt (@sub q) hq)
    ⟨fun _ _ hz ↦ h'.trace _ _ (hz.mono le),
     fun _ hz ↦ h'.recurs _ (fun _ _ ij ↦ (hz _ _ ij).mono le)⟩
  pAt q hq := h.pAt q (mt (@sub q) hq)
  unram q hq := h.unram q (mt (@sub q) hq)

end Wind
end OAI.NumberTheory.Langlands.BlochKato.TP
