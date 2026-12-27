module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.P3RangeReach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Negative

/-!
# Stable and attainable comparison — actual mode
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]
    {J : Finset ℝ}

namespace Atlas

variable (A : Atlas K S) (D : Sheet C) (J : Finset ℝ)

abbrev alphaNat (i : ℤ) :
    FRep.incl _ ⋙ CRep.HcFunctor ℤ S A.ref i ⋙ D.PW ⟶
      A.compactFunctor D J ⋙ HomologicalComplex.homologyFunctor _ _ i :=
  ⟨fun N => A.alpha D J N i, fun _ _ f => (A.alpha_naturality D J f i).symm⟩

abbrev anyNat (w : Place K) (i : ℤ) :
    FRep.incl _ ⋙ CRep.HFunctor ℤ _ i ⋙ D.PW ⟶
      A.anyFunctor D J w ⋙ HomologicalComplex.homologyFunctor _ _ i :=
  ⟨fun N => A.anyAlpha D J w N i, fun _ _ f => (A.anyAlpha_naturality D J w f i).symm⟩

abbrev laurentNat (w : Place K) (i : ℤ) :
    FRep.incl _ ⋙ CRep.resFunctor (GalS.loc S A.ref w) ⋙ CRep.HFunctor ℤ _ i ⋙ D.PW ⟶
      A.laurentFunctor D J w ⋙ HomologicalComplex.homologyFunctor _ _ i :=
  ⟨fun N => A.laurentAlpha D J N w i, fun _ _ f => (A.laurentAlpha_naturality D J w f i).symm⟩

end Atlas

def actualReach (D : Sheet C) : Reach C where
  Reached A J w M a := Attains a (A.anyAlpha D J w M)
  retract A J w M _ a t b :=
    (Pieces.retract t b (P := fun M => Attains a (A.anyAlpha D J w M))).attains
      (A.anyNat D J w) a (fun _ p => p)
  down A J w M a L sub live ha b := by
    rw [← funext (A.anyAlpha_omit D sub w M)]
    exact b.comp ⟨fun i hi => (A.anyL w M).isIso_omit D sub live i (by omega),
      fun i hi => (A.anyL w M).mono_omit D sub live i (by omega)⟩
  rat _ _ _ _ _ _ b := b
  geo _ _ _ _ _ _ _ _ _ b := b
  transfer i h r J w N a room b := by
    replace b := ((rational _).attains_laurent_iff ..).mpr b
    have := room.le
    refine ((geographic i h r).attains_laurent_iff ..).mp (.mk' (fun z l => ?_) ?_)
    · exact (geographic.transfer_laurent i h r N D J room.live z (by omega) w).2 (b.iso z l)
    · exact (geographic.transfer_laurent i h r N D J room.live a (by omega) w).1 (b.mono a le_rfl)

/-- Compact comparison for one coefficient on sufficiently large blocks. -/
structure Bulk (D : Sheet C) (N : FRep (GalS ℚ S)) : Prop where
  adm : Admissible S N.obj
  nonneg (L) (i) (hi : 0 ≤ i) (r : Stable.Room C L i) :
    IsIso ((rational S).alpha D L N i)

lemma Bulk.iso {D : Sheet C} {N : FRep (GalS ℚ S)}
    (b : Bulk D N) (L) (i) (r : Stable.Room C L i) :
    IsIso ((rational S).alpha D L N i) :=
  (le_total i 0).elim
    (fun l => (rational_partitions S).isIso_alpha_nonpos D L N l)
    (fun l => b.nonneg L i l r)

lemma StableInput.bulk {p} (hp : StableInput C p)
    (D : Sheet C) {N : FRep (GalS ℚ S)} (n : Stable.PrimaryAt p N) :
    Bulk D N :=
  ⟨n.admissible,
    fun L i hi => hp.compact D L N n i hi⟩

namespace StableInput

variable (stable : ∀ ℓ, StableInput C ℓ)
    (two : ⟨2, Nat.prime_two⟩ ∈ S) (D : Sheet C)
include stable

include two in
lemma compact_stable (N : FRep (GalS ℚ S)) (h : Admissible S N.obj) :
    Bulk D N := by
  refine ⟨h, fun J i hi r => (primary_pieces N h).iso ((rational S).alphaNat D J i) ?_⟩
  rintro M ⟨p, hp, m⟩
  exact ((stable p).bulk D ⟨hp, two, m⟩).nonneg J i hi r

include two in
lemma low_stable (N : FRep (GalS ℚ S)) (h : Admissible S N.obj)
    (J) (r : Stable.Room C J 0) (w : SPlace ℚ S) :
    Attains 2 ((rational S).laurentAlpha D J N w.val) := by
  refine (primary_pieces N h).attains ((rational S).laurentNat D J w.val) 2 ?_
  rintro M ⟨p, hp, m⟩
  obtain ⟨z, o, t⟩ := (stable p).low D J M ⟨hp, two, m⟩ r w
  refine .mk' (fun i l => ?_) t
  rcases lt_or_ge i 0 with e | e
  · exact (rational S).isIso_laurentAlpha_neg D J M w.val e
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact z
  · exact o

lemma input_low (v : Place ℚ) {a} (b : a ≤ 2) : (actualReach D).Input v id a :=
  fun T two vT J r N h =>
    ((rational T).attains_laurent_iff ..).mp
      ((low_stable stable two D N h J (r.low (by omega)) ⟨v, vT⟩).lower b)

lemma input_high (v : FPlace ℚ) (a) :
    (actualReach D).Input (.finite v) (fun T => T.erase v.p) a := by
  intro S two hv J room N h
  exact ((rational S).attains_laurent_iff ..).mp (.of_isIso (fun i l => by
    have r := room.lower l
    rcases lt_or_ge i 0 with l | l
    · exact (rational S).isIso_laurentAlpha_neg D J N _ l
    refine (primary_pieces N h).iso ((rational S).laurentNat D J (.finite v) i) ?_
    rintro M ⟨p, hp, m⟩
    obtain ⟨vp, pS⟩ := Finset.mem_erase.mp hp
    exact (stable p).away D J M ⟨pS, two, m⟩ v hv vp.symm i l r))

end StableInput

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
