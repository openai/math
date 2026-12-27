module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiscInjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Dark.Dark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.P3RangeReach

/-!
# Release the comparison down to the rim
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Night

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open Common Formal Raw

variable {C : P4.Context} {p : Nat.Primes}
variable {T : Type} [Group T] [TopologicalSpace T]

variable (γ : Dial (discι p) T) (M : FRep T) (D : Sheet C)

open TopologicalSpace

variable {J : Finset ℝ} {n : Node}

private lemma primes (away : Nat.Coprime (Nat.card M.obj) p) :
    ∃ S, p ∉ S ∧ Admissible S M.obj := by
  classical
  let S := (Nat.card M.obj).divisors.subtype Nat.Prime
  refine ⟨S, fun h => p.prop.coprime_iff_not_dvd.mp away.symm
    (Nat.dvd_of_mem_divisors (Finset.mem_subtype.mp h)), fun q h =>
      Finset.mem_subtype.mpr (Nat.mem_divisors.mpr ⟨h, Nat.card_pos.ne'⟩)⟩

section

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  [IsTopologicalGroup H] [CompactSpace H]
  [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] [SecondCountableTopology Q]
  {ι : H →ₜ* Q}

private lemma release (s : Seat n ι) (hi : Function.Injective ι) (δ : Dial ι T)
    (abs : ∀ N q, p ≠ q → Admissible {q} N.obj →
      ∀ K i, Stable.Room C K i →
        QuasiIsoAt ((s.station δ N).eval D K) i ∧
        QuasiIsoAt ((s.station δ N).evalC .f D K) i)
    (away : Nat.Coprime (Nat.card M.obj) p)
    (live : (J : Set ℝ) ⊆ C.model.axes) :
    Attains (J.card-1) (s.alpha hi D δ J M) ∧
      Attains (J.card-1) (s.alphaC hi .f D δ J M) := by
  let j : ℤ := J.card-1
  obtain ⟨K, e, r⟩ := Atlas.larger live j
  obtain ⟨S, np, h⟩ := primes M away
  have core (N : FRep T) (h : ∃ q ∈ S, Admissible {q} N.obj) :
      Attains j (fun i => homologyMap ((s.eval D δ K).app N) i) ∧
      Attains j (fun i => homologyMap ((s.evalC .f D δ K).app N) i) := by
    obtain ⟨q,hq,k⟩ := h
    have c := abs N q (by rintro rfl; exact np hq) k K
    constructor
    · exact .of_isIso fun i hi => (quasiIsoAt_iff_isIso_homologyMap ..).mp (c _ (r.lower hi)).1
    · exact .of_isIso fun i hi => (quasiIsoAt_iff_isIso_homologyMap ..).mp (c _ (r.lower hi)).2
  have a := (primary_pieces M h).attains
    (fun i => Functor.whiskerRight (s.eval D δ K) (homologyFunctor _ _ i)) j
    fun N h => (core N h).1
  have f := (primary_pieces M h).attains
    (fun i => Functor.whiskerRight (s.evalC .f D δ K) (homologyFunctor _ _ i)) j
    fun N h => (core N h).2
  let X := s.station δ M
  constructor
  · have b : Attains j (X.alpha hi D K) :=
      ⟨fun i h => (X.isIso_alpha_iff ..).mpr (a.iso i h),
       fun i h => (X.mono_alpha_iff ..).mpr (a.mono i h)⟩
    change Attains j (X.alpha hi D J)
    rw [← funext (X.alpha_omit hi D e)]
    exact b.comp ⟨fun i h => X.isIso_omit D e r.live i (by omega),
      fun i h => X.mono_omit D e r.live i (by omega)⟩
  · have b : Attains j (X.alphaC hi .f D K) :=
      ⟨fun i h => (X.isIso_alpha_iffC ..).mpr (f.iso i h),
       fun i h => (X.mono_alpha_iffC ..).mpr (f.mono i h)⟩
    change Attains j (X.alphaC hi .f D J)
    rw [← funext (X.alpha_omitC hi .f D e)]
    exact b.comp ⟨fun i h => X.isIso_omitC .f D e r.live i (by omega),
      fun i h => X.mono_omitC .f D e r.live i (by omega)⟩

end

theorem release_disc
    (away : Nat.Coprime (Nat.card M.obj) p)
    (live : (J : Set ℝ) ⊆ C.model.axes) :
    Attains (J.card-1) ((ratDisc p).alpha (discEmb_injective ..) D γ J M) ∧
      Attains (J.card-1) ((ratDisc p).alphaC (discEmb_injective ..) .f D γ J M) :=
  release M D _ _ _
    (fun N _ ne h _ _ r => ⟨Absolute.disc D r ne γ N h,
      Absolute.Dark.disc D r.live (by have := r.ten; omega) (by have := r.le; omega) ne γ N h⟩)
    away live

theorem release_laur {v : FPlace ℚ} (δ : Dial (Place.finite v).loc T)
    (away : Nat.Coprime (Nat.card M.obj) v.p)
    (live : (J : Set ℝ) ⊆ C.model.axes) :
    Attains (J.card-1)
      ((ratLaur (.finite v)).alpha ((Ref.canon ℚ).loc_injective _) D δ J M) ∧
    Attains (J.card-1)
      ((ratLaur (.finite v)).alphaC ((Ref.canon ℚ).loc_injective _) .f D δ J M) :=
  release M D _ _ _
    (fun N _ ne h _ _ r => ⟨Absolute.laur D r ne δ N h,
      Absolute.Dark.laur D r.live (by have := r.ten; omega) (by have := r.le; omega) ne δ N h⟩)
    away live

theorem fcubed {S : Finset Nat.Primes}
    (live : (J : Set ℝ) ⊆ C.model.axes) : FCubed (rational S) D J :=
  fun v M away => (release_laur M D ((rational S).anyDial (.finite v)) away live).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Night
