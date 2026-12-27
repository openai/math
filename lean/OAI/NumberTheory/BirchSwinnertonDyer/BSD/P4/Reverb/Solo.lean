module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Extend.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.AmpExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiscInjective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.DiscSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Sill

/-!
# Solo comparisons

* Exact amplification (supply `u : Spread ...`).
* Local-only comparison.
* Unramified comparison for the matching disc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb
open Common Strict

open Opposite Plumb P3.Raw

theorem spread_for {A : Type*} [Category* A] [Abelian A] [HasCountableLimits A]
    [HasFilteredColimitsOfSize.{0,0} A] [AB5OfSize.{0,0} A] [CountableAB4Star A] [Replete A]
    (p : Nat.Primes) (W : ModuleCat.{0} ℤ ⥤ A)
    [PreservesFiniteLimits W] [PreservesFiniteColimits W] :
    Nonempty (Spread p W) := by
  have := W.additive_of_preserves_binary_products
  refine Extend.exists_extend (amp p W) ?_
  exact fun _ _ _ _ hz h => amp_ses W h hz

section

variable {A : Type*} [Category* A] [Abelian A] [HasCountableLimits A]
variable {W : ModuleCat.{0} ℤ ⥤ A} {p : Nat.Primes}

/-- Reading the amplification on cohomology from a zigzag. -/
lemma read_zig (u : Spread p W)
    {X Y : CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ} {Z : CochainComplex A ℤ}
    (a : Y ⟶ X) (b : (u.U.mapHomologicalComplex _).obj Y ⟶ Z)
    (i : ℤ) (fg : Module.Finite ℤ_[p] (X.homology i))
    (ha : QuasiIsoAt a i) (hb : QuasiIsoAt b i) :
    Nonempty ((amp p W).obj (X.homology i) ≅ Z.homology i) :=
  ⟨(asIso (u.ρ.app _)).symm ≪≫
    (u.U.mapIso (asIso (homologyMap a i))).symm ≪≫
    (Y.mapHomologyIso u.U i).symm ≪≫ asIso (homologyMap b i)⟩

end

namespace Solo

variable {C : Context} (D : Sheet C)

theorem spread (p : Nat.Primes) : Nonempty (Spread p D.W) := spread_for p D.W

variable (e : ℕ ↪o ℝ) {p : Nat.Primes} {n : Node}
variable {T : Type} [Group T] [TopologicalSpace T]

variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] {ι : H →ₜ* G}

structure Spin (s : Seat n ι) (r : Dial ι T) (M : CRep ℤ_[p] T)
    [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (Y : ℕᵒᵖ ⥤ CochainComplex (Curr C) ℤ) where
  a (n : ℕ) : Axis Pro.const (coil D e (s.station r (reduced M n))) (Y.obj (op n))
  squares {i j} (t : op i ⟶ op j) :
    (a i).Square (a j) (coilMap D e (s.coeff r (descend M t))) (Y.map t)

variable {D e} {s : Seat n ι} {r : Dial ι T} {M : CRep ℤ_[p] T}
    [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M]
    {Y : ℕᵒᵖ ⥤ CochainComplex (Curr C) ℤ}

namespace Spin

variable (S : Spin D e s r M Y)

abbrev sounds (n : ℕ) :=
  play D e (s.station r (reduced M n)) ≫ (S.a n).hom

abbrev precision : Fold.source D.W (M.res r.hom) ι ⟶ Y where
  app n := (S.a n.unop).hear (play D e (s.station r (reduced M n.unop)))
  naturality _ _ t := (S.squares t).hear (play_natural D e (s.coeff r (descend M t)))

lemma map_precision (i : ℕ) :
    (Pro.const.mapHomologicalComplex _).map (S.precision.app (op i)) = S.sounds i :=
  (S.a i).map_hear _

variable [Module.IsTorsionFree ℤ_[p] M]
variable [IsTopologicalGroup H] [IsTopologicalGroup G] [CompactSpace H] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]

variable {c : Cone Y}

lemma compare (hi : Function.Injective ι) (u : Spread p D.W) (conv : Converges c)
    (fg : ∀ i, Module.Finite ℤ_[p] ((M.res r.hom).H i))
    {full : Prop} (h : ∀ i, Reaches (play D e (s.station r (reduced M i))) full) :
    ∃ b : (u.U.mapHomologicalComplex _).obj ((M.res r.hom).ambient ι) ⟶ c.pt,
      Reaches b full ∧ Point u (M.res r.hom) ι c b S.sounds := by
  have fg' i : Module.Finite ℤ_[p] (((M.res r.hom).ambient ι).homology i) :=
    have := (M.res r.hom).ambientRes_quasiIso _ hi
    Module.Finite.equiv (asIso (homologyMap ((M.res r.hom).ambientRes ι) i)).toLinearEquiv.symm
  obtain ⟨b,hb,hpoint⟩ := Fold.node u hi fg' conv S.precision
    (fun i => (S.a i.unop).reaches_hear _ (h i.unop))
  refine ⟨b,hb,?_⟩
  apply Point.apply_functor
  · exact hpoint
  · exact S.map_precision

end Spin

/-- Integral Laurent comparison. For local-only coefficients take
the standard dial `Dial.std` and T the local Galois group itself. -/
theorem laurent (live : ∀ i, e i ∈ C.model.axes)
    (v : Place ℚ) {r : Dial v.loc T} [Module.IsTorsionFree ℤ_[p] M]
    (u : Spread p D.W) (S : Spin D e (ratLaur v) r M Y) {c : Cone Y} (conv : Converges c) :
    ∃ b : (u.U.mapHomologicalComplex _).obj ((M.res r.hom).ambient v.loc) ⟶ c.pt,
      Reaches b (Concert.Away p v) ∧ Point u (M.res r.hom) v.loc c b S.sounds :=
  S.compare ((Ref.canon ℚ).loc_injective v) u conv ((M.res r.hom).fg_H_local)
    (fun i => Concert.local_play D e live v r (reduced M i)
      (Concert.primary _ i ModPow.nsmul_eq_zero))


variable {q : Nat.Primes}
open Filter Spiral

variable (D e)

lemma disc_play (live : ∀ i, e i ∈ C.model.axes)
    (hne : q ≠ p) (r : Dial (discι q) T) (N : FRep T) (h : Admissible {p} N.obj) :
    QuasiIso (play D e ((ratDisc q).station r N)) := by
  refine ⟨fun i => axis_tail (limit.isLimit _) _ i
    ((eventually_ge_atTop (max 10 (i+3).toNat)).mono (fun m hm => ?_))⟩
  rw [max_le_iff] at hm
  erw [play_π]
  exact P3.Absolute.disc D
    ⟨block_subset e live m, by rw [card_block]; omega, by rw [card_block]; omega⟩
    hne r N h

variable {D e} [Module.IsTorsionFree ℤ_[p] M]

theorem disc (live : ∀ i, e i ∈ C.model.axes)
    (hne : q ≠ p) {r : Dial (discι q) T}
    (u : Spread p D.W) (S : Spin D e (ratDisc q) r M Y) {c : Cone Y} (conv : Converges c) :
    ∃ b : (u.U.mapHomologicalComplex _).obj ((M.res r.hom).ambient (discι q)) ⟶ c.pt,
      Reaches b True ∧ Point u (M.res r.hom) (discι q) c b S.sounds :=
  S.compare (discEmb_injective ..) u conv ((M.res r.hom).fg_H_disc)
    (fun i => .of_quasi (disc_play D e live hne r (reduced M i)
      (Concert.primary _ i ModPow.nsmul_eq_zero)))

theorem disc_amp (live : ∀ i, e i ∈ C.model.axes)
    (hne : q ≠ p) {r : Dial (discι q) T}
    (S : Spin D e (ratDisc q) r M Y) {c : Cone Y} (conv : Converges c)
    (i : ℤ) :
    Nonempty ((amp p D.W).obj ((M.res r.hom).H i) ≅ c.pt.homology i) := by
  obtain ⟨u⟩ := spread D p
  obtain ⟨b,hb,-⟩ := disc live hne u S conv
  let M' := M.res r.hom
  have := M'.ambientRes_quasiIso (discι q) (discEmb_injective ..)
  exact read_zig u (M'.ambientRes (discι q)) b i (M'.fg_H_disc i)
    inferInstance (hb.at' i (.inr trivial))

end Solo
end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
