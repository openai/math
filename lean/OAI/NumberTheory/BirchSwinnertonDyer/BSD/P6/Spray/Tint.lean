module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.FiniteType.AdicFit

/-!
# Ultralimits in integral Betti

We must pass finite-level identities simultaneously through many
auxiliary choices that may not be compatible themselves. Throughout we
use a fixed nonprincipal ultrafilter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open Filter Sing Ultrafilter

variable {S T : Dia TopCat.{0}} {p : ℕ} [Fact p.Prime]

abbrev tintMap (p : ℕ) {n j : ℕ} (h : n ≤ j) :=
  ZMod.castHom (pow_dvd_pow p h) (ZMod (p^n))

lemma tintHigh (n : ℕ) : ∀ᶠ j in hyperfilter ℕ, n ≤ j :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop n)

/-- The finite-level classes give, in the ultralimit,
the integral p-adic class x. -/
def Tint (S : Dia TopCat.{0}) (p : ℕ) [Fact p.Prime]
    (x : S.B ℤ_[p]) (y : ∀ j : ℕ, S.B (ZMod (p^j))) : Prop :=
  ∀ n : ℕ, ∀ᶠ j in hyperfilter ℕ, ∃ h : n ≤ j,
    S.red p n x = S.extB (tintMap p h) (y j)

lemma exists_tint_of (hs : S.FiniteType)
    (hf : ∀ n : ℕ, Finite (S.B (ZMod (p^n))))
    (y : ∀ j : ℕ, S.B (ZMod (p^j))) : ∃ x, Tint S p x y := by
  have hn (n : ℕ) : ∃ z : S.B (ZMod (p^n)), ∀ᶠ j in hyperfilter ℕ, ∃ h : n ≤ j,
      z = S.extB (tintMap p h) (y j) := by
    rw [← Ultrafilter.eventually_exists_iff]
    filter_upwards [tintHigh n] with j h
    exact ⟨_,h,rfl⟩
  choose z hz using hn
  have hstep (n) : S.step p n (z (n+1)) = z n := by
    obtain ⟨j,⟨h,e⟩,h',e'⟩ := ((hz (n+1)).and (hz n)).exists
    rw [e,e',Dia.step,Dia.extB_extB]
    exact congrArg (fun f => S.extB f (y j)) (Subsingleton.elim ..)
  obtain ⟨x,hx⟩ := (hs.adic p).red_lift z hstep
  exact ⟨x,fun n => by rw [hx]; exact hz n⟩

namespace Tint

variable {x x' : S.B ℤ_[p]} {y y' : ∀ j : ℕ, S.B (ZMod (p^j))}

lemma congr (hx : Tint S p x y) (e : ∀ j, y j = y' j) : Tint S p x y' :=
  (funext e : y = y') ▸ hx

lemma unique (hx : Tint S p x y) (hs : S.FiniteType) (hx' : Tint S p x' y')
    (e : ∀ j, y j = y' j) : x = x' := by
  refine (hs.adic p).red_ext _ _ fun n => ?_
  obtain ⟨j,⟨_,h⟩,_,h'⟩ := ((hx n).and (hx' n)).exists
  rw [h,h',e]

lemma deg (hx : Tint S p x y) (hs : S.FiniteType) {d : ℤ}
    (hy : ∀ j, (S.B _).Deg d (y j)) : (S.B _).Deg d x := by
  change (S.B _).part d x = x
  refine (hs.adic p).red_ext _ _ fun n => ?_
  obtain ⟨j,h,e⟩ := (hx n).exists
  have k := (S.red p n).part_apply d x
  rw [sub_zero] at k
  rw [← k,e]
  exact (S.extB _).deg₀ (hy j)

lemma zsmul (hx : Tint S p x y) (c : ℤ) :
    Tint S p (c • x) (fun j => c • y j) := by
  intro n
  filter_upwards [hx n] with j hj
  obtain ⟨h,e⟩ := hj
  exact ⟨h, by rw [map_zsmul,map_zsmul,e]⟩

lemma sub (hx : Tint S p x y) (hx' : Tint S p x' y') :
    Tint S p (x-x') (fun j => y j-y' j) := by
  intro n
  filter_upwards [hx n,hx' n] with j hj hj'
  obtain ⟨h,e⟩ := hj
  obtain ⟨_,e'⟩ := hj'
  exact ⟨h, by rw [map_sub,map_sub,e,e']⟩

lemma smul (hx : Tint S p x y) (c : ℤ_[p]) :
    Tint S p (c • x) (fun j => PadicInt.toZModPow j c • y j) := by
  intro n
  filter_upwards [hx n] with j hj
  obtain ⟨h,e⟩ := hj
  refine ⟨h,?_⟩
  have hc : tintMap p h (PadicInt.toZModPow j c) = PadicInt.toZModPow n c :=
    DFunLike.congr_fun (GalTag.probes ((tintMap p h).comp (PadicInt.toZModPow j)) _) c
  unfold Dia.red at *
  rw [Dia.extB_smul,Dia.extB_smul,e,hc]

lemma map (hx : Tint S p x y)
    (f : ∀ (R : Type) [CommRing R] [GalTag R], S.B R → T.B R)
    (hf : ∀ {R R' : Type} [CommRing R] [CommRing R'] [GalTag R] [GalTag R']
      (u : R →+* R') z, T.extB u (f R z) = f R' (S.extB u z)) :
    Tint T p (f _ x) (fun j => f _ (y j)) := by
  intro n
  filter_upwards [hx n] with j hj
  obtain ⟨h,e⟩ := hj
  unfold Dia.red at *
  exact ⟨h,by rw [hf,hf,e]⟩

lemma pull (hx : Tint S p x y) {d : ℤ} (f : T.Hom S d) :
    Tint T p (f.B _ x) (fun j => f.B _ (y j)) :=
  hx.map (fun R _ _ => f.B R) (fun u z => Dia.extB_B f u z)

/-- Functions read exactly on reduction provided the reductions on the
finite side lie in a fixed finite set. -/
lemma reduce_functions {I : Type*} {x : I → S.B ℤ_[p]}
    {y : ∀ j : ℕ, I → S.B (ZMod (p^j))}
    (hx : ∀ i, Tint S p (x i) (fun j => y j i)) (n : ℕ)
    {W : Set (I → S.B (ZMod (p^n)))} (hw : W.Finite)
    (hy : ∀ j (h : n ≤ j), (fun i => S.extB (tintMap p h) (y j i)) ∈ W) :
    (fun i => S.red p n (x i)) ∈ W := by
  have he : ∃ w ∈ W, ∀ᶠ j in hyperfilter ℕ, ∃ h : n ≤ j,
      (fun i => S.extB (tintMap p h) (y j i)) = w := by
    rw [← Ultrafilter.eventually_exists_mem_iff hw]
    filter_upwards [tintHigh n] with j h
    exact ⟨_,hy j h,h,rfl⟩
  obtain ⟨w,hw,he⟩ := he
  have : (fun i => S.red p n (x i)) = w := by
    funext i
    obtain ⟨j,⟨_,e⟩,_,e'⟩ := ((hx i n).and he).exists
    exact e.trans (congrFun e' i)
  rw [this]
  exact hw

end Tint

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
