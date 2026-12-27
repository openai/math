module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Disc

/-!
# Rational disc seat and routes

The disc uses ambient group unramified at the single prime,
with the chosen local Frobenius. At global coefficients our
disc station uses a matched dial via the global quotient, and
similarly at arbitrary coefficients the matching Laurent station
uses a composite dial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open CategoryTheory Common

abbrev discι (p : Nat.Primes) := discEmb (Ref.canon ℚ) (ratPlace p)
abbrev discProj (p : Nat.Primes) := GalRam.proj ℚ (discSet p)
abbrev discDeg (p : Nat.Primes) := localDegreeMap (ratPlace p).Completion

abbrev ratDisc (p : Nat.Primes) : Seat (.disc p) (discι p) :=
  Seat.total _ _ (discProj p)
    (by
      rw [Node.ker, discProj, GalRam.proj_ker])
    (by
      rintro _ ⟨g, rfl⟩
      exact ⟨discDeg p g, discEmb_degree (Ref.canon ℚ) (ratPlace p) g⟩)

lemma ratDisc_tags (p F x) : (ratDisc p).Tags F x (discProj p ∘ x) :=
  Seat.tags_total ..

namespace rational
variable {p : Nat.Primes}

section Infl

abbrev discInflChange (p) : (ratDisc p).Change (ratLaur (.finite (ratPlace p))) where
  le := .incl p
  φ := discDeg p
  ψ := ⟨discProj p, (discProj p).continuous⟩
  comm g h := by
    change discProj p _ = _ * discEmb _ _ (localDegreeMap _ _)
    rw [discEmb_degree]
    exact map_mul (discProj p) g _
  tags k := k.change₀ (Node.incl p) (discProj p) le_rfl
    (by simp) (fun _ => rfl)

variable {T : Type} [Group T] [TopologicalSpace T]
    (r : Dial (discι p) T) (M : FRep T)

abbrev discInflDial : Dial (Place.finite (ratPlace p)).loc T where
  hom := r.hom.comp (discDeg p)
  ptr := r.ptr.comp (discInflChange p).ψ
  one := by
    change r.ptr (discProj p 1) = 1
    rw [map_one, r.one]
  mul g h := by
    rw [ContinuousMap.comp_apply, (discInflChange p).comm, r.mul]; rfl

abbrev discInfl :
    Route ((ratDisc p).station r M)
      ((ratLaur (.finite (ratPlace p))).station (discInflDial r) M) :=
  ⟨discInflChange p, 𝟙 (M.obj.res (discInflDial r).hom)⟩

lemma discInfl_ab : (discInfl r M).ab = 𝟙 M.ab := rfl

lemma discInfl_matched : (discInfl r M).Matched := by
  intro g; rw [discInfl_ab, Category.id_comp, Category.comp_id]; rfl

end Infl

variable {S : Finset Nat.Primes} (h : p ∉ S)

abbrev discToGlob := GalRam.transition ℚ (Node.primesOutside h)

abbrev unramChange : (ratGlob S).Change (ratDisc p) where
  le := .toDisc h
  φ := GalRam.unramLoc S (Ref.canon ℚ) (ratPlace p)
  ψ := ⟨discToGlob h, (discToGlob h).continuous⟩
  comm _ _ := map_mul (discToGlob h) _ _
  tags k := k.change₀ (Node.toDisc h) (discToGlob h) le_rfl trivial (fun _ => rfl)

abbrev discDial := Dial.via (discι p) (discToGlob h)

variable (M : FRep (GalS ℚ S))

/-- Matched disc station. -/
abbrev I := (ratDisc p).station (discDial h) M

abbrev unramRoute : Route ((rational S).M M) (I h M) :=
  ⟨unramChange h, 𝟙 (M.obj.unram (Ref.canon ℚ) (ratPlace p))⟩

abbrev unramInfl : Route (I h M) ((rational S).L M (.finite (ratPlace p))) :=
  ⟨discInflChange p, M.obj.unramHom (Ref.canon ℚ) (ratPlace p) h⟩

lemma unramRoute_ab : (unramRoute h M).ab = 𝟙 M.ab := rfl
lemma unramInfl_ab : (unramInfl h M).ab = 𝟙 M.ab := rfl

lemma unramRoute_matched : (unramRoute h M).Matched := by
  intro g; rw [unramRoute_ab, Category.id_comp, Category.comp_id]; rfl

lemma unramInfl_matched : (unramInfl h M).Matched := by
  intro g; rw [unramInfl_ab, Category.id_comp, Category.comp_id]; rfl

lemma unram_trans :
    (unramRoute h M).trans (unramInfl h M)
      = (rational S).locRoute M (.finite (ratPlace p)) := by
  apply Route.ext
  · apply Seat.Change.ext
    · exact DFunLike.ext _ _ (fun g =>
        GalRam.unramLoc_degree (s := S) (Ref.canon ℚ) (ratPlace p) h g)
    · rfl
  · exact (Route.trans_ab _ _).trans
      ((congrArg₂ (fun x y : M.ab ⟶ M.ab => x ≫ y) (unramRoute_ab h M)
        (unramInfl_ab h M)).trans
          ((Category.id_comp _).trans ((rational S).locRoute_ab M _).symm))

end rational

section
variable {n : Node} {H Q T : Type}
  [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  [Group T] [TopologicalSpace T] {ι : H →ₜ* Q}
  (s : Seat n ι) (r : Dial ι T) (M : FRep T)
  {F : Finset ℝ} {i j : ℝ} {x : Paint}

lemma Seat.station_turn {g : ℝ → Q}
    (hi : i ∈ F) (hj : j ∈ F) (t : s.Tags F x g) :
    (Route.refl (s.station r M)).turn F i j x =
    M.spin (r.ptr (g j) * (r.ptr (g i))⁻¹) := by
  rw [Route.turn_tags _ hi hj t, Route.refl_ab, Category.id_comp, FRep.spin_mul]
  rfl

end

namespace rational

variable {S : Finset Nat.Primes} {p : Nat.Primes} (h : p ∉ S)
    (M : FRep (GalS ℚ S)) {F : Finset ℝ} {i j : ℝ}

lemma glob_turn (hi : i ∈ F) (hj : j ∈ F) (x) :
    (Route.refl ((rational S).M M)).turn F i j x =
    M.spin (GalS.proj ℚ S (x j * (x i)⁻¹)) := by
  rw [map_mul, map_inv]
  exact Seat.station_turn (ratGlob S) (Atlas.globDial ℚ S) M hi hj (ratGlob_tags ..)

lemma laur_turn (v) (hi : i ∈ F) (hj : j ∈ F) (x) :
    (Route.refl ((rational S).L M v)).turn F i j x =
    M.spin (GalS.proj ℚ S (x j * (x i)⁻¹)) := by
  rw [map_mul, map_inv]
  exact Seat.station_turn (ratLaur v) ((rational S).locDial v) M hi hj (ratLaur_tags ..)

lemma disc_turn (hi : i ∈ F) (hj : j ∈ F) (x) :
    (Route.refl (I h M)).turn F i j x =
    M.spin (GalS.proj ℚ S (x j * (x i)⁻¹)) := by
  rw [map_mul, map_inv]
  exact Seat.station_turn (ratDisc p) (discDial h) M hi hj (ratDisc_tags ..)

end rational
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
