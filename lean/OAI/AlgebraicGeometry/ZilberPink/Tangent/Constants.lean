module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.BaseChange

/-!
Joining a finite constant extension.
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
  {x y z : R →+* ℂ} {u v : S →+* ℂ}

def rat_pt := algebraMap ℚ ℂ
def tide : Route x y → Route rat_pt rat_pt :=
  send (algebraMap ℚ R) (Subsingleton.elim ..) (Subsingleton.elim ..)

lemma tide_send (f : S →+* R) (i : x.comp f = u) (j : y.comp f = v)
    (p : Route x y) :
    tide (send _ i j p) = tide p := by
  unfold tide; rw [send_send]; exact send_congr (Subsingleton.elim ..) ..

lemma tide_trans (p : Route x y) (q : Route y z) :
    tide (p.trans q) = (tide p).trans (tide q) := send_trans ..

lemma tide_sail (p : Path x y) : tide (sail p) = .refl _ := by
  unfold tide
  rw [send_sail _ _ _ _ (Path.refl _) (fun _ => Subsingleton.elim ..),sail_refl]

def ocean (σ : ℂ →+* ℂ) : Route rat_pt rat_pt := via σ (Subsingleton.elim ..)

lemma ocean_id : ocean (.id _) = .refl _ := via_id _

variable {K : Type} [Field K] [CharZero K] {c d : K →+* ℂ}

lemma lid_etale [FiniteDimensional ℚ K] : Algebra.Etale ℚ K := by
  have := Algebra.FormallyEtale.of_isSeparable ℚ K
  have := Algebra.FinitePresentation.of_finiteType (R := ℚ) (A := K) |>.mp inferInstance
  exact .mk

lemma tide_field [FiniteDimensional ℚ K] (p : Route c d)
    {σ : ℂ →+* ℂ} (h : tide p = ocean σ) :
    σ.comp c = d := by
  have : Algebra.Etale ℚ K := lid_etale
  let a : Sol rat_pt K := ⟨c, RingHom.congr_fun (Subsingleton.elim (c.comp _) rat_pt)⟩
  let b : Sol c K := ⟨c,fun _ => rfl⟩
  have eq : (EtalePathAction.sol (tide p) a).toRingHom = d := by
    refine (EtalePathAction.natural _ _ _ (.id _) rfl p a b rfl).trans (EtalePathAction.self p b)
  rw [h] at eq
  exact (EtalePathAction.sol_field _ a).symm.trans eq

open scoped TensorProduct
variable (R K) in
abbrev Pool := R ⊗[ℚ] K

namespace Pool

abbrev left : R →+* Pool R K := algebraMap _ _
abbrev right : K →+* Pool R K := Algebra.TensorProduct.includeRight.toRingHom

omit [Algebra ℚ S] in lemma ext {f g : Pool R K →+* S} (l : f.comp left = g.comp left)
    (r : f.comp right = g.comp right) : f = g :=
  Algebra.TensorProduct.ringHom_ext l r

def both (f : R →+* S) (g : K →+* S) : Pool R K →+* S :=
  (Algebra.TensorProduct.lift (R := ℚ) (S := ℚ)
    ⟨f,RingHom.congr_fun (Subsingleton.elim (f.comp _) _)⟩
    ⟨g,RingHom.congr_fun (Subsingleton.elim (g.comp _) _)⟩
    (fun _ _ => Commute.all ..)).toRingHom

lemma pure (f : R →+* S) (g : K →+* S) (a b) :
    both f g (a ⊗ₜ b) = f a * g b := by simp [both]

lemma L (f : R →+* S) (g : K →+* S) : (both f g).comp left = f :=
  RingHom.ext fun _ => (pure ..).trans (by simp)

lemma Kside (f : R →+* S) (g : K →+* S) : (both f g).comp right = g :=
  RingHom.ext fun _ => (pure ..).trans (by simp)

abbrev map (f : S →+* R) : Pool S K →+* Pool R K := both (left.comp f) right

open RingHom
lemma point_map (f : S →+* R) (i : x.comp f = u) (c : K →+* ℂ) :
    (both x c).comp (map f) = both u c :=
  ext (by rw [comp_assoc,L,← comp_assoc,L,L,i]) (by rw [comp_assoc,Kside,Kside,Kside])

def stroll (p : Path x y) (c : K →+* ℂ) : Path (both x c) (both y c) :=
  p.map (f := fun x => both x c) (by
    apply continuous_points.mpr
    intro b
    induction b using TensorProduct.inductionOn with
    | tmul a d =>
      simp only [pure]
      exact (continuous_points.mp continuous_id a).mul continuous_const
    | add _ _ i j => simp only [map_add]; exact i.add j)

abbrev drain : Route (both x c) (both y d) → Route x y := send left (L ..) (L ..)

lemma drain_stroll (p : Path x y) (c : K →+* ℂ) :
    drain (sail (stroll p c)) = sail p := send_sail _ (L ..) (L ..) _ _ (fun _ => L ..)

lemma drain_trans {g : K →+* ℂ}
    (p : Route (both x c) (both y d)) (q : Route (both y d) (both z g)) :
    drain (p.trans q) = (drain p).trans (drain q) := send_trans ..

abbrev roll (f : S →+* R) (i : x.comp f = u) (j : y.comp f = v) :
    Route (both x c) (both y d) → Route (both u c) (both v d) :=
  send (map f) (point_map f i _) (point_map f j _)

lemma drain_roll (f : S →+* R) (i : x.comp f = u) (j : y.comp f = v)
    (p : Route (both x c) (both y d)) :
    drain (roll f i j p) = send f i j (drain p) := by
  unfold drain roll
  rw [send_send,send_send]
  exact send_congr (L ..) ..

variable [FiniteDimensional ℚ K] [IsNoetherianRing R]

lemma injective : Function.Injective (drain (x := x) (y := y) (c := c) (d := d)) :=
  have := lid_etale (K := K)
  injective_send ..

lemma slice (p : Route x y) {σ : ℂ →+* ℂ}
    (h : tide p = ocean σ) (eq : σ.comp c = d) :
    ∃ q : Route (both x c) (both y d), drain q = p := by
  have := lid_etale (K := K)
  obtain ⟨b,j,q,hq⟩ := lift_send (L x c) p
  have ht : tide q = ocean σ := by rw [← h,← hq,tide_send]
  have r := tide_field (send right (Kside ..) rfl q) ((tide_send ..).trans ht)
  have e : b = both y d := ext (j.trans (L ..).symm) (r.symm.trans (eq.trans (Kside ..).symm))
  subst b
  exact ⟨q,hq⟩

end Pool

end OAI.AlgebraicGeometry.ZilberPink.Tangent
