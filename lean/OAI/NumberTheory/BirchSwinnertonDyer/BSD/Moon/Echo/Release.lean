module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Broadcast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Chamber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Retune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinH
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Permutation

/-!
# Finishing the trace formula

The exact functor trick (Echo.Chamber) and finite-level algebra
have brought us to regular local systems with right translations.
We use twisting (Echo.Retune) and the scalar trace formula on curves.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo

open Box CategoryTheory Modular.Auto

variable {k : Type} [Field k] [Finite k] {p : Nat.Primes}
  {X Y : Land} {h : X ⟶ affine Unit (spec k)}

private theorem curve (v : (spec k).Inv p) {f : Y ⟶ X}
    (et : Et f) (fin : FinMap f) (o : Op h) :
    TraceFormula p (f ≫ h ≫ lane k) (𝟙 (U p Y)) := by
  exact traceFormula_curve v et fin o

private theorem push_bridge {f : Y ⟶ X} (fin : FinMap f) (v : X.Inv p)
    (A : Box Y) (a : Primary p A) :
    ∃ u : K! f A ⟶ push f A, Deg 0 u ∧ IsIso u := by
  have c := cart_revPush fin.thin A
  have r := cartR f A
  have := c.isIso_lift r
  exact ⟨_, ((K_proper v fin.proper).deg a).comp (c.deg_lift₀ r.deg), inferInstance⟩

private theorem cover_case (v : (spec k).Inv p) (o : Op h)
    (n : IsEmpty (Sections (h ≫ lane k)))
    {f : Y ⟶ X} (fin : FinMap f) (et : Et f) :
    Adic p (push f (U p Y)) ∧
    chi p (km (h ≫ lane k) (𝟙 (push f (U p Y)))) = 0 := by
  have : IsEmpty (Sections (f ≫ h ≫ lane k)) :=
    ⟨fun s => n.false (Samples.map _ _ _ s)⟩
  have r := no_samples.mp (curve v et fin o)
  have c := lane.chart.pre_et o.et o.sepMap
  have a := adic_U p Y
  rw [chi_comp v c.compact (c.pre_et et fin.proper.sepMap).compact a.primary, km_id] at r

  have w := v.pull (h ≫ lane k)
  obtain ⟨u,d,_⟩ := push_bridge fin w _ a.primary
  exact ⟨(adic_iso u).mp (a.K w fin.proper.compact),
    (chi_switch₀ d ((Category.comp_id _).trans (Category.id_comp _).symm)).symm.trans r⟩

private theorem pulse_cancel (v : (spec k).Inv p) {f : X ⟶ spec k} (c : Compact f)
    {A B : Box X} (a : Adic p A) (b : Adic p B)
    {r : A ⟶ A} {s : B ⟶ B}
    {d : Beat k} {w : Pin k} (g : d.Tempo p w)
    (t : Tune (tensorHom p r (pb f g.pulse)) (tensorHom p s (pb f g.pulse))) :
    chi p (km f r) = chi p (km f s) := by
  obtain ⟨_,e,_,h⟩ := t
  rw [← mul_left_inj' g.audible, ← mult v c a g.V.adic, ← mult v c b g.V.adic]
  exact chi_switch₀ e h.symm

section
variable {R K : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [IsIntegrallyClosed R] [Field K] [Countable K] [Algebra R K] [IsFractionRing R K]
local notation "η" => germPt R K

variable {j : spec R ⟶ affine Unit (spec k)}

private theorem regular (v : (spec k).Inv p) (o : Op j)
    (n : IsEmpty (Sections (j ≫ lane k)))
    (w : Pin K) (q : Radio (Inertial R (K := K))) (g : q.H)
    (A : Reed w (q.reg p)) (u : A.v.Raw A.v)
    (h : A.Chimes A u (q.rt p g)) :
    chi p (km (j ≫ lane k) (dcl u)) = 0 := by
  obtain ⟨b,d,rfl⟩ := Beat.hitting k g
  let f := j ≫ lane k
  obtain ⟨t⟩ := b.tempo p (Pin.onPt (f (η w.pt)))
  obtain ⟨ν,c,hν,gal⟩ := t.character f w
  obtain ⟨Y,m,⟨l⟩⟩ := normal_cover R (mixed q.r ν d) (mixed_lc q.lc c d)
    (fun σ i => mixed_fix d (q.inertia i) (hν σ i))

  obtain ⟨e,eq⟩ := l.permutation w (PMod p)
  have lives : (push m (U p Y)).Lives := (lives_constant Y (PMod p)).push l.et l.fin
  obtain ⟨a,z⟩ := cover_case v o n l.fin l.et
  have s := (rawSingle_U p Y).push m

  refine (pulse_cancel v (f := f) (lane.chart.pre_et o.et o.sepMap).compact
    A.v.adic a t ?_).trans z
  rw [Beat.Tempo.pulse, pb_dcl _ t.closed_move.cyc]
  exact tune_mixed A.v.single A.v.lives A.v.primary
    (t.V.single.pull f) (t.V.lives.pull f) (t.divisible.pull f)
    s lives (s.zeroD.primary_iff.mp a.primary)
    q.r ν d b.tick w A.c t.c e
    (fun σ x => congrFun (A.gal σ x)) gal
    (fun σ x i => by simpa [U] using! eq σ x ((mixed q.r ν d σ)⁻¹ i))
    (fun x => congrFun (h x)) t.step

variable [IsDomain R]

open AlgebraicGeometry in
private theorem muted (v : (spec k).Inv p) (o : Op j)
    (n : IsEmpty (Sections (j ≫ lane k))) :
    Muted p (j ≫ lane k) := by
  have : Nonempty (spec R).scm := inferInstanceAs (Nonempty (Spec (.of R)))
  obtain ⟨e,he⟩ := chamber v o (inferInstanceAs (IsAffine (Spec (.of R)))) n
  have : Countable (FractionRing R) := (IsLocalization.mk'_surjective (nonZeroDivisors R)).countable
  let w := Pin.std (FractionRing R)
  exact fun A t => (he A t).symm.trans (e.silent w
    (fun q g B u h => (he B.v u).trans (regular v o n w q g B u h)) A t)

end

variable {A : Box X} {t : A ⟶ A}

public theorem formula {f : X ⟶ spec k} (v : (spec k).Inv p) (hf : Compact f)
    (a : Adic p A) (d : Deg 0 t) : TraceFormula p f t :=
  reduction v (fun o => muted v o) hf a d

public theorem samples {f : X ⟶ Y} (v : Y.Inv p) (hf : Compact f)
    (a : Adic p A) (d : Deg 0 t) (j : spec k ⟶ Y) :
    chi p (pb j (km f t)) = ∑ᶠ s : Samples f j, chi p (pb s.1 t) :=
  fiber v hf a.primary j (fun sq =>
    formula (v.pull j) (hf.bc sq) (a.pull _) (d.pb _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
