module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Rows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# Elliptic marking hypotheses on the tuple algebra

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

variable {B : Type} [CommRing B]

/-- Geometric-point separation by elliptic markings on a tower's top level.
We need **no existence** theorem saying all marking data arise this way.

`B` represents noncusp Tate-normal parameters, `T` its coordinate.
The q-level markings are labeled on rows. The tame markings (at level
`n` away from q) can use arbitrary labels. -/
structure Tower (q : Nat.Primes) (E : GS B) (T : B) (F : Type)
    [CommRing F] [Algebra ℂ F] where
  dim : E.AbDim 1
  single : ∀ {K : Type} [Field K] (u v : B →+* K), u T = v T → u = v
  b : B →+* F
  n : ℕ
  pos : 0 < n
  away : ¬ q.val ∣ n
  labels : Type
  tame : labels → (E.tors n).pt b
  marking : Row q →+ (E.tors q).pt b
  injective : ∀ {K : Type} [Field K] {v : B →+* K}
    (φ : F →+* K) (hφ : φ.comp b = v),
    Function.Injective (fun r => (E.tors q).map φ hφ (marking r))
  separates : ∀ {K : Type} [Field K] [IsAlgClosed K] {v : B →+* K}
    (φ ψ : F →+* K) (hφ : φ.comp b = v) (hψ : ψ.comp b = v),
    Agrees φ ψ →
    (∀ i, (E.tors n).map φ hφ (tame i) = (E.tors n).map ψ hψ (tame i)) →
    (∀ r, (E.tors q).map φ hφ (marking r) = (E.tors q).map ψ hψ (marking r)) →
    φ = ψ

namespace Tower

variable {q : Nat.Primes} {E : GS B} {T : B}
    {F : Type} [CommRing F] [Algebra ℂ F] (t : Tower q E T F)

abbrev coord : F := t.b T

/-- Covariance of both markings under an operation (Galois or deck). -/
structure Operator (σ : F →+* F) (h : HQ q) : Prop where
  compat : σ.comp t.b = t.b
  fix_tame : ∀ i, (E.tors t.n).map σ compat (t.tame i) = t.tame i
  move : ∀ r, (E.tors q).map σ compat (t.marking r) = t.marking (back h r)

/-- Only need covariance of tame markings (away-center deck). -/
structure Scaling (σ : F →+* F) (z : ℤ) : Prop where
  compat : σ.comp t.b = t.b
  scale : ∀ i, (E.tors t.n).map σ compat (t.tame i) = z • t.tame i

lemma operator_id : t.Operator (.id F) 1 where
  compat := rfl
  fix_tame _ := GS.map_id _ _
  move r := by rw [GS.map_id,back_one]

section Ops

variable {t} {σ τ : F →+* F} {h g : HQ q} {z w : ℤ}

lemma Operator.scaling (hσ : t.Operator σ h) : t.Scaling σ 1 :=
  ⟨hσ.compat,fun i => (hσ.fix_tame i).trans (one_smul _ _).symm⟩

lemma Operator.comp (hσ : t.Operator σ h) (hτ : t.Operator τ g) :
    t.Operator (σ.comp τ) (h*g) where
  compat := ringHom_triangle hτ.compat hσ.compat
  fix_tame i := by
    rw [← GS.map_map _ _ hτ.compat _ hσ.compat, hτ.fix_tame,hσ.fix_tame]
  move r := by
    rw [← GS.map_map _ _ hτ.compat _ hσ.compat, hτ.move,hσ.move,back_mul]

lemma Scaling.comp (hσ : t.Scaling σ z) (hτ : t.Scaling τ w) :
    t.Scaling (σ.comp τ) (z*w) where
  compat := ringHom_triangle hτ.compat hσ.compat
  scale i := by
    rw [← GS.map_map _ _ hτ.compat _ hσ.compat, hτ.scale,map_zsmul,hσ.scale,mul_comm,mul_smul]

end Ops

section Tags

variable {K K' : Type} [Field K] [Field K']
variable {φ ψ : F →+* K} {v : B →+* K} {w : B →+* K'}

@[expose] def nt (hp : φ.comp t.b = v) (i : t.labels) : (E.tors t.n).pt v :=
  (E.tors t.n).map φ hp (t.tame i)

@[expose] def qt (hp : φ.comp t.b = v) : Row q →+ (E.tors q).pt v :=
  ((E.tors q).map φ hp).comp t.marking

lemma qt_injective (hp : φ.comp t.b = v) : Function.Injective (t.qt hp) := t.injective φ hp

lemma equal_iff [IsAlgClosed K] (hp : φ.comp t.b = v) (hq : ψ.comp t.b = v)
    (hc : Agrees φ ψ) :
    φ = ψ ↔ (∀ i, t.nt hp i = t.nt hq i) ∧ (∀ r, t.qt hp r = t.qt hq r) :=
  ⟨by rintro rfl; exact ⟨fun _ => rfl,fun _ => rfl⟩,
   fun h => t.separates φ ψ hp hq hc h.1 h.2⟩

lemma nt_map (hp : φ.comp t.b = v) (j : K →+* K') (hj : j.comp v = w) (i) :
    (E.tors t.n).map j hj (t.nt hp i) = t.nt (ringHom_triangle hp hj) i :=
  GS.map_map ..

lemma qt_map (hp : φ.comp t.b = v) (j : K →+* K') (hj : j.comp v = w) (r) :
    (E.tors q).map j hj (t.qt hp r) = t.qt (ringHom_triangle hp hj) r :=
  GS.map_map ..

variable {t} {σ : F →+* F} {z : ℤ} {h : HQ q}

lemma Scaling.nt (hσ : t.Scaling σ z) (hp : φ.comp t.b = v) (i) :
    t.nt (ringHom_triangle hσ.compat hp) i = z • t.nt hp i := by
  rw [Tower.nt,Tower.nt,← GS.map_map _ _ hσ.compat _ hp,hσ.scale,map_zsmul]

lemma Operator.nt (hσ : t.Operator σ h) (hp : φ.comp t.b = v) (i) :
    t.nt (ringHom_triangle hσ.compat hp) i = t.nt hp i :=
  (hσ.scaling.nt hp i).trans (one_smul _ _)

lemma Operator.qt (hσ : t.Operator σ h) (hp : φ.comp t.b = v) (r) :
    t.qt (ringHom_triangle hσ.compat hp) r = t.qt hp (back h r) := by
  simp only [Tower.qt,AddMonoidHom.comp_apply]
  rw [← GS.map_map _ _ hσ.compat _ hp,hσ.move]

end Tags

variable {K : Type} [Field K] [IsAlgClosed K]
variable {φ ψ : F →+* K} {v : B →+* K}

lemma qt_bijective (hp : φ.comp t.b = v) : Function.Bijective (t.qt hp) := by
  let i := φ.comp (algebraMap ℂ F)
  have : NeZero ((q:ℕ) : K) := ⟨by simpa using i.injective.ne (show ((q:ℕ):ℂ) ≠ 0 by
    exact_mod_cast q.2.ne_zero)⟩
  have hd := t.dim.bc v
  have := hd.isAV
  have hc : Nat.card ((E.tors q).pt v) = q.val ^ 2 :=
    ((E.bc v).card_ntors (.id K) q).trans (by rw [hd.dim,mul_one])
  have : Finite ((E.tors q).pt v) := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ q.2.ne_zero)
  exact (t.qt_injective hp).bijective_of_nat_card_le (by rw [hc,row_card])

lemma qt_change (hp : φ.comp t.b = v) (hq : ψ.comp t.b = v) :
    ∃ h : HQ q, ∀ r, t.qt hp (back h r) = t.qt hq r := by
  let f := AddEquiv.ofBijective _ (t.qt_bijective hp)
  let g := AddEquiv.ofBijective _ (t.qt_bijective hq)
  obtain ⟨h,hh⟩ := exists_back (g.trans f.symm)
  exact ⟨h, fun r => by rw [hh]; exact f.apply_symm_apply (g r)⟩

variable {L : Type} [CommRing L] [Algebra ℂ L]

/-- Interface for an intermediate level described by a deck subgroup. -/
structure Below (D : HQ q → Prop) (i : L →ₐ[ℂ] F) (u : L) : Prop where
  coord : i u = t.coord
  quotient : ∃ d, Beneath d D i ∧ ∀ h, t.Operator (d h).toAlgHom.toRingHom h

namespace Below

variable {t} {D : HQ q → Prop} {i : L →ₐ[ℂ] F} {u : L}

lemma lift (s : t.Below D i u) (f : L →+* K) :
    ∃ g : F →+* K, g.comp i.toRingHom = f :=
  s.quotient.choose_spec.1.lift f

private lemma iff (s : t.Below D i u)
    (hp : φ.comp t.b = v) (hq : ψ.comp t.b = v) (hc : Agrees φ ψ) :
    φ.comp i.toRingHom = ψ.comp i.toRingHom ↔
      (∀ j, t.nt hp j = t.nt hq j) ∧ ∃ h, D h ∧ ∀ r, t.qt hp (back h r) = t.qt hq r := by
  obtain ⟨d,hd,ho⟩ := s.quotient
  have key (h : HQ q) :
      φ.comp (d h).toAlgHom.toRingHom = ψ ↔
        (∀ j, t.nt hp j = t.nt hq j) ∧ ∀ r, t.qt hp (back h r) = t.qt hq r := by
    have hcd : Agrees (φ.comp (d h).toAlgHom.toRingHom) ψ := by
      simpa [Agrees,RingHom.comp_apply] using hc
    simpa only [(ho h).nt hp,(ho h).qt hp] using
      t.equal_iff (ringHom_triangle (ho h).compat hp) hq hcd
  rw [hd.orbit]
  simp only [key]
  exact ⟨fun ⟨h,hD,hn,hr⟩ => ⟨hn,h,hD,hr⟩, fun ⟨hn,h,hD,hr⟩ => ⟨h,hD,hn,hr⟩⟩

lemma allRows (s : t.Below AllRows i u)
    (hp : φ.comp t.b = v) (hq : ψ.comp t.b = v) (hc : Agrees φ ψ) :
    φ.comp i.toRingHom = ψ.comp i.toRingHom ↔ ∀ j, t.nt hp j = t.nt hq j := by
  obtain ⟨h,hh⟩ := t.qt_change hp hq
  exact (s.iff hp hq hc).trans (and_iff_left ⟨h,trivial,hh⟩)

lemma upper (s : t.Below Upper i u)
    (hp : φ.comp t.b = v) (hq : ψ.comp t.b = v) (hc : Agrees φ ψ) :
    φ.comp i.toRingHom = ψ.comp i.toRingHom ↔
      (∀ j, t.nt hp j = t.nt hq j) ∧ ∃ a : (ZMod q)ˣ,
        (a : ZMod q).val • t.qt hp lastRow = t.qt hq lastRow := by
  rw [s.iff hp hq hc]
  refine and_congr_right' ?_
  simp only [← map_nsmul, row_smul]
  constructor
  · rintro ⟨h,hD,hr⟩
    obtain ⟨a,ha⟩ := (upper_iff' h).mp hD
    exact ⟨a,by rw [← ha, hr]⟩
  · rintro ⟨a,ha⟩
    obtain ⟨h,hr⟩ := t.qt_change hp hq
    exact ⟨h,(upper_iff' h).mpr ⟨a,t.qt_injective hp ((hr _).trans ha.symm)⟩,hr⟩

end Below
end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
