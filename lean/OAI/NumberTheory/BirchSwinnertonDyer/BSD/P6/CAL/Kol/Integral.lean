module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Residue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Contact.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Reduction with coordinates

Use a smooth integral cubic and an embedding of local points in its
generic fiber. This includes changes of variable. With the obvious
embedding we also package inertia and Galois properties. Contact
products give injectivity on torsion prime to residue characteristic,
and the transitivity input for CM axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common Cubic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped LocalNorm
attribute [local instance] characteristic

/-- Smooth integral equation. -/
structure Integral (ℓ : Nat.Primes) where
  W : WeierstrassCurve (O ℓ)
  [ell : W.IsElliptic]

attribute [instance] Integral.ell

namespace Integral
variable {ℓ : Nat.Primes}

abbrev points (I : Integral ℓ) := (grp I.W).pts (O ℓ)
abbrev fiber (I : Integral ℓ) := (grp I.W).pts (closureOf ℓ)
abbrev special (I : Integral ℓ) := (grp I.W).pts (k ℓ)

def fraction (I : Integral ℓ) : I.points →+ I.fiber := (grp I.W).extend _ _

def specialize (I : Integral ℓ) : I.points →+ I.special := (grp I.W).extend _ _

lemma proper (I : Integral ℓ) : Function.Bijective I.fraction := by
  have : AlgebraicGeometry.IsProper (grp I.W).scheme.hom :=
    inferInstanceAs (AlgebraicGeometry.IsProper (space I.W).scheme.hom)
  exact (grp I.W).map_bijective_valuation rfl

def lift (I : Integral ℓ) : I.fiber ≃+ I.points := (AddEquiv.ofBijective _ I.proper).symm

def reduce (I : Integral ℓ) : I.fiber →+ I.special :=
  I.specialize.comp I.lift.toAddMonoidHom

lemma generic (I : Integral ℓ) (p : I.fiber) : I.fraction (I.lift p) = p :=
  I.lift.symm_apply_apply p

lemma cast_nonzero {n : ℕ} (h : ¬ ℓ.val ∣ n) : (n : k ℓ) ≠ 0 :=
  (CharP.cast_eq_zero_iff _ ℓ.val _).not.mpr h

lemma card (I : Integral ℓ) {n : ℕ} (h : ¬ ℓ.val ∣ n) :
    Nat.card (ntors I.special n) = n^2 := by
  have : NeZero (n : k ℓ) := ⟨cast_nonzero h⟩
  let E := ec (I.W.map (algebraMap _ (k ℓ)))
  exact (E.card_ntors (RingHom.id _) n).trans (by rw [E.dim_eq_one, mul_one])

local instance local_res (ℓ : Nat.Primes) : IsLocalHom (algebraMap (O ℓ) (k ℓ)) :=
  inferInstanceAs (IsLocalHom (IsLocalRing.residue (O ℓ)))

lemma inject (I : Integral ℓ) {n : ℕ} (h : ¬ ℓ.val ∣ n)
    {p} (ht : n • p = 0) (hr : I.reduce p = 0) : p = 0 := by
  apply I.lift.injective
  rw [map_zero]
  exact Contact.inject hr (by rw [← map_nsmul, ht, map_zero]) (cast_nonzero h)

private lemma affine (I : Integral ℓ) (u v : O ℓ) (e) :
    let p := aff I.W (algebraMap _ (O ℓ)) u v e
    I.specialize p ≠ 0 ∧ x (I.fraction p) = algebraMap _ _ u ∧ y (I.fraction p) = algebraMap _ _ v ∧
      x (I.specialize p) = algebraMap _ _ u ∧ y (I.specialize p) = algebraMap _ _ v := by
  dsimp only [fraction, specialize, GS.extend, GS.mapPts]
  simp only [map_aff, x_aff, y_aff]
  exact ⟨aff_ne_zero _ _ _ _, rfl, rfl, rfl, rfl⟩

lemma coords (I : Integral ℓ) {p} (h : I.reduce p ≠ 0) :
    Red (x p) (x (I.reduce p)) ∧ Red (y p) (y (I.reduce p)) := by
  let c := Plane.xy.chart I.W
  have hc : c.contains (I.lift p) := by
    refine (c.contains_map_local_iff (I.lift p) (algebraMap _ (k ℓ))
      (g := algebraMap _ (k ℓ)) rfl).mp ?_
    exact (Plane.xy_contains _ _).mpr (exists_affine h)
  obtain ⟨u,v,e,he⟩ := (Plane.xy_contains _ _).mp hc
  obtain ⟨-, hx, hy, hx', hy'⟩ := I.affine u v e
  change I.lift p = aff _ _ u v e at he
  rw [← he, I.generic] at hx hy
  rw [← he] at hx' hy'
  exact ⟨⟨u,hx.symm,hx'.symm⟩, ⟨v,hy.symm,hy'.symm⟩⟩

lemma survives (I : Integral ℓ) {p : I.fiber} (hp : p ≠ 0)
    {a b} (hx : Red (x p) a) (hy : Red (y p) b) : I.reduce p ≠ 0 := by
  obtain ⟨u, hu, -⟩ := hx
  obtain ⟨v, hv, -⟩ := hy
  let i := algebraMap (O ℓ) (closureOf ℓ)
  have e : I.W.toAffine.Equation u v :=
    (I.W.toAffine.map_equation (show Function.Injective i from Subtype.val_injective) u v).mp
      (by rw [hu, hv]; exact equation hp)
  let q : I.points := aff _ _ u v e
  have he : I.fraction q = p := by
    rw [← affine_xy hp]
    exact (map_aff I.W i (f := algebraMap _ (O ℓ)) (g := i) rfl u v e).trans
      (Point.affine_eq_affine.mpr ⟨hu,hv⟩)
  have hl := I.proper.injective ((I.generic p).trans he.symm)
  change I.specialize (I.lift p) ≠ 0
  rw [hl]
  exact (I.affine u v e).1

end Integral

section
variable {F : Type} [Field F] {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]

def pointCongr (e : W = W') : Point W ≃+ Point W' := by
  subst W'; exact AddEquiv.refl _

lemma x_congr (e : W = W') (p : Point W) : x (pointCongr e p) = x p := by subst W'; rfl

lemma y_congr (e : W = W') (p : Point W) : y (pointCongr e p) = y p := by subst W'; rfl

open Contact in
private lemma contact_congr (e : W = W') (p : Point W) :
    Tight (pointCongr e p) → Tight p ∧ θ (pointCongr e p) = θ p := by subst W'; exact fun h ↦ ⟨h,rfl⟩

end

/-- A smooth integral equation recovering the given curve on the generic fiber. -/
structure Plain (W : WeierstrassCurve ℚ) (ℓ : Nat.Primes) where
  I : Integral ℓ
  eqn : W.map (algebraMap _ (closureOf ℓ)) = I.W.map (algebraMap _ (closureOf ℓ))

namespace Plain
variable {ℓ : Nat.Primes} {W : WeierstrassCurve ℚ} [W.IsElliptic]

def align (D : Plain W ℓ) : (ec W).pts (closureOf ℓ) ≃+ D.I.fiber :=
  pointCongr D.eqn

def localRed (D : Plain W ℓ) : (ec W).pts (closureOf ℓ) →+ D.I.special :=
  D.I.reduce.comp D.align.toAddMonoidHom

lemma coords (D : Plain W ℓ) {p} (h : D.localRed p ≠ 0) :
    Red (x p) (x (D.localRed p)) ∧ Red (y p) (y (D.localRed p)) := by
  rw [← x_congr D.eqn p, ← y_congr D.eqn p]
  exact D.I.coords h

lemma survives (D : Plain W ℓ) {p : (ec W).pts (closureOf ℓ)} (hp : p ≠ 0)
    {a b} (hx : Red (x p) a) (hy : Red (y p) b) :
    D.localRed p ≠ 0 := by
  rw [← x_congr D.eqn p] at hx
  rw [← y_congr D.eqn p] at hy
  exact D.I.survives ((map_ne_zero_iff _ D.align.injective).mpr hp) hx hy

private lemma action (D : Plain W ℓ) {p} (h : D.localRed p ≠ 0)
    (g : GalAbs (base ℓ)) :
    let q := D.localRed (g.restrictScalars ℚ • p)
    q ≠ 0 ∧ x q = g • x (D.localRed p) ∧ y q = g • y (D.localRed p) := by
  have hp : p ≠ 0 := by rintro rfl; exact h (map_zero _)
  obtain ⟨hx,hy⟩ := D.coords h
  have ex : Red (x (g.restrictScalars ℚ • p)) (g • x (D.localRed p)) := by
    rw [x_smul]; exact hx.act g
  have ey : Red (y (g.restrictScalars ℚ • p)) (g • y (D.localRed p)) := by
    rw [y_smul]; exact hy.act g
  have hq := D.survives (by simpa only [Ne, smul_eq_zero_iff_eq] using hp) ex ey
  exact ⟨hq, (D.coords hq).1.unique ex, (D.coords hq).2.unique ey⟩

private lemma ker (D : Plain W ℓ) {p} (h : D.localRed p = 0) (g : GalAbs (base ℓ)) :
    D.localRed (g.restrictScalars ℚ • p) = 0 := by
  by_contra hn
  exact (D.action hn g⁻¹).1 (by
    change D.localRed ((g.restrictScalars ℚ)⁻¹ • g.restrictScalars ℚ • p) = 0
    rw [inv_smul_smul, h])

def reduction (D : Plain W ℓ) : Reduction (ec W) ℓ where
  M := D.I.special
  localRed := D.localRed
  trivial g hg p := by
    rcases eq_or_ne (D.localRed p) 0 with h|h
    · exact (D.ker h g).trans h.symm
    obtain ⟨hq,hx,hy⟩ := D.action h g
    exact xy_ext hq h (hx.trans (fix_res hg _)) (hy.trans (fix_res hg _))
  action g u v h := by
    rw [← sub_eq_zero, ← map_sub, ← smul_sub]
    exact D.ker (by rw [map_sub, h, sub_self]) g
  inject h u ht hr :=
    D.align.injective
      ((D.I.inject h (by rw [← map_nsmul, ht, map_zero]) hr).trans (map_zero _).symm)
  card := D.I.card

abbrev red (D : Plain W ℓ) : (ec W).pts Ω →+ D.I.special :=
  D.reduction.red

lemma down (D : Plain W ℓ) {p} (h : D.red p ≠ 0) :
    Down (x p) (x (D.red p)) ∧ Down (y p) (y (D.red p)) := by
  unfold Down
  rw [← x_mapPts, ← y_mapPts]
  exact D.coords h

lemma lasts (D : Plain W ℓ) {p : (ec W).pts Ω} (hp : p ≠ 0)
    {a b : k ℓ} (hx : Down (x p) a) (hy : Down (y p) b) : D.red p ≠ 0 := by
  unfold Down at hx hy
  rw [← x_mapPts] at hx
  rw [← y_mapPts] at hy
  exact D.survives
    ((map_ne_zero_iff _ ((ec W).mapPts_injective (inc ℓ))).mpr hp) hx hy

lemma agree (D : Plain W ℓ) {p q : (ec W).pts Ω} (hp : p ≠ 0) (hq : q ≠ 0)
    {a b : k ℓ} (hx : Down (x p) a) (hy : Down (y p) b)
    (hx' : Down (x q) a) (hy' : Down (y q) b) : D.red p = D.red q := by
  have h := D.lasts hp hx hy
  have h' := D.lasts hq hx' hy'
  exact xy_ext h h' (((D.down h).1.unique hx).trans ((D.down h').1.unique hx').symm)
    (((D.down h).2.unique hy).trans ((D.down h').2.unique hy').symm)

private def integral (D : Plain W ℓ) : (ec W).pts Ω →+ D.I.points :=
  D.I.lift.toAddMonoidHom.comp (D.align.toAddMonoidHom.comp ((ec W).mapPts (inc ℓ)))

open Contact

attribute [local instance] Integral.local_res

private lemma mark (D : Plain W ℓ) {p} (h : D.red p = 0) :
    let q := (ec W).mapPts (inc ℓ) p
    Tight q ∧ θ q = algebraMap _ _ (θ (D.integral p)) := by
  intro q
  have hr : D.I.specialize (D.integral p) = 0 := h
  have hf : D.I.fraction (D.integral p) = pointCongr D.eqn q := D.I.generic _
  have hb := (behavior hr).1
  have ht : Tight (D.I.fraction (D.integral p)) ∧
      θ (D.I.fraction (D.integral p)) = algebraMap _ _ (θ (D.integral p)) :=
    Tight.map hb (algebraMap _ (closureOf ℓ)) (map_triangle _ rfl)
  rw [hf] at ht
  obtain ⟨ht',he⟩ := contact_congr _ _ ht.1
  exact ⟨ht',he.symm.trans ht.2⟩

private lemma follows (D : Plain W ℓ) {p p'} (h : D.red p = 0) (h' : D.red p' = 0)
    (s : GalAbs (base ℓ)) (he : (ratPlace ℓ).loc s • p = p') :
    s • θ (D.integral p) = θ (D.integral p') := by
  obtain ⟨ht,hx⟩ := D.mark h
  have hq := (ec W).mapPts_galRestrict (inc ℓ) s p
  subst p'
  let i := (s.restrictScalars ℚ).toAlgHom
  apply Subtype.ext
  exact (LocalInt.coe_smul ..).trans ((congrArg s hx.symm).trans
    (((Tight.map ht i.toRingHom (map_triangle _ i.comp_algebraMap)).2).symm.trans
      ((congrArg θ hq.symm).trans (D.mark h').2)))

lemma transit (D : Plain W ℓ) {p : Nat.Primes} {S : Scenario} {a : ℤ}
    (C : CM (ec W) S.χ a) (hℓ : Admissible p ℓ)
    (v w : V (ec W) ℓ) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g ∈ (ratPlace ℓ).inertia, (V (ec W) ℓ).ρ g v = w := by
  let m := D.integral.comp (valV (p := ℓ))
  have inj : Function.Injective m :=
    (D.I.lift.injective.comp
      (D.align.injective.comp ((ec W).mapPts_injective (inc ℓ)))).comp valV_injective
  have sing (x : V (ec W) ℓ) : D.red (valV x) = 0 :=
    D.reduction.singular C hℓ (valV_tors x)
  have hr (x) : D.I.specialize (m x) = 0 := sing x
  refine full_inertia (fun x ↦ θ (m x)) (fun x ↦ (behavior (hr x)).2)
    (fun s x ↦ D.follows (sing x) (sing _) s (valV_ρ _ _).symm) ?_ v w hv hw
  intro I _ f hf hn
  exact contact_product (fun i ↦ m (f i)) (inj.comp hf)
    (fun i ↦ (map_ne_zero_iff m inj).mpr (hn i)) (fun _ ↦ hr _) ℓ.val
    (fun i ↦ by rw [← map_nsmul, tors_V, map_zero])

end Plain
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
