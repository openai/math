module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dew
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Weave

/-!
# Frobenius moves of seeds and analytic continuation

Seed-wise proof of Frobenius bijectivity: any two differ by a matrix
over the unramified constants, so we can pull back the change of basis.
And the translation matrix behaves with the expected scaling.

This allows evaluation of periods at the various radii with translation
compatibility. At a radius admitting legs i < j, we realize P as
δ applied to Φ^{-j} P (on crystalline coefficients), with log scaled
by p^j. Then evaluation at a leg i gives Φ^{-i} P.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common Hodge Disk Module Filter Function
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Disk
variable (p)

abbrev phiST : BST p →+* BST p := BST.phi.toRingHom

lemma phiST_cris :
    (phiST p).comp (toST p) = (toST p).comp BCris.phi.toRingHom :=
  RingHom.ext BST.phi_cris

lemma phiST_lambda :
    phiST p (BST.lambda p) = (p : BST p) * BST.lambda p := by
  apply BST.inj p
  rw [map_mul, map_natCast]
  exact (BST.algebraMap_phi _).trans (by rw [BST.algebraMap_lambda]; exact BDR.phi_lambda p)

lemma phiST_gal (g : Gp p) :
    (phiST p).comp (galST g) = (galST g).comp (phiST p) := by
  ext a
  apply BST.inj p
  change algebraMap _ (BDR p) (BST.phi (g • a)) = _
  rw [BST.algebraMap_phi, algebraMap.smul', BDR.phi_smul g (BST.mem p _),
    ← BST.algebraMap_phi, ← algebraMap.smul']; rfl

lemma phiST_int :
    (phiST p).comp (algebraMap ℤ_[p] _) = algebraMap _ _ :=
  RingHom.ext fun a => by
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]]
    exact BST.phi.commutes _

lemma phi_ice :
    BCris.phi.toRingHom.comp (Dew.ice p) = (Dew.ice p).comp (Dew.phi p 1) :=
  Dew.ext p fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, Dew.phi_of, Dew.ice_of, Dew.ice_of, zpow_one]
    exact BCris.phi_ainf a

end Disk

namespace MatRep

lemma moveST_phi (X : LocalRep p ι) (g : Gp p) (P : MIso ι ι (BST p)) :
    X.moveST g (P.map (phiST p)) = (X.moveST g P).map (phiST p) := by
  rw [moveST, moveST, MIso.map_mul, MIso.map_map, MIso.map_map, phiST_int, MIso.map_map, phiST_gal]

namespace Seed
variable (s t : X.Seed)

def phi : X.Seed where
  P := s.P.map (phiST p)
  dr := s.dr
  fixed := s.fixed.mono fun g e => by rw [moveST_phi, e]
  cris h := by
    refine ⟨fun g => by rw [moveST_phi, (s.cris h).1], ?_⟩
    obtain ⟨M, e⟩ := (s.cris h).2
    exact ⟨M.map BCris.phi.toRingHom, by rw [← e, MIso.map_map, MIso.map_map, phiST_cris]⟩

lemma phi_P : s.phi.P = s.P.map (phiST p) := rfl

lemma move_phi (g : Gp p) : s.phi.move g = (s.move g).phi :=
  Seed.ext (X.moveST_phi g s.P)

lemma phi_column (f : BCris p →+* R) (x : R) :
    s.phi.columnST f x =
      s.columnST (f.comp BCris.phi.toRingHom) ((p:R)*x) := by
  rw [columnST, columnST, phi_P, MIso.map_map, ← unlift p ((BST.lift f x).comp (phiST p)),
    RingHom.comp_assoc, phiST_cris, ← RingHom.comp_assoc, bist,
    RingHom.comp_apply, phiST_lambda, map_mul, map_natCast, BST.lift_lambda]

lemma phi_tau (f : Dew p →+* R) (x : R) :
    s.phi.tau t.phi f x = s.tau t (f.comp (Dew.phi p 1)) ((p:R)*x) := by
  obtain ⟨A, B, _, _, g, G, j, k, a, _, hj, e, rfl, rfl, _⟩ :=
    two_stage _ (Dew.ice_inj p) f x 0
  rw [← map_natCast k, ← map_mul, RingHom.comp_assoc, ← map_tau, ← map_tau]
  refine congrArg (fun M : MIso ι ι A => M.map k) (MIso.map_injective hj ?_)
  dsimp only
  rw [map_tau, map_tau, ← RingHom.comp_assoc, e, map_mul, map_natCast,
    RingHom.comp_assoc, ← phi_ice, ← RingHom.comp_assoc]
  exact (s.phi.columnST G 0).cancelL (by
    rw [columnST_translate, phi_column, phi_column, columnST_translate, mul_add])

/-! ## Bijectivity of Frobenius on seeds -/

abbrev backDew (p : Nat.Primes) : Dew p →+* BST p :=
  (Dew.st p).comp (Dew.phi p (-1))

lemma phi_injective : Injective (phi (X := X)) := by
  intro s t h
  have e := s.phi_tau t (backDew p) 0
  rw [h, tau_zero, mul_zero, backDew, RingHom.comp_assoc, ← Dew.phi_add, neg_add_cancel,
    Dew.phi_zero, RingHom.comp_id] at e
  refine Seed.ext ?_
  rw [← change_seed s t, ← e, MIso.mul_one]

lemma phi_surjective : Surjective (phi (X := X)) := by
  intro s
  let Q := s.P * s.phi.tau s (backDew p) 0
  have fixed (g : Gp p) (h : s.move g = s) : X.moveST g Q = Q := by
    unfold Q
    rw [moveST, MIso.map_mul, map_tau, map_zero, ← MIso.mul_assoc, ← moveST, ← move_P,
      backDew, ← RingHom.comp_assoc, ← Dew.st_gal, RingHom.comp_assoc, ← Dew.phi_gal,
      ← RingHom.comp_assoc, ← move_tau, move_phi, h]
  refine ⟨⟨Q, s.dr, s.eventually_move.mono fixed, fun h =>
    ⟨fun g => fixed g (s.move_cris h g), ?_⟩⟩, Seed.ext ?_⟩
  · refine (s.cris h).2.mul ⟨s.phi.tau s ((Dew.ice p).comp (Dew.phi p (-1))) 0, ?_⟩
    rw [map_tau, map_zero]; rfl
  · change Q.map (phiST p) = _
    unfold Q
    rw [MIso.map_mul, map_tau, map_zero, ← phi_P, backDew, ← RingHom.comp_assoc,
      Dew.phi_st, RingHom.comp_assoc, ← Dew.phi_add, add_neg_cancel, Dew.phi_zero,
      RingHom.comp_id, change_seed]

def phiEquiv : Equiv.Perm X.Seed := .ofBijective phi ⟨phi_injective, phi_surjective⟩

/-- Φ^i s. -/
def spiral (i : ℤ) : X.Seed := (phiEquiv ^ i) s

lemma spiral_zero : s.spiral 0 = s := by rw [spiral, zpow_zero]; rfl

lemma spiral_add (i j : ℤ) : s.spiral (i+j) = (s.spiral j).spiral i := by
  rw [spiral, zpow_add]; rfl

lemma spiral_next (i : ℤ) : s.spiral (i+1) = (s.spiral i).phi := by
  rw [add_comm, spiral_add, spiral, zpow_one]; rfl

lemma move_spiral (i : ℤ) (g : Gp p) :
    (s.spiral i).move g = (s.move g).spiral i := by
  induction i using Int.induction_on with
  | zero => rw [spiral_zero, spiral_zero]
  | succ i ih => rw [spiral_next, move_phi, ih, spiral_next]
  | pred i ih =>
    apply phi_injective
    rw [← move_phi, ← spiral_next, ← spiral_next, sub_add_cancel, ih]

lemma spiral_column (n : ℕ) (f : BCris p →+* R) (x : R) :
    (s.spiral n).columnST f x =
      s.columnST (f.comp (BCris.phi ^ n).toRingHom) ((p:R)^n*x) := by
  induction n generalizing f x with
  | zero => rw [Nat.cast_zero, spiral_zero, pow_zero, pow_zero, one_mul]; rfl
  | succ n ih => rw [Nat.cast_succ, spiral_next, phi_column, ih,
      pow_succ', pow_succ, mul_assoc]; rfl

lemma spiral_tau_nat (n : ℕ) (f : Dew p →+* R) (x : R) :
    (s.spiral n).tau (t.spiral n) f x =
      s.tau t (f.comp (Dew.phi p n)) ((p:R)^n*x) := by
  induction n generalizing f x with
  | zero =>
    rw [Nat.cast_zero, spiral_zero, spiral_zero, Dew.phi_zero, RingHom.comp_id, pow_zero, one_mul]
  | succ n ih =>
    rw [Nat.cast_succ, spiral_next, spiral_next, phi_tau, ih,
      RingHom.comp_assoc, ← Dew.phi_add, add_comm, pow_succ, mul_assoc]

lemma spiral_tau (i : ℤ) (f : Dew p →+* R) (q : ℚ_[p] →+* R) (x : R) :
    (s.spiral i).tau (t.spiral i) f x =
      s.tau t (f.comp (Dew.phi p i)) (q ((p:ℚ_[p])^i)*x) := by
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · rw [spiral_tau_nat, zpow_natCast, map_pow, map_natCast]
  · have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
    have h := (s.spiral (-n)).spiral_tau_nat (t.spiral (-n)) n
      (f.comp (Dew.phi p (-n))) (q ((p:ℚ_[p])^(-(n:ℤ)))*x)
    rw [← spiral_add, ← spiral_add, add_neg_cancel, spiral_zero, spiral_zero,
      RingHom.comp_assoc, ← Dew.phi_add, neg_add_cancel, Dew.phi_zero, RingHom.comp_id,
      ← mul_assoc, ← map_natCast q, ← map_pow, ← map_mul, ← zpow_natCast, ← zpow_add₀ hp,
      add_neg_cancel, zpow_zero, map_one, one_mul] at h
    exact h.symm

end Seed
end MatRep

namespace Disk.Cut
variable (c : Cut p)

def dew : Dew p →+* c.D := InvertP.lift p c.of c.unit

lemma dew_of (a) : c.dew (Dew.of p a) = c.of a :=
  InvertP.lift_algebraMap ..

lemma delta_ice :
    c.delta.comp (Dew.ice p) = (c.inc.comp c.dew).comp (Dew.phi p c.j) :=
  Dew.ext p fun _ => by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, Dew.ice_of, delta_ainf,
      Dew.phi_of, dew_of]

def qscale : c.M := c.inc (algebraMap _ _ ((p:ℚ_[p])^c.j))

end Disk.Cut

namespace MatRep.Seed
variable (s t : X.Seed) (c : Cut p)

/-- Meromorphic specialization (evaluating the polynomial by
giving the target, map and log value). -/
def clouds (f : c.M →+* R) (x : R) : MIso ι ι R :=
  (s.spiral (-c.j)).columnST (f.comp c.delta) (f c.qscale * x)

lemma map_clouds (f : c.M →+* R) (x) (g : R →+* S) :
    (s.clouds c f x).map g = s.clouds c (g.comp f) (g x) := by
  rw [clouds, map_columnST, map_mul]; rfl

lemma translate_clouds (f : c.M →+* R) (x y) :
    s.clouds c f x * s.tau t ((f.comp c.inc).comp c.dew) y = t.clouds c f (x+y) := by
  have e := (s.spiral (-c.j)).spiral_tau (t.spiral (-c.j)) c.j ((f.comp c.inc).comp c.dew)
    ((f.comp c.inc).comp (algebraMap _ _)) y
  rw [← spiral_add, ← spiral_add, add_neg_cancel, spiral_zero, spiral_zero,
    RingHom.comp_assoc c.dew, RingHom.comp_assoc (Dew.phi p _), ← Cut.delta_ice,
    ← RingHom.comp_assoc c.dew, ← RingHom.comp_assoc] at e
  rw [e, clouds, columnST_translate, clouds, mul_add]; rfl

/-- Leg evaluation recovers the period matrix specialized at the
proper log value. -/
lemma clouds_leg {i : ℤ} (hi : i < c.j) :
    s.clouds c (c.eval hi) (incPlus p (logLeg p i)) =
      (s.spiral (-i)).P.map (algebraMap _ _) := by
  obtain ⟨n, e⟩ := Int.le.dest hi.le
  have δ : (c.eval hi).comp c.delta =
      ((algebraMap _ _).comp (toST p)).comp (BCris.phi ^ n).toRingHom := by
    rw [← IsScalarTower.algebraMap_eq]
    exact RingHom.ext (c.eval_delta_phi hi n e)
  have k : c.eval hi c.qscale = algebraMap _ _ ((p:ℚ_[p])^c.j) := by
    rw [Cut.qscale, ← Cut.delta_rat, c.eval_delta_phi hi n e, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
  have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  rw [clouds, δ, k, logLeg, map_mul, ← IsScalarTower.algebraMap_apply,
    ← mul_assoc, ← map_mul, ← zpow_add₀ hp, show c.j + -i = n by omega, zpow_natCast,
    map_pow, map_natCast, ← spiral_column, ← spiral_add, show (n:ℤ) + -c.j = -i by omega,
    show incPlus p (BDRPlus.lambda p) = BDR.lambda p from rfl, ← BST.algebraMap_lambda,
    columnST_self]

end MatRep.Seed

/-! ## Leg matrix in de Rham coordinates -/

namespace MatRep

abbrev DChart (X : LocalRep p ι) := Basis ι ℚ_[p] (DR (base p) X.V)

namespace Seed
variable (s : X.Seed) (b : X.DChart)

def terrain : MIso ι ι (BDR p) :=
  (s.dr.lambda b).symm * s.P.map (algebraMap _ (BDR p))

lemma move_terrain (g : Gp p) :
    (s.move g).terrain b = (s.terrain b).map (galt g) := by
  have e : (s.dr.lambda b).symm * (X.actIso g).map (algebraMap _ (BDR p)) =
      (s.dr.lambda b).symm.map (galt g) := MIso.ext ((s.dr.isPeriods b).action_inv _)
  have h : (algebraMap _ (BDR p)).comp (galST g) =
      (galt g).comp (algebraMap _ _) := RingHom.ext (fun x => algebraMap.smul' g x (BDR p))
  rw [terrain, terrain, move_P, moveST, MIso.map_mul, MIso.map_mul,
    MIso.map_map, ← IsScalarTower.algebraMap_eq, ← MIso.mul_assoc, e, MIso.map_map, h,
    MIso.map_map]

lemma descends_terrain :
    (s.terrain b).Descends (algebraMap (PadicAlgCl p) _) := by
  have h : ∀ᶠ g in 𝓝 1, (s.terrain b).map (galt g) = s.terrain b :=
    s.eventually_move.mono fun _ e => by rw [← move_terrain, e]
  refine .of_injective (algebraMap (PadicAlgCl p) (BDR p)).injective
    (.of_entry fun i j => BDR.invariant_eventually _ (h.mono fun _ e => ?_))
    (.of_entry fun i j => BDR.invariant_eventually _ (h.mono fun _ e => ?_))
  · exact congrArg (·.val i j) e
  · exact congrArg (·.inv i j) e

/-- A seed in de Rham coordinates. -/
@[no_expose] def land : MIso ι ι (PadicAlgCl p) := (s.descends_terrain b).lift

lemma map_land :
    (s.land b).map (algebraMap _ (BDR p)) = s.terrain b :=
  (s.descends_terrain b).map_lift

lemma move_land (g : Gp p) :
    (s.move g).land b = (s.land b).map g.toAlgHom.toRingHom := by
  have e : (galt g).comp (algebraMap (PadicAlgCl p) _) =
      (algebraMap _ _).comp g.toAlgHom.toRingHom := RingHom.ext (BDR.smul_algebraMap g)
  apply MIso.map_injective (algebraMap (PadicAlgCl p) (BDR p)).injective
  dsimp only
  rw [map_land, move_terrain, ← map_land, MIso.map_map, MIso.map_map, e]

end Seed
end MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
