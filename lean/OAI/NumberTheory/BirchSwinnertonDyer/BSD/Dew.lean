module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Cut.Delta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Unramified
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.STConstant

/-!
# Translation of semistable periods

If P and Q are two seeds, their change of basis, even at
translated log arguments,

  Q(λ+b) = P(λ) τ(b),

has coefficients over a finite unramified extension: indeed all
the coefficients are Galois-fixed over some finite field
extension, hence unramified algebraic. We record τ as a polynomial
matrix over A_inf[1/p]. This is convenient for its many
specializations in analytic continuation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Hodge Disk Module Filter Function
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Disk

abbrev Dew (p : Nat.Primes) := InvertP p (AInf p)

namespace Dew
variable (p)

/-- The map to crystalline periods. -/
def ice : Dew p →+* BCris p :=
  InvertP.lift p (algebraMap _ _) (by
    rw [← map_natCast (algebraMap ℚ_[p] _)]
    exact (Nat.cast_ne_zero.mpr p.property.ne_zero).isUnit.map _)

def st : Dew p →+* BST p := (algebraMap _ _).comp (ice p)

abbrev of : AInf p →+* Dew p := algebraMap _ _

lemma ice_of (a) : ice p (of p a) = algebraMap _ _ a := InvertP.lift_algebraMap ..

lemma st_of (a) : st p (of p a) = algebraMap _ _ a := by
  rw [st, RingHom.comp_apply, ice_of, ← IsScalarTower.algebraMap_apply]

lemma ext {f g : Dew p →+* R} (h : ∀ a, f (of p a) = g (of p a)) : f = g :=
  InvertP.ext p f g h

lemma inj : Injective (st p) := by
  intro a b e
  apply InvertP.lift_injective p (algebraMap _ (BDR p)) (by
    rw [← map_natCast (incPlus p)]
    exact (bdrUnit p).map _) (BDR.ainf_injective p)
  have comm (hp : IsUnit (p : BDR p)) :
      InvertP.lift p (algebraMap (AInf p) _) hp =
        (algebraMap _ _).comp (st p) := ext p fun _ => by
    rw [RingHom.comp_apply, st_of, ← IsScalarTower.algebraMap_apply]; exact InvertP.lift_algebraMap ..
  rw [comm, RingHom.comp_apply, RingHom.comp_apply, e]

lemma descent {a : BST p} (h : ∀ᶠ g in 𝓝 1, galST g a = a) :
    a ∈ (st p).range := by
  obtain ⟨x, e⟩ := BDR.invariant_eventually (algebraMap _ _ a)
    (h.mono fun g hg => by rw [← algebraMap.smul']; exact congrArg _ hg)
  have hx := BDR.mem_maxUnr_of_st_fraction (x := x) (one_mem _) one_ne_zero
    (by rw [mul_one, e]; exact BST.mem p a)
  have ht : Tendsto (fun n : ℕ => (p : PadicAlgCl p)^n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap, norm_one, mul_one]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ := ((ht.mul_const x).norm.eventually
    (ge_mem_nhds (show ‖0*x‖ < 1 by simp))).exists
  obtain ⟨b, hb⟩ := BDR.maxUnr_lift (mul_mem (pow_mem ((maxUnr p).natCast_mem _) _) hx) hn
  let u := ((InvertP.isUnit_p p (AInf p)).pow n).unit
  refine ⟨(u⁻¹).val * of p b, (u.isUnit.map (st p)).mul_left_cancel ?_⟩
  rw [← map_mul, Units.mul_inv_cancel_left, st_of]
  apply BST.inj p
  rw [← IsScalarTower.algebraMap_apply, hb]
  change _ = algebraMap _ _ (st p ((p : Dew p)^n) * _)
  rw [map_mul, e, map_pow, map_natCast, map_mul, map_pow, map_natCast, map_pow, map_natCast]

def phi (i : ℤ) : Dew p →+* Dew p :=
  InvertP.map p (AInf.phi ^ i).toRingHom

lemma phi_of (i) (a) : phi p i (of p a) = of p ((AInf.phi ^ i) a) :=
  InvertP.map_algebraMap ..

lemma phi_add (i j) : phi p (i+j) = (phi p i).comp (phi p j) :=
  ext p fun _ => by rw [RingHom.comp_apply, phi_of, phi_of, phi_of, zpow_add]; rfl

lemma phi_zero : phi p 0 = RingHom.id _ :=
  ext p fun _ => by rw [phi_of, zpow_zero]; rfl

variable {p}

def gal (g : Gp p) : Dew p →+* Dew p :=
  InvertP.map p (MulSemiringAction.toRingHom _ _ g)

lemma gal_of (g : Gp p) (a) : gal g (of p a) = of p (g • a) :=
  InvertP.map_algebraMap ..

lemma st_gal (g : Gp p) : (st p).comp (gal g) = (galST g).comp (st p) :=
  ext p fun _ => by
    rw [RingHom.comp_apply, RingHom.comp_apply, gal_of, st_of, st_of]
    exact algebraMap.smul' ..

lemma phi_gal (g : Gp p) (i) : (phi p i).comp (gal g) = (gal g).comp (phi p i) :=
  ext p fun _ => by
    rw [RingHom.comp_apply, RingHom.comp_apply, gal_of, phi_of, phi_of, gal_of,
      AInf.phi_zpow_smul]

lemma phi_st (p) : BST.phi.toRingHom.comp (st p) = (st p).comp (phi p 1) :=
  ext p fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, st_of, phi_of, st_of, zpow_one]
    exact BST.phi_ainf a

end Dew

/-! ## Polynomial identity principle -/

open Polynomial (mapRingHom C eval₂RingHom)

/-- To prove bivariate polynomial identities over a ring R one
may assume the target receives S for R ↪ S. -/
lemma two_stage (i : R →+* S) (hi : Injective i) (f : R →+* T) (x y : T) :
    ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B)
      (g : R →+* A) (G : S →+* B) (j : A →+* B) (t : A →+* T) (a b : A),
      Injective j ∧ j.comp g = G.comp i ∧ t.comp g = f ∧ t a = x ∧ t b = y :=
  ⟨_, _, _, _, C.comp C, C.comp C, mapRingHom (mapRingHom i),
    eval₂RingHom (eval₂RingHom f x) y, C Polynomial.X, Polynomial.X,
    Polynomial.map_injective _ (Polynomial.map_injective _ hi),
    RingHom.ext (by simp), RingHom.ext (by simp), by simp, by simp⟩

/-! ## Translation -/

variable (p)

abbrev toST : BCris p →+* BST p := algebraMap _ _

lemma bist (f : BCris p →+* R) (x : R) :
    (BST.lift f x).comp (toST p) = f := RingHom.ext (BST.lift_cris _ _)

lemma unlift (f : BST p →+* R) :
    BST.lift (f.comp (toST p)) (f (BST.lambda p)) = f :=
  BST.hom_ext_cris _ _ (BST.lift_cris _ _) (BST.lift_lambda ..)

def trST : BST p →+* Polynomial (BST p) :=
  BST.lift (C.comp (toST p)) (C (BST.lambda p) + Polynomial.X)

lemma trST_gal (g : Gp p) :
    (trST p).comp (galST g) =
      (mapRingHom (galST g)).comp (trST p) := by
  apply BST.hom_ext_cris
  · intro x
    rw [RingHom.comp_apply, galST_cris, RingHom.comp_apply, trST,
      BST.lift_cris, BST.lift_cris, RingHom.comp_apply, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_C, galST_cris]
  · rw [RingHom.comp_apply, galST_lambda, map_add, RingHom.comp_apply, trST,
      BST.lift_cris, BST.lift_lambda, RingHom.comp_apply, map_add, Polynomial.coe_mapRingHom,
      Polynomial.map_X, Polynomial.map_C, galST_lambda, map_add, add_right_comm]

lemma trST_int :
    (trST p).comp (algebraMap ℤ_[p] _) = C.comp (algebraMap _ _) :=
  RingHom.ext fun _ => by
    rw [trST, RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply ℤ_[p] (BCris p),
      BST.lift_cris]; rfl

variable {p}

omit [Fintype ι] [DecidableEq ι] in
lemma poly_dew {M : Matrix ι ι (Polynomial (BST p))}
    (h : ∀ᶠ g in 𝓝 1, M.map (mapRingHom (galST g)) = M) :
    M.Descends (mapRingHom (Dew.st p)) := by
  refine .of_entry fun i j => (Polynomial.mem_map_range _).mpr (fun n =>
    Dew.descent p (h.mono fun g e => ?_))
  have e' := congrArg (fun M => M i j) e
  rw [Matrix.map_apply, Polynomial.coe_mapRingHom] at e'
  exact (Polynomial.coeff_map ..).symm.trans (congrArg (·.coeff n) e')

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso.cancelL {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {R : Type*} [Semiring R]
    (A : MIso l m R) {B C : MIso m n R} (h : A * B = A * C) : B = C :=
  MIso.ext (A.val_mul_cancel (congrArg MIso.val h))

lemma Dew.ice_inj (p) : Injective (Dew.ice p) :=
  fun _ _ h => Dew.inj p (congrArg (toST p) h)

end Disk

namespace MatRep.Seed
open Polynomial (C mapRingHom eval₂RingHom)

variable (s t u : X.Seed)

def ratioST : MIso ι ι (Polynomial (BST p)) :=
  (s.P.map C).symm * t.P.map (trST p)

lemma move_ratioST (g : Gp p) :
    (s.move g).ratioST (t.move g) = (s.ratioST t).map (mapRingHom (galST g)) := by
  rw [ratioST, ratioST, move_P, move_P, moveST, moveST, MIso.map_mul, MIso.map_mul,
    MIso.map_map _ _ (trST p), trST_int, ← MIso.map_map, MIso.symm_mul,
    MIso.mul_assoc, MIso.symm_mul_mul, MIso.map_mul, MIso.map_symm, MIso.map_poly_C,
    MIso.map_map _ _ (trST p), trST_gal, ← MIso.map_map]

lemma descends_ratioST :
    (s.ratioST t).Descends (mapRingHom (Dew.st p)) := by
  have h : ∀ᶠ g in 𝓝 1, (s.ratioST t).map (mapRingHom (galST g)) = s.ratioST t :=
    (s.eventually_move.and t.eventually_move).mono fun _ e => by
      rw [← move_ratioST, e.1, e.2]
  exact .of_injective (Polynomial.map_injective _ (Dew.inj p))
    (poly_dew (h.mono fun _ e => congrArg MIso.val e))
    (poly_dew (h.mono fun _ e => congrArg MIso.inv e))

@[no_expose] def translation : MIso ι ι (Polynomial (Dew p)) :=
  (s.descends_ratioST t).lift

lemma map_translation :
    (s.translation t).map (mapRingHom (Dew.st p)) = s.ratioST t :=
  (s.descends_ratioST t).map_lift

lemma move_translation (g : Gp p) :
    (s.move g).translation (t.move g) =
      (s.translation t).map (mapRingHom (Dew.gal g)) := by
  have inj : Injective (mapRingHom (Dew.st p)) := Polynomial.map_injective _ (Dew.inj p)
  apply MIso.map_injective inj
  dsimp only
  rw [map_translation, move_ratioST, ← map_translation, MIso.map_map, MIso.map_map,
    Polynomial.mapRingHom_comp, Polynomial.mapRingHom_comp, Dew.st_gal]

/-- Translation of periods. -/
def tau (f : Dew p →+* R) (x : R) : MIso ι ι R := (s.translation t).eval f x

lemma map_tau (f : Dew p →+* R) (x) (g : R →+* S) :
    (s.tau t f x).map g = s.tau t (g.comp f) (g x) := MIso.map_eval ..

lemma move_tau (g : Gp p) (f : Dew p →+* R) (x) :
    (s.move g).tau (t.move g) f x = s.tau t (f.comp (Dew.gal g)) x := by
  rw [tau, move_translation, MIso.eval_map]; rfl

/-- Evaluate P in an algebra receiving crystalline periods,
with log value x. -/
def columnST (f : BCris p →+* R) (x : R) : MIso ι ι R :=
  s.P.map (BST.lift f x)

lemma map_columnST (f : BCris p →+* R) (x) (g : R →+* S) :
    (s.columnST f x).map g = s.columnST (g.comp f) (g x) := by
  rw [columnST, MIso.map_map, post_lift]; rfl

lemma columnST_self (f : BST p →+* R) :
    s.columnST (f.comp (toST p)) (f (BST.lambda p)) = s.P.map f := by
  rw [columnST, unlift]

lemma cris_columnST (h : X.IsCris) (f : BCris p →+* R) (x y) :
    s.columnST f x = s.columnST f y := by
  obtain ⟨M, e⟩ := (s.cris h).2
  rw [columnST, columnST, ← e, MIso.map_map, MIso.map_map, bist, bist]

lemma columnST_translate (f : BCris p →+* R) (x y) :
    s.columnST f x * s.tau t (f.comp (Dew.ice p)) y = t.columnST f (x+y) := by
  have e : (BST.lift f x).comp (Dew.st p) = f.comp (Dew.ice p) := by
    rw [Dew.st, ← RingHom.comp_assoc, bist]
  rw [tau, ← e, ← MIso.eval_map, map_translation, ratioST, MIso.eval_mul,
    ← MIso.map_symm, MIso.eval_C, MIso.map_symm, columnST, MIso.mul_symm_mul,
    MIso.eval, trST, MIso.map_map, post_lift, ← RingHom.comp_assoc,
    Polynomial.eval₂RingHom_comp_C, bist, columnST]
  simp [BST.lift_lambda]

lemma tau_add (f : Dew p →+* R) (x y) :
    s.tau t f x * t.tau u f y = s.tau u f (x+y) := by
  obtain ⟨A, B, _, _, g, G, j, k, a, b, hj, e, rfl, rfl, rfl⟩ :=
    two_stage _ (Dew.ice_inj p) f x y
  rw [← map_add, ← map_tau, ← map_tau, ← map_tau, ← MIso.map_mul]
  refine congrArg (fun M : MIso ι ι A => M.map k) (MIso.map_injective hj ?_)
  dsimp only
  rw [MIso.map_mul, map_tau, map_tau, map_tau, e, map_add]
  exact (s.columnST G 0).cancelL (by
    rw [← MIso.mul_assoc, columnST_translate, columnST_translate, columnST_translate, add_assoc])

lemma tau_zero (f : Dew p →+* R) : s.tau s f 0 = 1 :=
  (s.tau s f 0).cancelL (by rw [tau_add, zero_add, MIso.mul_one])

lemma tau_neg (f : Dew p →+* R) (x) :
    s.tau t f (-x) = (t.tau s f x).symm :=
  (t.tau s f x).cancelL (by rw [tau_add, add_neg_cancel, tau_zero, MIso.mul_symm])

lemma tau_cris (h : X.IsCris) (f : Dew p →+* R) (x) :
    s.tau s f x = 1 := by
  obtain ⟨A, B, _, _, g, G, j, k, a, _, hj, e, rfl, rfl, _⟩ :=
    two_stage _ (Dew.ice_inj p) f x 0
  rw [← map_tau, ← MIso.map_one k]
  refine congrArg (fun M : MIso ι ι A => M.map k) (MIso.map_injective hj ?_)
  dsimp only
  rw [map_tau, MIso.map_one, e]
  exact (s.columnST G 0).cancelL (by
    rw [columnST_translate, MIso.mul_one]
    exact s.cris_columnST h ..)

lemma change_seed :
    s.P * s.tau t (Dew.st p) 0 = t.P := by
  have := s.columnST_translate t ((RingHom.id _).comp (toST p))
    (RingHom.id _ (BST.lambda p)) 0
  simpa only [add_zero, columnST_self, MIso.map_id] using! this

end MatRep.Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
