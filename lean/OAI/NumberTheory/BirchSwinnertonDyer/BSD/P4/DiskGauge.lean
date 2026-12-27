module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskDiagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules

/-!
# Gauge: the embedding of a frame in period coordinates

We work in the weight range [0,w]. At small radii (all legs below
the frame frequency) the gauge and its inverse are regular by
the pole test. At any radius we can accordingly use period coordinates
as a reference frame at some high frequency. Thus we get for the
gauge matrix at every frequency:

* regularity;
* the denominator (product of intervening ξ to exponent w) kills
  the cokernel;
* the comparison at all legs (full de Rham lattice, respectively
  diagonal description, according to frequency).

We keep the log value as a variable throughout; the dependence is
polynomial via the τ-matrix.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Hodge Disk Module Filter Function
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Disk

/-! ## Denominators -/

def Denom (M : Matrix ι ι R) (d : R) : Prop :=
  ∃ N, M*N = d • 1 ∧ N*M = d • 1

namespace Denom
variable {M : Matrix ι ι R} {d : R}

lemma map (h : Denom M d) (f : R →+* S) : Denom (M.map f) (f d) := by
  obtain ⟨N,h,k⟩ := h
  have e := Matrix.map_one (n := ι) f (map_zero f) (map_one f)
  exact ⟨N.map f, by rw [← Matrix.map_mul, h, map_scale, e], by rw [← Matrix.map_mul, k, map_scale, e]⟩

lemma prepend (h : Denom M d) (P : MIso ι ι R) : Denom (P.val * M) d := by
  obtain ⟨N,h,k⟩ := h
  exact ⟨N * P.inv, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, P.val_inv],
    by rw [Matrix.mul_assoc, P.inv_val_mul, k]⟩

lemma cancel (h : Denom M d) (reg : IsRegular d) {X Y : Matrix ι ι R} (e : M*X = M*Y) : X = Y := by
  obtain ⟨N,_,h⟩ := h
  have eq := congrArg (N * ·) e
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.one_mul] at eq
  exact cancel_scale reg eq

lemma unit (h : Denom M d) (u : IsUnit d) : IsUnit M := by
  obtain ⟨N,h,_⟩ := h
  have : M * ((u.unit⁻¹).val • N) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, u.val_inv_mul, one_smul]
  exact ⟨⟨_,_,this,mul_eq_one_comm.mp this⟩, rfl⟩

lemma of_generic (f : R →+* S) (hf : Injective f) (P : MIso ι ι S)
    (e : M.map f = P.val) (g : (f d • P.inv).Descends f) :
    Denom M d := by
  obtain ⟨N,n⟩ := g
  refine ⟨N, Matrix.map_injective hf ?_, Matrix.map_injective hf ?_⟩
  all_goals
    dsimp only
    rw [Matrix.map_mul, e, n, map_scale, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [Matrix.mul_smul, P.val_inv]
  · rw [Matrix.smul_mul, P.inv_val]

end Denom

lemma map_chain {α β : Type} (M : Matrix α β R) (f : R →+* S) (g : S →+* T) :
    (M.map f).map g = M.map (g.comp f) := rfl

lemma Cut.inc_mer (c : Cut p) :
    c.inc.comp c.of = c.mer.comp (Mer.of p) :=
  RingHom.ext fun _ => (c.mer_of _).symm

lemma Cut.eval_plus (c : Cut p) {i} (hi : i < c.j) :
    (c.eval hi).comp c.inc = (incPlus p).comp (c.leg hi) :=
  RingHom.ext (c.eval_inc hi)

end Disk

namespace MatRep

/-- A frame with weight bounds. -/
structure Desk (X : LocalRep p ι) where
  i : ℤ
  B : MIso ι ι (Mer p)
  frame : X.IsFrame i B
  w : ℕ
  weights : X.DRWeights 0 w

namespace Desk
variable (A : X.Desk) (s t : X.Seed) (c : Cut p)

include A in
lemma exists_at (i : ℤ) : ∃ H : X.Desk, H.i = i :=
  ⟨⟨i, _, A.frame.isDR.isFrame i, A.w, A.weights⟩, rfl⟩

def den (j : ℤ) : AInf p := AInf.xiProd p A.i j ^ A.w

lemma den_one {j} (h : j ≤ A.i) : A.den j = 1 := by
  simp [den, AInf.xiProd, Finset.Ico_eq_empty_of_le h]

lemma step (H : X.Desk) (le : A.i ≤ H.i) :
    ∃ U : Matrix ι ι (AInf p), U.map (Mer.of p) = H.B.inv * A.B.val ∧ Denom U (A.den H.i) := by
  obtain ⟨U,h⟩ := A.frame.inc H.frame le A.weights
  exact ⟨U,h,.of_generic _ (Mer.of_injective p) (H.B.symm * A.B) h (A.frame.dec H.frame le A.weights)⟩

/-- Gauge at zero log, over the meromorphic disk. -/
def raw : MIso ι ι c.M :=
  (s.clouds c (RingHom.id _) 0).symm * A.B.map c.mer

lemma clouds_raw (f : c.M →+* R) :
    s.clouds c f 0 * (A.raw s c).map f = A.B.map (f.comp c.mer) := by
  rw [raw, MIso.map_mul, MIso.map_symm, Seed.map_clouds, map_zero, RingHom.comp_id,
    MIso.mul_symm_mul, MIso.map_map]

lemma raw_small (hi : c.j ≤ A.i) : (A.raw s c).Descends c.inc := by
  obtain ⟨b,_⟩ := s.dr.exists_adapted
  refine (c.descends_iso _ fun i lt => ?_)
  rw [raw, MIso.map_mul, MIso.map_symm, Seed.map_clouds, RingHom.comp_id, map_zero, MIso.map_map,
    Cut.eval_mer]
  refine (A.frame.low (s.dr.isPeriods b) (lt.trans_le hi)).trans ?_ |>.symm.descends
  have mid : (s.dr.lambda b).SameLattice (incPlus p)
      (s.clouds c (c.eval lt) (incPlus p (logLeg p i))) := by
    rw [Seed.clouds_leg]
    exact ⟨((s.spiral (-i)).land b).map (algebraMap _ _), by
      rw [MIso.map_map, ← IsScalarTower.algebraMap_eq, Seed.map_land]; rfl⟩
  have tr := s.translate_clouds s c (c.eval lt) (incPlus p (logLeg p i)) (-incPlus p (logLeg p i))
  rw [add_neg_cancel] at tr
  rw [← tr]
  exact mid.trans (.of_mul _ ⟨s.tau s ((c.leg lt).comp c.dew) (-logLeg p i), by
    rw [Seed.map_tau, map_neg, Cut.eval_plus, RingHom.comp_assoc]⟩)

lemma raw_step (H : X.Desk) {U : Matrix ι ι (AInf p)}
    (e : U.map (Mer.of p) = H.B.inv * A.B.val) :
    (A.raw s c).val = (H.raw s c).val * (U.map c.of).map c.inc := by
  rw [raw, raw, MIso.val_mul, MIso.val_mul, map_chain, Cut.inc_mer, ← map_chain, e,
    Matrix.map_mul, ← MIso.inv_map, ← MIso.val_map, Matrix.mul_assoc, MIso.val_inv_mul]

lemma exists_gauge :
    ∃ G : Matrix ι ι c.D, G.map c.inc = (A.raw s c).val ∧ Denom G (c.of (A.den c.j)) := by
  obtain ⟨H,hh⟩ := A.exists_at (max A.i c.j)
  obtain ⟨P,e⟩ := H.raw_small s c (hh ▸ le_max_right ..)
  obtain ⟨U,u,d⟩ := A.step H (hh ▸ le_max_left ..)
  have eq : A.den c.j = A.den H.i := by
    rw [hh]
    rcases le_total A.i c.j with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h, A.den_one h, A.den_one le_rfl]
  rw [eq]
  exact ⟨P.val * U.map c.of, by rw [A.raw_step s c H u, Matrix.map_mul, ← MIso.val_map, e],
    (d.map c.of).prepend P⟩

/-- Gauge on the disk at log zero. -/
@[no_expose] def pad : Matrix ι ι c.D :=
  (A.exists_gauge s c).choose

lemma map_pad : (A.pad s c).map c.inc = (A.raw s c).val :=
  (A.exists_gauge s c).choose_spec.1

lemma den_pad : Denom (A.pad s c) (c.of (A.den c.j)) :=
  (A.exists_gauge s c).choose_spec.2

lemma tau_pad : (s.tau t c.dew 0).val * A.pad t c = A.pad s c := by
  apply Matrix.map_injective c.inj
  dsimp only
  rw [Matrix.map_mul, map_pad, map_pad, ← MIso.val_map, Seed.map_tau, map_zero, ← MIso.val_mul]
  apply congrArg MIso.val
  have e := s.translate_clouds t c (RingHom.id _) 0 0
  rw [RingHom.id_comp, add_zero] at e
  rw [raw, raw, ← e, MIso.symm_mul, MIso.mul_assoc, MIso.mul_symm_mul]

lemma pad_step (H : X.Desk) {U : Matrix ι ι (AInf p)}
    (e : U.map (Mer.of p) = H.B.inv * A.B.val) :
    A.pad s c = H.pad s c * U.map c.of := by
  apply Matrix.map_injective c.inj
  dsimp only
  rw [Matrix.map_mul, map_pad, map_pad, A.raw_step s c H e]

/-- Gauge in any specialization of the disk and at any log value. -/
def gauge (f : c.D →+* R) (x : R) : Matrix ι ι R :=
  (s.tau s (f.comp c.dew) (-x)).val * (A.pad s c).map f

lemma map_gauge (f : c.D →+* R) (x) (g : R →+* S) :
    (A.gauge s c f x).map g = A.gauge s c (g.comp f) (g x) := by
  rw [gauge, Matrix.map_mul, ← MIso.val_map, Seed.map_tau, map_neg]; rfl

lemma gauge_zero (f : c.D →+* R) :
    A.gauge s c f 0 = (A.pad s c).map f := by
  rw [gauge, neg_zero, Seed.tau_zero, MIso.val_one, Matrix.one_mul]

lemma gauge_cris (h : X.IsCris) (f : c.D →+* R) (x) :
    A.gauge s c f x = A.gauge s c f 0 := by
  rw [gauge_zero, gauge, Seed.tau_cris s h, MIso.val_one, Matrix.one_mul]

lemma den_gauge (f : c.D →+* R) (x) :
    Denom (A.gauge s c f x) (f (c.of (A.den c.j))) :=
  ((A.den_pad s c).map f).prepend _

lemma unit_gauge (hi : c.j ≤ A.i) (f : c.D →+* R) (x) :
    IsUnit (A.gauge s c f x) :=
  (A.den_gauge s c f x).unit (by rw [A.den_one hi, map_one, map_one]; exact isUnit_one)

lemma translate_gauge (f : c.D →+* R) (x y) :
    (s.tau t (f.comp c.dew) y).val * A.gauge t c f (x+y) = A.gauge s c f x := by
  rw [gauge, gauge, ← Matrix.mul_assoc, ← MIso.val_mul, Seed.tau_add,
    neg_add_rev, add_neg_cancel_left, ← A.tau_pad s t, Matrix.map_mul, ← MIso.val_map,
    Seed.map_tau, map_zero, ← Matrix.mul_assoc, ← MIso.val_mul, Seed.tau_add, add_zero]

lemma clouds_gauge (f : c.M →+* R) (x) :
    (s.clouds c f x).val * A.gauge s c (f.comp c.inc) x = (A.B.map (f.comp c.mer)).val := by
  rw [gauge, ← Matrix.mul_assoc, ← MIso.val_mul, Seed.translate_clouds, add_neg_cancel,
    ← map_chain, map_pad, ← MIso.val_map, ← MIso.val_mul, clouds_raw]

lemma gauge_step (H : X.Desk) {U : Matrix ι ι (AInf p)}
    (e : U.map (Mer.of p) = H.B.inv * A.B.val) (f : c.D →+* R) (x) :
    A.gauge s c f x = H.gauge s c f x * U.map (f.comp c.of) := by
  rw [gauge, gauge, A.pad_step s c H e, Matrix.map_mul, map_chain, Matrix.mul_assoc]

/-! ## Legs -/

variable {i : ℤ}

/-- Gauge *is* jet inverse at a low leg, in the basis given by
the specialization of the seed. -/
lemma gauge_low (hi : i < c.j) (low : i < A.i) (b : X.DChart) :
    (((s.spiral (-i)).land b).map (algebraMap _ (BDRPlus p))).val *
      A.gauge s c (c.leg hi) (logLeg p i) =
        (A.frame.jetIso low b).inv := by
  apply Matrix.map_injective (BDRPlus.inj p)
  dsimp only
  rw [Matrix.map_mul, ← MIso.val_map, MIso.map_map, ← IsScalarTower.algebraMap_eq,
    Seed.map_land, Seed.terrain, map_gauge, ← MIso.inv_map, IsFrame.map_jetIso, MIso.inv_mul,
    ← Seed.clouds_leg s c hi, ← c.eval_plus hi, MIso.val_mul, Matrix.mul_assoc, clouds_gauge,
    Cut.eval_mer]; rfl

/-- Diagonal calculation at intervening legs. -/
lemma gauge_high (hi : i < c.j) (high : A.i ≤ i) {b : X.DChart} {w : ι → ℤ}
    (hb : DR.Adapted (K := base p) b w) :
    ∃ K : MIso ι ι (BDRPlus p),
    (((s.spiral (-i)).land b).map (algebraMap _ (BDRPlus p))).val *
      A.gauge s c (c.leg hi) (logLeg p i) =
        weightDiag (legPlus p i (AInf.xi p i)) w * K.val := by
  obtain ⟨H,e⟩ := A.exists_at c.j
  have lt : i < H.i := e ▸ hi
  obtain ⟨U,h,_⟩ := A.step H (high.trans lt.le)
  obtain ⟨K,k⟩ := H.frame.jet_transition_diagonal lt hb A.frame high h
    (fun l => ((hb.weights_iff.mp A.weights.weights) l).1) (legPlus_xi_assoc p i)
  have f : (c.leg hi).comp c.of = legPlus p i := RingHom.ext (c.leg_of hi)
  exact ⟨K, by rw [A.gauge_step s c H h, f, ← Matrix.mul_assoc, H.gauge_low s c hi lt, k,
    Matrix.mul_assoc (H.frame.jetIso lt b).val, MIso.inv_val_mul]⟩

/-! ## Compatibility -/

variable {c} {d : Cut p} (h : d.a ≤ c.a)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Cut.res_dew :
    (Cut.res h).comp c.dew = d.dew :=
  Dew.ext p fun _ => by rw [RingHom.comp_apply, Cut.dew_of, Cut.dew_of, Cut.res_of]

lemma res_pad : (A.pad s c).map (Cut.res h) = A.pad s d := by
  let i := min (min c.j d.j) A.i - 1
  have hic : i < c.j := by unfold i; omega
  have hid : i < d.j := by unfold i; omega
  have low : i < A.i := by unfold i; omega
  obtain ⟨b,_⟩ := s.dr.exists_adapted
  have eq := c.leg_unique hic ((d.leg hid).comp (Cut.res h)) (fun _ => by
    rw [RingHom.comp_apply, Cut.res_of, Cut.leg_of])
  have g := (A.gauge_low s c hic low b).trans (A.gauge_low s d hid low b).symm
  have g := MIso.val_mul_cancel _ g
  rw [gauge, gauge, eq, RingHom.comp_assoc, Cut.res_dew] at g
  apply Matrix.map_injective (d.leg_injective hid)
  dsimp only
  rw [map_chain]
  exact MIso.val_mul_cancel _ g

lemma res_gauge (f : d.D →+* R) (x) :
    A.gauge s c (f.comp (Cut.res h)) x = A.gauge s d f x := by
  rw [gauge, gauge, RingHom.comp_assoc, Cut.res_dew, ← map_chain, res_pad]

end Desk
end MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
