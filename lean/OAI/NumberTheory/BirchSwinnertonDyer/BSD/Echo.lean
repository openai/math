module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskGauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Series

/-!
# Echo of a crystalline period

Express a crystalline period v (of a possibly noncrystalline
representation) in the semistable basis. This gives a column
of unramified coefficients. The continued period matrix sends
this column to the continued v, for any log value. We will use
the resulting description on a small disk in the gauge.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common Hodge Disk Module Filter Function
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open scoped _root_.Matrix

namespace Disk

omit [DecidableEq ι] in
lemma across (f : R →+* S) (M : Matrix ι ι R) (v : ι → R) :
    f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) :=
  funext (f.map_mulVec _ _)

omit [Fintype ι] [DecidableEq ι] in
lemma across_chain (g : S →+* T) (f : R →+* S) (v : ι → R) :
    g ∘ (f ∘ v) = g.comp f ∘ v := rfl

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso.cancelVec (P : MIso ι ι R) {v w} (e : P.val *ᵥ v = P.val *ᵥ w) :
    v = w := by
  rw [← P.inv_val_mulVec v, e, P.inv_val_mulVec]

end Disk

namespace MatRep.Seed

variable (s : X.Seed) (v : Cris (base p) X.V)

def echoST : ι → BST p :=
  s.P.inv *ᵥ (toST p ∘ X.crisCol v)

lemma bdr_echoST :
    algebraMap _ (BDR p) ∘ s.echoST v =
      (s.P.map (algebraMap _ (BDR p))).inv *ᵥ Periods.col p v.val := by
  have col : algebraMap _ (BDR p) ∘ X.crisCol v = Periods.col p v.val :=
    funext (map_crisCol v)
  rw [echoST, across, across_chain, ← IsScalarTower.algebraMap_eq, col]; rfl

lemma move_echoST (g : Gp p) :
    galST g ∘ s.echoST v = (s.move g).echoST v := by
  have e : (algebraMap _ (BDR p)).comp (galST g) =
      (galt g).comp (algebraMap _ _) := RingHom.ext fun a => algebraMap.smul' g a (BDR p)
  have col : ((X.actIso g).map (algebraMap _ (BDR p))).val *ᵥ
      (galt g ∘ Periods.col p v.val) = Periods.col p v.val := act_col (base p) X v g
  apply (BST.inj p).comp_left
  dsimp only
  rw [bdr_echoST, across_chain, e, ← across_chain, bdr_echoST, across, ← MIso.inv_map,
    MIso.map_map, ← col, move_P, moveST, MIso.map_mul, MIso.map_map, MIso.map_map,
    ← IsScalarTower.algebraMap_eq, e, MIso.inv_mul, ← Matrix.mulVec_mulVec, MIso.inv_val_mulVec,
    col]

lemma descent_echoST (i : ι) :
    s.echoST v i ∈ (Dew.st p).range :=
  Dew.descent p (s.eventually_move.mono fun g h => congrFun ((s.move_echoST v g).trans (by rw [h])) i)

/-- Coordinates of v in the seed. -/
@[no_expose] def echo (i : ι) : Dew p := (s.descent_echoST v i).choose

lemma st_echo : Dew.st p ∘ s.echo v = s.echoST v :=
  funext fun i => (s.descent_echoST v i).choose_spec

lemma move_echo (g : Gp p) :
    Dew.gal g ∘ s.echo v = (s.move g).echo v := by
  apply (Dew.inj p).comp_left
  dsimp only
  rw [st_echo, across_chain, Dew.st_gal, ← across_chain, st_echo, move_echoST]

lemma echo_column (f : BCris p →+* R) (x : R) :
    (s.columnST f x).val *ᵥ (f.comp (Dew.ice p) ∘ s.echo v) =
      f ∘ X.crisCol v := by
  have e : (BST.lift f x).comp (Dew.st p) = f.comp (Dew.ice p) := by
    rw [Dew.st, ← RingHom.comp_assoc, bist]
  rw [← e, ← across_chain, st_echo, echoST, across, ← MIso.inv_map, columnST,
    MIso.val_inv_mulVec, across_chain, bist]

lemma phi_echo :
    Dew.phi p 1 ∘ s.echo v = s.phi.echo (X.frob 1 v) := by
  have c : BCris.phi.toRingHom ∘ X.crisCol v = X.crisCol (X.frob 1 v) := by
    refine funext fun i => BCris.inj p ?_
    change algebraMap _ (BDR p) (BCris.phi _) = _
    rw [BCris.algebraMap_phi, map_crisCol, map_crisCol]
    exact col_phi_iter v i 1
  apply (Dew.inj p).comp_left
  dsimp only
  rw [st_echo, across_chain, ← Dew.phi_st, ← across_chain, st_echo, echoST, echoST, across,
    across_chain, phiST_cris, ← across_chain, c]; rfl

lemma spiral_echo (i : ℤ) :
    Dew.phi p i ∘ s.echo v = (s.spiral i).echo (X.frob i v) := by
  induction i using int_induction with
  | h => rw [Dew.phi_zero, spiral_zero, frob, zpow_zero]; rfl
  | hs i =>
    have e : X.frob (i+1) v = X.frob 1 (X.frob i v) := by
      rw [add_comm, frob, zpow_add]; rfl
    rw [e, spiral_next, ← phi_echo, add_comm, Dew.phi_add, ← across_chain]
    have hinj : Injective (Dew.phi p 1) :=
      fun _ _ h => by
        have : (Dew.phi p (-1)).comp (Dew.phi p 1) = RingHom.id _ := by
          rw [← Dew.phi_add, neg_add_cancel, Dew.phi_zero]
        apply show Injective (RingHom.id _) from fun _ _ e => e
        rw [← this, RingHom.comp_apply, RingHom.comp_apply, h]
    exact hinj.comp_left.eq_iff.symm

lemma clouds_echo (c : Cut p) (f : c.M →+* R) (x : R) :
    (s.clouds c f x).val *ᵥ (((f.comp c.inc).comp c.dew) ∘ s.echo v) =
      f ∘ (c.delta ∘ X.crisCol (X.frob (-c.j) v)) := by
  have e := (s.spiral (-c.j)).echo_column (X.frob (-c.j) v)
    (f.comp c.delta) (f c.qscale*x)
  rw [RingHom.comp_assoc, Cut.delta_ice, ← RingHom.comp_assoc, ← across_chain,
    ← spiral_echo, across_chain (Dew.phi p _), ← Dew.phi_add, add_neg_cancel, Dew.phi_zero] at e
  exact e

end MatRep.Seed

namespace MatRep.Desk

variable (A : X.Desk) (s : X.Seed) {c : Cut p} (hi : c.j ≤ A.i)
include hi

lemma series_echo_mer (f : c.M →+* R) (v : Cris (base p) X.V) (x : R) :
    A.gauge s c (f.comp c.inc) x *ᵥ (f.comp c.inc ∘ X.series c A.B v) =
      ((f.comp c.inc).comp c.dew) ∘ s.echo v := by
  apply (s.clouds c f x).cancelVec
  rw [Matrix.mulVec_mulVec, clouds_gauge, Seed.clouds_echo, ← across_chain, A.frame.inc_series hi,
    across, ← MIso.inv_map, MIso.map_map, MIso.val_inv_mulVec]

lemma series_echo (f : c.D →+* R) (v : Cris (base p) X.V) (x : R) :
    A.gauge s c f x *ᵥ (f ∘ X.series c A.B v) =
      f.comp c.dew ∘ s.echo v := by
  obtain ⟨_, _, _, _, g, G, j, k, a, _, hj, e, rfl, rfl, _⟩ := two_stage _ c.inj f x 0
  rw [← map_gauge, ← across_chain, ← across, RingHom.comp_assoc, ← across_chain]
  congr 1
  apply hj.comp_left
  dsimp only
  rw [across, map_gauge, across_chain, across_chain, ← RingHom.comp_assoc, e,
    A.series_echo_mer s hi]

end MatRep.Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
