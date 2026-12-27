module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Cut.Delta

/-!
# Horizontal sections on disks

For a crystalline period v we interpolate its jets on all legs of
the disk below the frame frequency. Any single jet characterizes the
series. Evaluating also defines the period column in nilpotent tests.

For a crystalline representation and a basis of crystalline periods,
these series give an invertible matrix on the disk.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
open Common Hodge Disk Module
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι]
  {X : LocalRep p ι} {B : MIso ι ι (Mer p)} {i j : ℤ} {c : Cut p}

/-! ## Column coordinates and Frobenius -/

/-- Column over B_cris. -/
@[no_expose] def crisCol (X : LocalRep p ι) (v : Cris (base p) X.V) (l : ι) : BCris p :=
  ((BDR.mem_cris_iff p _).mp (v.property.2 (LinearMap.proj l))).choose

lemma map_crisCol (v : Cris (base p) X.V) (l : ι) :
    algebraMap _ (BDR p) (X.crisCol v l) = Periods.col p v.val l :=
  ((BDR.mem_cris_iff p _).mp (v.property.2 (LinearMap.proj l))).choose_spec

abbrev frob (X : LocalRep p ι) (i : ℤ) :=
  Cris.phiEquiv (base p) X.V ^ i

/-- De Rham specialization at leg i. -/
def specialize (X : LocalRep p ι) (i : ℤ) :
    Cris (base p) X.V →ₗ[ℚ_[p]] DR (base p) X.V :=
  (Cris.toDR (base p) X.V).comp (X.frob (-i)).toLinearMap

lemma specialize_val (i : ℤ) (v : Cris (base p) X.V) :
    (X.specialize i v).val = (X.frob (-i) v).val := rfl

lemma specialize_frob (i n : ℤ) (v : Cris (base p) X.V) :
    X.specialize i (X.frob n v) = X.specialize (i - n) v := by
  unfold specialize frob
  rw [neg_sub, sub_eq_add_neg, add_comm n, zpow_add]
  rfl

lemma col_phi_iter (v : Cris (base p) X.V) (l : ι) (n : ℕ) :
    BDR.phi^[n] (Periods.col p v.val l) = Periods.col p (X.frob n v).val l := by
  induction n with
  | zero => rw [frob, Nat.cast_zero, zpow_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, frob, frob, Nat.cast_succ,
      add_comm (n : ℤ) 1, Cris.phiEquiv_zpow_succ]
    rfl

lemma eval_crisCol (hi : i < c.j) (v : Cris (base p) X.V) (l : ι) :
    c.eval hi (c.delta (X.crisCol (X.frob (-c.j) v) l)) =
      Periods.col p (X.specialize i v).val l := by
  let n := (c.j - i).toNat
  rw [c.eval_delta hi n (by unfold n; omega), map_crisCol, col_phi_iter,
    specialize_val, frob, frob, ← LinearEquiv.mul_apply, ← zpow_add,
    show ↑n + -c.j = -i by unfold n; omega]

/-! ## The series -/

private def merSeries (X : LocalRep p ι) (c : Cut p) (B : MIso ι ι (Mer p))
    (v : Cris (base p) X.V) : ι → c.M :=
  (B.map c.mer).inv *ᵥ (c.delta ∘ X.crisCol (X.frob (-c.j) v))

section
variable (h : X.IsFrame j B) (le : c.j ≤ j)
include h le

private lemma eval_merSeries (hi : i < c.j) (v : Cris (base p) X.V) (l : ι) :
    c.eval hi (X.merSeries c B v l) = incPlus p (X.jet i B (X.specialize i v) l) := by
  rw [merSeries, RingHom.map_mulVec, ← MIso.inv_map, MIso.map_map, Cut.eval_mer,
    show c.eval hi ∘ (c.delta ∘ X.crisCol (X.frob (-c.j) v)) = _ from funext (eval_crisCol hi v),
    ← h.map_jet (hi.trans_le le)]
  rfl

private lemma exists_series_val (v : Cris (base p) X.V) :
    ∃ w : ι → c.D, c.inc ∘ w = X.merSeries c B v ∧
      ∀ i (hi : i < c.j), c.leg hi ∘ w = X.jet i B (X.specialize i v) := by
  choose w e using fun l => c.regular (X.merSeries c B v l)
    (fun i hi => ⟨_, (eval_merSeries h le hi v l).symm⟩)
  refine ⟨w, funext e, fun i hi => funext fun l => BDRPlus.inj p ?_⟩
  rw [Function.comp_apply, ← c.eval_inc, e, eval_merSeries h le]

private lemma exists_series :
    ∃ F : Cris (base p) X.V →ₗ[ℚ_[p]] (ι → c.D), ∀ v,
      c.inc ∘ F v = X.merSeries c B v ∧
      ∀ i (hi : i < c.j), c.leg hi ∘ F v = X.jet i B (X.specialize i v) := by
  choose f e g using exists_series_val h le
  let i := c.j - 1
  have hi : i < c.j := by unfold i; omega
  have leg (v l) : c.leg hi (f v l) = X.jet i B (X.specialize i v) l := congrFun (g v i hi) l
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, fun v => ⟨e v, g v⟩⟩
  · exact fun v w => funext fun l => c.leg_injective hi (by
      rw [Pi.add_apply, map_add, leg, leg, leg, map_add, map_add]; rfl)
  · intro a v; change f (a • v) = a • f v
    exact funext fun l => c.leg_injective hi (by
      rw [Pi.smul_apply, Algebra.smul_def, map_mul, leg, leg, Cut.leg_algebraMap,
        map_smul, map_smul, Pi.smul_apply, Algebra.smul_def])

end

/-- Crystalline period column on a disk. -/
@[no_expose] def series (X : LocalRep p ι) (c : Cut p) (B : MIso ι ι (Mer p)) :
    Cris (base p) X.V →ₗ[ℚ_[p]] (ι → c.D) :=
  Classical.epsilon fun F => ∀ v, c.inc ∘ F v = X.merSeries c B v ∧
    ∀ i (hi : i < c.j), c.leg hi ∘ F v = X.jet i B (X.specialize i v)

namespace IsFrame
variable (h : X.IsFrame j B) (le : c.j ≤ j)
include h le

lemma inc_series (v : Cris (base p) X.V) :
    c.inc ∘ X.series c B v =
      (B.map c.mer).inv *ᵥ (c.delta ∘ X.crisCol (X.frob (-c.j) v)) :=
  (Classical.epsilon_spec (exists_series h le) v).1

lemma leg_series (hi : i < c.j) (v : Cris (base p) X.V) :
    c.leg hi ∘ X.series c B v = X.jet i B (X.specialize i v) :=
  (Classical.epsilon_spec (exists_series h le) v).2 i hi

lemma res_series {d : Cut p} (le' : d.j ≤ j) (g : c.D →+* d.D) (hg : g.comp c.of = d.of)
    (v : Cris (base p) X.V) : g ∘ X.series c B v = X.series d B v := by
  let i := min c.j d.j - 1
  have hic : i < c.j := by unfold i; omega
  have hid : i < d.j := by unfold i; omega
  have eq := c.leg_unique hic ((d.leg hid).comp g) (fun a => by
    rw [RingHom.comp_apply, show g (c.of a) = _ from RingHom.congr_fun hg a, Cut.leg_of])
  refine (d.leg_injective hid).comp_left ?_
  dsimp only
  rw [h.leg_series le' hid, ← h.leg_series le hic, eq]
  rfl

end IsFrame

/-! ## Nilpotent tests -/

variable {R : Type} [CommRing R]

private lemma IsFrame.eq_aux (h : X.IsFrame j B) {d : Cut p} (le : c.j ≤ j) (le' : d.j ≤ j)
    (r : d.a ≤ c.a) (g : c.D →+* R) (g' : d.D →+* R)
    (e : g.comp c.of = g'.comp d.of) (hz : IsNilpotent (g (c.of (AInf.z p))))
    (v : Cris (base p) X.V) :
    g ∘ X.series c B v = g' ∘ X.series d B v := by
  let res := Disc.res p c.rad d.rad (zPow_dvd p r)
  have hr : res.comp c.of = d.of := RingHom.ext (Disc.res_of _ _ _ _)
  have eq : g = g'.comp res :=
    c.visible_z.thick.ext_nil c.visible_z.reg
      (fun a => RingHom.congr_fun (show g.comp c.of = (g'.comp res).comp c.of by
        rw [e, RingHom.comp_assoc, hr]) a) hz
  rw [eq, ← h.res_series le le' res hr]
  rfl

/-- Implementation of the period column at nilpotent z. -/
@[no_expose] def periodImpl (X : LocalRep p ι) (j : ℤ) (B : MIso ι ι (Mer p))
    (f : AInf p →+* R) : Cris (base p) X.V →+ (ι → R) :=
  Classical.epsilon fun P => ∀ c : Cut p, c.j ≤ j → ∀ g : c.D →+* R, g.comp c.of = f →
    ∀ v, g ∘ X.series c B v = P v

lemma IsFrame.periodImpl_eq (h : X.IsFrame j B) (le : c.j ≤ j) (g : c.D →+* R)
    (hz : IsNilpotent (g (c.of (AInf.z p)))) (v : Cris (base p) X.V) :
    g ∘ X.series c B v = X.periodImpl j B (g.comp c.of) v := by
  unfold periodImpl
  refine Classical.epsilon_spec (p := fun P : Cris (base p) X.V →+ (ι → R) =>
    ∀ d : Cut p, d.j ≤ j → ∀ k : d.D →+* R, k.comp d.of = g.comp c.of →
      ∀ v, k ∘ X.series d B v = P v) ?_ c le g rfl v
  let P : Cris (base p) X.V →+ (ι → R) := {
    toFun := fun v => g ∘ X.series c B v
    map_zero' := by rw [map_zero]; exact funext fun _ => map_zero g
    map_add' := fun v w => by rw [map_add]; exact funext fun _ => map_add g ..
  }
  refine ⟨P, fun d le' k e v => ?_⟩
  rcases le_total d.a c.a with r|r
  · exact (h.eq_aux le le' r g k e.symm hz v).symm
  · exact h.eq_aux le' le r k g e
      (by change IsNilpotent ((k.comp d.of) _); rw [e]; exact hz) v

/-! ## Invertible period matrices -/

variable [Fintype κ] [DecidableEq κ]

lemma IsCris.exists_crisIso (h : X.IsCris) (b : Basis κ ℚ_[p] (Cris (base p) X.V)) :
    ∃ P : MIso ι κ (BCris p), ∀ k, P.val.col k = X.crisCol (b k) := by
  have lifts : (X.colIso .cris (base p) b h.adm).Descends (algebraMap (BCris p) (BDR p)) :=
    .of_injective (BCris.inj p)
      (.of_entry fun l k => (BDR.mem_cris_iff p _).mp (val_colIso_mem .cris (base p) X b h.adm l k))
      (.of_entry fun l k => (BDR.mem_cris_iff p _).mp (inv_colIso_mem .cris (base p) X b h.adm l k))
  obtain ⟨P, e⟩ := lifts
  refine ⟨P, fun k => funext fun l => BCris.inj p ?_⟩
  rw [map_crisCol]
  change (P.map (algebraMap _ (BDR p))).val l k = _
  rw [e, val_colIso]; rfl

lemma IsFrame.exists_seriesIso (h : X.IsFrame j B) (le : c.j ≤ j) (hX : X.IsCris)
    (b : Basis κ ℚ_[p] (Cris (base p) X.V)) :
    ∃ F : MIso ι κ c.D, ∀ k, F.val.col k = X.series c B (b k) := by
  obtain ⟨P, he⟩ := hX.exists_crisIso (b.map (X.frob (-c.j)))
  have col (k) : (P.map c.delta).val.col k =
      c.delta ∘ X.crisCol (X.frob (-c.j) (b k)) := by
    change c.delta ∘ P.val.col k = _
    rw [he, Basis.map_apply]
  have legs (i) (hi : i < c.j) : X.IsPeriods ((P.map c.delta).map (c.eval hi)) := by
    let v := fun k => X.specialize i (b k)
    have val : ((P.map c.delta).map (c.eval hi)).val = X.columns .dr (base p) v := by
      refine Matrix.ext fun l k => ?_
      change c.eval hi ((P.map c.delta).val.col k l) = _
      rw [col]; exact eval_crisCol ..
    intro g
    apply MIso.ext
    rw [MIso.val_mul, MIso.val_map, MIso.val_map, val]
    exact X.columns_gal .dr (base p) v g
  obtain ⟨F, e⟩ := c.descends_iso ((B.map c.mer).symm * P.map c.delta) (fun i hi => by
    rw [MIso.map_mul, MIso.map_symm, B.map_map, Cut.eval_mer]
    exact h.low (legs i hi) (hi.trans_le le))
  refine ⟨F, fun k => c.inj.comp_left ?_⟩
  change (F.map c.inc).val.col k = c.inc ∘ X.series c B (b k)
  rw [e, h.inc_series le, ← col]; rfl

/-! ## Behavior on maps -/

variable {Y : LocalRep p κ} {C : MIso κ κ (Mer p)} {A : Matrix κ ι ℤ_[p]}
    {F : Matrix κ ι (AInf p)} {w : AInf p} {k : ℤ}

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.map_mulVec_eq
    {R S : Type*} [CommRing R] [CommRing S] {M : Matrix κ ι R} {v : ι → R} {u : κ → R} {a : R}
    (f : R →+* S) :
    f ∘ (M *ᵥ v) = f ∘ (a • u) ↔
      M.map f *ᵥ (f ∘ v) = f a • (f ∘ u) := by
  rw [show f ∘ (M *ᵥ v) = _ from funext (f.map_mulVec M v),
    show f ∘ (a • u) = f a • (f ∘ u) from funext fun _ => map_mul f ..]

lemma IsEquivariant.specialize_map (hA : X.IsEquivariant Y A)
    (i : ℤ) (v : Cris (base p) X.V) :
    Y.specialize i (Cris.map (base p) hA.Vhom v) =
      DR.map (base p) hA.Vhom (X.specialize i v) := by
  apply D.ext; rw [specialize_val, frob, Cris.phiEquiv_zpow_map]; rfl

namespace IsEquivariant
variable (hA : X.IsEquivariant Y A)
  (h : X.IsFrame j B) (h' : Y.IsFrame k C)
  (hF : F.map (Mer.of p) =
      Mer.of p w • (C.inv * A.map (algebraMap _ (Mer p)) * B.val))
include hA h h' hF

lemma jet_clear (hi : i < j) (hi' : i < k) (v : DR (base p) X.V) :
    F.map (legPlus p i) *ᵥ X.jet i B v =
      legPlus p i w • Y.jet i C (DR.map (base p) hA.Vhom v) := by
  have e : (F.map (legPlus p i)).map (incPlus p) = (F.map (Mer.of p)).map (Mer.eval p i) :=
    Matrix.ext fun _ _ => (Mer.eval_of ..).symm
  have a : (A.map (algebraMap _ (Mer p))).map (Mer.eval p i) =
      A.map (algebraMap _ (BDR p)) :=
    Matrix.ext fun _ _ => Mer.eval_algebraMap ..
  refine (BDRPlus.inj p).comp_left ((map_mulVec_eq (incPlus p)).mpr ?_)
  rw [e, hF, map_scale, Matrix.smul_mulVec, Matrix.map_mul, Matrix.map_mul,
    ← MIso.inv_map, a, ← MIso.val_map, h.map_jet hi, h'.map_jet hi',
    ← Matrix.mulVec_mulVec, MIso.val_inv_mulVec, ← Matrix.mulVec_mulVec,
    ← hA.col_map (K := base p) (k := .dr) v, Mer.eval_of]

lemma series_clear (le : c.j ≤ j) (le' : c.j ≤ k) (v : Cris (base p) X.V) :
    F.map c.of *ᵥ X.series c B v =
      c.of w • Y.series c C (Cris.map (base p) hA.Vhom v) := by
  have hi : c.j - 1 < c.j := by omega
  refine (c.leg_injective hi).comp_left ((map_mulVec_eq _).mpr ?_)
  rw [show (F.map c.of).map (c.leg hi) = F.map (legPlus p _) from
      Matrix.ext fun _ _ => c.leg_of hi _,
    h.leg_series le hi, h'.leg_series le' hi, c.leg_of, hA.specialize_map]
  exact hA.jet_clear h h' hF (hi.trans_le le) (hi.trans_le le') _

end IsEquivariant

lemma frob_fixed {v : Cris (base p) X.V} (hv : Cris.phi (base p) X.V v = v)
    (n : ℤ) : X.frob n v = v := by
  induction n using int_induction with
  | h => rw [frob, zpow_zero]; rfl
  | hs n =>
    rw [add_comm n 1]
    have e : X.frob (1+n) v = Cris.phi (base p) X.V (X.frob n v) :=
      Cris.phiEquiv_zpow_succ ..
    rw [e]; exact (by rw [← (Cris.bijective_phi _ _).injective.eq_iff, hv])

lemma specialize_fixed {v : Cris (base p) X.V} (hv : Cris.phi (base p) X.V v = v)
    (i : ℤ) : X.specialize i v = Cris.toDR (base p) X.V v := by
  apply D.ext; rw [specialize_val, frob_fixed hv]; rfl

lemma IsFrame.series_pure (h : X.IsFrame j B) (le : c.j ≤ j)
    {v : Cris (base p) X.V} {x : ι → ℤ_[p]}
    (hv : v.val = Periods.pure p _ (algebraMap _ _ ∘ x)) {a : ι → AInf p}
    (ha : Mer.of p ∘ a = B.inv *ᵥ (algebraMap _ _ ∘ x)) :
    X.series c B v = c.of ∘ a := by
  have fix : Cris.phi (base p) X.V v = v := by
    apply D.ext
    rw [Cris.val_phi, hv]
    exact Periods.ext fun _ => BDR.phi_padic _
  have hi : c.j - 1 < c.j := by omega
  refine (c.leg_injective hi).comp_left ?_
  dsimp only
  rw [h.leg_series le hi, specialize_fixed fix]
  apply jet_eq
  have e : Periods.col p v.val =
      Mer.eval p (c.j-1) ∘ algebraMap _ _ ∘ x := by
    rw [hv, Periods.col_pure]
    funext l
    simp only [Function.comp_apply, Mer.eval_algebraMap, ← IsScalarTower.algebraMap_apply]
  change _ = _ *ᵥ Periods.col p v.val
  rw [e, MIso.inv_map]
  funext l
  rw [← RingHom.map_mulVec, ←ha, Function.comp_apply (f := (Mer.of p)),
    Mer.eval_of, Function.comp_apply, Function.comp_apply, Function.comp_apply, c.leg_of]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
