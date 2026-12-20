module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Skeleton
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Bounds
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Bridge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Weil
import OAI.AlgebraicGeometry.FunctionFieldBSD.CellularTrace.Access
import OAI.AlgebraicGeometry.FunctionFieldBSD.CellularTrace.Voyage
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.MonodromyTheory
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.FixEquiv
import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine

/-!
# Trace calculation on a test

Excise the boundary from the smooth projective curve's count
to get the count from ports. In detail:

1. Send the compact tower to the ordinary tower of this curve,
   with boundary tower from disks using the bank row. Compute
   rational traces; boundary from finite levels.
2. Interior port contribution from the same local calculation
   at fibers.
3. Combine counts via the semilinear Weil formula; conclude
   using regular tests.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Function OAI.NumberTheory.Transcendence Deep
open _root_.AlgebraicGeometry CategoryTheory

namespace Test
open La Sea

lemma repeat_trace {S : Site} (D : Obs S) (r n) (A) :
    (repeatObs D r).trace n (.id A) = ztr n (D.iter r A) := by
  rw [Obs.trace, Obs.id]
  rfl

variable {p ℓ r : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

abbrev et (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}} (f : X ⟶ X) (i : ℤ) :
    TowerAct.{1} ℓ where
  T := Et.tower X ℓ i
  op := Et.pullTower ℓ i f

namespace Voyage

variable {P : Packet p ℓ} (v : Voyage P r)

abbrev total (i : ℤ) := et ℓ v.S.total i
abbrev disk (d : Bool) := et ℓ (v.S.XD d) 0
abbrev boundary := TowerAct.pi v.disk

lemma disk_lattice (d) : (v.disk d).T.IsLattice := by
  have hf (n) : Finite (Et.tower (v.M.XD d) ℓ 0 n) := v.M.XD_finite (ZMod (ℓ^n)) d 0
  exact lattice_zero _ (fun n => v.M.XD_vanish _ d (by decide))

lemma disk_fine (d) : (v.disk d).Fine :=
  TowerAct.fine_of_lattice (v.disk_lattice d)

section Excision
variable [BridgeTheory]

abbrev Z (ℓ n : ℕ) := ZMod (ℓ^n)
abbrev bankReduce {n m : ℕ} (h : n ≤ m) := v.M.post ((ATower.base ℓ).map h)
abbrev bankAction (n : ℕ) := v.S.pull (Z ℓ n)
abbrev bridge (i : ℤ) (n : ℕ) := v.M.bridge (v.w n) i

lemma red_compat (i : ℤ) {n m} (h : n ≤ m) (x) :
    v.bridge i n ((P.compact r i).T.map h x) = (v.bankReduce h).C.H i (v.bridge i m x) :=
  v.M.bridge_post _ _ _ (Sea.map (P.map h)) (v.red h) i x

lemma action_compat (i : ℤ) (n) (x) :
    v.bridge i n ((P.compact r i).op.f n x) = (v.bankAction n).C.H i (v.bridge i n x) := by
  have s : v.S.post (.id (Z ℓ n)) = v.bankAction n := by
    refine Sel.Bank.Hom.ext ?_ (fun _ => ?_)
    all_goals
      change (Et.post _ (.id _)).comp _ = _
      rw [Et.post_id, Cx.Hom.id_comp]
  rw [← P.spin_eq, ← s]
  exact v.M.bridge_sail _ _ _ _ _ (fun _ => Geom.comp_id _) (v.run n) i x

def project (i : ℤ) : (P.compact r i).T.Hom (v.total i).T where
  f n := v.M.project (v.w n) i
  comm h x := ((v.bankReduce h).project _ _ (v.red_compat i h x)).symm

lemma project_op (i : ℤ) (n) (x) :
    (v.project i).f n ((P.compact r i).op.f n x) = (v.total i).op.f n ((v.project i).f n x) :=
  (v.bankAction n).project (v.bridge i n) (v.bridge i n) (v.action_compat i n x)

def shore : (v.total 0).T.Hom v.boundary.T where
  f n := v.M.shore (Z ℓ n)
  comm h x := ((v.bankReduce h).toRim x).symm

def fromShore : v.boundary.T.Hom (P.compact r 1).T where
  f n := v.M.fromShore (v.w n)
  comm h x := ((v.bankReduce h).fromRim (v.bridge 1 _) (v.bridge 1 _) _ (v.red_compat 1 h) x).symm

lemma excise (h : Bounds p ℓ) (hf : (P.compact r 1).Fine) :
    -(P.compact r 1).tr + (P.compact r 2).tr =
      (v.total 0).tr - (v.total 1).tr + (v.total 2).tr - v.boundary.tr := by
  have hi : (P.compact r 2).tr = (v.total 2).tr :=
    TowerAct.tr_of_bijective (v.project 2)
      (fun n => v.M.project_bijective (v.w n) (by decide)) (v.project_op 2)
  obtain ⟨_,_,lo⟩ := TowerAct.four (A := v.total 0) (B := v.boundary) (D := v.total 1)
    (TowerAct.fine_pi _ v.disk_fine) hf v.shore v.fromShore (v.project 1)
    (fun n => v.M.compact_low (v.w n)
      (h.compact_zero n ((P.lisse n).pull _) 0 (by decide) (by decide)))
    (fun n => (v.bankAction n).toRim)
    (fun n => (v.bankAction n).fromRim (v.bridge 1 n) (v.bridge 1 n) _ (v.action_compat 1 n))
    (v.project_op 1)
  rw [hi, ← lo]
  abel

end Excision

abbrev edgeCount (d) := Nat.card (Hits v.M.f ((C p).edge d) v.S.total (σ p r).toRingHom)

lemma wind_iso (p r : ℕ) [Fact p.Prime] : IsIso (Sp.map (σ p r).toRingHom) :=
  ⟨Sp.map (σ p r).symm.toRingHom, by simp [← Sp.map_comp], by simp [← Sp.map_comp]⟩

lemma disk_trace (d) : (v.disk d).tr = v.edgeCount d := by
  have := wind_iso p r
  exact TowerAct.cast_tr (v.disk_lattice d) _ (fun n =>
    Slot.trace (.of_hasPullback ..) (shore_strict _) rfl
      (v.S.XD_fst _) (v.S.XD_snd _) (Shore.inc_rot _) _)

lemma boundary_trace : v.boundary.tr = ((∑ d, v.edgeCount d : ℕ) : ℚ_[ℓ]) := by
  rw [boundary, TowerAct.tr_pi _ v.disk_fine]
  simp_rw [v.disk_trace, Nat.cast_sum]

abbrev hit (x : Station p r) := Nat.card (Hits v.g x.val v.S.main (σ p r).toRingHom)

variable [BridgeTheory]
open Limits

lemma port_trace (x : Station p r) (n : ℕ) :
    (portObs x).trace (ℓ^n) (P.deck n) = v.hit x := by
  have := wind_iso p r
  let l := pullback.fst v.g x.val
  let q := pullback.snd v.g x.val
  let s := Sp.map (σ p r).toRingHom
  have pb : IsPullback l q v.g x.val := .of_hasPullback ..
  obtain ⟨u, hl, hq⟩ := pb.exists_lift (l ≫ v.S.main) (q ≫ s) (by
    rw [Category.assoc, ← v.S.main_comm, ← Category.assoc, pb.w, Category.assoc, x.property.2,
      Category.assoc])
  have center : IsStrictCenter (𝟙 (Sp (k p)) default) := isStrictCenter_field _
  rw [trace_test]
  refine Eq.trans ?_ (Slot.trace pb center (Category.id_comp x.val) hl hq (by simp [s]) _)
  obtain ⟨t, ht⟩ := (v.w n).exists_pull pb _ rfl (berth_pull x _)
  refine ztr_conj ((Slot.zfree pb center _).of_equiv (t.shapiro 0).symm)
    (e := (t.shapiro 0).toAddMonoidHom) (t.shapiro 0).bijective ?_
  have align : t.Align t (portTest x (P.deck n)) u (.id _) := by
    apply ht.of_comp (berth_pull x _)
    · rw [portTest, AbSh.Arrow.comp_assoc, portF_berth, ← AbSh.Arrow.comp_assoc, post_berth,
          AbSh.Arrow.comp_assoc, hl]
      exact ht.comp (v.run n)
    · have e : (portTest x (P.deck n)).base = EtSite.map s := Geom.comp_id _
      rw [e, ← EtSite.map_comp, ← EtSite.map_comp, hq]
  intro y
  have := t.shapiro_naturality _ _ _ _ align 0 y
  rw [Et.post_id, Cx.Hom.id_H] at this
  exact this

end Voyage

variable [Mu.Weil]

theorem count_curve (ne : ℓ ≠ p) (hr : 0 < r)
    {X : Scheme.{0}} {π : X ⟶ Sp (k p)}
    (proj : IsProjective π) (dim : SmoothOfRelativeDimension 1 π)
    {f : X ⟶ X}
    (semi : f ≫ π = π ≫ Sp.map (σ p r).toRingHom) :
    Finite (Fixed π f (σ p r).toRingHom) ∧
    (et ℓ f 0).tr - (et ℓ f 1).tr + (et ℓ f 2).tr = Nat.card (Fixed π f (σ p r).toRingHom) := by
  have hl : (ℓ : k p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p, Nat.prime_dvd_prime_iff_eq Fact.out Fact.out]
    exact ne.symm
  have := IsProjective.isProper π
  have : IsSFT π := {}
  let Y : SchFT (k p) := ⟨X, π⟩
  have : IsProjective Y.π := proj
  obtain ⟨fin, eq⟩ := Mu.Weil.semi Y dim p hr _ (IntegralCell.pow_geo r) f semi hl
  refine ⟨fin, ?_⟩
  norm_num [Finset.sum_range_succ] at eq
  simpa only [sub_eq_add_neg] using! eq

lemma finite (p : ℕ) [Fact p.Prime] (hr : 0 < r) : Finite (Station p r) := by
  obtain ⟨ℓ, h, h'⟩ := Nat.exists_infinite_primes (p+1)
  have : Fact ℓ.Prime := ⟨h'⟩
  have := (count_curve (show ℓ ≠ p by omega) hr (line_projective _) (C p).dim (wind p r).semi).1
  exact (wind p r).finite

lemma fixed_finite (p : ℕ) [Fact p.Prime] (hr : 0 < r) : Finite (Fix p r) :=
  have := finite p hr
  Finite.of_equiv _ (paths p r)

variable [BoundsTheory] [BridgeTheory]

theorem test (ne : ℓ ≠ p) (hr : 0 < r)
    [Fintype (Station p r)] (s : Skeleton p ℓ)
    {P : Packet p ℓ} (v : Voyage P r) (n : ℕ) :
    ∑ x : Station p r, (portObs x).trace (ℓ^n) (P.deck n) =
      -(repeatObs s.C1 r).trace (ℓ^n) (P.deck n) +
      (repeatObs s.C2 r).trace (ℓ^n) (P.deck n) := by
  simp_rw [v.port_trace, ← Nat.cast_sum]
  apply P.via_compact
  intro hf
  rw [v.excise (BoundsTheory.bounds ne) hf, v.boundary_trace, eq_sub_iff_add_eq, ← Nat.cast_add]
  have h := (count_curve ne hr (v.M.projective (line_projective _)) v.M.dim v.S.semi).2
  rw [v.S.count] at h
  exact h.symm

end Test

open Test

public instance instSkeletonTrace [BridgeTheory] [BoundsTheory] [Mu.Weil] : SkeletonTrace where
  fixed_finite _ := Test.fixed_finite _
  trace {p ℓ} _ _ ne s n {A} h r hr M := by
    obtain rfl | hn := n.eq_zero_or_pos
    · have : Subsingleton (ZMod (ℓ^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    have := Test.finite p hr
    let := Fintype.ofFinite (Station p r)
    rw [← finsum_comp_equiv (paths p r), finsum_eq_sum_of_fintype,
        ← repeat_trace, ← repeat_trace]
    refine Eq.trans (Finset.sum_congr rfl (fun x _ => (compare x h _).symm)) ?_
    refine Obs.trace_detect (EtSite.preconnected _)
      (OverPoint.ofPoint (Classical.ofNonempty))
      (fun k _ => repeat_good (s.good1 k) r) (fun k _ => repeat_good (s.good2 k) r)
      (fun x _ _ => good x) ?_ hn h
    intro G _ _ m a k _
    exact test ne hr s (voyage m a).some k

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
