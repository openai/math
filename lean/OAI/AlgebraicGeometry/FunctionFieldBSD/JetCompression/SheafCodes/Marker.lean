module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Jet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Nodes
public import Mathlib.Algebra.Ring.Divisibility.Lemmas

/-!
# Detecting code evaluations via markers on the jet
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Carrier Coding

variable {k : Type} [Field k] {d : ℕ}

/-- The thick marker: unit on one corner, zero on others on the same side. -/
def BFlag.marker {X : Scheme.{0}} (F : BFlag X) (q : Setup d) (b : BFlag.Mark d) :=
  (F.ι q.m).rawMap (F.mark b.1 b.2) ^ (q.m + q.B)

lemma BFlag.map_marker {X Y : Scheme.{0}} {F : BFlag X} {G : BFlag Y}
    {u : X ⟶ Y} (h : G.pull u = F) (q : Setup d) (b : BFlag.Mark d) :
    (mapD h q.m).rawMap (G.marker q b) = F.marker q b := by
  subst F
  rw [marker, map_pow, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, mapD_ι,
    Scheme.Hom.comp_rawMap]
  rfl

namespace Panel.Path

variable {P : Panel k d} (R : P.Path) (q : Setup d) {j : ℕ} (hj : 0 < j)

lemma marker_unit (b : BFlag.Mark d) :
    IsUnit ((R.jetF j).marker q b (R.pointD hj q.mpos b)) := by
  let s := R.baseClosed hj (IsLocalRing.closedPoint k)
  unfold BFlag.marker
  rw [Pi.pow_apply]
  apply IsUnit.pow
  rw [Scheme.Hom.rawMap_apply, isUnit_map_iff, ι_pointD, ← R.jet_point hj b s]
  exact ((R.jetSplit j).unit_mark ..).mpr rfl

lemma marker_dvd (b : BFlag.Mark d) (p : (R.jetF j).D q.m)
    (hp : p ≠ R.pointD hj q.mpos b) :
    ((R.jetF j).axisD b.1 q.m p)^q.B ∣ (R.jetF j).marker q b p := by
  by_cases hut : IsUnit ((R.jetF j).axisD b.1 q.m p)
  · exact (hut.pow _).dvd
  obtain ⟨i,e⟩ := R.exists_pointD hj q.mpos hut
  have hne : i ≠ b.2 := by rintro rfl; exact hp e.symm
  let s := R.baseClosed hj (IsLocalRing.closedPoint k)
  have m := (R.jetSplit j).mark_linear (b.1,i) s b.2
  rw [R.jet_point hj, ← R.ι_pointD hj q.mpos, e] at m
  simp only [ite_eq_right hne, sub_zero] at m
  obtain ⟨u,v,g⟩ := m
  rw [BFlag.marker, Pi.pow_apply, Scheme.Hom.rawMap_apply, g, map_add, map_mul, map_mul]
  refine dvd_trans ?_ (Commute.pow_dvd_add_pow_of_pow_eq_zero_left
    (show q.m + q.B ≤ _ from Nat.le_succ _) (Commute.all ..) ?_)
  · exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
  · rw [mul_pow]; exact mul_eq_zero_of_left (congrFun ((R.jetF j).carrierX_pow q.m) p) _

end Panel.Path

/-- Vanishing of a sum of evaluations with monomial coefficients. -/
def Carrier.Relation (q : Setup d) (C : Code k d) (i : Coding.Site d)
    (s : Fin q.m → Fin q.B → C.S) : Prop :=
  ∑ a, ∑ b, (C.corner i).mon a.val b.val (C.ev i (s a b)) = 0

namespace Carrier

lemma Node.relation {X : Scheme.{0}} (N : Node k d X) (q : Setup d) {M : X.Mod}
    (i : Coding.Site d) (s : Fin q.m → Fin q.B → M.Sections) :
    Relation q (N.code q M) i s ↔ ∃ v,
      ∑ a, ∑ b,
        ((N.x (N.point i))^a.val * (N.t i (N.point i))^b.val) • s a b (N.point i) () =
          (N.t i (N.point i))^q.B • v := by
  let := M.stalkModule N.π (N.point i)
  change (∑ a, ∑ b, ((N.spot i).corner q.B _).mon a.val b.val
    ((N.spot i).proj q.B _ (s a b (N.point i) ()))) = 0 ↔ _
  simp only [Spot.mon_proj, ← map_sum, Spot.proj_zero]
  exact exists_congr fun _ => eq_comm

lemma relation_pi (q : Setup d) {I : Type} (C : I → Code k d)
    (i : Coding.Site d) (s : Fin q.m → Fin q.B → (Code.pi C).S) :
    Relation q (Code.pi C) i s ↔ ∀ j, Relation q (C j) i (fun a b => s a b j) := by
  let p (j : I) : ((Code.pi C).corner i).Hom ((C j).corner i) :=
    ⟨LinearMap.proj j, fun _ => rfl, fun _ => rfl⟩
  have ext (v : (Code.pi C).J i) : v = 0 ↔ ∀ j, (p j).f v = 0 :=
    ⟨by rintro rfl _; rfl, fun h => funext h⟩
  unfold Relation
  rw [ext]
  simp only [map_sum, Corner.Hom.mon]
  rfl

end Carrier

namespace Panel.Path
variable {P : Panel k d} (R : P.Path) (q : Setup d) {j : ℕ} (hj : 0 < j)

lemma mark_detect (b : BFlag.Mark d) {M : ((R.jetF j).D q.m).Mod}
    (v : ∀ p, M p) :
    (∃ w, v (R.pointD hj q.mpos b) =
      (R.jetF j).axisD b.1 q.m (R.pointD hj q.mpos b) ^q.B • w) ↔
    ∀ p, ∃ w, (R.jetF j).marker q b p • v p =
      (R.jetF j).axisD b.1 q.m p ^q.B • w := by
  constructor
  · rintro ⟨w,e⟩ p
    by_cases hp : p = R.pointD hj q.mpos b
    · subst p; rw [e, smul_comm]; exact ⟨_,rfl⟩
    · obtain ⟨z,e⟩ := R.marker_dvd q hj b p hp
      rw [e, mul_smul]
      exact ⟨_,rfl⟩
  · intro h
    obtain ⟨w,e⟩ := h (R.pointD hj q.mpos b)
    obtain ⟨w,rfl⟩ := (R.marker_unit q hj b).smul_bijective.2 w
    refine ⟨w,(R.marker_unit q hj b).smul_bijective.1 ?_⟩
    exact e.trans (smul_comm ..)

end Panel.Path
end OAI.AlgebraicGeometry.FunctionFieldBSD
