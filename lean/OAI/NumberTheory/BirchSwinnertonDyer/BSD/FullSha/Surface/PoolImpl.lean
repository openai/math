module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Sip

/-!
# Galois bounds and the pool
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


open CategoryTheory AlgebraicGeometry
namespace Surface

open OnePole Model Seed

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X : Surface} {f : R →+* X.K}

variable {q : Nat.Primes} {u : Above q}

open IsLocalRing

namespace Model
variable (M : X.Model f) (σ : Gal X.K)

lemma generic_act (x : M.G.pt (Q f)) :
    M.generic (M.G.map _ (Q_gal f σ) x) = X.act σ (M.generic x) :=
  M.e.hom.naturality _ (Gal.commutes σ) x

namespace Pod
variable {M} (D : M.Pod u)

lemma inertia_map (hi : σ.val ∈ u.inertia) :
    ∃ i : u.VR →+* u.VR, i.comp D.a = D.a ∧ (residue u.VR).comp i = residue u.VR ∧
      ∀ x, u.inc (i x) = σ.val (u.inc x) := by
  let i := (σ.val.toRingHom.comp u.inc).codRestrict u.valRing
    (fun x => (u.abs_decomp hi.1 _).trans_le (u.inc_abs x))
  refine ⟨i, RingHom.ext fun x => u.inc_inj ?_, RingHom.ext fun x =>
    (u.residue_VR _ _).mpr (hi.2 _ (u.inc_abs x)), fun x => rfl⟩
  change σ.val ((u.inc.comp D.a) x) = (u.inc.comp D.a) x
  rw [D.w]
  exact DFunLike.congr_fun (Q_gal f σ) x

lemma equiv_act (i : u.VR →+* u.VR) (e : i.comp D.a = D.a)
    (hi : ∀ x, u.inc (i x) = σ.val (u.inc x)) (x : M.G.pt D.a) :
    D.equiv (M.G.map _ e x) = X.act σ (D.equiv x) :=
  (congrArg M.generic (M.G.space.map_square (hi := e) (ha := D.w) (hj := D.w) (hb := Q_gal f σ)
    (RingHom.ext hi) x)).trans (M.generic_act _ _)

end Pod
end Model

namespace Outflow

variable (O : X.Outflow f)

abbrev slot {a : R →+* S} (z : O.J.pt a) (k) := O.W.val (O.out z k)

lemma slot_map {a : R →+* S} {b : R →+* T} (j : S →+* T) (e : j.comp a = b) (z : O.J.pt a) (k) :
    O.slot (O.J.map j e z) k = j (O.slot z k) := by
  rw [slot, out_map]
  exact O.W.val_map ..

lemma unram_slot (D : O.M.Pod u) (z : O.J.pt D.a) (σ : Gal X.K) (hi : σ.val ∈ u.inertia)
    (h : X.act σ (D.equiv (O.deliver.app D.a z)) = D.equiv (O.deliver.app D.a z))
    (k) :
    σ.val (u.inc (O.slot z k)) = u.inc (O.slot z k) := by
  obtain ⟨i, e, red, g⟩ := D.inertia_map σ hi
  rw [← g, ← slot_map O i e]
  have he : O.J.map i e z = z := O.deliver.ext_residue
    (O.J.map_map_eq red z)
    ((O.deliver.naturality ..).trans (D.equiv.injective ((D.equiv_act σ i e g _).trans h)))
  rw [he]

namespace Booth

open Function in
private lemma stable_finite {s : Set Qbar} (hs : s.Finite) {σ : GQ} (h : Set.MapsTo σ s s)
    {n : ℕ} (hn : s.ncard ≤ n) {x} (hx : x ∈ s) :
    (σ ^ n.factorial) x = x := by
  let := hs.fintype
  let a := h.restrict _ _ _
  have act (m : ℕ) (y : s) : (σ ^ m) y.val = (a^[m] y).val := by
    induction m generalizing y with
    | zero => simp
    | succ m ih => rw [pow_succ, iterate_succ_apply]; exact ih (a y)
  refine (act _ ⟨x, hx⟩).trans (congrArg Subtype.val (show _ = (⟨x, hx⟩:s) from ?_))
  have hi : Injective a := fun _ _ e => Subtype.ext (σ.injective (congrArg Subtype.val e))
  have hp := injective_iff_iterate_factorial_card_eq_id.mp hi
  exact IsPeriodicPt.trans_dvd (congrFun hp _) (Nat.factorial_dvd_factorial (by simpa using hn))


variable {O} (B : O.Booth) (D : O.M.Pod u)

lemma pow_slot (z : O.J.pt D.a) (σ : Gal X.K)
    (h : X.act σ (D.equiv (O.deliver.app D.a z)) = D.equiv (O.deliver.app D.a z))
    (k) :
    (σ.val ^ B.pool.N) (u.inc (O.slot z k)) = u.inc (O.slot z k) := by
  let y := O.M.G.map _ D.w (O.deliver.app D.a z)
  obtain ⟨hy, hc⟩ := B.count y
  refine stable_finite (hy.image (fun w => O.slot w k)) ?_
    ((Set.ncard_image_le hy).trans hc)
    ⟨_, O.deliver.naturality _ D.w z, O.slot_map _ D.w z k⟩
  rintro _ ⟨w, hw : O.deliver.app _ _ = _, rfl⟩
  refine ⟨_, ?_, O.slot_map _ (Q_gal f σ) w k⟩
  change O.deliver.app _ _ = y
  rw [O.deliver.naturality, hw]
  exact O.M.generic.injective ((O.M.generic_act σ y).trans h)

lemma inertia_answer {v : u.VR} (σ : Gal X.K) (hi : σ.val ∈ u.inertia)
    (hv : σ.val (u.inc v) = u.inc v)
    {y} (hy : y ∈ B.pool.ans (u.inc v)) (j) :
    (σ.val ^ 2) (y j) = y j ∧ (O.W.Safe D.a v → σ.val (y j) = y j) := by
  obtain ⟨i, e, red, g⟩ := D.inertia_map σ hi
  obtain ⟨p, rfl, rfl⟩ := (B.mem_local D _ _).mp hy
  let s := O.W.E.map i e
  have r (x) : O.W.E.reduce x = O.W.E.reduce (s x) := (O.W.E.map_map_eq red x).symm
  have h : i (O.W.val p) = O.W.val p := u.inc_inj ((g _).trans hv)
  have h₁ : O.W.val p = O.W.val (s p) := ((O.W.val_map p _ e).trans h).symm
  have h₂ : O.W.val p = O.W.val (s (s p)) :=
    ((O.W.val_map (s p) _ e).trans (by rw [← h₁, h])).symm
  have act (x) : σ.val (B.give D x j) = B.give D (s x) j :=
    (g _).symm.trans (congrArg u.inc (O.answer_map B.d x i e j)).symm
  rw [pow_two, AlgEquiv.mul_apply, act, act]
  constructor
  · obtain h|h|h := O.W.pair h₁ h₂ (r p) ((r p).trans (r _))
    · rw [← h, ← h]
    · rw [← h]
    · rw [← h]
      apply σ.val.injective
      rw [act, act, ← h]
  · intro hs
    rw [← O.W.ext hs h₁ (r p)]

lemma clear {v : u.VR} (hs : O.W.Safe D.a v) : B.pool.Clear u (u.inc v) :=
  fun σ hi hv _ hy j => (B.inertia_answer D σ hi hv hy j).2 hs

variable [IsNoetherianRing R]

include D in
lemma target (x : X.Pt) : ∃ v, B.pool.Target u x v := by
  have := Krull.lqf_unramified O.deliver.scheme.left
  obtain ⟨x, rfl⟩ := D.equiv.surjective x
  obtain ⟨z, rfl⟩ := O.deliver.val_lift_of_mem Qbar x (O.deliver.scheme.left.surjective _)
  exact ⟨fun i => u.inc (O.slot z i), {
    integral i := u.inc_abs _
    power σ _ := B.pow_slot D z σ
    inertia := O.unram_slot D z
    sol := B.sol D z
    unram i _ h := by
      obtain ⟨w, hs, rfl⟩ := near_safe D _ (O.out_safe z i) h
      exact B.clear D hs
  }⟩

lemma valid (D : ∀ u : Above q, O.M.Pod u) : B.pool.Valid q where
  square {u v} h σ hi hv _ hy j :=
    (B.inertia_answer (D u) (v := ⟨v, h⟩) σ hi hv hy j).1
  unram {u v} h := by
    obtain ⟨_, hs, rfl⟩ := small_safe (D u) h
    exact B.clear _ hs
  zero h _ := B.zero (D _) h
  target u := B.target (D u)

end Booth
end Outflow

lemma exists_pool_impl (X : Surface) :
    ∃ P : X.Pool, ∀ᶠ q in cofinite, P.Valid q := by
  obtain ⟨R, _, f, _, _, ⟨O⟩⟩ := X.exists_outflow
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨B⟩ := O.exists_booth
  exact ⟨B.pool, O.M.eventually_pod.mono fun _ h => B.valid (fun u => (h u).some)⟩

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
