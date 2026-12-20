module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Step
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Jet

/-! Induction of triangular lifting through path jets. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

variable {Y Z : Scheme.{0}}

lemma Tri.pull {U : Fin 3 → Y.Opens} {d : Fin 3 → Y.Raw}
    (td : Tri U d) (f : X ⟶ Y) :
    Tri (back f U) (fun i ↦ f.rawMap (d i)) where
  reg i := by
    rw [←back_edge]
    simpa using (td.reg i).pull f
  mul := by rw [← map_mul, ←map_mul, td.mul, map_one]

def Liftable (q : Z ⟶ Y) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (U : Fin 3 → Y.Opens), (∀ i, IsAffineOpen (edge U i)) →
    ∀ (d : Fin 3 → Y.Raw), Tri U d →
    ∀ (g : Fin 3 → Matrix n n Z.Raw),
    Cocycle (back q U) g → TrVanish (back q U) g →
    (∀ i, q.rawMap (d i) = (g i).det) →
    ∃ G : Fin 3 → Matrix n n Y.Raw,
      Cocycle U G ∧ (∀ i, matMap q (G i) = g i) ∧ ∀ i, (G i).det = d i

lemma Liftable.same (q : Z ⟶ Y) [IsClosedImmersion q]
    (inj : Function.Injective q.rawMap) : Liftable q := by
  intro n _ _ _ U aff d td g cg tv e
  choose G r h using fun i ↦ closed_lift_mat q (aff i) (cg.reg i)
  have mi : Function.Injective (matMap (n:=n) q) := fun _ _ e' ↦
    Matrix.ext fun i j ↦ inj (congrArg (fun a ↦ a i j) e')
  refine ⟨G, ⟨r, mi ?_⟩, h, fun i ↦ inj ?_⟩
  · rw [map_mul, map_mul, h, h, h, cg.mul, map_one]
  · rw [RingHom.map_det, h, e]

lemma Liftable.layer {q : Z ⟶ Y} [IsClosedImmersion q]
    {q₀ : Z ⟶ X} (lh : Liftable q₀) {f : X ⟶ Y} [IsClosedImmersion f]
    (fac : q₀ ≫ f = q) {t : Y.Raw} (H : Layer f q t) :
    Liftable q := by
  intro n _ _ _ U aff d td g cg tv e
  have b : back q₀ (back f U) = back q U := by rw [←fac]; rfl
  obtain ⟨A, c, eq, h⟩ := lh n (back f U)
    (fun i ↦ by rw [←back_edge]; exact (aff i).preimage _)
    _ (td.pull f) g (by rwa [b]) (by rwa [b]) (fun i ↦ by
      rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, fac, e])
  obtain ⟨G, c', eq', h'⟩ := H.step aff c td (fun i ↦ (h i).symm) q₀ fac (by rwa [funext eq])
  exact ⟨G, c', fun i ↦ by rw [←fac, matMap_comp, eq', eq], h'⟩

lemma raw_ker {f : X ⟶ Y} {s : Y.Raw} (h : f.IsHypersurface s) (a : Y.Raw) :
    f.rawMap a = 0 ↔ s ∣ a := by
  constructor
  · intro e
    have d (y) : s y ∣ a y := by
      by_cases u : IsUnit (s y)
      · exact u.dvd
      obtain ⟨x, rfl⟩ := (h.mem_range_iff y).mpr u
      exact (h.mapOs_zero_iff x _).mp (congrFun e x)
    choose b hb using d
    exact ⟨b, funext hb⟩
  · rintro ⟨_, rfl⟩; rw [map_mul, h.eq_zero, zero_mul]

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} (R : P.Path)

private lemma tnil (n : ℕ) : R.jetT n ^ n = 0 := by
  rw [Panel.Path.jetT, ← map_pow]; exact (R.hyp_jetι n).eq_zero

lemma liftable_closed {n : ℕ} (hn : 0 < n) : Liftable (R.closed hn) := by
  induction n, hn using Nat.le_induction with
  | base =>
    apply Liftable.same
    refine (injective_iff_map_eq_zero _).mpr fun a h ↦ ?_
    have e : R.jetT 1 = 0 := by simpa using tnil R 1
    rwa [raw_ker (R.hyp_closed _), e, zero_dvd_iff] at h
  | succ n hn ih =>
    let f := R.X.thickIncl R.t (Nat.le_succ n)
    have hf : f.IsHypersurface (R.jetT (n + 1) ^ n) := by
      rw [Panel.Path.jetT, ←map_pow]
      exact R.reg_t.thickIncl _
    have eq : R.closed hn ≫ f = R.closed (Nat.succ_pos n) := by
      rw [← cancel_mono (R.jetι (n + 1)), R.closed_jetι, Category.assoc]
      rw [show f ≫ R.jetι (n + 1) = R.jetι n from Scheme.thickIncl_ι .., R.closed_jetι]
    let hq := R.hyp_closed (Nat.succ_pos n)
    let := hf.closed
    refine ih.layer eq {
      onto := (R.closed _).surjective
      ker := raw_ker hf
      reg := ?_
      sq := ?_
      ann := ?_ }
    · simpa using (R.reg_t.pull (R.jetι (n + 1))).pow n
    · rw [←pow_mul]
      exact pow_eq_zero_of_le (by omega) (tnil R _)
    · intro z a
      rw [hq.mapOs_zero_iff, Pi.pow_apply]
      have e := R.powFlat_jet (R.closed (Nat.succ_pos n) z)
        (show 1 + n=n + 1 by omega) a
      simp only [smul_eq_mul, pow_one] at e
      rw [e]
      exact exists_congr fun _ ↦ eq_comm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
