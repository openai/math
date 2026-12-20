module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Frame

/-!
# Stability under agreement

Two good codes are related by common sections with the same polynomial relations.
This yields invertible gauges on corners and memory that match those evaluations.
(The gauges needn't intertwine the entire corners.) Frame choices can differ, but
only at low rank: we test if chosen strips on one side have components among the
common sections, then if their counterparts on the other side belong to its frame.
Both tests are cheap. On the subspace where enough such tests pass, coefficients
must agree.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function Module

variable {k : Type} [Field k]

namespace Code
open Setup

variable {d : ℕ} {q : Setup d} {A D E : Code k d} {r : ℕ}


variable {S : Type} [AddCommGroup S] [Module k S]

private theorem gauge {X Y : Type} [AddCommGroup X] [Module k X] [Module.Finite k X]
    [AddCommGroup Y] [Module k Y] [Module.Finite k Y]
    (f : S →ₗ[k] X) (g : S →ₗ[k] Y) (dim : finrank k X = finrank k Y)
    (e : ∀ s, f s = 0 ↔ g s = 0) :
    ∃ u : X ≃ₗ[k] Y, ∀ s, u (f s) = g s := by
  let i := LinearEquiv.ofFinrankEq _ _ dim.symm
  let h := i.toLinearMap ∘ₗ g
  have ker : LinearMap.ker f = LinearMap.ker h :=
    Submodule.ext fun s => by simp [e, h]
  obtain ⟨u, hu⟩ := Submodule.exists_linearEquiv_restrict_eq
    (f.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ ker).trans h.quotKerEquivRange))
  refine ⟨u.trans i.symm, fun s => i.symm_apply_eq.mpr ?_⟩
  specialize hu (f.quotKerEquivRange (Submodule.Quotient.mk s))
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hu
  exact hu.symm

private theorem retract (U : Submodule k S) :
    ∃ p : S →ₗ[k] U, ∀ v ∈ U, (p v : S) = v := by
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  exact ⟨p, fun v hv => congrArg Subtype.val (LinearMap.congr_fun hp ⟨v,hv⟩)⟩

/-- Gauged common sections. -/
structure Link (A D : Code k d) (r : ℕ) where
  T : Submodule k A.S
  cost : finrank k (A.S ⧸ T) ≤ r
  g : A.S →ₗ[k] D.S
  u (i) : A.J i ≃ₗ[k] D.J i
  mon (i a b) (v) (hv : v ∈ T) :
    u i ((A.corner i).mon a b (A.ev i v)) =
      (D.corner i).mon a b (D.ev i (g v))

theorem Agrees.link (ha : A.Good q r) (hd : D.Good q r) (h : A.Agrees q r D) :
    Nonempty (Link A D r) := by
  have := ha.finite
  obtain ⟨S, _, _, f, g, cost, rel⟩ := h
  have aux (i) : ∃ u : A.J i ≃ₗ[k] D.J i, ∀ a b v,
      u ((A.corner i).mon a b (A.ev i (f v))) =
        (D.corner i).mon a b (D.ev i (g v)) := by
    have := (ha.corner i).finite
    have := (hd.corner i).finite
    obtain ⟨u, hu⟩ := gauge
      ((A.corner i).synth q.m q.B (A.ev i ∘ₗ f))
      ((D.corner i).synth q.m q.B (D.ev i ∘ₗ g))
      ((ha.corner i).dim.trans (hd.corner i).dim.symm)
      (fun v => by
        simp only [Corner.synth, assemble_apply, Fintype.sum_prod_type]
        exact rel i (fun a b => v (a,b)))
    refine ⟨u, fun a b v => ?_⟩
    by_cases o : q.m ≤ a ∨ q.B ≤ b
    · rw [(ha.laws i).vanish o, (hd.laws i).vanish o]; simp
    simpa only [Corner.synth_single, LinearMap.comp_apply] using
      hu (Pi.single (⟨a, by omega⟩, ⟨b, by omega⟩) v)
  choose u hu using aux
  obtain ⟨p, hp⟩ := retract (LinearMap.range f)
  obtain ⟨e, he⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (by simp)
  refine ⟨⟨LinearMap.range f, ?_, g ∘ₗ e ∘ₗ p, u, fun i a b v hv => ?_⟩⟩
  · have := (LinearMap.range f).finrank_quotient_add_finrank
    omega
  · have eq : f (e (p v)) = v :=
      (congrArg Subtype.val (LinearMap.congr_fun he (p v))).trans (hp v hv)
    simpa [eq] using hu i a b (e (p v))

namespace Link

variable (l : Link A D r) (ha : A.Good q r) (hd : D.Good q r)

include ha hd

theorem memory : ∃ p : A.Mem q ≃ₗ[k] D.Mem q, ∀ v ∈ l.T,
    p ((A.corner q.root).square q.P (A.ev q.root v)) =
      (D.corner q.root).square q.P (D.ev q.root (l.g v)) := by
  have := (ha.corner q.root).finite
  have := (hd.corner q.root).finite
  obtain ⟨p, hp⟩ := gauge
    ((A.corner q.root).square q.P ∘ₗ A.ev q.root ∘ₗ l.T.subtype)
    ((D.corner q.root).square q.P ∘ₗ D.ev q.root ∘ₗ l.g ∘ₗ l.T.subtype)
    ((ha.sq_dim _).trans (hd.sq_dim _).symm)
    (fun v => by
      simp only [LinearMap.comp_apply, Corner.square_zero, Submodule.coe_subtype]
      rw [((ha.full _).tail q.Pm q.PB).2, ((hd.full _).tail q.Pm q.PB).2]
      exact forall_congr' fun _ => forall_congr' fun _ => by
        rw [← l.mon _ _ _ _ v.2, map_eq_zero_iff _ (l.u _).injective])
  exact ⟨p, fun v hv => hp ⟨v,hv⟩⟩

theorem blank {t} (al : q.Allowed t) {v} (hv : v ∈ l.T)
    (h : v ∈ A.blank q t) : l.g v ∈ D.blank q t := by
  apply blank_iff.mpr
  intro i
  rw [((hd.full i).stair (al.anti i) (al.le i)).2]
  intro a b
  rw [← l.mon _ _ _ _ hv,
    (((ha.full i).stair (al.anti i) (al.le i)).2 _).mp (blank_iff.mp h i) a b, map_zero]

variable (F : A.Frame q) (G : D.Frame q)

abbrev Error (s : Side) :=
  (Fin q.b → A.S ⧸ l.T) × ((D.Strips q s) ⧸ G.U s)

theorem cost_bound (s) :
    finrank k (l.Error G s) ≤ q.b*r + q.b*r*(q.P + 2*q.c*q.m) := by
  have := ha.finite
  have := hd.finite
  unfold Error
  rw [finrank_prod, finrank_pi_fintype]
  apply Nat.add_le_add
  · simpa using Nat.mul_le_mul_left q.b l.cost
  · have d := (G.U s).finrank_quotient_add_finrank
    rw [(G.root s).finrank_eq, hd.sq_dim] at d
    have := hd.strip_dim s
    omega

/-- Test components of chosen strips for common membership;
then test their counterparts modulo the other frame. -/
theorem test
    (p : A.Mem q ≃ₗ[k] D.Mem q)
    (hp : ∀ v ∈ l.T, p ((A.corner q.root).square q.P (A.ev q.root v)) =
      (D.corner q.root).square q.P (D.ev q.root (l.g v)))
    (s) : ∃ t : A.Mem q →ₗ[k] l.Error G s,
    ∀ v, t v = 0 → F.sections s v ∈ l.T ∧
      l.g (F.sections s v) = G.sections s (p v) := by
  let component (a) : A.Mem q →ₗ[k] A.S :=
    (A.blank q (q.strip s a)).subtype ∘ₗ LinearMap.proj a ∘ₗ F.launch s
  choose r hr using fun a => retract (D.blank q (q.strip s a))
  let image : A.Mem q →ₗ[k] D.Strips q s :=
    LinearMap.pi fun a => r a ∘ₗ l.g ∘ₗ component a
  refine ⟨(LinearMap.pi fun a => l.T.mkQ ∘ₗ component a).prod ((G.U s).mkQ ∘ₗ image),
    fun v e => ?_⟩
  have common a : component a v ∈ l.T :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrFun (congrArg Prod.fst e) a)
  have frame : image v ∈ G.U s :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd e)
  have mem : F.sections s v ∈ l.T := by
    rw [Frame.sections, LinearMap.comp_apply, total, assemble_apply]
    exact l.T.sum_mem fun a _ => common a
  have eq : l.g (F.sections s v) = D.total q s (image v) := by
    rw [Frame.sections, LinearMap.comp_apply, total, assemble_apply, map_sum, total, assemble_apply]
    exact Finset.sum_congr rfl fun a _ => (hr a _
      (l.blank ha hd (q.allowed s a) (common a) (F.launch s v a).2)).symm
  have root : D.query q s q.root (image v) = p v := by
    rw [query, LinearMap.comp_apply, LinearMap.comp_apply, ← eq, ← hp _ mem]
    exact congrArg p (F.norm s v)
  rw [eq, G.uniq frame root]
  exact ⟨mem, rfl⟩

abbrev Bill := l.Error G .H × (q.Λ → l.Error G .V)

theorem bill_bound :
    finrank k (l.Bill G) * q.N ≤ r * q.P^2 := by
  have := ha.finite
  have := hd.finite
  have bnd s : finrank k (l.Error G s) ≤ q.b * r * q.P * (2*q.c*q.h + 2) := by
    calc
      _ ≤ _ := l.cost_bound ha hd G s
      _ ≤ q.b*r*q.P + q.b*r*(q.P + 2*q.c*q.m) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ q.Ppos) _
      _ = _ := by unfold m; ring
  unfold Bill
  rw [finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have card : Fintype.card q.Λ = d*q.h*q.l := by simp [Setup.Λ, mul_assoc]
  rw [card]
  calc
    _ ≤ _ := Nat.mul_le_mul_right q.N
      (Nat.add_le_add (bnd _) (Nat.mul_le_mul_left _ (bnd _)))
    _ = q.b*r*q.P * ((2*q.c*q.h + 2)*(1 + d*q.h*q.l)*q.N) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ q.b_ge
    _ = _ := by unfold P; ring

include l in
theorem near : F.tuple.Near G.tuple (1/q.N) := by
  have := ha.finite
  have := hd.finite
  have := (ha.corner q.root).finite
  obtain ⟨p, hp⟩ := l.memory ha hd
  choose t ht using l.test ha hd F G p hp
  let pay : A.Mem q →ₗ[k] l.Bill G :=
    (t .H).prod (LinearMap.pi fun a => t .V ∘ₗ F.tuple.op a)
  refine ⟨p, LinearMap.ker pay, ?_, ?_⟩
  · intro a v (hv : pay v = 0)
    refine F.compare G p (fun i => (l.u i).toLinearMap) (fun s w => t s w = 0) ?_
      v (congrArg Prod.fst hv) (fun b => congrFun (congrArg Prod.snd hv) b) a
    intro s w h i a b
    rw [← (ht s w h).2]
    exact l.mon i a b _ (ht s w h).1
  · have dim : finrank k F.tuple.V = r*q.P^2 := ha.sq_dim _
    have pos : 0 < (q.N : ℝ) := by exact_mod_cast q.N_pos
    calc
      _ = _ := congrArg (Nat.cast : ℕ → ℝ) pay.finrank_range_add_finrank_ker.symm
      _ ≤ _ := by
        push_cast
        rw [add_comm]
        apply add_le_add le_rfl
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ pos]
        exact_mod_cast (Nat.mul_le_mul_right q.N (LinearMap.range pay).finrank_le).trans
          ((l.bill_bound ha hd G).trans dim.ge)

end Link

theorem Frame.near_of_agrees (ha : A.Good q r) (hd : D.Good q r)
    (h : A.Agrees q r D) (F : A.Frame q) (G : D.Frame q) :
    F.tuple.Near G.tuple (1/q.N) :=
  (h.link ha hd).some.near ha hd F G

theorem Frame.near (F G : A.Frame q) :
    F.tuple.Near G.tuple (1/q.N) := by
  obtain ⟨r, h⟩ := F.has
  refine F.near_of_agrees h h ?_ G
  exact ⟨_, _, _, LinearMap.id, LinearMap.id, by rw [LinearMap.range_id]; simp, fun _ _ => Iff.rfl⟩

end Code
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
