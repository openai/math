module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Contraction

/-!
# A diagonal span lemma for comparison maps

Given a diagonal comparison for two connected PD algebras, it suffices
to check Künneth, centrality and point-class nonzero on the target;
comparison is then an isomorphism. Connectedness at target need not
be given in advance.

Here we use contraction with **any** linear functional detecting
the image of the source point class. This also gives a filtration
test and an annihilator computation by PD.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
open Function

variable {K : Type} [Field K]
variable {A C B D : GAlg K} {n : ℕ} {l r : A.Hom C} {p : C.Hom A} {z : C n}

structure Seal (h : IsDiagonal l r p z) (f : A.Hom B) (g : C.Hom D)
    (l' r' : B.Hom D) : Prop where
  kunneth : GMod.Kunneth (cross l' r')
  coords {i j : ℕ} (e : i + j = n) (x y) :
    g n (cross l r e x y) = cross l' r' e (f i x) (f j y)
  ne : f n (p n z) ≠ 0
  central {i : ℕ} (v) :
    D.cup (Nat.add_comm n i) (g n z) (r' i v) =
      D.cup rfl (l' i v) (g n z)

namespace Seal

variable {h : IsDiagonal l r p z} {f : A.Hom B} {g : C.Hom D} {l' r' : B.Hom D}
variable (s : Seal h f g l' r') {i : ℕ}

include s

lemma exists_functional : ∃ φ : B n →ₗ[K] K, φ (f n (p n z)) = 1 := by
  obtain ⟨φ, hφ⟩ := not_forall.mp ((Module.forall_dual_apply_eq_zero_iff K _).not.mpr s.ne)
  exact ⟨(φ (f n (p n z)))⁻¹ • φ, by simp [hφ]⟩

lemma injective (i) : Injective (f i) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => h.eq_zero x ?_
  intro j e y
  obtain ⟨a, ha⟩ := h.point_basis.2 (A.cup e y x)
  have := congrArg (f n) ha
  simp [hx, s.ne] at this
  simp [← ha, this]

lemma test (φ : B n →ₗ[K] K) (hφ : φ (f n (p n z)) = 1)
    (v : B i) (M : Submodule K (B i)) (P : ∀ a b, A a → A b → Prop)
    (hz : ∀ S : AddSubgroup (C n),
      (∀ {a b} (e : a + b = n) x y, P a b x y → cross l r e x y ∈ S) → z ∈ S)
    (hv : ∀ {j} (e : j + i = n) (x : A i) (y : A j), P i j x y →
      φ (B.cup e (f j y) v) • f i x ∈ M) :
    v ∈ M := by
  have left (w : C n) :
      s.kunneth.cut rfl φ (D.cup rfl (l' i v) (g n w)) = φ (f n (p n w)) • v := by
    induction w using h.kunneth.induction with
    | zero => simp
    | add _ _ ih ih' => simp [ih, ih', add_smul]
    | @pure a b e x y =>
      rw [s.coords]
      by_cases ha : a = 0
      · subst a
        obtain rfl : b = n := by omega
        obtain ⟨t, rfl⟩ := h.connected.2 x
        have hcut := s.kunneth.cut_pure rfl φ v (f _ y)
        rw [cross_apply] at hcut
        simp [cross_apply, hcut, h.pr, smul_smul]
      · have hcut := s.kunneth.cut_pure_of_ne (i := i) rfl φ (by omega) (by omega)
          (B.cup rfl v (f a x)) (f b y)
        rw [cross_apply, Hom.map_cup, D.cup_assoc _ _ e] at hcut
        simp [cross_apply, hcut, h.pl ha]
  let right := (s.kunneth.cut rfl φ).comp
    (((D.cup (Nat.add_comm n i)).flip (r' i v)).comp (g n))
  have := left z
  rw [hφ, one_smul, ← s.central] at this
  rw [← this]
  apply hz (M.comap right).toAddSubgroup
  intro a b e x y hp
  change s.kunneth.cut rfl φ (D.cup _ (g _ _) _) ∈ M
  rw [s.coords, cross_apply]
  by_cases hi : i = a
  · subst a
    rw [D.cup_assoc _ _ (Nat.add_comm _ _ |>.trans e), ← Hom.map_cup, ← cross_apply,
      s.kunneth.cut_pure]
    exact hv _ _ _ hp
  · rw [D.cup_assoc _ _ rfl, ← Hom.map_cup, ← cross_apply, s.kunneth.cut_pure_of_ne _ _ _ hi]
    exact zero_mem M

lemma bijective (i) : Bijective (f i) := by
  refine ⟨s.injective i, fun v => ?_⟩
  obtain ⟨φ, hφ⟩ := s.exists_functional
  apply s.test φ hφ v (LinearMap.range (f i)) (fun _ _ _ _ => True)
  · intro S hs
    suffices ∀ w : C n, w ∈ S from this z
    intro w
    induction w using h.kunneth.induction with
    | zero => exact zero_mem S
    | add _ _ ih ih' => exact add_mem ih ih'
    | pure e x y => exact hs e x y trivial
  · intro j e x y _
    exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

lemma connected : B.Connected := by
  have : (fun a : K => a • B.one) = (f 0) ∘ (fun a => a • A.one) := by
    ext; simp
  unfold Connected
  rw [this]
  exact (s.bijective _).comp h.connected

end Seal

/-- Orthogonal complements for filtered PD, phrased without choosing a trace. -/
def OppositeCup (G : ∀ i, ℕ → Submodule K (B i)) (N d : ℕ) : Prop :=
  ∀ i p (x : B i), x ∈ G i p ↔ ∀ ⦃j⦄ (e : j + i = N) (y : B j),
    y ∈ G j (d + 1 - p) → B.cup e y x = 0

/-- Basic filtered laws through a top weight. -/
structure CupFil (G : ∀ i, ℕ → Submodule K (B i)) (d : ℕ) : Prop where
  anti (i) : Antitone (G i)
  cup {i j k a b} (e : i + j = k) {x y} :
    x ∈ G i a → y ∈ G j b → B.cup e x y ∈ G k (a+b)
  top (i) : G i (d+1) = ⊥

lemma CupFil.eq_zero {G : ∀ i, ℕ → Submodule K (B i)} {d i j k p : ℕ}
    (h : CupFil G d) {x y} (e : j + i = k) (hx : x ∈ G i p) (hy : y ∈ G j (d+1-p)) :
    B.cup e y x = 0 :=
  (show B.cup e y x ∈ (⊥ : Submodule K (B k)) from h.top k ▸ h.anti k
    (by omega : d+1 ≤ d+1-p+p) (h.cup e hy hx))

lemma Seal.filtered
    {h : IsDiagonal l r p z} {f : A.Hom B} {g : C.Hom D} {l' r' : B.Hom D}
    (s : Seal h f g l' r')
    {F : ∀ i, ℕ → Submodule K (A i)} {G : ∀ i, ℕ → Submodule K (B i)} {d : ℕ}
    (hf : ∀ i a x, x ∈ F i a → f i x ∈ G i a)
    (hanti : ∀ i, Antitone (F i)) (hG : CupFil G d)
    (hz : ∀ S : AddSubgroup (C n),
      (∀ {i j a b} (e : i + j = n), a + b = d → ∀ {x y},
        x ∈ F i a → y ∈ F j b → cross l r e x y ∈ S) → z ∈ S) :
    OppositeCup G n d ∧ ∀ i a x, f i x ∈ G i a → x ∈ F i a := by
  let annihilator i p (x : B i) := ∀ ⦃j⦄ (e : j + i = n) (y : B j),
    y ∈ G j (d+1-p) → B.cup e y x = 0
  have le i p (x : B i) (hx : x ∈ G i p) : annihilator i p x :=
    fun _ e _ => hG.eq_zero e hx
  have ge i p x (hx : annihilator i p x) : x ∈ (F i p).map (f i) := by
    obtain ⟨φ, hφ⟩ := s.exists_functional
    apply s.test φ hφ _ _
      (fun k j v y => ∃ a b, a + b = d ∧ v ∈ F k a ∧ y ∈ F j b)
    · intro S hS
      exact hz S fun e he _ _ hv hy => hS e _ _ ⟨_, _, he, hv, hy⟩
    · rintro j e v y ⟨a, b, he, hv, hy⟩
      by_cases hp : p ≤ a
      · exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hanti i hp hv))
      · have := hf j b y hy
        rw [hx e _ (hG.anti j (by omega : d+1-p ≤ b) this), map_zero, zero_smul]
        exact zero_mem _
  refine ⟨fun i p x => ⟨le i p x, fun hx => ?_⟩, fun i a x hx => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := ge i p x hx
    exact hf i p v hv
  · obtain ⟨v, hv, h⟩ := ge i a _ (le i a _ hx)
    exact (s.injective _ h) ▸ hv

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
