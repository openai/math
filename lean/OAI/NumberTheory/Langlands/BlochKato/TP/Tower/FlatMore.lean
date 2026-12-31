module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Flat

/-!
# More criteria for flat towers

Elementwise criterion, using the limit, and short exact sequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Tower

open Function

variable {R : Type} [Ring R] {S T U : Tower R} {p : ℕ}

lemma epi_of_π_surjective (h : ∀ n, Surjective (T.π n)) : T.Epi := by
  intro m n d x
  obtain ⟨y, rfl⟩ := h m x
  exact ⟨_, T.down_π d y⟩

lemma epi_of_surjective (hs : S.Epi) (f : S ⟶t T)
    (hf : ∀ n, Surjective (f.f n)) : T.Epi := by
  intro m n d x
  obtain ⟨y, rfl⟩ := hf _ x
  obtain ⟨z, rfl⟩ := hs d y
  exact ⟨_, f.down_f d z⟩


lemma flat_of_steps (he : T.Epi)
    (h₁ : ∀ (n : ℕ) (x : T.X (n+1)), p • x = 0 ↔ T.down (Nat.le_succ n) x = 0)
    (h₂ : ∀ (n : ℕ) (x : T.X (n+1)), T.down (Nat.succ_pos n) x = 0 ↔ ∃ y, p • y = x) :
    T.Flat p := by
  let f n (x : T.X n) := p • surjInv (he (Nat.le_succ n)) x
  have hf (n : ℕ) y : f n (T.down (Nat.le_succ n) y) = p • y := by
    unfold f
    rw [← sub_eq_zero, ← smul_sub, h₁, map_sub, surjInv_eq (he (Nat.le_succ n)), sub_self]
  refine ⟨⟨{
      u n := { toFun := f n, map_add' := ?_, map_smul' := ?_ }
      u_down := hf
      inj := ?_
      exact := ?_
    }⟩, he⟩
  · intro x y
    obtain ⟨x, rfl⟩ := he (Nat.le_succ n) x
    obtain ⟨y, rfl⟩ := he (Nat.le_succ n) y
    rw [← map_add, hf, hf, hf, smul_add]
  · intro r x
    obtain ⟨x, rfl⟩ := he (Nat.le_succ n) x
    rw [← map_smul, hf, hf]
    exact smul_comm _ _ _
  · intro n
    refine (injective_iff_map_eq_zero _).mpr fun x => ?_
    obtain ⟨x, rfl⟩ := he (Nat.le_succ n) x
    exact fun e => (h₁ n x).mp ((hf n x).symm.trans e)
  · intro n x
    rw [h₂]
    exact ⟨fun ⟨y,e⟩ => ⟨_,(hf n y).trans e⟩, fun ⟨_,e⟩ => ⟨_,e⟩⟩

lemma flat_of_limit (he : T.Epi) (hk : T.Killed p)
    (hinj : Injective (fun x : T.lim => p • x))
    (h : ∀ n x, T.π n x = 0 → ∃ y, p ^ n • y = x) :
    T.Flat p := by
  refine flat_of_steps he ?_ ?_
  · intro n x
    obtain ⟨x, rfl⟩ := he.π_surjective (n+1) x
    rw [down_π, ← map_nsmul]
    constructor
    · intro e
      obtain ⟨y, hy⟩ := h _ _ e
      rw [pow_succ', mul_smul] at hy
      rw [← hinj hy, map_nsmul, hk]
    · intro e
      obtain ⟨y, rfl⟩ := h _ _ e
      rw [← mul_smul, ← pow_succ', map_nsmul, hk]
  · intro n x
    constructor
    · obtain ⟨x, rfl⟩ := he.π_surjective (n+1) x
      rw [down_π]
      intro e
      obtain ⟨y, rfl⟩ := h _ _ e
      rw [pow_one, map_nsmul]
      exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      simpa only [map_nsmul, pow_one] using hk 1 (T.down (Nat.succ_pos n) y)

lemma epi_middle (f : S ⟶t T) (g : T ⟶t U)
    (h : ∀ n, SES (f.f n) (g.f n)) (hs : S.Epi) (hu : U.Epi) : T.Epi := by
  intro m n d y
  obtain ⟨z, hz⟩ := hu d (g.f m y)
  obtain ⟨w, rfl⟩ := (h n).surj z
  rw [g.down_f] at hz
  rw [← sub_eq_zero, ← map_sub] at hz
  obtain ⟨a, ha⟩ := ((h m).ex _).mp hz
  obtain ⟨b, rfl⟩ := hs d a
  exact ⟨w - f.f n b, by rw [map_sub, f.down_f, ha, sub_sub_cancel]⟩

lemma flat_middle (f : S ⟶t T) (g : T ⟶t U)
    (h : ∀ n, SES (f.f n) (g.f n)) (hs : S.Flat p) (hu : U.Flat p) (hk : T.Killed p) :
    T.Flat p := by
  have hl := lim_SES_of_epi f g hs.epi h
  refine flat_of_limit (epi_middle f g h hs.epi hu.epi) hk ?_ ?_
  · intro x y e
    change p • x = p • y at e
    rw [← sub_eq_zero, ← smul_sub] at e
    obtain ⟨a, ha⟩ := (hl.ex (x-y)).mp <| hu.lim_mul_injective (by
      dsimp only; rw [← map_nsmul, e, map_zero, smul_zero])
    have h0 : a = 0 := hs.lim_mul_injective (hl.inj (by
      dsimp only; rw [map_nsmul, ha, e, smul_zero, map_zero]))
    rw [h0, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  · intro n x e
    obtain ⟨y, hy⟩ := (hu.π_eq_zero_iff n (g.lim x)).mp (by rw [g.π_lim, e, map_zero])
    obtain ⟨z, rfl⟩ := hl.surj y
    rw [← map_nsmul, ← sub_eq_zero, ← map_sub] at hy
    obtain ⟨a, ha⟩ := (hl.ex _).mp hy
    obtain ⟨b, rfl⟩ := (hs.π_eq_zero_iff n a).mp ((h n).inj (by
      rw [← f.π_lim, ha, map_sub, map_nsmul, hk, e, sub_self, map_zero]))
    exact ⟨z - f.lim b, by rw [smul_sub, ← map_nsmul, ha, sub_sub_cancel]⟩

lemma flat_right (f : S ⟶t T) (g : T ⟶t U)
    (h : ∀ n, SES (f.f n) (g.f n)) (hs : S.Flat p) (ht : T.Flat p) :
    U.Flat p := by
  have hl := lim_SES_of_epi f g hs.epi h
  refine flat_of_limit (epi_of_surjective ht.epi g (fun n => (h n).surj)) ?_ ?_ ?_
  · intro n x
    obtain ⟨y, rfl⟩ := (h n).surj x
    rw [← map_nsmul, ht.killed, map_zero]
  · intro x y e
    obtain ⟨z, hz⟩ := hl.surj (x-y)
    change p • x = p • y at e
    rw [← sub_eq_zero, ← smul_sub, ← hz, ← map_nsmul] at e
    obtain ⟨a, ha⟩ := (hl.ex _).mp e
    obtain ⟨b, rfl⟩ := (hs.π_eq_zero_iff 1 a).mp ((h 1).inj (by
      rw [← f.π_lim, ha, map_nsmul, map_zero]
      simpa only [pow_one] using ht.killed 1 (T.π 1 z)))
    rw [pow_one, map_nsmul] at ha
    rw [← sub_eq_zero, ← hz, ← ht.lim_mul_injective ha, hl.zero]
  · intro n x e
    obtain ⟨y, rfl⟩ := hl.surj x
    rw [g.π_lim] at e
    obtain ⟨a, ha⟩ := ((h n).ex _).mp e
    obtain ⟨b, rfl⟩ := hs.π_surjective n a
    obtain ⟨z, hz⟩ := (ht.π_eq_zero_iff n (y - f.lim b)).mp (by
      rw [map_sub, f.π_lim, ha, sub_self])
    exact ⟨g.lim z, by rw [← map_nsmul, hz, map_sub, hl.zero, sub_zero]⟩

lemma flat_of_bijective (f : S ⟶t T) (hf : ∀ n, Bijective (f.f n)) (hs : S.Flat p) :
    T.Flat p := by
  refine flat_of_steps (epi_of_surjective hs.epi f fun n => (hf n).2) ?_ ?_
  · intro n x
    obtain ⟨y, rfl⟩ := (hf _).2 x
    rw [← map_nsmul, map_eq_zero_iff _ (hf _).1, f.down_f, map_eq_zero_iff _ (hf _).1]
    exact hs.step.mul_eq_zero_iff ..
  · intro n x
    obtain ⟨y, rfl⟩ := (hf _).2 x
    rw [f.down_f, map_eq_zero_iff _ (hf _).1, hs.down_eq_zero_iff, pow_one]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (map_nsmul ..).symm⟩
    · rintro ⟨z, hz⟩
      obtain ⟨a, rfl⟩ := (hf _).2 z
      exact ⟨_, (hf _).1 ((map_nsmul ..).trans hz)⟩

def Hom.inverse (f : S ⟶t T) (hf : ∀ n, Bijective (f.f n)) : T ⟶t S where
  f n := (LinearEquiv.ofBijective (f.f n) (hf n)).symm
  down_f {m n} d y := by
    obtain ⟨x, rfl⟩ := (hf n).2 y
    rw [f.down_f]
    simp

lemma flat_of_bijective' (f : S ⟶t T) (hf : ∀ n, Bijective (f.f n)) (ht : T.Flat p) :
    S.Flat p :=
  flat_of_bijective (f.inverse hf) (fun n => (LinearEquiv.ofBijective _ (hf n)).symm.bijective)
    ht

lemma budget_of_bijective' (f : S ⟶t T) (hf : ∀ n, Bijective (f.f n)) (ht : T.Budget p) :
    S.Budget p := by
  let u n := ((f.inverse hf).f (n+1)).comp ((ht.step.u n).comp (f.f n))
  have comm n x : f.f (n+1) (u n x) = ht.step.u n (f.f n x) := by
    simp [u, Hom.inverse]
  refine ⟨{u := u, inj := ?_, exact := ?_, u_down := ?_}⟩
  · intro n x y e
    have e' := congrArg (f.f (n+1)) e
    rw [comm, comm] at e'
    exact (hf _).1 (ht.step.inj n e')
  · intro n x
    rw [← map_eq_zero_iff _ (hf 1).1, ← f.down_f, ht.step.exact]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := (hf _).2 y
      exact ⟨_, (hf _).1 ((comm n z).trans hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, (comm n y).symm⟩
  · intro n x
    exact (hf _).1 (by rw [comm, ← f.down_f, ht.step.u_down, map_nsmul])

lemma budget_of_bijective (f : S ⟶t T) (hf : ∀ n, Bijective (f.f n)) (hs : S.Budget p) :
    T.Budget p :=
  budget_of_bijective' (f.inverse hf)
    (fun n => (LinearEquiv.ofBijective _ (hf n)).symm.bijective) hs

lemma flat_left (f : S ⟶t T) (g : T ⟶t U)
    (h : ∀ n, SES (f.f n) (g.f n)) (ht : T.Flat p) (hu : U.Budget p) :
    S.Flat p := by
  let k := g.ker.restrict f fun n x => (h n).zero x
  refine flat_of_bijective' k ?_ (g.ker_flat ht hu (h 1).surj)
  intro n
  refine ⟨fun x y e => (h n).inj (congrArg Subtype.val e), fun y => ?_⟩
  obtain ⟨x, hx⟩ := ((h n).ex _).mp y.2
  exact ⟨x, Subtype.ext hx⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Tower
