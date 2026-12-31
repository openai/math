module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

open scoped ENNReal

namespace Lane

variable {R I : Type} [Ring R]
  {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

abbrev box (A : ∀ i, Submodule R (M i)) := Submodule.pi Set.univ A

variable (A B : ∀ i, Submodule R (M i))

lemma mem {x} : x ∈ box A ↔ ∀ i, x i ∈ A i := by simp [box, Submodule.mem_pi]

lemma inf : box (fun i => A i ⊓ B i) = box A ⊓ box B := by
  ext; simp only [mem, Submodule.mem_inf, forall_and]

lemma sup : box (fun i => A i ⊔ B i) = box A ⊔ box B := by
  ext x
  simp only [mem, Submodule.mem_sup]
  constructor
  · intro h
    choose y hy z hz e using h
    exact ⟨y, hy, z, hz, funext e⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨y i, hy i, z i, hz i, rfl⟩

lemma map (f : ∀ i, M i →ₗ[R] N i) :
    box (fun i => (A i).map (f i)) = (box A).map (LinearMap.piMap f) := by
  ext x
  simp only [mem, Submodule.mem_map]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨y, hy, funext e⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨y i, hy i, rfl⟩

lemma comap (f : ∀ i, N i →ₗ[R] M i) :
    box (fun i => (A i).comap (f i)) = (box A).comap (LinearMap.piMap f) := rfl

lemma ker (f : ∀ i, M i →ₗ[R] N i) :
    box (fun i => (f i).ker) = (LinearMap.piMap f).ker := by
  ext; simp only [mem, LinearMap.mem_ker]; exact funext_iff.symm

def equiv : box A ≃ₗ[R] (∀ i, A i) where
  toFun x i := ⟨x.val i, (mem A).mp x.property i⟩
  invFun y := ⟨fun i => (y i).val, (mem A).mpr (fun i => (y i).property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Lane

section
open Lane

variable (E : Point) {I : Type} [Fintype I]
  {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module E.R (M i)]

lemma lane_length_pi (A : ∀ i, Submodule E.R (M i)) :
    E.length (box A) = ∑ i, E.length (A i) :=
  (E.length_equiv (equiv A)).trans (E.length_pi _)

lemma lane_h_pi (A B : ∀ i, Submodule E.R (M i)) :
    E.h (box A : Set (∀ i, M i)) (box B) = ∑ i, E.h (A i : Set (M i)) (B i) := by
  simp_rw [← E.length_map_mkQ (A _) (B _)]
  rw [← E.lane_length_pi, Lane.map, E.length_map, ← Lane.ker]
  simp

end

namespace Transfer

open Lane Filter
open scoped Topology

variable {Ω : Type} {E : Ω → Point} {s : Ω → ℝ≥0∞} {κ : Ω → Cardinal.{0}} {u : Ultrafilter Ω}
  (T : Transfer E u s κ) {I : Ω → Type}
  {M : ∀ n, I n → Type} [∀ n i, AddCommGroup (M n i)] [∀ n i, Module (E n).R (M n i)]
  {N : ∀ n, I n → Type} [∀ n i, AddCommGroup (N n i)] [∀ n i, Module (E n).R (N n i)]
  (A B : ∀ n i, Submodule (E n).R (M n i))

variable (M) in
/-- Product transfer for arrays of modules. -/
abbrev lanes := T.Obj (fun n => ∀ i, M n i)

/-- Transfer of product submodules. -/
def lane : Submodule T.target.R (T.lanes M) :=
  T.submodule (fun n => box (A n))

/-- Transfer of componentwise maps. -/
def flock (f : ∀ n i, M n i →ₗ[(E n).R] N n i) : T.lanes M →ₗ[T.target.R] T.lanes N :=
  T.lin (fun n => LinearMap.piMap (f n))

lemma rep_flock (f : ∀ n i, M n i →ₗ[(E n).R] N n i) (x : T.lanes M) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (T.flock f x) ω i = f _ i (T.rep x ω i) :=
  (T.rep_lin _ x).mono fun _ h => congrFun h

lemma mem_lane {x : T.lanes M} :
    x ∈ T.lane A ↔ ∀ᶠ ω in T.env, ∀ i, T.rep x ω i ∈ A _ i := by
  simp only [lane, T.mem_submodule, Lane.mem]

variable {A B}

lemma lane_mono (h : ∀ᶠ n in u, ∀ i, A n i ≤ B n i) :
    T.lane A ≤ T.lane B :=
  T.submodule_mono (h.mono fun _ e => Submodule.pi_mono fun i _ => e i)

lemma lane_congr (h : ∀ᶠ n in u, ∀ i, A n i = B n i) :
    T.lane A = T.lane B :=
  le_antisymm (T.lane_mono (h.mono fun _ e i => (e i).le))
    (T.lane_mono (h.mono fun _ e i => (e i).ge))

variable (A B)

variable (M) in
lemma lane_bot : T.lane (M := M) (fun _ _ => ⊥) = ⊥ := by
  simp only [lane, box, Submodule.pi_univ_bot, T.submodule_bot]

variable (M) in
lemma lane_top : T.lane (M := M) (fun _ _ => ⊤) = ⊤ := by
  simp only [lane, box, Submodule.pi_top, T.submodule_top]

lemma lane_inf : T.lane (fun n i => A n i ⊓ B n i) = T.lane A ⊓ T.lane B := by
  simp only [lane, Lane.inf, T.submodule_inf]

lemma lane_sup : T.lane (fun n i => A n i ⊔ B n i) = T.lane A ⊔ T.lane B := by
  simp only [lane, Lane.sup, T.submodule_sup]

lemma lane_map (f : ∀ n i, M n i →ₗ[(E n).R] N n i) :
    T.lane (fun n i => (A n i).map (f n i)) = (T.lane A).map (T.flock f) := by
  simp only [lane, flock, Lane.map, T.submodule_map]

lemma lane_comap (f : ∀ n i, N n i →ₗ[(E n).R] M n i) :
    T.lane (fun n i => (A n i).comap (f n i)) = (T.lane A).comap (T.flock f) :=
  T.submodule_comap (fun n => box (A n)) (fun n => LinearMap.piMap (f n))

lemma lane_ker (f : ∀ n i, M n i →ₗ[(E n).R] N n i) :
    T.lane (fun n i => (f n i).ker) = (T.flock f).ker := by
  simp only [lane, flock, Lane.ker, T.submodule_ker]

lemma lane_range (f : ∀ n i, M n i →ₗ[(E n).R] N n i) :
    T.lane (fun n i => (f n i).range) = (T.flock f).range := by
  simpa only [T.lane_top, Submodule.map_top] using T.lane_map (fun _ _ => ⊤) f

section
variable [∀ n, Fintype (I n)]

lemma tendsto_lane_length : Tendsto (fun n => s n * ∑ i, (E n).length (A n i)) u
    (𝓝 (T.target.length (T.lane A))) := by
  simp_rw [← lane_length_pi]
  exact T.tendsto_submodule_length _

lemma lane_le_iff : T.lane A ≤ T.lane B ↔
    Tendsto (fun n => s n * ∑ i, (E n).h (A n i : Set (M n i)) (B n i)) u (𝓝 0) := by
  simp_rw [← lane_h_pi]
  exact T.submodule_le_iff

end

lemma flock_eq (f : ∀ n i, M n i →ₗ[(E n).R] N n i)
    {x : T.lanes M} {y : T.lanes N}
    (h : ∀ᶠ ω in T.env, ∀ i, f _ i (T.rep x ω i) = T.rep y ω i) :
    T.flock f x = y := by
  apply T.ext
  filter_upwards [T.rep_flock f x, h] with ω e k
  exact funext fun i => (e i).trans (k i)

lemma flock_congr {f g : ∀ n i, M n i →ₗ[(E n).R] N n i}
    (h : ∀ᶠ n in u, ∀ i, f n i = g n i) :
    T.flock f = T.flock g := by
  have h' := eventually_map.mp (T.projection.symm ▸ h)
  ext x
  apply T.flock_eq
  filter_upwards [T.rep_flock g x, h'] with ω e k i
  rw [k i, e i]

variable (M) in
lemma flock_id : T.flock (M := M) (N := M) (fun _ _ => LinearMap.id) = LinearMap.id := by
  ext x
  exact T.flock_eq _ (Eventually.of_forall fun _ _ => rfl)

lemma flock_comp
    {P : ∀ n, I n → Type} [∀ n i, AddCommGroup (P n i)] [∀ n i, Module (E n).R (P n i)]
    (g : ∀ n i, N n i →ₗ[(E n).R] P n i) (f : ∀ n i, M n i →ₗ[(E n).R] N n i) :
    T.flock (fun n i => (g n i).comp (f n i)) = (T.flock g).comp (T.flock f) := by
  ext x
  rw [LinearMap.comp_apply]
  apply T.flock_eq
  filter_upwards [T.rep_flock f x, T.rep_flock g (T.flock f x)] with ω e k i
  rw [k i, e i, LinearMap.comp_apply]

variable (M N) in
lemma flock_zero : T.flock (M := M) (N := N) (fun _ _ => 0) = 0 := by
  ext x
  rw [LinearMap.zero_apply]
  apply T.flock_eq
  filter_upwards [T.rep_zero (X := fun n => ∀ i, N n i)] with ω e i
  rw [e]; rfl

lemma flock_add (f g : ∀ n i, M n i →ₗ[(E n).R] N n i) :
    T.flock (fun n i => f n i + g n i) = T.flock f + T.flock g := by
  ext x
  rw [LinearMap.add_apply]
  apply T.flock_eq
  filter_upwards [T.rep_flock f x, T.rep_flock g x, T.rep_add (T.flock f x) (T.flock g x)]
    with ω e k l i
  rw [l, Pi.add_apply, e i, k i, LinearMap.add_apply]

lemma flock_injective (f : ∀ n i, M n i →ₗ[(E n).R] N n i)
    (h : ∀ᶠ n in u, ∀ i, Function.Injective (f n i)) : Function.Injective (T.flock f) := by
  rw [← LinearMap.ker_eq_bot, ← T.lane_ker, ← T.lane_bot M]
  exact T.lane_congr (h.mono fun _ e i => LinearMap.ker_eq_bot.mpr (e i))

lemma flock_surjective (f : ∀ n i, M n i →ₗ[(E n).R] N n i)
    (h : ∀ᶠ n in u, ∀ i, Function.Surjective (f n i)) : Function.Surjective (T.flock f) := by
  rw [← LinearMap.range_eq_top, ← T.lane_range, ← T.lane_top N]
  exact T.lane_congr (h.mono fun _ e i => LinearMap.range_eq_top.mpr (e i))

end Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP.Point
