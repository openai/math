module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Complex.Basic

/-! # Bases adapted to a filtration -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
variable {V W Y : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Y]
  [Module ℂ V] [Module ℂ W] [Module ℂ Y]
variable {I J : Type} [Fintype I] [Fintype J]

structure Staff (D : Submodule ℂ V) (F : ℕ → Submodule ℂ V) (fuel : I → ℕ) (b : I → V) : Prop where
  mem (i) : b i ∈ D
  mark (i) : ∀ p ≤ fuel i, b i ∈ F p
  span (p) (x) : x ∈ D → x ∈ F p →
    ∃ c : I → ℂ, (∀ i, fuel i < p → c i = 0) ∧ ∑ i, c i • b i = x
  free (c : I → ℂ) : ∑ i, c i • b i = 0 → ∀ i, c i = 0

namespace Staff

variable {D : Submodule ℂ V} {F : ℕ → Submodule ℂ V} {fuel : I → ℕ} {b : I → V}

lemma extension {E : Submodule ℂ W} {G : ℕ → Submodule ℂ W} {U : Submodule ℂ Y} {H : ℕ → Submodule ℂ Y}
    {fuel' : J → ℕ} {b' : J → Y}
    (s : Staff D F fuel b) (s' : Staff U H fuel' b')
    (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] Y)
    (onto : ∀ x ∈ E, g x = 0 → ∃ v ∈ D, f v = x)
    (zero : ∀ v ∈ D, g (f v) = 0)
    (inj : ∀ v ∈ D, f v = 0 → v = 0)
    (reflects : ∀ v ∈ D, ∀ p, f v ∈ G p → v ∈ F p)
    (maps : ∀ x ∈ E, g x ∈ U ∧ ∀ p, x ∈ G p → g x ∈ H p)
    (c : I ⊕ J → W)
    (mem : ∀ k, c k ∈ E) (mark : ∀ k, ∀ p ≤ Sum.elim fuel fuel' k, c k ∈ G p)
    (l : ∀ i, c (.inl i) = f (b i))
    (r : ∀ j, g (c (.inr j)) = b' j) :
    Staff E G (Sum.elim fuel fuel') c where
  mem := mem
  mark := mark
  free a h := by
    rw [Fintype.sum_sum_type] at h
    simp_rw [l] at h
    have k := congrArg g h
    have van (i) := zero _ (s.mem i)
    simp [van, r] at k
    have z := s'.free _ k
    simp [z] at h
    have z' := s.free (fun i => a (.inl i)) (inj _
      (sum_mem fun i _ => D.smul_mem _ (s.mem i)) (by simpa))
    rintro (i|j)
    exacts [z' i, z j]
  span p x hx hx' := by
    obtain ⟨a, ha, e⟩ := s'.span p (g x) (maps x hx).1 ((maps x hx).2 p hx')
    let z := ∑ j, a j • c (.inr j)
    obtain ⟨v, hv, k⟩ := onto (x-z)
      (E.sub_mem hx (sum_mem fun j _ => E.smul_mem _ (mem _))) (by simp [z, r, e])
    have hv' : v ∈ F p := by
      apply reflects _ hv
      rw [k]
      refine (G p).sub_mem hx' (sum_mem fun j _ => ?_)
      rcases le_or_gt p (fuel' j) with h|h
      · exact (G p).smul_mem _ (mark _ p h)
      · rw [ha j h, zero_smul]
        exact zero_mem _
    obtain ⟨a', ha', e'⟩ := s.span p v hv hv'
    refine ⟨Sum.elim a' a, ?_, ?_⟩
    · rintro (i|j)
      exacts [ha' i, ha j]
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, l]
      simp_rw [← f.map_smul, ← map_sum, e', k]
      exact sub_add_cancel _ _

private lemma single (p) (e : Module.Basis I ℂ D)
    (yes : ∀ q ≤ p, D ≤ F q) (no : ∀ q, p < q → ∀ x ∈ D, x ∈ F q → x = 0) :
    Staff D F (fun _ : I => p) (fun i => e i) where
  mem i := (e i).2
  mark i q h := yes q h (e i).2
  span q x hx hx' := by
    refine ⟨e.repr ⟨x, hx⟩, fun i l => ?_, ?_⟩
    · have h : (⟨x, hx⟩ : D) = 0 := Subtype.ext (no q l x hx hx')
      rw [h]; simp
    · simpa only [map_sum, map_smul] using! congrArg D.subtype (e.sum_repr ⟨x, hx⟩)
  free c h := by
    have eq : ∑ i, c i • e i = 0 := Subtype.ext (by simpa)
    simpa [eq] using congrFun (e.repr_sum_self c).symm

lemma choose (D : Submodule ℂ V) (F : ℕ → Submodule ℂ V) [FiniteDimensional ℂ V]
    (start : D ≤ F 0)
    (van : ∀ q, 2 ≤ q → ∀ x ∈ D, x ∈ F q → x = 0) :
    ∃ (I : Type) (_ : Fintype I) (fuel : I → ℕ) (b : I → V), Staff D F fuel b := by
  let L := D ⊓ F 1
  let f := (F 1).mkQ
  let U := D.map f
  let a := Module.finBasis ℂ L
  let b := Module.finBasis ℂ U
  have lo : ∀ q ≤ 1, L ≤ F q := by
    intro q h
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · exact inf_le_left.trans start
    · exact inf_le_right
  have l := single 1 a lo (fun _ h x hx => van _ h x hx.1)
  have r := single (F:=fun q => if q = 0 then ⊤ else ⊥) 0 b (by simp) (by
    intro q h x _ h'; rwa [_root_.ite_eq_right h.ne'] at h')
  choose c hc e using fun i => (b i).2
  refine ⟨_, _, _, _, l.extension r .id f ?_ ?_ (fun _ _ h => h) (fun _ _ _ h => h) ?_
    (Sum.elim (fun i => a i) c) ?_ ?_ (fun _ => rfl) e⟩
  · exact fun x hx h => ⟨x, ⟨hx, by simpa [f] using h⟩, rfl⟩
  · intro x hx; simpa [f] using hx.2
  · intro x hx
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro (_ | _ | q) h
    · simp
    · simpa [f]
    · rw [van _ (by omega) x hx h, map_zero]
      exact zero_mem _
  · rintro (i|j)
    exacts [(a i).2.1, hc j]
  · rintro (i|j) q h
    · exact lo q h (a i).2
    · rw [Nat.eq_zero_of_le_zero h]; exact start (hc j)

lemma zero (s : Staff D F fuel b) (L : V →ₗ[ℂ] Module.Dual ℂ W) (w : W) (p : ℕ) :
    (∀ i, p ≤ fuel i → L (b i) w = 0) ↔ ∀ v ∈ D, v ∈ F p → L v w = 0 := by
  refine ⟨?_, fun h _ hi => h _ (s.mem _) (s.mark _ _ hi)⟩
  intro h x hx hx'
  obtain ⟨c, hc, rfl⟩ := s.span p x hx hx'
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases le_or_gt p (fuel i) with l|l
  · simp [h i l]
  · simp [hc i l]

lemma bij (s : Staff D F fuel b) (L : V →ₗ[ℂ] Module.Dual ℂ W)
    (start : D ≤ F 0)
    (left : ∀ v ∈ D, (∀ w, L v w = 0) → v = 0)
    (right : ∀ w, (∀ v ∈ D, L v w = 0) → w = 0) :
    Function.Bijective (LinearMap.pi fun i => L (b i)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun w h => right w fun v hv =>
      (s.zero L w 0).mp (fun i _ => congrFun h i) v hv (start hv)
  classical
  rw [← LinearMap.range_eq_top, ← Submodule.dualAnnihilator_eq_bot_iff]
  apply bot_unique
  intro φ hφ
  let c i := φ (Pi.single i 1)
  have eq x : φ x = ∑ i, c i * x i := by
    have ex : x = ∑ i, x i • (Pi.single i 1 : I → ℂ) := by
      ext j
      simp [Pi.single_apply]
    nth_rw 1 [ex]
    simp [c, mul_comm]
  have k := s.free c (left _ (sum_mem fun i _ => D.smul_mem _ (s.mem i)) fun w => by
    rw [Submodule.mem_dualAnnihilator] at hφ
    have h := hφ _ ⟨w, rfl⟩
    rw [eq] at h
    simpa using h)
  rw [Submodule.mem_bot]
  ext x
  simp [eq, k]

lemma unit (v : V) (hv : v ∈ D) (ne : v ≠ 0)
    (m : v ∈ F 0)
    (span : ∀ x ∈ D, ∃ c : ℂ, c • v = x) (van : ∀ p, 0 < p → ∀ x ∈ D, x ∈ F p → x = 0) :
    Staff D F (fun _ : Unit => 0) (fun _ => v) where
  mem _ := hv
  mark _ := by simpa
  free c h i := by
    simpa [smul_eq_zero, ne] using h
  span p x hx hx' := by
    obtain ⟨c, rfl⟩ := span x hx
    exact ⟨_, fun _ l => (smul_eq_zero.mp (van _ l _ hx hx')).resolve_right ne, by simp⟩

lemma pull {E : Submodule ℂ W} {G : ℕ → Submodule ℂ W}
    (s : Staff D F fuel b)
    (f : W →ₗ[ℂ] V)
    (inj : ∀ x ∈ E, f x = 0 → x = 0)
    (maps : ∀ x ∈ E, f x ∈ D ∧ ∀ p, x ∈ G p → f x ∈ F p)
    (a : I → W)
    (mem : ∀ i, a i ∈ E) (mark : ∀ i, ∀ p ≤ fuel i, a i ∈ G p)
    (eq : ∀ i, f (a i) = b i) :
    Staff E G fuel a where
  mem := mem
  mark := mark
  span p x dx hx := by
    obtain ⟨c, hc, e⟩ := s.span p _ (maps x dx).1 ((maps x dx).2 _ hx)
    refine ⟨c, hc, sub_eq_zero.mp (inj _ (sub_mem
      (sum_mem fun i _ => E.smul_mem _ (mem i)) dx) ?_)⟩
    simp [eq, e]
  free c h := s.free c (by simpa [eq] using congrArg f h)

end Staff
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
