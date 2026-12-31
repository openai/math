module

public import Mathlib.Analysis.Convex.KreinMilman

/-!
# A short common eigenvector trick
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open Set

/-- Compact set with commuting self-maps has a compact subsystem on which
they're onto. -/
private lemma subsystem {ι X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} (ne : s.Nonempty) (cp : IsCompact s) (F : ι → X → X)
    (cts : ∀ i, ContinuousOn (F i) s)
    (maps : ∀ i, MapsTo (F i) s s)
    (comm : ∀ i j, ∀ x ∈ s, F i (F j x) = F j (F i x)) :
    ∃ t ⊆ s, t.Nonempty ∧ IsCompact t ∧ ∀ i, F i '' t = t := by
  let G := {t | t ⊆ s ∧ IsClosed t ∧ t.Nonempty ∧ ∀ i, MapsTo (F i) t t}
  obtain ⟨t, min⟩ : ∃ t, Minimal (· ∈ G) t := by
    apply zorn_superset
    intro C hC tot
    rcases C.eq_empty_or_nonempty with rfl|⟨t, ht⟩
    · exact ⟨s, ⟨Subset.rfl, cp.isClosed, ne, maps⟩, fun _ => False.elim⟩
    let : Nonempty (↥C) := ⟨⟨t, ht⟩⟩
    refine ⟨⋂₀ C, ⟨(sInter_subset_of_mem ht).trans (hC ht).1,
      isClosed_sInter fun _ h => (hC h).2.1, ?_, ?_⟩, fun _ => sInter_subset_of_mem⟩
    · rw [sInter_eq_iInter]
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
        (fun t u => ?_) (fun v => (hC v.property).2.2.1)
        (fun v => cp.of_isClosed_subset (hC v.property).2.1 (hC v.property).1)
        (fun v => (hC v.property).2.1)
      rcases tot.total t.property u.property with h|h
      · exact ⟨t, Subset.rfl, h⟩
      · exact ⟨u, h, Subset.rfl⟩
    · exact fun i _ hx _ hu => (hC hu).2.2.2 i (hx _ hu)
  obtain ⟨ts, ct, nt, mt⟩ := min.prop
  have kt := cp.of_isClosed_subset ct ts
  refine ⟨t, ts, nt, kt, fun i => ?_⟩
  have sub := (mt i).image_subset
  have gf : F i '' t ∈ G := by
    refine ⟨sub.trans ts, (kt.image_of_continuousOn ((cts i).mono ts)).isClosed,
      nt.image _, ?_⟩
    rintro j _ ⟨x, hx, rfl⟩
    exact ⟨_, mt j hx, comm i j x (ts hx)⟩
  exact sub.antisymm (min.2 gf sub)

/-- A family of shifts preserving a cone with compact section, commuting on
the cone. Find a member of the section simultaneously scaling them all. -/
theorem commonEigen {ι κ : Type*} (e : κ) (C : Set (κ → ℝ))
    (add : ∀ {x y}, x ∈ C → y ∈ C → x + y ∈ C)
    (smul : ∀ {x}, x ∈ C → ∀ a : ℝ, 0 ≤ a → a • x ∈ C)
    (nn : ∀ {x}, x ∈ C → 0 ≤ x e)
    (ne : {x ∈ C | x e = 1}.Nonempty)
    (cp : IsCompact {x ∈ C | x e = 1})
    (s : ι → κ → κ)
    (shift : ∀ i, ∀ x ∈ C, x ∘ s i ∈ C)
    (comm : ∀ i j, ∀ x ∈ C, ∀ k, x (s i (s j k)) = x (s j (s i k))) :
    ∃ x ∈ C, x e = 1 ∧ ∀ i k, x (s i k) = x (s i e) * x k := by
  -- Projectivize I+c S_i. These continuous self-maps commute.
  let K := {x ∈ C | x e = 1}
  let G (u : ι × {c : ℝ // 0 ≤ c}) (x : κ → ℝ) :=
    x + u.2.val • (x ∘ s u.1)
  let F u x k := G u x k / G u x e
  have pos u x (hx : x ∈ K) : 0 < G u x e := by
    exact add_pos_of_pos_of_nonneg (by rw [hx.2]; norm_num)
      (mul_nonneg u.2.property (nn (shift _ _ hx.1)))
  have maps u : MapsTo (F u) K K := by
    intro x hx
    refine ⟨?_, div_self (pos u x hx).ne'⟩
    have hg : G u x ∈ C :=
      add hx.1 (smul (shift _ _ hx.1) _ u.2.property)
    convert smul hg _ (inv_nonneg.mpr (pos u x hx).le) using 1
    ext k
    simp [F, div_eq_mul_inv, mul_comm]
  have cts u : ContinuousOn (F u) K := by
    have h k : Continuous (fun x => G u x k) := by
      simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      fun_prop
    exact continuousOn_pi.mpr fun k =>
      (h k).continuousOn.div (h e).continuousOn fun x hx => (pos u x hx).ne'
  have com u v x (hx : x ∈ K) : F u (F v x) = F v (F u x) := by
    have aux a b k : F a (F b x) k =
        G a (G b x) k / G a (G b x) e := by
      have h i : G a (F b x) i = G a (G b x) i / G b x e := by
        change G b x i / _ + _ * (_ / _) = (_ + _ * _) / _
        rw [← mul_div_assoc, ← add_div]
        rfl
      unfold F at *
      rw [h, h, div_div_div_cancel_right₀ (pos b x hx).ne']
    have h : G u (G v x) = G v (G u x) := by
      ext k
      simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      rw [comm _ _ x hx.1]
      ring
    ext k
    rw [aux, aux, h]

  obtain ⟨t, sub, nt, ct, onto⟩ := subsystem ne cp F cts maps com
  obtain ⟨x, hx, ex⟩ := ct.extremePoints_nonempty nt
  refine ⟨x, (sub hx).1, (sub hx).2, ?_⟩
  intro i k
  let u : ι × {c : ℝ // 0 ≤ c} := ⟨i, 1, by norm_num⟩
  let v : ι × {c : ℝ // 0 ≤ c} := ⟨i, 2, by norm_num⟩
  obtain ⟨y, hy, fy⟩ : x ∈ F u '' t := by rwa [onto]
  have vy : F v y ∈ t := by rw [← onto v]; exact ⟨y, hy, rfl⟩
  have pu := pos u y (sub hy)
  have pv := pos v y (sub hy)
  have avg j : y j + G v y j = 2 * G u y j := by
    change y j + (y j + 2 * y (s i j)) = 2 * (y j + 1 * y (s i j))
    ring
  have eq : y = x := by
    apply ex hy vy
    refine ⟨1 / (2 * G u y e), G v y e / (2 * G u y e),
      by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq (by positivity)]
      simpa [(sub hy).2] using avg e
    rw [← fy]
    ext j
    change _ * y j + _ * (_ / _) = _ / _
    field_simp
    linarith [avg j]
  subst y
  have h := (div_eq_iff pu.ne').mp (congrFun fy k)
  change x k + 1 * x (s i k) = x k * (x e + 1 * x (s i e)) at h
  rw [(sub hx).2] at h
  linarith only [h]

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
