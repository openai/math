module

public import OAI.NumberTheory.Langlands.LocalClear
public import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-!
# Global clearing of denominators

For powers of a line section. No chosen coherence necessary.
-/

public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG.QC

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {L : Line X}
  {A : CommAlgCat.{0} k} {x : X A} {M : QC X}

variable {P : ℕ → QC X}

/-- A multiplicative family with the expected first power. -/
structure Powers (s : L.sheaf.Sec) (t : ∀ n, (P n).Sec) : Prop where
  first : ∃ f : L.sheaf ⟶ P 1, s.map f = t 1
  add (m n : ℕ) : ∃ f : (P m).tensor (P n) ⟶ P (m+n),
    ((t m).tensor (t n)).map f = t (m+n)

namespace Powers

variable {s : L.sheaf.Sec} {t : ∀ n, (P n).Sec} (ht : Powers s t)

include ht

lemma divisible (e : L.Frame x) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ v, (t n).eval x = e.coeff (s.eval x) ^ m • v := by
  let a := e.coeff (s.eval x)
  obtain ⟨w, hw⟩ : ∃ w, (t 1).eval x = a • w := by
    obtain ⟨f, hf⟩ := ht.first
    refine ⟨f.app x e.vec, ?_⟩
    rw [← hf, Sec.eval_map, ← f.app_smul, e.coeff_smul_vec]
  refine (eventually_ge_atTop m).mono ?_
  change ∀ n ≥ m, ∃ v, (t n).eval x = a ^ m • v
  induction m with
  | zero => exact fun n _ ↦ ⟨_, by rw [pow_zero, one_smul]⟩
  | succ m ih =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨f, hf⟩ := ht.add n 1
      obtain ⟨v, hv⟩ := ih n (by omega)
      refine ⟨f.app x (tmul v w), ?_⟩
      rw [← hf, Sec.eval_map, Sec.eval_tensor, hv, hw,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← mul_smul, ← pow_succ,
        f.app_smul]

variable {j : Y ⟶ X} (hj : OpenImm j) (hr : Set.range (ptMap j) = s.nonvanishing)

include hj hr

lemma matches_loc (e : L.Frame x) (u : ((pull j).obj M).Sec) :
    ∀ᶠ n : ℕ in atTop, ∃ v : (M.tensor (P n)).obj x,
      Matches (u.tensor ((t n).pull j)) v := by
  obtain ⟨m, hm⟩ := (basicAt_frame hj hr e).extend u
  exact (ht.divisible e m).mono fun _ ↦ hm _ _

lemma matches_zero (e : L.Frame x) (v : M.obj x) (hv : Matches (j := j) 0 v) :
    ∀ᶠ n : ℕ in atTop, ((t n).right M).app x v = 0 := by
  obtain ⟨m, hm⟩ := (basicAt_frame hj hr e).kill hv
  refine (ht.divisible e m).mono ?_
  rintro n ⟨w, hw⟩
  rw [Sec.right_app, hw, ← TensorProduct.smul_tmul, hm, TensorProduct.zero_tmul]

variable [IsScheme X] [CompactSpace X.Pt]

lemma kill (v : M.Sec) (hv : v.pull j = 0) :
    ∀ᶠ n : ℕ in atTop, v.tensor (t n) = 0 := by
  obtain ⟨_, c, hc, he⟩ := framed_cover L
  have hk : ∀ᶠ n : ℕ in atTop, ∀ i, (v.tensor (t n)).eval (c i).x = 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    obtain ⟨e⟩ := he i
    have hm := matches_eval (j := j) v (c i).x
    rw [hv] at hm
    simpa only [Sec.eval_tensor, Sec.right_app] using ht.matches_zero hj hr e _ hm
  exact hk.mono fun _ hn ↦ sec_ext_chart hc hn

lemma extend (hq : CompactOverlaps X) (u : ((pull j).obj M).Sec) :
    ∀ᶠ n : ℕ in atTop, ∃ v : (M.tensor (P n)).Sec, v.pull j = u.tensor ((t n).pull j) := by
  obtain ⟨_, c, hc, he⟩ := framed_cover L
  obtain ⟨m, hm⟩ := (eventually_all.mpr (fun i ↦ ht.matches_loc hj hr (he i).some u)).exists
  have hw := eventually_extend_chart hq hc hm (fun n ↦ (t n).right _) (by
    rintro i a ⟨φ, hφ⟩ v hv
    exact ht.matches_zero hj hr ((he i).some.map φ hφ) _ hv)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hw
  refine eventually_atTop.mpr ⟨m+n₀, fun n hn ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
  obtain ⟨w, hw⟩ := hn₀ n (by omega)
  obtain ⟨f, hf⟩ := ht.add m n
  refine ⟨(w.map (tensorAssoc _ _ _).hom).map (tensorHom (𝟙 M) f), ?_⟩
  rw [Sec.pull_map, Sec.pull_map, hw]
  let g : ((pull j).obj (P m)).tensor ((pull j).obj (P n)) ⟶ ((pull j).obj (P (m+n))) :=
    (pull j).map f
  have hg : (((t m).pull j).tensor ((t n).pull j)).map g = (t (m+n)).pull j := by
    rw [← hf, Sec.pull_map]; rfl
  rw [Sec.pull_right]
  change ((((u.tensor ((t m).pull j)).map (((t n).pull j).right _)).map
    (tensorAssoc _ _ _).hom).map (tensorHom (𝟙 _) g)) = _
  rw [Sec.map_right, Sec.map_tensorAssoc, Sec.map_tensorHom, Sec.map_id, hg]

end Powers
end OAI.NumberTheory.Langlands.AG.QC
