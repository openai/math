module

public import OAI.NumberTheory.HeckeWeil.Prism.PL.Basic
public import Mathlib.Analysis.Convex.Function
import OAI.NumberTheory.HeckeWeil.Prism.PL.Pieces
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Data.Finset.Lattice.Prod

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace PL

variable {f g : PL V}

lemma Cvx.convexOn (hf : f.Cvx) : ConvexOn ℝ Set.univ f := by
  obtain ⟨s, hs, rfl⟩ := hf
  exact Finset.sup'_induction hs _ (p := fun f : PL V => ConvexOn ℝ Set.univ f)
    (fun _ h _ k => h.sup k) fun p _ =>
      ((innerₗ V p.site).convexOn convex_univ).add_const p.b

/-- Genuine pieces are supporting when convex. -/
private lemma support (h : ConvexOn ℝ Set.univ f) :
    ∃ (s : Finset (Pair V)) (hs : s.Nonempty),
      f = s.sup' hs Pair.pl ∧ ∀ p ∈ s, ∃ x, f x = p x := by
  obtain ⟨s, k, l⟩ := f.exists_genuine
  have hs : s.Nonempty := (k 0).imp fun _ a => a.1
  refine ⟨s, hs, ?_, fun p hp => (l p hp).imp fun _ e => e.eq_of_nhds⟩
  apply le_antisymm
  · intro x
    obtain ⟨p, hp, e⟩ := k x
    exact e.le.trans (Finset.le_sup' Pair.pl hp x)
  · refine Finset.sup'_le _ _ fun p hp y => ?_
    obtain ⟨x, he⟩ := l p hp
    have low : IsLocalMin (fun z => f z - p z) x :=
      he.mono fun z hz => by simp [he.eq_of_nhds, hz]
    have conc : ConcaveOn ℝ Set.univ (p : V → ℝ) :=
      ((innerₗ V p.site).concaveOn convex_univ).add_const p.b
    have := IsMinOn.of_isLocalMin_of_convex_univ low (h.sub conc) y
    rw [he.eq_of_nhds, sub_self, sub_nonneg] at this
    exact this

lemma cvx_iff_convexOn (f : PL V) : f.Cvx ↔ ConvexOn ℝ Set.univ f :=
  ⟨Cvx.convexOn, fun h =>
    let ⟨s, hs, e, _⟩ := support h
    ⟨s, hs, e⟩⟩

lemma cvx_zero : Cvx (0 : PL V) :=
  (cvx_iff_convexOn _).mpr (convexOn_const _ convex_univ)

lemma Cvx.sup (hf : f.Cvx) (hg : g.Cvx) : (f ⊔ g).Cvx :=
  (cvx_iff_convexOn _).mpr (hf.convexOn.sup hg.convexOn)

lemma cvx_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → PL V}
    (hf : ∀ i ∈ s, (f i).Cvx) : (s.sup' hs f).Cvx :=
  Finset.sup'_induction hs _ (fun _ h _ k => h.sup k) hf

lemma Cvx.add (hf : f.Cvx) (hg : g.Cvx) : (f + g).Cvx :=
  (cvx_iff_convexOn _).mpr (hf.convexOn.add hg.convexOn)

lemma Cvx.sub_const (hf : f.Cvx) (a) : (f - const a).Cvx :=
  (cvx_iff_convexOn _).mpr (hf.convexOn.sub (concaveOn_const a convex_univ))

lemma Cvx.smul {a : ℝ} (hf : f.Cvx) (ha : 0 ≤ a) : (a • f).Cvx :=
  (cvx_iff_convexOn _).mpr (hf.convexOn.smul ha)

lemma Cvx.exists_pair_le (hf : f.Cvx) (P : V) :
    ∃ p : Pair V, p.pl ≤ f ∧ p P = f P := by
  obtain ⟨s, hs, rfl⟩ := hf
  rw [sup'_apply]
  obtain ⟨p, hp, e⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
  exact ⟨p, Finset.le_sup' _ hp, e.symm⟩

/-- Finite minimum of convex functions. -/
lemma exists_inf'_cvx (f : PL V) :
    ∃ (s : Finset (PL V)) (hs : s.Nonempty), (∀ g ∈ s, Cvx g) ∧ f = s.inf' hs id := by
  classical
  induction f using PL.induction with
  | pair p =>
    exact ⟨{p.pl}, Finset.singleton_nonempty _, by simpa using p.cvx, by simp⟩
  | sup _ _ h k =>
    obtain ⟨s, hs, h, rfl⟩ := h
    obtain ⟨t, ht, k, rfl⟩ := k
    refine ⟨(s ×ˢ t).image (fun p => p.1 ⊔ p.2), (hs.product ht).image _, ?_, ?_⟩
    · intro f hf
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
      exact (h _ (Finset.mem_product.mp hp).1).sup (k _ (Finset.mem_product.mp hp).2)
    · rw [Finset.inf'_image]
      exact Finset.inf'_sup_inf' hs ht id id
  | inf _ _ h k =>
    obtain ⟨s, hs, h, rfl⟩ := h
    obtain ⟨t, ht, k, rfl⟩ := k
    exact ⟨s ∪ t, hs.mono Finset.subset_union_left,
      fun _ hf => (Finset.mem_union.mp hf).elim (h _) (k _),
      (Finset.inf'_union hs ht id).symm⟩

lemma homog_zero : Homog (0 : PL V) := fun _ _ _ => by simp

namespace Homog

lemma apply_zero (hf : f.Homog) : f 0 = 0 := by simpa using hf 0 le_rfl 0

lemma add (hf : f.Homog) (hg : g.Homog) : (f + g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_add]

lemma neg (hf : f.Homog) : (-f).Homog := by
  intro c hc P; simp [hf c hc]

lemma sub (hf : f.Homog) (hg : g.Homog) : (f - g).Homog := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma smul (hf : f.Homog) (a : ℝ) : (a • f).Homog := by
  intro c hc P; simp only [smul_apply, hf c hc]; ring

lemma sup (hf : f.Homog) (hg : g.Homog) : (f ⊔ g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_max_of_nonneg _ _ hc]

lemma inf (hf : f.Homog) (hg : g.Homog) : (f ⊓ g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_min_of_nonneg _ _ hc]

end Homog

/-- Homogeneous specialization: finite max of linear pairs. -/
lemma Cvx.exists_lin (hf : f.Cvx) (hf' : f.Homog) :
    ∃ (s : Finset V) (hs : s.Nonempty), f = s.sup' hs (fun x => (Pair.mk x 0).pl) := by
  classical
  obtain ⟨s, hs, e, touch⟩ := support hf.convexOn
  refine ⟨s.image Pair.site, hs.image _, e.trans ?_⟩
  rw [Finset.sup'_image]
  apply Finset.sup'_congr _ rfl
  intro p hp
  apply congrArg Pair.pl
  refine Pair.ext rfl ?_
  have le (x) : p x ≤ f x := by rw [e]; exact Finset.le_sup' Pair.pl hp x
  have h := le 0
  rw [Pair.apply_zero, hf'.apply_zero] at h
  refine h.antisymm ?_
  -- A tap with negative intercept couldn't touch: double the touching point.
  obtain ⟨x, hx⟩ := touch p hp
  have h := le ((2 : ℝ) • x)
  rw [hf' _ (by norm_num), hx, Pair.apply_def, real_inner_smul_right, Pair.apply_def] at h
  linarith only [h]

end PL

end OAI.NumberTheory.HeckeWeil.Prism
