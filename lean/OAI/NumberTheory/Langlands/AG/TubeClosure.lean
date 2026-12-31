module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.QIdeal.Ops
import OAI.NumberTheory.Langlands.AG.QIdealDescent
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Closed-set control for high-order tubes
-/

@[expose] public section

open Set Filter CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y : Space k}

namespace TubeClosure

open Langlands

variable {I J : QIdeal X}

set_option backward.isDefEq.respectTransparency.types false in
private lemma raises (hI : I.FG) (h : J.vanishing ⊆ I.vanishing)
    {A} (f : Spec A ⟶ X) :
    ∀ᶠ n : ℕ in atTop, (I^n).pull f ≤ J.pull f := by
  let x := f.app (𝟙 A)
  have l : I.val x ≤ (J.val x).radical := by
    rw [Ideal.radical_eq_sInf]
    rintro a ha
    rw [Ideal.mem_sInf]
    rintro P ⟨j,p⟩
    exact (I.mem_vanishing x ⟨P,p⟩).mp (h ((J.mem_vanishing x ⟨P,p⟩).mpr j)) ha
  obtain ⟨m,hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg l (hI x)
  filter_upwards [eventually_ge_atTop m] with n hn
  intro B (y : A ⟶ B)
  have e : f.app y = X.map y x := by
    rw [show x = f.app (𝟙 A) from rfl, ← f.naturality]
    exact congrArg f.app (Category.id_comp _).symm
  rw [QIdeal.val_pull,QIdeal.val_pull,e,QIdeal.naturality,QIdeal.naturality,QIdeal.val_pow]
  exact Ideal.map_mono ((Ideal.pow_le_pow_right hn).trans hm)

private lemma bound [ChartedAPI k] (hx : Charted X) (hI : I.FG)
    (h : J.vanishing ⊆ I.vanishing) : ∀ᶠ n : ℕ in atTop, I^n ≤ J := by
  obtain ⟨U,a,ha,hs⟩ := hx.atlas
  have := ha.domain.qcSepScheme
  have := QcSepScheme.compact (X := U)
  obtain ⟨s,t⟩ := isCompact_univ (X := U.Pt) |>.elim_finite_subcover Chart.range Chart.isOpen_range
    (fun x _ => mem_iUnion.mpr (Chart.cover x))
  let f (i : s) := i.val.ι ≫ a
  have e (i) : Etale (f i) := i.val.openImm.etale.comp ha.etale
  have q : FpqcJoint f := by
    refine FpqcJoint.of_flat_lfp (fun i => (etale_iff.mp (e i)).1)
      (fun i => (etale_iff.mp (e i)).2.2) fun x => ?_
    obtain ⟨y,rfl⟩ := hs x
    obtain ⟨i,hi,l⟩ := mem_iUnion₂.mp (t (mem_univ y))
    rw [← i.range_ptMap] at l
    obtain ⟨z,rfl⟩ := l
    exact ⟨⟨i,hi⟩,z,by simp [f]⟩
  exact (eventually_all.mpr fun i => raises hI h (f i)).mono fun _ => q.ideal_le

private lemma clopen (hI : I.FG) {n : ℕ} (s : I^n ≤ I^(n+1)) :
    IsClosed I.good := by
  refine (pt_isClosed _).mpr fun A x => ?_
  have e := s x
  rw [pow_succ', QIdeal.val_mul] at e
  obtain ⟨r,b,w⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    _ _ (hI.pow n x) e
  refine Eq.mp (congrArg IsClosed ?_) (PrimeSpectrum.isClosed_zeroLocus ({r} : Set A))
  ext p
  rw [PrimeSpectrum.mem_zeroLocus, singleton_subset_iff, mem_preimage, I.mem_good]
  change r ∈ p.asIdeal ↔ _
  constructor
  · intro h u
    have l := p.asIdeal.sub_mem h (u b)
    rw [sub_sub_cancel] at l
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr l)
  · intro u
    by_contra h
    apply u
    intro t ht
    have z : r * t ^ n = 0 := w _ (by rw [QIdeal.val_pow]; exact Ideal.pow_mem_pow ht _)
    have m := p.isPrime.mem_or_mem_of_mul_eq_zero z
    exact p.isPrime.mem_of_pow_mem n (m.resolve_left h)

/-- Suppose a closed set contains the zero set of a system over an open.
Thicken the system by allowing multiples of a sufficiently high power
of the ideal cutting out the boundary. Then every specialization from
the open to boundary subject to these thickened equations still lands
in the given closed set. -/
theorem bound_closure [ChartedAPI k] (hx : Charted X) (hI : I.FG)
    {s : Set X.Pt} (hs : IsClosed s)
    (h : J.vanishing ∩ I.good ⊆ s) :
    ∃ m : ℕ, ∀ ⦃Y : Space k⦄ (f : Y ⟶ X),
      J.pull f ≤ (I.pull f)^m →
        closure (ptMap f ⁻¹' I.good) ∩ (ptMap f ⁻¹' I.vanishing) ⊆ ptMap f ⁻¹' s := by
  let i := (X.onSet sᶜ).ι
  have oi := openImm_onSet hs.isOpen_compl
  have u : (J.pull i).vanishing ⊆ (I.pull i).vanishing := by
    rw [QIdeal.vanishing_pull,QIdeal.vanishing_pull]
    intro x hx
    by_contra hn
    have w : ptMap i x ∈ sᶜ := (range_ptMap_onSet _).subset (mem_range_self x)
    exact w (h ⟨hx,hn⟩)
  obtain ⟨n,b⟩ := (bound (hx.openImm oi) (hI.pull i) u).exists
  use n+1
  intro Y f e y p
  by_contra hy
  have sq := pb.isPullback f i
  obtain ⟨z,rfl⟩ := sq.range_ptMap.symm.subset (show y ∈ _ from
    (range_ptMap_onSet _).symm.subset hy)

  have q := (oi.base sq.flip).isOpenMap.preimage_closure_subset_closure_preimage
    (mem_preimage.mpr p.1)
  have c : IsClosed (((I.pull f).pull (pb.fst f i)).good) := by
    refine clopen ((hI.pull f).pull _) (n := n) ?_
    refine le_trans (b := (J.pull f).pull (pb.fst f i)) ?_ ?_
    · rw [← QIdeal.pull_comp,← QIdeal.pull_comp,sq.w,QIdeal.pull_comp,QIdeal.pull_comp,
        ← QIdeal.pull_pow]
      exact QIdeal.pull_mono _ b
    · rw [← QIdeal.pull_pow]
      exact QIdeal.pull_mono _ e
  rw [QIdeal.good_pull,QIdeal.good_pull] at c
  rw [c.closure_eq] at q
  exact q p.2

end TubeClosure
end OAI.NumberTheory.Langlands.AG
