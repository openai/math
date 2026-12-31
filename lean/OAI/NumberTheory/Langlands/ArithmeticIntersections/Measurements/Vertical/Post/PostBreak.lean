module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Post.PostPin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Broken.Break

/-!
# Printed decomposition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Post

open Assembly World Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {u v w : D.post.W}
variable {a : Apt N} {t b : ℝ}

open Assembly.Model Capture

variable [Engine] [Nontrivial N] [Law D.post]
variable {M : Model D.post} [Good M]
variable {x : M.A w t} {y z : Raw p Ls}

private lemma exists_piece (M : Model D.post) [Good M]
    (a : Apt N) (s : Slice) (h : D.post.Val w t z b) :
    ∀ᶠ v in ahead w, ∃ y, v.val.Pin a t b s y ∧
      M.val v t y = (M.cuts v t a).proj s.cell (M.val v t z) := by
  refine ahead_iff.mpr fun u hu => ?_
  have k := h.extend (visit_le hu)
  have hz : Grade (M.val u t z) b := (Good.grade_val k.1 _).mpr k.2
  obtain ⟨v,hv,y,p,e⟩ := pin s
    (hz.of_norm_le (SpectrumLaw.norm_proj_le a s.cell _))
    ((M.cuts u t a).on_proj ..)
  refine ⟨v,hv,fun r hr => ⟨y,p.extend (visit_le hr),?_⟩⟩
  have py : D.post.Live v t y := p.val.1
  rw [← Good.map_val (visit_le hr) py,e,Good.map_trans,Good.map_cuts,Good.map_val _ k.1]

omit [Engine] [Nontrivial N] in
private lemma val_sum {ι : Type} (M : Model D.post) [Good M]
    (y : ι → D.post.Z) (hy : ∀ i, D.post.Live w t (y i)) (s : Finset ι) :
    D.post.Live w t (∑ i ∈ s, y i) ∧
    M.val w t (∑ i ∈ s, y i) = ∑ i ∈ s, M.val w t (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    refine ⟨Data.live_zero,?_⟩
    rw [← BaseLaw.sc_zero,Good.val_sc,map_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Good.val_add (hy i) ih.1,ih.2]
    exact ⟨(hy i).add ih.1,rfl⟩

lemma broken (M : Model D.post) [Good M]
    (a : Apt N) {C} (F : Plan C) (h : D.post.Val w t z b) :
    ∀ᶠ v in ahead w, ∃ y, v.val.Broken a t b F z y := by
  filter_upwards [eventually_all.mpr (fun i => exists_piece M a (F.piece i) h),
    ahead_le w] with v hp hv
  choose y hy e using hp
  refine ⟨y,hy,?_⟩
  obtain ⟨k,eq⟩ := val_sum (w := v) (t := t) M y (fun i => (hy i).val.1) Finset.univ
  have eq : M.val v t (∑ i, y i) = M.val v t z := by
    rw [eq]
    simp_rw [e]
    exact F.sum ..
  have l := (h.1.extend hv).sub k
  have h0 : M.val v t (z - ∑ i, y i) = 0 :=
    add_right_cancel (by rw [← Good.val_add l k, sub_add_cancel, zero_add,eq])
  exact fun _ => ⟨l,(Good.grade_val (M := M) l _).mp (h0.symm ▸ grade_zero)⟩

end Post

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
