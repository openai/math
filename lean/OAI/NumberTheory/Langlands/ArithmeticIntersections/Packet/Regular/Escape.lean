module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Spry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Pencil

/-!
# From one-box to array test property

Escape a proper predicate by some coordinate axis; then using pencils,
choose a common map from a one-box array escaping any finite list.
Apply one-box interpolation on preimages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

variable {S : Space} {P : Palette S} {a b c : Shape} {I J : Ivl S} {X Y R : Cut S}

theorem pair_arrow {f g : Cut S} (pf : Gen P (a ⋈ b) f) (pg : Gen P (a ⋈ c) g)
    (hf : f.Hom (P.arr a) (P.arr b)) (hg : g.Hom (P.arr a) (P.arr c)) :
    ∃ u, Gen P (a ⋈ (b ⋈ c)) u ∧ u.Hom (P.arr a) (P.arr (b ⋈ c)) ∧
      ∀ x y z, pair x (pair y z) ∈ u ↔ pair x y ∈ f ∧ pair x z ∈ g := by
  let u := (rot (f.prod (P.arr c).hi) ⊓ rot (rot (g.rev.prod (P.arr b).hi))).rev
  have mem (x y z) : pair x (pair y z) ∈ u ↔ pair x y ∈ f ∧ pair x z ∈ g := by
    simp only [u, pair_mem_rev, mem_inf, mem_rot, pair_mem_prod]
    exact ⟨fun h => ⟨h.1.1,h.2.1⟩,
      fun h => ⟨⟨h.1,(pg.rel.2 h.2).2⟩, h.2,(pf.rel.2 h.1).2⟩⟩
  have pu : Gen P (a ⋈ (b ⋈ c)) u :=
    ((pf.prod (.hi c)).rotate.inf (pg.rev.prod (.hi b)).rotate.rotate).rev

  refine ⟨u,pu,⟨pu.rel, le_antisymm pu.rel.dom_le ?_, ?_⟩,mem⟩
  · intro x hx
    obtain ⟨y,hy⟩ := hf.exists_output hx
    obtain ⟨z,hz⟩ := hg.exists_output hx
    exact ⟨_,(mem _ _ _).mpr ⟨hy,hz⟩⟩
  · rw [arr_join, Ivl.prod_lo, ← hf.mulVal, ← hg.mulVal]
    exact ext_pair fun y z => mem 0 y z

theorem escape (ne : ¬ (P.arr a).hi ≤ X) :
    ∃ f, Gen P (.one ⋈ a) f ∧ f.Hom (P.arr .one) (P.arr a) ∧ ¬ f.ran ≤ X := by
  induction a generalizing X with
  | one => exact ⟨_,Gen.ident _,Ivl.hom_ident _,by rwa [Ivl.ran_ident]⟩
  | join b c ihb ihc =>
    rw [arr_join,Ivl.prod_hi,prod_le,not_and_or] at ne
    have p := full P .one
    rcases ne with l|r
    · obtain ⟨f,pf,hf,nf⟩ := ihb l
      obtain ⟨u,pu,hu,mem⟩ := pair_arrow pf (p.zero (full P c)) hf (Ivl.hom_zero ..)
      refine ⟨u,pu,hu,fun le => nf ?_⟩
      rintro y ⟨x,hx⟩
      exact le (mem_ran_of ((mem _ _ _).mpr ⟨hx,(pf.rel.2 hx).1,Cut.zero_mem _⟩))
    · obtain ⟨g,pg,hg,ng⟩ := ihc r
      obtain ⟨u,pu,hu,mem⟩ := pair_arrow (p.zero (full P b)) pg (Ivl.hom_zero ..) hg
      refine ⟨u,pu,hu,fun le => ng ?_⟩
      rintro y ⟨x,hx⟩
      exact le (mem_ran_of ((mem _ _ _).mpr ⟨⟨(pg.rel.2 hx).1,Cut.zero_mem _⟩,hx⟩))

theorem spry_all (h : Spry P .one) (a : Shape) : Spry P a := by
  intro ι _ _ x hx σ δ hs hd
  obtain ⟨f,pf,hf,n⟩ :=
    simultaneous_escape (full P .one) (full P a) x (fun i =>
      escape (fun le => (hx i).2 (le_antisymm (hx i).1.has.2 le)))
  have pre (i) : Gen P .one (f.rev.image (x i)) ∧ f.rev.image (x i) ≠ (P.arr .one).hi := by
    refine ⟨pf.rev.image (hx i).1, fun e => n i ?_⟩
    rw [← pf.rel.image_hi, hf.image_le_iff (Ivl.has_hi _) (hx i).1.has, e]
  obtain ⟨y,py,bd,m⟩ := h _ pre (lt_min hs zero_lt_one) hd
  have p := pf.image py
  refine ⟨_,p,(hf.size_image_le py.has).trans bd,fun i => ?_⟩
  have mul : f.mulVal ≤ x i := hf.mulVal.trans_le (hx i).1.has.1
  have ker : f.ker ≤ f.rev.image (x i) := by
    rw [← mulVal_rev]; exact mulVal_le_image ..
  refine lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_right (min_le_left σ 1) p.has.size_nonneg)
  rw [inf_comm, ← image_inf_rev_image _ mul, hf.size_image (py.has.inf (pre i).1.has),
    inf_assoc, inf_of_le_right ker, hf.size_image py.has, mul_sub,
    inf_comm y (f.rev.image _)]
  refine (sub_lt_sub_right (m i) _).trans_le (sub_le_sub_left ?_ _)
  exact (mul_le_of_le_one_left
    (py.has.inf pf.rel.has_ker).size_nonneg (min_le_right ..))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
