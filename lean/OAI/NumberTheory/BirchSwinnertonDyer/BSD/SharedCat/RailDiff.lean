module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Difference map

We may use any sum presentations. When each right restriction is
epic the difference is epic; when they have sections of nonnegative
delay so does the difference (in fast presentations). The kernel
exists given fast splittings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Preadditive

namespace BSD.SharedCat

variable {C D : Type*} [Category* C] [Category* D]

namespace Rail

variable {n : ℕ}

section additive
variable [Preadditive C] {E O E' O' K K' T : C}
variable (r : Rail n C) (e : Parts r.piece E) (o : Parts r.overlap O)

/-- Difference map. -/
def diff : E ⟶ O :=
  o.lift (fun i => e.π i.succ ≫ r.right i - e.π i.castSucc ≫ r.left i)

@[reassoc]
lemma diff_π (i) : r.diff e o ≫ o.π i =
    e.π i.succ ≫ r.right i - e.π i.castSucc ≫ r.left i :=
  o.lift_π ..

@[reassoc]
lemma diff_naturality {s : Rail n C} (e' : Parts s.piece E') (o' : Parts s.overlap O')
    (f : r ⟶ s) :
    r.diff e o ≫ o.diag o' f.overlap = e.diag e' f.piece ≫ s.diff e' o' := by
  apply o'.π_ext
  intro i
  simp only [Category.assoc, Parts.diag_π]
  rw [diff_π_assoc,diff_π, sub_comp, comp_sub]
  simp only [Category.assoc, Parts.diag_π_assoc, f.left, f.right]


lemma diff_post [Preadditive D] (F : C ⥤ D) [F.Additive] :
    (r.post F).diff (e.map F) (o.map F) = F.map (r.diff e o) := by
  apply (o.map F).π_ext
  intro i
  erw [diff_π]
  change F.map _ ≫ F.map _ - F.map _ ≫ F.map _ = _ ≫ F.map _
  erw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← F.map_sub, diff_π]

lemma kernel_iff (g : T ⟶ E) :
    g ≫ r.diff e o = 0 ↔
    ∀ i : Fin n, (g ≫ e.π i.castSucc) ≫ r.left i = (g ≫ e.π i.succ) ≫ r.right i := by
  constructor
  · intro h i
    have z := h =≫ o.π i
    rw [zero_comp,Category.assoc,diff_π,comp_sub,sub_eq_zero] at z
    rw [Category.assoc,Category.assoc,z]
  · intro h
    apply o.π_ext
    intro i
    rw [zero_comp,Category.assoc,diff_π,comp_sub,sub_eq_zero]
    simpa using (h i).symm

/-- Legs from an arrow landing in the kernel. -/
def legs (f : K ⟶ E) (h : f ≫ r.diff e o = 0) : r.Legs K :=
  ⟨fun i => f ≫ e.π i, (kernel_iff ..).mp h⟩

variable {r}

namespace Legs

variable (d : r.Legs K)

/-- Inclusion into pieces. -/
def ι : K ⟶ E := e.lift d.π

@[reassoc]
lemma ι_π (i) : d.ι e ≫ e.π i = d.π i := e.lift_π ..

@[reassoc]
lemma ι_diff : d.ι e ≫ r.diff e o = 0 := by rw [kernel_iff]; simp [ι_π,d.eq]

lemma ι_post [Preadditive D] (F : C ⥤ D) [F.Additive] :
    (d.post F).ι (e.map F) = F.map (d.ι e) := by
  apply (e.map F).π_ext
  intro i
  erw [ι_π]
  exact (congrArg F.map (d.ι_π e i)).symm.trans (F.map_comp ..)

@[reassoc]
lemma ι_naturality {s : Rail n C} (e' : Parts s.piece E') (d' : s.Legs K')
    (f : r ⟶ s) (g : K ⟶ K') (h : ∀ i, d.π i ≫ f.piece i = g ≫ d'.π i) :
    d.ι e ≫ e.diag e' f.piece = g ≫ d'.ι e' := by
  apply e'.π_ext
  intro i
  simp only [Category.assoc, Parts.diag_π, ι_π_assoc, ι_π, h]

end Legs

lemma legs_ι (f : K ⟶ E) (h : f ≫ r.diff e o = 0) :
    (r.legs e o f h).ι e = f :=
  e.π_ext (fun _ => Legs.ι_π ..)

namespace Core

variable {d : r.Legs K} (h : Core d)
include h

lemma mono_ι : Mono (d.ι e) :=
  ⟨fun _ _ p => h.hom_ext (fun i => by rw [← d.ι_π e, ← Category.assoc,p,Category.assoc])⟩

lemma factor (f : T ⟶ E) (z : f ≫ r.diff e o = 0) : ∃ g, g ≫ d.ι e = f := by
  refine ⟨h.lift (r.legs e o f z),e.π_ext (fun i => ?_)⟩
  rw [Category.assoc,Legs.ι_π,lift_π]
  rfl

def isKernel : IsLimit (KernelFork.ofι _ (d.ι_diff e o)) :=
  have := h.mono_ι e
  KernelFork.IsLimit.ofι' _ _ (fun f z =>
    ⟨_,(h.factor e o f z).choose_spec⟩)

omit h

lemma of_factor (m : Mono (d.ι e))
    (k : ∀ ⦃T⦄ (f : T ⟶ E), f ≫ r.diff e o = 0 → ∃ g, g ≫ d.ι e = f) :
    Core d where
  hom_ext w := (cancel_mono (d.ι e)).mp (e.π_ext fun i => by
    rw [Category.assoc, Category.assoc, Legs.ι_π]; exact w i)
  lift_exists c := by
    obtain ⟨g,p⟩ := k _ (c.ι_diff e o)
    exact ⟨g,fun i => by rw [← d.ι_π e, ← Category.assoc,p,Legs.ι_π]⟩

lemma of_kernel (k : IsLimit (KernelFork.ofι _ (d.ι_diff e o))) :
    Core d :=
  of_factor e o (Fork.IsLimit.mono k) (fun _ f z =>
    ⟨_,(KernelFork.IsLimit.lift' k f z).property⟩)

lemma legs (j : K ⟶ E) (z : j ≫ r.diff e o = 0)
    (k : IsLimit (KernelFork.ofι _ z)) : Core (r.legs e o j z) :=
  of_factor e o (by rw [legs_ι]; exact Fork.IsLimit.mono k) (fun _ f z' => by
    rw [legs_ι]; exact ⟨_,(KernelFork.IsLimit.lift' k f z').property⟩)

end Core

variable (r)

/-- The difference is epic if all right restrictions are epic. -/
lemma epi_diff (h : ∀ i, Epi (r.right i)) : Epi (r.diff e o) := by
  apply epi_of_cancel_zero
  intro T f z
  have t : ∑ i, o.π i ≫ o.ι i = 𝟙 _ := o.total (by simp)
  apply o.ι_ext
  simp only [comp_zero]
  intro i
  induction i using (wellFounded_gt (α:=Fin n)).induction with
  | h i ih =>
    have ne' {j : Fin n} (h : j ≤ i) : i.succ ≠ j.castSucc :=
      (show j.castSucc < i.succ from Nat.lt_succ_of_le h).ne'
    have w : ∑ j, e.ι i.succ ≫ r.diff e o ≫ o.π j ≫ o.ι j ≫ f = 0 := by
      rw [← comp_sum, ← comp_sum, show ∑ j, o.π j ≫ o.ι j ≫ f = f by
        simpa [sum_comp] using t =≫ f, z, comp_zero]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at w
    · have := h i
      rw [diff_π_assoc,sub_comp,comp_sub,Category.assoc,Category.assoc,e.ι_π_assoc,
        e.ι_π_ne_assoc (ne' le_rfl), zero_comp, sub_zero] at w
      rw [← cancel_epi (r.right i),w,comp_zero]
    · intro j _ ne
      obtain lt|gt := lt_or_gt_of_ne ne
      · rw [diff_π_assoc,sub_comp,comp_sub,Category.assoc,Category.assoc,
          e.ι_π_ne_assoc ((Fin.succ_injective n).ne lt.ne'),
          e.ι_π_ne_assoc (ne' lt.le), zero_comp, zero_comp, sub_zero]
      · rw [ih j gt]
        simp

end additive

section abelian
variable [Abelian C] {r : Rail n C} {E O K : C}
variable (e : Parts r.piece E) (o : Parts r.overlap O)

lemma exists_core (r : Rail n C) : ∃ K, ∃ d : r.Legs K, Core d := by
  let e : Parts r.piece _ := Parts.coproduct .finite
  let o : Parts r.overlap _ := Parts.coproduct .finite
  exact ⟨_,_, Core.legs e o _ (kernel.condition _) (kernelIsKernel _)⟩

variable {d : r.Legs K} (h : Core d)
include h

lemma Core.ses (ep : ∀ i, Epi (r.right i)) : IsSES (d.ι e) (r.diff e o) :=
  ⟨.of_isKernel _ (h.isKernel e o), h.mono_ι e, r.epi_diff e o ep⟩

lemma Core.post [Abelian D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] : Core (d.post F) := by
  let e : Parts r.piece _ := Parts.coproduct .finite
  let o : Parts r.overlap _ := Parts.coproduct .finite
  have k := isLimitForkMapOfIsLimit' F (d.ι_diff e o) (h.isKernel e o)
  apply of_factor (e.map F) (o.map F)
  · rw [Legs.ι_post]
    exact Fork.IsLimit.mono k
  · rw [Legs.ι_post, diff_post]
    exact fun _ f z => ⟨_,(KernelFork.IsLimit.lift' k f z).property⟩

end abelian

end Rail

variable [Preadditive C]

section fast
variable [FDel C]

def FastSum.toParts {I : Type*} [Finite I] {x : I → C} (S : FastSum x) :
    Parts x S.obj where
  ι := S.ι
  π := S.π
  ι_π := S.ι_π_self
  ι_π_ne := S.ι_π_ne
  sum_id :=
    letI := Fintype.ofFinite I
    ⟨Finset.univ,S.total⟩

namespace Rail

variable {n : ℕ} {r : Rail n C} {K : C}

/-- Fast projections detecting all delays. -/
structure Precise (d : r.Legs K) : Prop where
  fast i : Del 0 (d.π i)
  detect {a : ℝ} {T : C} {f : T ⟶ K} (h : ∀ i, Del a (f ≫ d.π i)) : Del a f

lemma Precise.const (n : ℕ) (K : C) : Precise (Legs.const n K) where
  fast _ := Del.id K
  detect {a _ f} h := (Category.comp_id f) ▸ (show Del a (f ≫ 𝟙 K) from h 0)

variable (e : FastSum r.piece) (o : FastSum r.overlap)

lemma del_diff (l : ∀ i, Del 0 (r.left i)) (k : ∀ i, Del 0 (r.right i)) :
    Del 0 (r.diff e.toParts o.toParts) :=
  o.del_to fun i => by
    change Del 0 (_ ≫ o.toParts.π i)
    rw [diff_π]
    exact ((e.π_del _).zero_comp (k i)).sub ((e.π_del _).zero_comp (l i))

lemma exists_del_section (l : ∀ i, Del 0 (r.left i))
    (s : ∀ i, ∃ a, a ≫ r.right i = 𝟙 _ ∧ Del 0 a) :
    ∃ g, g ≫ r.diff e.toParts o.toParts = 𝟙 _ ∧ Del 0 g := by
  choose a k d using s
  let u : ∀ i, o.obj ⟶ r.piece i :=
    Fin.induction 0 (fun i f => (o.π i + f ≫ r.left i) ≫ a i)
  have t i : u i.succ = (o.π i + u i.castSucc ≫ r.left i) ≫ a i :=
    Fin.induction_succ ..
  have fast i : Del 0 (u i) := by
    induction i using Fin.induction with
    | zero => exact Del.zero
    | succ i ih =>
      rw [t]
      exact ((o.π_del i).add (ih.zero_comp (l i))).zero_comp (d i)
  refine ⟨e.lift u, o.toParts.π_ext (fun i => ?_), e.del_lift fast⟩
  rw [Category.assoc,diff_π,Category.id_comp,comp_sub]
  erw [e.lift_π_assoc,e.lift_π_assoc,t,Category.assoc,k,Category.comp_id,add_sub_cancel_right]
  rfl

section
variable {g : o.obj ⟶ e.obj}
variable (hg : g ≫ r.diff e.toParts o.toParts = 𝟙 _)
variable (b : FastSplit (𝟙 _ - r.diff e.toParts o.toParts ≫ g))

include hg

lemma section_idem :
    (𝟙 _ - r.diff e.toParts o.toParts ≫ g) ≫
      (𝟙 _ - r.diff e.toParts o.toParts ≫ g) =
    𝟙 _ - r.diff e.toParts o.toParts ≫ g := by
  rw [sub_comp,Category.id_comp,comp_sub,Category.comp_id,Category.assoc]
  rw [← Category.assoc g,hg,Category.id_comp, sub_self, sub_zero]

lemma split_zero : b.ι ≫ r.diff e.toParts o.toParts = 0 := by
  rw [← cancel_epi b.π, b.π_ι_assoc, sub_comp, Category.assoc, hg]
  simp

/-- Legs given splitting of the projector onto the kernel of the difference map. -/
def splitLegs : r.Legs b.obj := r.legs _ _ _ (split_zero _ _ hg b)

lemma splitLegs_ι : (splitLegs e o hg b).ι e.toParts = b.ι := legs_ι ..

lemma split_core : Core (splitLegs e o hg b) :=
  .of_factor e.toParts o.toParts (by rw [splitLegs_ι]; infer_instance) (by
    intro T f z
    refine ⟨f ≫ b.π, ?_⟩
    rw [splitLegs_ι,Category.assoc,b.π_ι,comp_sub,Category.comp_id,
      ← Category.assoc,z,zero_comp,sub_zero])

lemma split_precise : Precise (splitLegs e o hg b) where
  fast i := b.ι_del.zero_comp (e.π_del i)
  detect {a _ f} h := by
    have hi : Del a (f ≫ b.ι) := e.del_to fun i => by rw [Category.assoc]; exact h i
    simpa using hi.comp_zero b.π_del

end

lemma exists_precise (r : Rail n C) [HasFastSums C] [HasFastSplitting C]
    (l : ∀ i, Del 0 (r.left i)) (k : ∀ i, Del 0 (r.right i))
    (s : ∀ i, ∃ a, a ≫ r.right i = 𝟙 _ ∧ Del 0 a) :
    ∃ K, ∃ d : r.Legs K, Core d ∧ Precise d := by
  let e := fastSum r.piece
  let o := fastSum r.overlap
  obtain ⟨g,hg,d⟩ := exists_del_section e o l s
  let b := fastSplit (section_idem e o hg) ((Del.id _).sub ((del_diff e o l k).zero_comp d))
  exact ⟨_,_,split_core e o hg b,split_precise e o hg b⟩

end Rail
end fast
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
