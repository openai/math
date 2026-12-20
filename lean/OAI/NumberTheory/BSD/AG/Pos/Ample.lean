module
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.Nary.Product
import OAI.NumberTheory.BSD.AG.Pos.Generated
import OAI.NumberTheory.BSD.AG.VB.LineSection
import OAI.NumberTheory.BSD.AG.Space.QCS
import OAI.NumberTheory.BSD.AG.Nary.ProductInduction

/-!
# Ample lines

A line is ample here if there is a finite affine cover by nonvanishing
loci of sections of positive powers. We give elementary permanence
properties and basic-open API. Nonvanishing loci always give affine
*morphisms*. Consequently presence of an ample line entails QCS.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space}

namespace Line

variable {L M : Line X} {s t : Val X} {n : ℕ}

namespace Section

theorem basic_pull (h : L.Section s) (f : Hom Y X) :
    (h.pull f).basic = f.pre h.basic := rfl

theorem basic_pow (h : L.Section s) (hn : 0 < n) : (h.pow n).basic = h.basic :=
  TopologicalSpace.Opens.ext (Set.ext fun _ => isUnit_pow_iff hn.ne')

theorem basic_mul (h : L.Section s) (k : M.Section t) :
    (h.mul k).basic = h.basic ⊓ k.basic :=
  TopologicalSpace.Opens.ext (Set.ext fun _ => IsUnit.mul_iff)

theorem basic_one : (Section.one (X := X)).basic = ⊤ :=
  top_unique fun _ _ => isUnit_one

theorem basic_transport (h : L.Section s) (e : L.Iso M) :
    (e.transport h).basic = h.basic :=
  TopologicalSpace.Opens.ext (Set.ext fun p =>
    IsUnit.mul_iff.trans (and_iff_right (e.isUnit.map (Val.eval p.x))))

/-- Trivialization on the nonvanishing locus. -/
def basicIso (h : L.Section s) : Iso 0 (L.pull h.basic.incl) :=
  Iso.mk' (h.basic.incl.val s) (by rw [sub_zero]; exact h.pull _) fun p => p.x.property

@[simp] theorem basicIso_val (h : L.Section s) :
    h.basicIso.val = h.basic.incl.val s := rfl

end Section

theorem exists_open_iso (L : Line X) (p : Point X) :
    ∃ U : Open X, p ∈ U ∧ Nonempty (Iso 0 (L.pull U.incl)) := by
  obtain ⟨U,hp,h⟩ := regAt_iff.mp (L.regAt_frame p)
  exact ⟨U,hp,⟨Iso.mk' _ (by rw [sub_zero]; exact h.restrict)
    fun q => (L.frame p).isUnit.map (Val.eval (U.incl q.x))⟩⟩

theorem Section.isAff (h : L.Section s) : h.basic.incl.IsAff := by
  refine Hom.isAff_local fun p => ?_
  obtain ⟨U,hp,⟨e⟩⟩ := L.exists_open_iso p
  refine ⟨U,hp,?_⟩
  obtain ⟨i,hi,-,he⟩ := (h.basic.incl.cart_restrict U).unique_iso
    (U.incl.cart_restrict h.basic).flip
  rw [← he]
  refine Hom.IsAff.comp ?_ hi.isAff
  rw [← h.basic_pull, ← (h.pull U.incl).basic_transport e.symm]
  exact isAff_basicOpen
    ⟨_, zero_section_iff.mp (e.symm.transport (h.pull U.incl))⟩

theorem Section.affine [Affine X] (h : L.Section s) : Affine h.basic.space :=
  Hom.IsAff.affine h.isAff

theorem Section.qcs [QCS X] (h : L.Section s) : QCS h.basic.space := Hom.IsAff.qcs h.isAff

/-- A principal open in given degree. -/
def Principal (L : Line X) (U : Open X) : Prop :=
  ∃ s, ∃ h : L.Section s, h.basic = U

theorem Section.principal (h : L.Section s) : L.Principal h.basic :=
  ⟨_,h,rfl⟩

namespace Principal

variable {U V : Open X}

theorem zero : Principal (X := X) 0 ⊤ :=
  ⟨_, Section.one, Section.basic_one⟩

theorem add : L.Principal U → M.Principal V → (L+M).Principal (U ⊓ V) := by
  rintro ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
  exact ⟨_, h.mul k, h.basic_mul k⟩

theorem nsmul (h : L.Principal U) (hn : 0 < n) : (n • L).Principal U := by
  obtain ⟨_,h,rfl⟩ := h
  exact ⟨_, h.pow n, h.basic_pow hn⟩

theorem pull (h : L.Principal U) (f : Hom Y X) : (L.pull f).Principal (f.pre U) := by
  obtain ⟨_,h,rfl⟩ := h
  exact ⟨_, h.pull f, rfl⟩

theorem iso (h : L.Principal U) (e : L.Iso M) : M.Principal U := by
  obtain ⟨_,h,rfl⟩ := h
  exact ⟨_, e.transport h, h.basic_transport e⟩

theorem isAff : L.Principal U → U.incl.IsAff := by
  rintro ⟨_,h,rfl⟩
  exact h.isAff

end Principal

/-- Ampleness with powers all one. -/
def Charted (L : Line X) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (U : ι → Open X), (∀ i, L.Principal (U i)) ∧
    (∀ i, Affine (U i).space) ∧ (∀ p : Point X, ∃ i, p ∈ U i)

namespace Charted

theorem of_cover {ι : Type*} [Finite ι] (U : ι → Open X)
    (h : ∀ i, L.Principal (U i)) (a : ∀ i, Affine (U i).space)
    (c : ∀ p : Point X, ∃ i, p ∈ U i) : L.Charted :=
  let ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  ⟨Fin n, inferInstance, fun i => U (e.symm i), fun _ => h _, fun _ => a _,
    fun p => let ⟨i,hi⟩ := c p; ⟨e i, by simpa using hi⟩⟩

theorem of_sections {ι : Type*} [Finite ι] (s : ι → Val X)
    (h : ∀ i, L.Section (s i)) (a : ∀ i, Affine (h i).basic.space)
    (c : ∀ p : Point X, ∃ i, p ∈ (h i).basic) : L.Charted :=
  of_cover _ (fun i => (h i).principal) a c

theorem sections (h : L.Charted) :
    ∃ (ι : Type) (_ : Finite ι) (s : ι → Val X) (h : ∀ i, L.Section (s i)),
      (∀ i, Affine (h i).basic.space) ∧ (∀ p : Point X, ∃ i, p ∈ (h i).basic) := by
  obtain ⟨ι,fin,U,h,a,c⟩ := h
  choose s h e using h
  exact ⟨ι,fin,s,h, by simpa only [e], by simpa only [e]⟩

theorem generated (h : L.Charted) : L.Generated :=
  let ⟨_,_,s,h,_,c⟩ := h.sections
  .of_sections s h c

theorem qcs (h : L.Charted) : QCS X :=
  let ⟨_,_,U,h,a,c⟩ := h
  .of_isAff_cover U c a (fun i => (h i).isAff)

theorem iso (h : L.Charted) (e : L.Iso M) : M.Charted :=
  let ⟨ι,fin,U,h,a,c⟩ := h
  ⟨ι,fin,U,fun i => (h i).iso e,a,c⟩

theorem nsmul (h : L.Charted) (hn : 0 < n) : (n • L).Charted :=
  let ⟨ι,fin,U,h,a,c⟩ := h
  ⟨ι,fin,U,fun i => (h i).nsmul hn,a,c⟩

theorem pull (h : L.Charted) {f : Hom Y X} (hf : f.IsAff) :
    (L.pull f).Charted :=
  let ⟨_,_,_,h,_,c⟩ := h
  of_cover _ (fun i => (h i).pull f) (fun _ => hf.affine_pre _) fun p => c (f.point p)

theorem add_generated (h : L.Charted) (k : M.Generated) : (L+M).Charted := by
  obtain ⟨ι,fin,U,h,a,c⟩ := h
  obtain ⟨n,s,k,d⟩ := k.sections
  refine of_cover (fun i : ι × Fin n => U i.1 ⊓ (k i.2).basic)
    (fun _ => (h _).add (k _).principal)
    (fun _ => (Open.cart_inf _ _).affine (k _).isAff) fun p => ?_
  obtain ⟨i,hi⟩ := c p
  obtain ⟨j,hj⟩ := d p
  exact ⟨⟨i,j⟩,hi,hj⟩

theorem prod {M : Line Y} (h : L.Charted) (k : M.Charted) :
    (L.pull (.fst X Y) + M.pull (.snd X Y)).Charted := by
  obtain ⟨ι,fin,U,h,a,c⟩ := h
  obtain ⟨κ,fin',V,k,b,d⟩ := k
  refine of_cover (fun i : ι × κ => (U i.1).prod (V i.2))
    (fun _ => ((h _).pull _).add ((k _).pull _))
    (fun _ => inferInstance) fun p => ?_
  obtain ⟨i,hi⟩ := c ((Hom.fst X Y).point p)
  obtain ⟨j,hj⟩ := d ((Hom.snd X Y).point p)
  exact ⟨⟨i,j⟩,hi,hj⟩

theorem zero [Affine X] : Charted (0 : Line X) :=
  of_sections (fun _ : Unit => 1) (fun _ => Section.one)
    (fun _ => Section.one.affine) fun _ => ⟨(),isUnit_one⟩

end Charted

theorem ample_iff_charted : L.Ample ↔ ∃ n : ℕ, 0 < n ∧ (n • L).Charted := by
  constructor
  · rintro ⟨ι,fin,n,s,h,pos,a,c⟩
    let := Fintype.ofFinite ι
    have hp : 0 < ∏ i, n i := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (pos i).ne')
    refine ⟨_,hp,Charted.of_cover _ ?_ a c⟩
    intro i
    obtain ⟨m,hm⟩ : n i ∣ ∏ j, n j := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [hm] at hp ⊢
    rw [mul_comm, mul_smul]
    exact (h i).principal.nsmul (Nat.pos_of_mul_pos_left hp)
  · rintro ⟨n,pos,h⟩
    obtain ⟨ι,fin,s,h,a,c⟩ := h.sections
    exact ⟨ι,fin,_,s,h,fun _ => pos,a,c⟩

theorem Charted.ample (h : L.Charted) : L.Ample :=
  ample_iff_charted.mpr ⟨1, by decide, by rwa [one_smul]⟩

namespace Ample

theorem charted (h : L.Ample) : ∃ n : ℕ, 0 < n ∧ (n • L).Charted :=
  ample_iff_charted.mp h

theorem qcs (h : L.Ample) : QCS X :=
  let ⟨_,_,h⟩ := h.charted
  h.qcs

theorem nsmul (h : L.Ample) (hn : 0 < n) : (n • L).Ample :=
  let ⟨m,hm,h⟩ := h.charted
  ample_iff_charted.mpr ⟨m,hm,by rw [smul_comm]; exact h.nsmul hn⟩

theorem of_nsmul (hn : 0 < n) (h : (n • L).Ample) : L.Ample :=
  let ⟨_,hm,h⟩ := h.charted
  ample_iff_charted.mpr ⟨_,Nat.mul_pos hm hn,by rwa [mul_smul]⟩

theorem iso (h : L.Ample) (e : L.Iso M) : M.Ample :=
  let ⟨_,hm,h⟩ := h.charted
  ample_iff_charted.mpr ⟨_,hm,h.iso (e.nsmul _)⟩

theorem zero [Affine X] : Ample (0 : Line X) := Charted.zero.ample

theorem pull (h : L.Ample) {f : Hom Y X} (hf : f.IsAff) : (L.pull f).Ample :=
  let ⟨_,hm,h⟩ := h.charted
  ample_iff_charted.mpr ⟨_,hm,by rw [← nsmul_pull]; exact h.pull hf⟩

theorem add_generated (h : L.Ample) (k : M.Generated) : (L+M).Ample :=
  let ⟨_,hm,h⟩ := h.charted
  ample_iff_charted.mpr ⟨_,hm,by rw [smul_add]; exact h.add_generated (k.nsmul _)⟩

theorem of_generated_sub (h : L.Ample) (k : (M - L).Generated) : M.Ample := by
  simpa using h.add_generated k

theorem add (h : L.Ample) (k : M.Ample) : (L+M).Ample := by
  obtain ⟨m,hm,k⟩ := k.charted
  refine of_nsmul hm ?_
  rw [smul_add]
  exact (h.nsmul hm).add_generated k.generated

theorem charted_pair {M : Line Y} (h : L.Ample) (k : M.Ample) :
    ∃ n : ℕ, 0 < n ∧ (n • L).Charted ∧ (n • M).Charted :=
  let ⟨_,hm,h⟩ := h.charted
  let ⟨_,hn,k⟩ := k.charted
  ⟨_,Nat.mul_pos hm hn, by rw [mul_comm, mul_smul]; exact h.nsmul hn,
    by rw [mul_smul]; exact k.nsmul hm⟩

theorem prod {M : Line Y} (h : L.Ample) (k : M.Ample) :
    (L.pull (.fst X Y) + M.pull (.snd X Y)).Ample := by
  obtain ⟨n,hn,h,k⟩ := h.charted_pair k
  refine ample_iff_charted.mpr ⟨_,hn,?_⟩
  rw [smul_add, ← nsmul_pull, ← nsmul_pull]
  exact h.prod k

end Ample

theorem ample_nsmul_iff (hn : 0 < n) : (n • L).Ample ↔ L.Ample :=
  ⟨Ample.of_nsmul hn, fun h => h.nsmul hn⟩

theorem Iso.ample_iff (e : L.Iso M) : L.Ample ↔ M.Ample :=
  ⟨(·.iso e), (·.iso e.symm)⟩

end Line

variable {A : Type} [CommRing A] {P : Space} [Over A P]

section Prod

variable [Over A X] [Over A Y] {a : Hom P X} {b : Hom P Y} {L : Line X} {M : Line Y}

theorem IsProd.ample (e : IsProd A a b) (h : L.Ample) (k : M.Ample) :
    (L.pull a + M.pull b).Ample := by
  have v := (h.prod k).pull (e.cart.diagonal.isAff (Hom.isAff_of_affine _))
  rw [Line.add_pull] at v
  exact v

theorem IsProd.charted (e : IsProd A a b) (h : L.Charted) (k : M.Charted) :
    (L.pull a + M.pull b).Charted := by
  have v := (h.prod k).pull (e.cart.diagonal.isAff (Hom.isAff_of_affine _))
  rw [Line.add_pull] at v
  exact v

end Prod

namespace IsPi

variable {I : Type} [Fintype I] {X : I → Space} [∀ i, Over A (X i)]
  {p : ∀ i, Hom P (X i)} {L : ∀ i, Line (X i)}

theorem line_induction (e : IsPi A p)
    (D : {T : Space} → [Over A T] → Line T → Prop)
    (empty : ∀ {T : Space} [Over A T], (base A T).IsIso → D (0 : Line T))
    (prod : ∀ {T U V : Space} [Over A T] [Over A U] [Over A V]
      {u : Hom T U} {v : Hom T V} {B C}, IsProd A u v →
        D B → D C → D (B.pull u + C.pull v))
    (h : ∀ i, D (L i)) : D (∑ i, (L i).pull (p i)) := by
  classical
  induction hn : Nat.card I using Nat.strong_induction_on generalizing P I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl hem =>
      rw [Fintype.sum_empty]
      exact empty e.empty
    | inr hne =>
      obtain ⟨i⟩ := hne
      have tail := RelPi.isPi A (fun j : {j // j ≠ i} => X j)
      obtain ⟨r, hr, e'⟩ := e.split i tail
      have k := prod hr (h i) (ih _ ((card_tail_lt i).trans_eq hn)
        tail (L := fun j : {j // j ≠ i} => L j) (fun j => h j) rfl)
      rw [Line.sum_pull] at k
      simp only [← Line.pull_comp, e'] at k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
      exact k

theorem ample (e : IsPi A p) (h : ∀ i, (L i).Ample) : (∑ i, (L i).pull (p i)).Ample :=
  e.line_induction (fun L => L.Ample)
    (fun he => have := he.affine_iff.mpr inferInstance; .zero)
    (fun e => e.ample) h

theorem charted (e : IsPi A p) (h : ∀ i, (L i).Charted) : (∑ i, (L i).pull (p i)).Charted :=
  e.line_induction (fun L => L.Charted)
    (fun he => have := he.affine_iff.mpr inferInstance; .zero)
    (fun e => e.charted) h

end IsPi
end OAI.NumberTheory.BSD.AG
