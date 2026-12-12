module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Arc.LeadingTerm
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Spread
public import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Realizing qbar constructible types
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic AG Set Filter

variable {Y Z : Type} [Var Y] [QForm Y] [Var Z] [QForm Z]
variable {α : Type} {l : Filter α} {f : α → Y}

def Hears (l : Filter α) (f : α → Y) (y : Y) :=
  ∀ s : Set Y, ZK s → Defined s → (∀ᶠ z in l, f z ∈ s) → y ∈ s

def Law (l : Filter α) (f : α → Y) (y : Y) :=
  ∀ s : Set Y, ZK s → Defined s → ((∀ᶠ z in l, f z ∈ s) ↔ y ∈ s)

lemma hears (l : Filter α) [NeBot l] (f : α → Y) : ∃ y, Hears l f y := by
  let A := {s : Set Y | ZK s ∧ Defined s ∧ ∀ᶠ z in l, f z ∈ s}
  -- as for spread_bound
  have : Countable A := by
    change A.Countable
    apply countable_defined_zk.mono
    exact fun _ hs => ⟨hs.1,hs.2.1⟩
  have : Nonempty A := ⟨⟨_,zk_univ,defined_univ,.of_forall fun _ => trivial⟩⟩
  obtain ⟨y,h⟩ := exists_forall_mem_zk (fun a : A => a.val) (fun a => a.2.1)
    (fun a => by obtain ⟨_,h⟩ := a.2.2.2.exists; exact ⟨_,h⟩) (by
      rintro ⟨_,s,d,e⟩ ⟨_,t,d',e'⟩
      exact ⟨⟨_,s.inter t,d.inter d',e.and e'⟩,inter_subset_left,inter_subset_right⟩)
  exact ⟨y,fun s k d e => h ⟨s,k,d,e⟩⟩

lemma Hears.mono {k : Filter α} {y} (h : Hears k f y) (le : k ≤ l) : Hears l f y :=
  fun s a b c => h s a b (c.filter_mono le)

lemma Hears.map {y} (h : Hears l f y) {g : Y → Z} (hg : QMorph g) :
    Hears l (g ∘ f) (g y) :=
  fun _ a b => h _ (a.preimage hg.morph) (b.preimage hg)

lemma Law.of_hears {y} (h : Hears l f y) (eq : ∀ z, Hears l f z → ∃ σ, qconj σ y = z) :
    Law l f y := by
  intro s a b
  refine ⟨h s a b,fun hy => ?_⟩
  by_contra e
  let k := l ⊓ 𝓟 {z | f z ∉ s}
  have : NeBot k := frequently_iff_neBot.mp (not_eventually.mp e)
  obtain ⟨z,hz⟩ := hears k f
  obtain ⟨σ,rfl⟩ := eq z (hz.mono inf_le_left)
  exact hz sᶜ a.compl b.compl (le_principal_iff.mp inf_le_right) (b σ hy)

lemma poly_conj {ι : Type} [Finite ι] {f : α → ι → ℂ}
    (dec : ∀ p : MvPolynomial ι qbar,
      (∀ᶠ z in l, MvPolynomial.aeval (f z) p = 0) ∨ ∀ᶠ z in l, MvPolynomial.aeval (f z) p ≠ 0)
    {y y'} (hy : Hears l f y) (hy' : Hears l f y') : ∃ σ, qconj σ y = y' := by
  apply exists_qconj
  apply Inseparable.eq
  rw [inseparable_iff_forall_isClosed]
  intro s c
  obtain ⟨P,h⟩ := (zc_preimage_qsupp.mpr c).equations_q
    (defined_preimage_qsupp _) ClosedImm.id.imm QMorph.id
  rw [← mem_preimage, ← mem_preimage (a:=y'),h,mem_ofPred,mem_ofPred]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  have m := QMorph.aeval (f:=fun z => z) qmorph_apply p
  have k := m.morph.zo_nz.zk
  have d := m.defined_nz
  apply not_iff_not.mp
  rcases dec p with e | e
  · exact iff_of_false
      (hy _ k.compl d.compl (e.mono fun _ => not_not.mpr))
      (hy' _ k.compl d.compl (e.mono fun _ => not_not.mpr))
  · exact iff_of_true (hy _ k d e) (hy' _ k d e)

/-- Augment a polynomial observation vector with a point uniquely determined
by a qbar constructible relation. Obtain a joint realized law and a coordinate-field
inclusion. -/
lemma jointLaw {ι : Type} [Finite ι] {f : α → ι → ℂ} [NeBot l]
    (dec : ∀ p : MvPolynomial ι qbar,
      (∀ᶠ z in l, MvPolynomial.aeval (f z) p = 0) ∨ ∀ᶠ z in l, MvPolynomial.aeval (f z) p ≠ 0)
    {g : α → Y} {r : Set ((ι → ℂ) × Y)}
    (k : ZK r) (d : Defined r) (uniq : ∀ a, {y | (a,y) ∈ r}.Subsingleton)
    (e : ∀ᶠ z in l, (f z,g z) ∈ r) :
    ∃ a y, Law l (fun z => (f z,g z)) (a,y) ∧ fld y ≤ fld a := by
  obtain ⟨⟨a,y⟩,h⟩ := hears l (fun z => (f z,g z))
  have hr := h _ k d e
  have move {σ b} (eq : qconj σ a = b) : (b,qconj σ y) ∈ r := by
    rw [← eq,← qconj_prodMk]
    exact d σ hr
  refine ⟨_,_,.of_hears h ?_,fld_le_fld_iff.mpr fun _ eq => uniq a (move eq) hr⟩
  rintro ⟨b,w⟩ h'
  obtain ⟨σ,eq⟩ := poly_conj dec (h.map qmorph_fst) (h'.map qmorph_fst)
  exact ⟨σ, (qconj_prodMk ..).trans (Prod.ext eq (uniq b (move eq) (h' _ k d e)))⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
