module

public import OAI.NumberTheory.Langlands.AG.Higher.Shapes

/-!
# Dimension via coordinate annihilators

A bounded dimension on k-point sets forces nonzero annihilating
polynomials for any tuple of functions longer than the bound.
Conversely, given finitely many separating coordinates, if all
their subtuples above the bound admit annihilators then dimension
is bounded (for constructible sets). Peel by maximal dense
coordinate projections, showing fibers are finite off a
lower-dimensional exception; then the remaining piece has
strictly fewer dense projections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology Filter
open scoped RatTopology
variable {k : Type} [Field k]
    [BM (Space k)] [PlotAPI k] [ChowModelAPI k] [Shapes k]
    {X : Space k} [Good X] {ι : Type} [Finite ι]
    {s : Set X.BasePts} (f : ι → (X ⟶ axis k))

def project (a : Set ι) : X ⟶ plane k a := plane.lift fun j => f j.val

def facets (s : Set X.BasePts) : Set (Set ι) :=
  {a | Dense ((project f a).app '' s)}

private lemma chip_coord (c : IsConstructible s) (a : Set ι)
    (h : ∀ b ∈ facets f s, a ⊆ b → b ⊆ a) (j : ι) :
    ∀ᶠ x in wide Set.univ, ((f j).app '' (s ∩ (project f a).app ⁻¹' {x})).Finite := by
  by_cases t : j ∈ a
  · refine Eventually.of_forall fun x => (Set.finite_singleton (x ⟨j,t⟩)).subset ?_
    rintro _ ⟨_,⟨-,e⟩,rfl⟩
    exact congrFun e ⟨j,t⟩
  let b := insert j a
  have u : a ⊆ b := Set.subset_insert _ _
  let g : plane k b ⟶ plane k a := plane.lift fun j => plane.eval ⟨_,u j.prop⟩
  have d : Thin ((project f b).app '' s) (↑(Nat.card b)-1) :=
    (plane_body k _).goner (Set.subset_univ _)
      fun e => t (h b (fun _ => e trivial) u (Set.mem_insert _ _))
  have e : Nat.card b = Nat.card a + 1 := by
    simpa [Nat.card_coe_set_eq] using Set.ncard_insert_of_notMem t
  refine (wide_fiber (d:=0) g (c_image _ c) (d.mono ?_) (plane_body k _).eq.ge).mono ?_
  · omega
  intro x hx
  refine ((wt_finite.mp hx).image (plane.eval (k:=k) (⟨j,Set.mem_insert _ _⟩ : b)).app).subset ?_
  rintro _ ⟨y,⟨ys,yx⟩,rfl⟩
  exact ⟨_, ⟨⟨y,ys,rfl⟩,yx⟩, rfl⟩

private lemma chip_open (c : IsConstructible s)
    (e : Set.InjOn ((plane.lift f).app) s) (a : Set ι)
    (h : ∀ b ∈ facets f s, a ⊆ b → b ⊆ a) :
    ∃ u : Set (plane k a).BasePts, IsOpen u ∧ u.Nonempty ∧
      Thin (s ∩ (project f a).app ⁻¹' u) (Nat.card a) := by
  obtain ⟨u,uw,uo,p⟩ := wide_open (eventually_all.mpr (chip_coord f c a h))
  have := wide_ne (s:= (Set.univ : Set (plane k a).BasePts)) ⟨fun _ => 0,trivial⟩
  refine ⟨u,uo,nonempty_of_mem uw,
    thin_fiber (project f a) (c.inter (c_pre _ uo.cstr))
      ((wt_mono (Set.subset_univ _)).trans (plane_body k _).eq.le) ?_ (add_zero _).le⟩
  rintro _ ⟨x,⟨-,xu⟩,rfl⟩
  apply wt_finite.mpr
  refine Set.Finite.of_finite_image ?_
    (e.mono (Set.inter_subset_left.trans Set.inter_subset_left))
  have big := Set.Finite.pi' (p _ ⟨trivial,xu⟩)
  refine big.subset ?_
  rintro _ ⟨y,⟨⟨ys,-⟩,ey⟩,rfl⟩ j
  exact ⟨y,⟨ys,ey⟩,rfl⟩

lemma thin_facets {d : ℤ} (c : IsConstructible s)
    (e : Set.InjOn (plane.lift f).app s)
    (h : ∀ a ∈ facets f s, (Nat.card a : ℤ) ≤ d) : Thin s d := by
  induction t : facets f s using WellFoundedLT.induction generalizing s with
  | ind t ih =>
    subst t
    obtain rfl|⟨x,hx⟩ := s.eq_empty_or_nonempty
    · exact .empty _
    have : ∅ ∈ facets f s :=
      fun _ => subset_closure ⟨x,hx,funext (fun i => i.prop.elim)⟩
    obtain ⟨a,ha,max⟩ := (Set.toFinite _).exists_maximal ⟨_,this⟩
    obtain ⟨u,uo,un,g⟩ := chip_open f c e a (fun _ b => max b)
    let v := s \ (project f a).app ⁻¹' u
    have small : facets f v ⊂ facets f s := by
      refine ⟨fun b q => Dense.mono (Set.image_mono Set.sdiff_subset) q,
        fun le => ?_⟩
      obtain ⟨_,hy,z,⟨-,hz⟩,rfl⟩ := Dense.inter_open_nonempty (le ha) u uo un
      exact hz hy
    have gv : Thin v d := ih _ small (c.sdiff (c_pre _ uo.cstr)) (e.mono Set.sdiff_subset)
      (fun _ w => h _ (small.1 w)) rfl
    simpa only [v, Set.inter_union_sdiff] using (g.mono (h a ha)).union gv

section
omit [Good X]

open PrimeSpectrum
variable {u : Set (plane k ι).BasePts}

def primeCanvas : (plane k ι).Pt ≃ₜ PrimeSpectrum (MvPolynomial ι k) :=
  (ptHomeo (asIso (canvas k ι)).symm).trans (ptSpec (paint k ι))

omit [Finite ι] [BM (Space k)] [PlotAPI k] [ChowModelAPI k] [Shapes k] in
lemma prime_canvas (p : MvPolynomial ι k) (x : (plane k ι).BasePts) :
    primeCanvas (ratPt x) ∈ basicOpen p ↔ MvPolynomial.eval x p ≠ 0 := by
  let y : (Spec (paint k ι)).BasePts := CommAlgCat.ofHom (MvPolynomial.aeval x)
  have h : primeCanvas (ratPt x) = ptSpec _ (ratPt y) := by
    have hx : (canvas k ι).app y = x := funext fun i => MvPolynomial.aeval_X _ _
    rw [← hx]
    exact congrArg (ptSpec _) ((ptHomeo (asIso (canvas k ι))).symm_apply_apply (ratPt y))
  erw [mem_basicOpen,h,← MvPolynomial.aeval_eq_eval]
  exact Iff.rfl

omit [Finite ι] [BM (Space k)] [PlotAPI k] [ChowModelAPI k] [Shapes k] in
lemma closed_poly (p : MvPolynomial ι k) :
    IsClosed {x : (plane k ι).BasePts | MvPolynomial.eval x p = 0} := by
  rw [← isOpen_compl_iff]
  have : {x : (plane k ι).BasePts | MvPolynomial.eval x p = 0}ᶜ =
      (primeCanvas ∘ ratPt) ⁻¹' basicOpen p := Set.ext fun _ => (prime_canvas p _).symm
  rw [this]
  exact (basicOpen p).isOpen.preimage (primeCanvas.continuous.comp (rat_cont _))

lemma poly_nondense : ¬ Dense u ↔
    ∃ p : MvPolynomial ι k, p ≠ 0 ∧ ∀ x ∈ u, MvPolynomial.eval x p = 0 := by
  constructor
  · intro n
    obtain ⟨x,hx⟩ := not_forall.mp n
    obtain ⟨_,⟨p,rfl⟩,hp,t⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show primeCanvas (ratPt x) ∈ primeCanvas.symm ⁻¹' (veil u)ᶜ from by
        rw [Set.mem_preimage,primeCanvas.symm_apply_apply]
        rwa [← tr_veil] at hx)
      ((veil_closed u).isOpen_compl.preimage primeCanvas.symm.continuous)
    refine ⟨p,fun e => (prime_canvas _ _).mp hp (by rw [e,map_zero]),fun y hy => ?_⟩
    by_contra ne
    have := t ((prime_canvas p y).mpr ne)
    rw [Set.mem_preimage,primeCanvas.symm_apply_apply] at this
    exact this (sub_veil u hy)
  · rintro ⟨p,hp,e⟩ d
    let s : Set (plane k ι).Pt := primeCanvas ⁻¹' basicOpen p
    have c : IsOpen s := (basicOpen p).isOpen.preimage primeCanvas.continuous
    have sn : s.Nonempty := ⟨primeCanvas.symm ⊥, by
      dsimp only [s]; rw [ Set.mem_preimage, primeCanvas.apply_symm_apply]; exact hp⟩
    obtain ⟨x,hx⟩ := d.inter_open_nonempty (tr s) (c.preimage (rat_cont _)) (PlotAPI.enough c.cstr sn)
    exact (prime_canvas p x).mp hx.1 (e x hx.2)

end

def Scribes (f : ι → (X ⟶ axis k)) (s : Set X.BasePts) (d : ℤ) :=
  ∀ a : Set ι, d < (Nat.card a : ℤ) → ∃ p : MvPolynomial a k, p ≠ 0 ∧
    ∀ x ∈ s, MvPolynomial.eval ((project f a).app x) p = 0

lemma Thin.scribes {d} (h : Thin s d) : Scribes f s d := by
  intro a ha
  have n : ¬ Dense ((project f a).app '' s) := by
    intro w
    have := h.image (project f a)
    rw [Thin, ← wt_closure,w.closure_eq,(plane_body k a).eq] at this
    exact ha.not_ge (WithBot.coe_le_coe.mp this)
  obtain ⟨p,hp,t⟩ := poly_nondense.mp n
  exact ⟨p,hp,fun _ hx => t _ (Set.mem_image_of_mem _ hx)⟩

lemma Scribes.thin {f : ι → (X ⟶ axis k)} {d : ℤ} (h : Scribes f s d)
    (c : IsConstructible s) (e : Set.InjOn (plane.lift f).app s) :
    Thin s d := by
  refine thin_facets f c e fun a ha => le_of_not_gt (fun gt => ?_)
  obtain ⟨p,hp,t⟩ := h a gt
  exact poly_nondense.mpr ⟨p,hp,by rintro _ ⟨x,hx,rfl⟩; exact t x hx⟩ ha
