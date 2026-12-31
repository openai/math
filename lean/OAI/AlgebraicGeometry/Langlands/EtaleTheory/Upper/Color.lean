module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Spectrum
import all OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Spectrum
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Tone
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Lattice
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Iso
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ladder

/-! The point spectrum (`color`). Exact sequences and Leray. -/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open CategoryTheory NumberTheory.Langlands.AG Space Site Function

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Spc} {n : ℕ}
  (ι : ℚ_[ℓ] →+* ℂ) {x : spec Ω ⟶ X}

@[expose] def color (A : Adic ℓ etale X) (h : GFFixed p n x) : Multiset ℂ :=
  spectrum ι (A.gf h).Q

lemma color_congr (A : Adic ℓ etale X)
    {y : spec Ω ⟶ X} (h : GFFixed p n x) (k : GFFixed p n y) (e : x = y) :
    color ι A h = color ι A k := by subst y; rfl

lemma color_pull (A : Adic ℓ etale Y) (u : X ⟶ Y) (h : GFFixed p n x) :
    color ι (A.pull u) h = color ι A (h.comp u) := by
  rw [color, Adic.pull_gf]; rfl

variable {A B C : Adic ℓ etale X} (h : GFFixed p n x)
private lemma spectrum_equiv {U V : Type*} [AddCommGroup U] [Module ℚ_[ℓ] U]
    [AddCommGroup V] [Module ℚ_[ℓ] V]
    {f : Module.End ℚ_[ℓ] U} {g : Module.End ℚ_[ℓ] V}
    (e : U ≃ₗ[ℚ_[ℓ]] V) (he : ∀ x, e (f x) = g (e x)) :
    spectrum ι f = spectrum ι g := by
  by_cases h : FiniteDimensional ℚ_[ℓ] U
  · have := Module.Finite.equiv e
    exact spectrum_congr ι e he
  · have k : ¬ FiniteDimensional ℚ_[ℓ] V := fun _ => h (Module.Finite.equiv e.symm)
    rw [spectrum, dite_eq_right h, spectrum, dite_eq_right k]

lemma gf_natural (f : A.Hom B) (v) :
    (f.pt (geoPt x)).Q ((A.gf h).Q v) = (B.gf h).Q ((f.pt (geoPt x)).Q v) := by
  rw [← LinearMap.comp_apply, ← Tower.Hom.comp_Q, Adic.gf, ← f.pass, Tower.Hom.comp_Q]
  rfl

lemma color_bij {f : A.Hom B} (hf : Bijective (f.pt (geoPt x)).Q) :
    color ι A h = color ι B h :=
  spectrum_equiv ι (LinearEquiv.ofBijective _ hf) (gf_natural h f)

lemma color_iso (e : A.Iso B) :
    color ι A h = color ι B h := by
  obtain ⟨f, hf⟩ := e
  exact color_bij ι h (hf.pt (geoPt x)).Q

omit [Fact ℓ.Prime] in
lemma gf_bij (A : Adic ℓ etale X) : (A.gf h).Bijective := by
  let s := sp (gFrob Ω p n).symm.toRingHom
  have l : s ≫ spGF Ω p n = 𝟙 _ := by
    unfold s spGF
    rw [← sp_comp, ← sp_id]; congr 1; ext; simp
  have r : spGF Ω p n ≫ s = 𝟙 _ := by
    unfold s spGF
    rw [← sp_comp, ← sp_id]; congr 1; ext; simp
  have sx : s ≫ x = x := calc
    _ = s ≫ spGF Ω p n ≫ x := congrArg (s ≫ ·) h.symm
    _ = _ := by rw [← Category.assoc, l, Category.id_comp]
  let a : (geoPt x).Step (geoPt x) := ⟨s,sx⟩
  have L : (A.pass a).comp (A.gf h) = (A.pt _).id := by
    rw [Adic.gf, ← Adic.pass_trans, show h.step.trans a = .refl _ from Pt.Step.ext l,
      Adic.pass_refl]
  have R : (A.gf h).comp (A.pass a) = (A.pt _).id := by
    rw [Adic.gf, ← Adic.pass_trans, show a.trans h.step = .refl _ from Pt.Step.ext r,
      Adic.pass_refl]
  intro i
  refine ⟨LeftInverse.injective (g := (A.pass a).app i) (fun u => ?_),
    RightInverse.surjective (g := (A.pass a).app i) (fun u => ?_)⟩
  · exact congrArg (fun f => f.app i u) L
  · exact congrArg (fun f => f.app i u) R

lemma color_ne {a} (m : a ∈ color ι A h) : a ≠ 0 := by
  by_cases t : FiniteDimensional ℚ_[ℓ] (A.pt (geoPt x)).Q
  · exact spectrum_ne_zero ι (gf_bij h A).Q m
  · rw [color, spectrum, dite_eq_right t] at m
    simp at m

lemma color_pow (A : Adic ℓ etale X) (k : ℕ) :
    color ι A (h.mul k) = (color ι A h).map (· ^ k) := by
  rw [color, Adic.gf_pow, color]
  by_cases t : FiniteDimensional ℚ_[ℓ] (A.pt (geoPt x)).Q
  · exact spectrum_pow ι _ _
  · simp [spectrum, t]

lemma color_sum (A : Adic ℓ etale X) :
    (color ι A h).sum = ι (tone A.id h) := by
  rw [color, tone,
    show A.id.pt (geoPt x) = (A.pt _).id from rfl, Tower.id_Q,
    LinearMap.id_comp]
  by_cases t : FiniteDimensional ℚ_[ℓ] (A.pt (geoPt x)).Q
  · exact spectrum_sum ι _
  · rw [spectrum, dite_eq_right t]

    rw [LinearMap.trace, dite_eq_right ?_, LinearMap.zero_apply, map_zero, Multiset.sum_zero]
    rintro ⟨_, ⟨b⟩⟩; exact t (Module.Finite.of_basis b)


lemma color_card (A : Adic ℓ etale X) :
    (color ι A h).card = Module.finrank ℚ_[ℓ] (A.pt (geoPt x)).Q := by
  by_cases t : FiniteDimensional ℚ_[ℓ] (A.pt (geoPt x)).Q
  · exact spectrum_card ι _
  · rw [color, spectrum, dite_eq_right t, Module.finrank_of_not_finite t, Multiset.card_zero]

lemma color_zero (t : Subsingleton (A.pt (geoPt x)).Q) : color ι A h = 0 :=
  (spectrum_eq_zero ι _).mpr t

lemma color_refrain [LynFacts] (A : Adic ℓ etale (Lyn X))
    [Fintype (GFSubfield Ω p n)] (t : h.clock.Equation (Lyn.π X) A A.id) :
    (color ι (A.image (Lyn.π X) 0) h).sum -
      (color ι (A.image (Lyn.π X) 1) h).sum +
      (color ι (A.image (Lyn.π X) 2) h).sum =
    (color ι A (h.comp (Lyn.top X))).sum +
      ∑ u : GFSubfield Ω p n, (color ι A ((gfFixed_zeta h u).mpr u.property)).sum := by
  simpa only [Adic.id_image, color_sum, map_add, map_sub, map_sum] using
    congrArg ι (refrain h A.id t)


structure Tight (A : Adic ℓ etale X) (v : etale.Pt X) : Prop where
  finite : (A.pt v).FiniteLevels
  fg : (A.pt v).FG

private lemma tight {a : A.Hom B} {b : B.Hom C} {v : etale.Pt X}
    (e : Adic.Exact a b) (l : Tight A v) (r : Tight C v) : Tight B v := by
  refine ⟨fun i => ?_, (e.pt v).fg l.finite l.fg r.fg⟩
  have := l.finite i
  have := r.finite i
  let f := (a.pt v).app i
  let g := (b.pt v).app i
  let send : (A.pt v).obj i × (C.pt v).obj i → (B.pt v).obj i :=
    fun z => f z.1 + invFun g z.2
  apply Finite.of_surjective send
  intro y
  have h : g (y - invFun g (g y)) = 0 := by rw [map_sub, invFun_eq (show ∃ z, g z = g y from ⟨_,rfl⟩), sub_self]
  obtain ⟨x, hx⟩ := ((e.pt v) i _).mp h
  exact ⟨(x,g y), (sub_eq_iff_eq_add.mp hx.symm).symm⟩

lemma color_zero_iff (l : Tight A (geoPt x)) :
    color ι A h = 0 ↔ Subsingleton (A.pt (geoPt x)).Q := by
  have := l.fg.Q
  exact spectrum_eq_zero ι _

lemma color_exact {a : A.Hom B} {b : B.Hom C}
    (e : Adic.Exact a b) (l : Tight A (geoPt x)) (r : Tight C (geoPt x)) :
    color ι B h ≤ color ι A h + color ι C h := by
  have := l.fg.Q
  have := r.fg.Q
  have := (tight e l r).fg.Q
  exact spectrum_exact ι _ _ ((e.pt _).Q l.finite) (gf_natural h a) (gf_natural h b)

lemma color_ses {a : A.Hom B} {b : B.Hom C}
    (s : Adic.SES a b) (l : Tight A (geoPt x)) (r : Tight C (geoPt x)) :
    color ι B h = color ι A h + color ι C h := by
  have := l.fg.Q
  have := r.fg.Q
  have e : Adic.Exact a b := fun n p => (s n p).exact
  have := (tight e l r).fg.Q
  refine spectrum_shortExact ι _ _ ?_ ?_ ((e.pt _).Q l.finite)
    (gf_natural h a) (gf_natural h b)
  · exact Tower.Hom.Injective.Q (fun n => (s n _).inj)
  · exact Tower.Hom.Surjective.Q (fun n => (s n _).surj) (tight e l r).finite

lemma color_of_surj {f : A.Hom B}
    (s : Surjective (f.pt (geoPt x)).Q) (l : Tight A (geoPt x)) :
    color ι B h ≤ color ι A h := by
  have := l.fg.Q
  have := Module.Finite.of_surjective _ s
  exact spectrum_le_of_surj ι _ s (gf_natural h f)

lemma color_of_inj {f : A.Hom B}
    (s : Injective (f.pt (geoPt x)).Q) (r : Tight B (geoPt x)) :
    color ι A h ≤ color ι B h := by
  have := r.fg.Q
  have := Module.Finite.of_injective _ s
  exact spectrum_le_of_inj ι _ s (gf_natural h f)

variable (f : Z ⟶ Y) (g : Y ⟶ X) (D : Adic ℓ etale Z)
  (t : ∀ i j, Tight ((D.image f i).image g j) (geoPt x))
include t

/-- Spectral inclusion, Leray. -/
lemma color_comp (d : ℕ) (Q : ℂ → Prop)
    (r : ∀ i j : ℕ, i+j = d → ∀ a ∈ color ι ((D.image f i).image g j) h, Q a) :
    ∀ a ∈ color ι (D.image (f ≫ g) d) h, Q a := by
  obtain ⟨l⟩ := D.exists_ladder f g
  refine (l.diagonal d (fun A => Tight A (geoPt x) ∧ ∀ a ∈ color ι A h, Q a) ?_
    (fun i j e => ⟨t i j, r i j e⟩)).2
  rintro A B C _ _ e ⟨a, l⟩ ⟨c, r⟩
  refine ⟨tight e a c, fun v hv => ?_⟩
  exact (Multiset.mem_add.mp (Multiset.mem_of_le (color_exact ι h e a c) hv)).elim (l v) (r v)

/-- Low-degree term (to prove vanishing in a Leray argument). -/
lemma color_edge :
    color ι ((D.image f 1).image g 0) h ≤
      color ι (D.image (f ≫ g) 1) h + color ι ((D.image f 0).image g 2) h := by
  obtain ⟨l⟩ := D.exists_ladder f g
  have node : Tight (l.node 0 1) (geoPt x) :=
    l.five_node (P := fun A => Tight A (geoPt x))
      (by intro _ _ _ _ _ _ _ _ _ _ e _ _ a c _; exact tight e a c) t 0 1
  rw [color_iso ι h (l.start 1), color_iso ι h (B := l.node 1 0) ⟨_,(l.rung 1).bijective⟩]
  exact color_exact ι h ((l.rung 0).exact_C 0) node (t 0 2)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
