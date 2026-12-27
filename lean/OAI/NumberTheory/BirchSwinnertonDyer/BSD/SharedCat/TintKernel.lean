module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open CochainComplex HomComplex

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Preadditive C] {B : Type*} {T : B → C} {k : ℤ}

section

variable {X E O X' E' O' : CochainComplex C ℤ}

variable {x : Palette T X} {e : Palette T E} {o : Palette T O}
  {x' : Palette T X'} {e' : Palette T E'}

/-- Lift into a kernel degreewise. -/
lemma PMor.exists_kernelLift (u' : X' ⟶ E') (q' : E' ⟶ O')
    (hm : ∀ i, Mono (u'.f i))
    (hlift : ∀ i ⦃A⦄ (f : A ⟶ E'.X i), f ≫ q'.f i = 0 → ∃ t, t ≫ u'.f i = f)
    (g : PMor k E E') (hg : g.comp (ofHom k q') = 0) :
    ∃ t : PMor k E X', t.comp (ofHom k u') = g := by
  choose t ht using fun i => hlift i (g.f i) (by simpa using congrArg (·.f i) hg)

  have comm (i j) (_ : i + 1 = j) (d : i ≤ k) :
      t i ≫ X'.d i j = E.d i j ≫ t j := by
    rw [← cancel_mono (u'.f j), Category.assoc, Category.assoc, ← u'.comm,
      ← Category.assoc, ht, ht, g.comm _ _ d]
  exact ⟨ofHoms t comm, PMor.f_ext (by simpa)⟩

/-- A good graded lift out of a contractible complex improves to
a good lift through degree k. We correct it into a PMor without changing
its pushforward *in any degree*. -/
lemma Contracts.improveLift (hc : Contracts k o o (𝟙 _))
    (q' : E' ⟶ O') (h : O ⟶ O') (b : Cochain O E' 0)
    (hb : b.comp (Cochain.ofHom q') (zero_add 0) = Cochain.ofHom h)
    (vo : o.Valid) (ve' : e'.Valid) (gb : o.Good e' b) :
    ∃ v : PMor k O E', v.comp (PMor.ofHom k q') = PMor.ofHom k h ∧ PMor.Good o e' v := by
  obtain ⟨H,hH,gH⟩ := Contracts.iff.mp hc
  let z := H.comp (δ 0 1 b) (neg_add_cancel 1)
  have hz : EqLE k (δ 0 1 z) (-(δ 0 1 b)) := by
    rw [δ_comp H _ _ 0 2 1 rfl rfl rfl, δ_δ, Cochain.comp_zero, zero_add]
    simpa using (hH.post (δ 0 1 b) (show (0:ℤ) + 1 = 1 from rfl)).usmul (Int.negOnePow 1)
  let v : PMor k O E' := PMor.mk (b + z) (by
    simpa using (EqLE.refl (δ 0 1 b)).add hz)
  refine ⟨v, ?_, PMor.Good.coe_iff.mp (gb.add (gH.comp (gb.diff vo ve' _) rfl))⟩
  have e := δ_comp b (Cochain.ofHom q') (show (0:ℤ) + 0 = 0 from rfl) 1 1 1 rfl rfl rfl
  rw [hb, δ_ofHom, δ_ofHom, Cochain.comp_zero, zero_add, Int.negOnePow_zero, one_smul] at e
  apply PMor.ext
  simp only [v, z, PMor.coe_comp, PMor.coe_mk, PMor.coe_ofHom]
  rw [Cochain.add_comp, hb,
    Cochain.comp_assoc H _ _ _ (add_zero 1) (by decide : (-1:ℤ) + 1 + 0 = 0), ← e, Cochain.comp_zero, add_zero]

/-- Contraction of the kernel transition. -/
lemma Contracts.of_kernel (ce : Contracts k e e (𝟙 _)) (co : Contracts k o o (𝟙 _))
    (u : X ⟶ E) (q : E ⟶ O) (u' : X' ⟶ E') (q' : E' ⟶ O') (f : X ⟶ X') (g : E ⟶ E') (h : O ⟶ O')
    (zero : u ≫ q = 0)
    (mono : ∀ i, Mono (u'.f i))
    (ker : ∀ i ⦃A⦄ (s : A ⟶ E'.X i), s ≫ q'.f i = 0 → ∃ t, t ≫ u'.f i = s)
    (sq₁ : u ≫ g = f ≫ u') (sq₂ : q ≫ h = g ≫ q')
    (b : Cochain O E' 0)
    (lift : b.comp (Cochain.ofHom q') (zero_add 0) = Cochain.ofHom h)
    (vo : o.Valid) (ve' : e'.Valid)
    (gu : PMor.Good x e (PMor.ofHom k u))
    (gq : PMor.Good e o (PMor.ofHom k q))
    (gg : PMor.Good e e' (PMor.ofHom k g))
    (gb : o.Good e' b)
    (strict : ∀ i, Color.Strict (x'.app i) (e'.app i) (u'.f i)) :
    Contracts k x x' f := by
  obtain ⟨v,hv,gv⟩ := co.improveLift q' h b lift vo ve' gb
  let w := PMor.ofHom k g - (PMor.ofHom k q).comp v
  have hw : w.comp (PMor.ofHom k q') = 0 := by
    rw [PMor.sub_comp, PMor.comp_assoc, hv, ← PMor.ofHom_comp, ← PMor.ofHom_comp, sq₂, sub_self]

  obtain ⟨t,ht⟩ := PMor.exists_kernelLift u' q' mono ker w hw
  have gt : PMor.Good e x' t := fun i => (strict i).cancel (by
    have gw : PMor.Good e e' w := gg.sub (gq.comp gv)
    rw [← ht] at gw
    simpa using gw i)
  have eq : (PMor.ofHom k u).comp t = PMor.ofHom k f := by
    apply PMor.comp_cancel (h := PMor.ofHom k u') (by simpa)
    rw [PMor.comp_assoc, ht]
    unfold w
    rw [PMor.comp_sub, ← PMor.comp_assoc, ← PMor.ofHom_comp, ← PMor.ofHom_comp,
      zero, PMor.ofHom_zero, PMor.zero_comp, sub_zero, sq₁, PMor.ofHom_comp]
  rw [Contracts, ← eq]
  simpa using (PMor.Same.post ce gt).pre gu

end

namespace Cell

variable {ι : Type*} [Preorder ι] (c : Cell ι) [c.HasCochain C]
  {X E O X' E' O' : ι ⥤ C}

lemma mono_cochainMap_term (u : X ⟶ E) (mono : ∀ i, Mono (u.app i)) (n) :
    Mono ((c.cochainMap u).f n) := by
  constructor
  intro _ f g e
  refine c.π_ext X fun i _ => (cancel_mono (u.app i)).mp ?_
  simpa [cochainMap_π] using e =≫ c.π E n i

lemma kernel_cochainMap_term (u : X ⟶ E) (q : E ⟶ O)
    (ker : ∀ i ⦃A⦄ (s : A ⟶ E.obj i), s ≫ q.app i = 0 → ∃ t, t ≫ u.app i = s)
    (n) ⦃A⦄ (s : A ⟶ (c.cochain E).X n) (hs : s ≫ (c.cochainMap q).f n = 0) :
    ∃ t, t ≫ (c.cochainMap u).f n = s := by
  choose t ht using fun i => ker i (s ≫ c.π E n i)
    (by simpa [cochainMap_π] using hs =≫ c.π O n i)
  refine ⟨c.lift X n (fun i _ => t i), c.π_ext E fun i hi => ?_⟩
  rw [Category.assoc, cochainMap_π, lift_π_assoc _ _ _ _ hi, ht]

variable {x : Tint T X} {e : Tint T E} {o : Tint T O}
  {x' : Tint T X'} {e' : Tint T E'}

theorem Null.of_kernel
    (u : X ⟶ E) (q : E ⟶ O) (u' : X' ⟶ E') (q' : E' ⟶ O') (f : X ⟶ X') (g : E ⟶ E') (h : O ⟶ O')
    (b : ∀ i, O.obj i ⟶ E'.obj i)
    (ce : c.Contractible k e) (co : c.Contractible k o)
    (zero : u ≫ q = 0)
    (mono : ∀ i, Mono (u'.app i))
    (ker : ∀ i ⦃A⦄ (s : A ⟶ E'.obj i), s ≫ q'.app i = 0 → ∃ t, t ≫ u'.app i = s)
    (sq₁ : u ≫ g = f ≫ u') (sq₂ : q ≫ h = g ≫ q')
    (lift : ∀ i, b i ≫ q'.app i = h.app i)
    (gu : x.Good e u) (gq : e.Good o q) (gg : e.Good e' g)
    (gb : ∀ i, Color.Good (o.app i) (e'.app i) (b i))
    (strict : x'.Strict e' u') :
    c.Null k x x' f := by
  let z (n) := c.lift E' n (fun i _ => c.π O n i ≫ b i)
  have zπ (n i) : z n ≫ c.π E' n i = c.π O n i ≫ b i := by
    by_cases hi : c.deg i = n
    · exact c.lift_π _ _ _ hi
    · simp [c.π_zero _ hi]

  refine Contracts.of_kernel ce co (c.cochainMap u) (c.cochainMap q)
    (c.cochainMap u') (c.cochainMap q') (c.cochainMap f) (c.cochainMap g) (c.cochainMap h)
    ?_ (c.mono_cochainMap_term u' mono) (c.kernel_cochainMap_term u' q' ker) ?_ ?_
    (Cochain.ofHoms z) ?_ (c.valid_palette _) (c.valid_palette _)
    (PMor.Good.ofHom (c.good_cochainMap gu)) (PMor.Good.ofHom (c.good_cochainMap gq))
    (PMor.Good.ofHom (c.good_cochainMap gg)) ?_ (c.strict_cochainMap strict)
  · ext n
    refine c.π_ext O ?_
    intro i _
    have e₀ := NatTrans.congr_app zero i
    change u.app i ≫ q.app i = 0 at e₀
    simp [cochainMap_π, cochainMap_π_assoc, e₀]
  · simpa only [Functor.map_comp] using! congrArg c.cochainFunctor.map sq₁
  · simpa only [Functor.map_comp] using! congrArg c.cochainFunctor.map sq₂
  · refine Cochain.ext₀ _ _ fun n => ?_
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHoms_v, Cochain.ofHom_v, Cochain.ofHom_v]
    refine c.π_ext _ ?_
    intro i _
    rw [Category.assoc, cochainMap_π, cochainMap_π, ← Category.assoc, zπ, Category.assoc, lift]
  · intro n m p
    obtain rfl : n = m := by omega
    rw [Cochain.ofHoms_v, good_iff_π]
    intro i
    rw [zπ]
    exact (c.good_π o n i).comp (gb i)

theorem Contractible.of_kernel
    (u : X ⟶ E) (q : E ⟶ O) (b : ∀ i, O.obj i ⟶ E.obj i)
    (ce : c.Contractible k e) (co : c.Contractible k o)
    (zero : u ≫ q = 0)
    (mono : ∀ i, Mono (u.app i))
    (ker : ∀ i ⦃A⦄ (s : A ⟶ E.obj i), s ≫ q.app i = 0 → ∃ t, t ≫ u.app i = s)
    (split : ∀ i, b i ≫ q.app i = 𝟙 _)
    (strict : x.Strict e u) (gq : e.Good o q)
    (gb : ∀ i, Color.Good (o.app i) (e.app i) (b i)) :
    c.Contractible k x :=
  (c.null_id_iff).mp (Null.of_kernel c u q u q (𝟙 X) (𝟙 E) (𝟙 O) b ce co zero mono ker
    (by simp) (by simp) split strict.good gq Tint.Good.id gb strict)

variable {c}

theorem Null.post {f : X ⟶ X'} (cf : c.Null k x x' f) {g : X' ⟶ E} (gg : x'.Good e g) :
    c.Null k x e (f ≫ g) := by
  have eq : c.cochainMap (f ≫ g) = c.cochainMap f ≫ c.cochainMap g :=
    c.cochainFunctor.map_comp _ _
  rw [Null, Contracts, eq, PMor.ofHom_comp]
  simpa only [PMor.zero_comp] using PMor.Same.post cf (PMor.Good.ofHom (c.good_cochainMap gg))

theorem Null.pre {f : X ⟶ X'} (cf : c.Null k x x' f) {g : E ⟶ X} (gg : e.Good x g) :
    c.Null k e x' (g ≫ f) := by
  have eq : c.cochainMap (g ≫ f) = c.cochainMap g ≫ c.cochainMap f :=
    c.cochainFunctor.map_comp _ _
  rw [Null, Contracts, eq, PMor.ofHom_comp]
  simpa only [PMor.comp_zero] using PMor.Same.pre cf (PMor.Good.ofHom (c.good_cochainMap gg))

theorem Null.via (ce : c.Contractible k e) {f : X ⟶ E} {g : E ⟶ X'} (gf : x.Good e f)
    (gg : e.Good x' g) : c.Null k x x' (f ≫ g) := by
  simpa using (((c.null_id_iff).mpr ce).post gg).pre gf

@[simp] theorem Null.zero : c.Null k x x' 0 := by
  have eq : c.cochainMap (0 : X ⟶ X') = 0 := c.cochainFunctor.map_zero _ _
  rw [Null, Contracts, eq, PMor.ofHom_zero]

theorem Null.add {f g : X ⟶ X'} (hf : c.Null k x x' f) (hg : c.Null k x x' g) :
    c.Null k x x' (f + g) := by
  have eq : c.cochainMap (f + g) = c.cochainMap f + c.cochainMap g :=
    c.cochainFunctor.map_add
  rw [Null, Contracts, eq, PMor.ofHom_add]
  simpa using PMor.Same.add hf hg

variable {J : Type*}

theorem Null.sum {s : Finset J} {f : J → (X ⟶ X')} (h : ∀ j ∈ s, c.Null k x x' (f j)) :
    c.Null k x x' (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem Contractible.of_sum [Fintype J] {F : J → ι ⥤ C} {t : ∀ j, Tint T (F j)}
    (p : ∀ j, X ⟶ F j) (u : ∀ j, F j ⟶ X) (total : ∑ j, p j ≫ u j = 𝟙 _)
    (gp : ∀ j, x.Good (t j) (p j)) (gu : ∀ j, (t j).Good x (u j))
    (hf : ∀ j, c.Contractible k (t j)) :
    c.Contractible k x := by
  rw [← null_id_iff, ← total]
  exact Null.sum fun j _ => Null.via (hf j) (gp j) (gu j)

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
