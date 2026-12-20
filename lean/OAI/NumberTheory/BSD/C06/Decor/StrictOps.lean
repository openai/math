module

import OAI.NumberTheory.BSD.C03.TensorStrict
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.C08.Pose.Strict
public import OAI.NumberTheory.BSD.C06.Decor.Strict
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C03.Form.Prod

/-!
# Operations and strict maps
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} {ι : Type} [Finite ι]

namespace Form

section

variable {X Y Z : A.G.Obj} {L : A.Form X} {M : A.Form Y} {N : A.Form Z}
variable {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

theorem Integral.strict_of_le (hf : L.Integral M f)
    (h : L.deg f.ker + M.deg f.range ≤ ↑L.mass) : L.IsStrict M f :=
  ⟨hf, le_antisymm h hf.lift.mass_le_deg⟩

theorem Integral.embeds_of_le (hf : L.Integral M f) (hi : Injective f)
    (h : M.deg f.range ≤ ↑L.mass) : L.Embeds M f := by
  refine ⟨hf.strict_of_le ?_, hi⟩
  rwa [Hom.ker_eq_bot.mpr hi, show L.deg ⊥ = 0 from L.bundle.deg_bot, zero_add]

theorem Integral.embeds_of_comp (hf : L.Integral M f) (hg : M.Integral N g)
    (h : L.Embeds N (g.comp f)) : L.Embeds M f := by
  -- As in Cat.Form.ChartOps.
  refine hf.embeds_of_le (fun _ _ e => h.injective (congrArg g e)) ?_
  rw [h.mass_eq, Hom.range_comp]
  have he : f.range ⊓ g.ker = ⊥ := by
    rw [← f.map_comap, ← Hom.ker_comp, Hom.ker_eq_bot.mpr h.injective, Hom.map_bot]
  exact hg.lift.deg_le_map he

theorem Integral.projects_of_comp (hg : M.Integral N g) (hf : L.Integral M f)
    (h : L.Projects N (g.comp f)) : M.Projects N g := by
  have hc := (projects_iff (hg.lift ∘ᵦ hf.lift)).mp h
  exact (projects_iff hg.lift).mpr fun z =>
    (hc z).elim fun x e => ⟨hf.lift.obj x,e⟩

end

section prod

variable {X Y Z W : A.G.Obj} (L : A.Form X) (M : A.Form Y)

@[simp] theorem embeds_inl : L.Embeds (L.prod M) (X.inl Y) :=
  (L.integral_inl M).embeds (L.integral_fst M) rfl

@[simp] theorem embeds_inr : M.Embeds (L.prod M) (X.inr Y) :=
  (L.integral_inr M).embeds (L.integral_snd M) rfl

@[simp] theorem projects_fst : (L.prod M).Projects L (X.fst Y) :=
  (L.integral_fst M).projects (L.integral_inl M) rfl

@[simp] theorem projects_snd : (L.prod M).Projects M (X.snd Y) :=
  (L.integral_snd M).projects (L.integral_inr M) rfl

variable {L M} {N : A.Form Z} {P : A.Form W}
variable {f : X ⟶ₒ Z} {g : Y ⟶ₒ W}

theorem IsStrict.prodMap (hf : L.IsStrict N f) (hg : M.IsStrict P g) :
    (L.prod M).IsStrict (N.prod P) (f.prodMap g) :=
  (hf.integral.lift.prodMap hg.integral.lift).form_strict_iff.mpr
    (hf.lift.prodMap hg.lift)

theorem Embeds.prodMap (hf : L.Embeds N f) (hg : M.Embeds P g) :
    (L.prod M).Embeds (N.prod P) (f.prodMap g) :=
  ⟨hf.strict.prodMap hg.strict, fun _ _ e =>
    Prod.ext (hf.injective (congrArg Prod.fst e)) (hg.injective (congrArg Prod.snd e))⟩

theorem Projects.prodMap (hf : L.Projects N f) (hg : M.Projects P g) :
    (L.prod M).Projects (N.prod P) (f.prodMap g) := by
  refine ⟨hf.strict.prodMap hg.strict, ?_⟩
  rintro ⟨z,w⟩
  obtain ⟨x,rfl⟩ := hf.surjective z
  obtain ⟨y,rfl⟩ := hg.surjective w
  exact ⟨(x,y),rfl⟩

end prod

section pi

variable {X Y : ι → A.G.Obj} (L : ∀ i, A.Form (X i))

@[simp] theorem embeds_single [DecidableEq ι] (i : ι) :
    (L i).Embeds (pi L) (single X i) :=
  (integral_single L i).embeds (integral_eval L i) (by ext; simp)

@[simp] theorem projects_eval (i : ι) : (pi L).Projects (L i) (eval X i) := by
  classical exact (integral_eval L i).projects (integral_single L i) (by ext; simp)

variable {L} {M : ∀ i, A.Form (Y i)} {f : ∀ i, X i ⟶ₒ Y i}

theorem IsStrict.piMap (hf : ∀ i, (L i).IsStrict (M i) (f i)) :
    (pi L).IsStrict (pi M) (Hom.piMap f) :=
  (Bundle.Hom.piMap fun i => (hf i).integral.lift).form_strict_iff.mpr
    (.piMap fun i => (hf i).lift)

theorem Embeds.piMap (hf : ∀ i, (L i).Embeds (M i) (f i)) :
    (pi L).Embeds (pi M) (Hom.piMap f) :=
  ⟨.piMap fun i => (hf i).strict, Hom.injective_piMap fun i => (hf i).injective⟩

theorem Projects.piMap (hf : ∀ i, (L i).Projects (M i) (f i)) :
    (pi L).Projects (pi M) (Hom.piMap f) :=
  ⟨.piMap fun i => (hf i).strict, Hom.surjective_piMap fun i => (hf i).surjective⟩

end pi
end Form

namespace Decor.Mark

variable {D : A.Decor} [D.Lawful]

@[simp] theorem form_prod {X Y : A.G.Obj} (x : D.Mark X) (y : D.Mark Y) :
    (x.prod y).form = x.form.prod y.form := by
  apply le_antisymm
  · exact Form.le_prod_iff.mpr ⟨(x.allows_fst y).integral, (x.allows_snd y).integral⟩
  · exact Form.prod_le_iff.mpr ⟨(x.allows_inl y).integral, (x.allows_inr y).integral⟩

variable {X Y : ι → A.G.Obj} (m : ∀ i, D.Mark (X i))

@[simp] theorem form_pi :
    (pi m).form = Form.pi fun i => (m i).form := by
  classical
  apply le_antisymm
  · exact Form.le_pi_iff.mpr fun i => (allows_eval m i).integral
  · exact Form.pi_le_iff.mpr fun i => (allows_single m i).integral

theorem Allows.piMap {m : ∀ i, D.Mark (X i)} {n : ∀ i, D.Mark (Y i)}
    {f : ∀ i, X i ⟶ₒ Y i} (h : ∀ i, (m i).Allows (n i) (f i)) :
    (Mark.pi m).Allows (Mark.pi n) (Hom.piMap f) :=
  Allows.pi fun i => (h i).comp (allows_eval m i)

variable {κ : Type} [Finite κ] {Z : κ → A.G.Obj} (p : ∀ i, D.Mark (Z i))

theorem allows_iff_entry (f : A.G.pi X ⟶ₒ A.G.pi Z) :
    (pi m).Allows (pi p) f ↔ ∀ i j, (m j).Allows (p i) (f.entry i j) := by
  classical
  rw [allows_pi_iff]
  simp_rw [pi_allows_iff, Hom.entry_eq]
  rfl

end Decor.Mark

variable [A.Tensor]

namespace Form

variable {X Y Z W : A.G.Obj} {L : A.Form X} {M : A.Form Y}
variable {N : A.Form Z} {P : A.Form W} {f : X ⟶ₒ Z} {g : Y ⟶ₒ W}

theorem IsStrict.tens (hf : L.IsStrict N f) (hg : M.IsStrict P g) :
    (L.tens M).IsStrict (N.tens P) (f ⊗ₕ g) :=
  (hf.integral.lift ⊗ₕᵦ hg.integral.lift).form_strict_iff.mpr (hf.lift.tens hg.lift)

theorem Embeds.tens (hf : L.Embeds N f) (hg : M.Embeds P g) :
    (L.tens M).Embeds (N.tens P) (f ⊗ₕ g) :=
  ⟨hf.strict.tens hg.strict, Hom.tens_injective hf.injective hg.injective⟩

theorem Projects.tens (hf : L.Projects N f) (hg : M.Projects P g) :
    (L.tens M).Projects (N.tens P) (f ⊗ₕ g) :=
  ⟨hf.strict.tens hg.strict, Hom.tens_surjective hf.surjective hg.surjective⟩

end Form
end OAI.NumberTheory.BSD.AC
