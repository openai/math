module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Length
import OAI.LinearAlgebra.TensorProduct.Induction

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

open Length
open scoped TensorProduct

variable {p : Nat.Primes} {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
  {a b : ℝ}

lemma amb_sum (z : Amb p D) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → Ainf p) (x : ι → D),
      z = ∑ i, r i ⊗ₜ[ℤ] x i := by
  induction z using TensorProduct.inductionWithZero with
  | zero => exact ⟨Empty, inferInstance, 0, 0, by simp⟩
  | tmul r x => exact ⟨Unit, inferInstance, fun _ => r, fun _ => x, by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨ι,inst,r,x,rfl⟩ := ih
    obtain ⟨ι',inst',r',x',rfl⟩ := ih'
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim r r', Sum.elim x x', by rw [Fintype.sum_sum_type]; rfl⟩

lemma ambMap_tmul (f : D →+ E) (r : Ainf p) (x : D) :
    ambMap p f (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℤ] f x :=
  f.toIntLinearMap.baseChange_tmul r x

lemma ambMap_id (p : Nat.Primes) (D : Type) [AddCommGroup D] :
    ambMap p (.id D) = LinearMap.id :=
  LinearMap.baseChange_id

lemma ambMap_zero :
    ambMap p (0 : D →+ E) = 0 :=
  LinearMap.baseChange_zero

lemma ambMap_comp (p : Nat.Primes) (f : E →+ F) (g : D →+ E) :
    ambMap p (f.comp g) = (ambMap p f).comp (ambMap p g) :=
  LinearMap.baseChange_comp g.toIntLinearMap f.toIntLinearMap

lemma ambMap_comp_apply (f : E →+ F) (g : D →+ E) (x : Amb p D) :
    ambMap p (f.comp g) x = ambMap p f (ambMap p g x) := by
  rw [ambMap_comp]; rfl

lemma ambMap_surj (p : Nat.Primes) (f : D →+ E) (hf : Function.Surjective f) :
    Function.Surjective (ambMap p f) :=
  LinearMap.baseChange_surjective (g := f.toIntLinearMap) _ hf

lemma amb_finite (p : Nat.Primes) (D : Type) [AddCommGroup D] [Finite D] :
    Module.Finite (Ainf p) (Amb p D) := by
  have : Module.Finite ℤ D := Module.Finite.of_finite
  exact Module.Finite.base_change _ _ _

lemma weight_nonneg (p : Nat.Primes) (D : Type) [AddCommGroup D] [Finite D] :
    0 ≤ weight p D :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α := D)))) (W.log_pos p).le

/-- Product with independent coordinates. -/
def prodLat (L : Lat p D) (K : Lat p E) : Lat p (D × E) :=
  L.comap (ambMap p (AddMonoidHom.fst D E)) ⊓ K.comap (ambMap p (AddMonoidHom.snd D E))

variable {L : Lat p D} {K : Lat p E}

lemma Length.Chain.prodLat {t : Prop} (h : Chain t L ⊤ a) (g : Chain t K ⊤ b) :
    Chain t (prodLat L K) ⊤ (a + b) := by
  rw [Witt.prodLat, inf_comm]
  refine Chain.trans ((Link.onto _ ?_).symm.chain h)
    ((Link.comap _ (ambMap_surj p _ (show Function.Surjective (AddMonoidHom.snd D E)
      from fun y => ⟨(0,y),rfl⟩)) K).symm.chain g)
  intro x
  refine ⟨ambMap p (AddMonoidHom.inl D E) x, ?_, ?_⟩
  · rw [Submodule.mem_comap, ← ambMap_comp_apply, AddMonoidHom.snd_comp_inl, ambMap_zero]
    exact K.zero_mem
  · rw [← ambMap_comp_apply, AddMonoidHom.fst_comp_inl, ambMap_id, LinearMap.id_apply, sub_self]
    exact L.zero_mem

lemma Sized.prodLat (h : Sized L ⊤) (g : Sized K ⊤) : Sized (prodLat L K) ⊤ :=
  (h.len_spec.prodLat g.len_spec).sized

lemma Tight.prodLat (h : Tight L ⊤) (g : Tight K ⊤) : Tight (prodLat L K) ⊤ :=
  (h.len_spec.prodLat g.len_spec).tight

lemma Sized.prodLat_eq (h : Sized L ⊤) (g : Sized K ⊤) :
    colength (Witt.prodLat L K) = colength L + colength K :=
  (h.len_spec.prodLat g.len_spec).len_eq

lemma mem_prodLat {z : Amb p (D × E)} :
    z ∈ prodLat L K ↔ ambMap p (AddMonoidHom.fst D E) z ∈ L ∧
      ambMap p (AddMonoidHom.snd D E) z ∈ K :=
  Iff.rfl

lemma prodLat_top : prodLat (⊤ : Lat p D) (⊤ : Lat p E) = ⊤ :=
  top_unique (fun _ _ => mem_prodLat.mpr ⟨trivial,trivial⟩)

lemma ambMap_add (f g : D →+ E) :
    ambMap p (f + g) = ambMap p f + ambMap p g :=
  LinearMap.baseChange_add f.toIntLinearMap g.toIntLinearMap

section prod

open AddMonoidHom (fst snd inl inr)

def ambPair (x : Amb p D) (y : Amb p E) : Amb p (D × E) :=
  ambMap p (inl D E) x + ambMap p (inr D E) y

lemma fst_ambPair (x : Amb p D) (y : Amb p E) :
    ambMap p (fst D E) (ambPair x y) = x := by
  rw [ambPair, map_add, ← ambMap_comp_apply, ← ambMap_comp_apply,
    AddMonoidHom.fst_comp_inl, AddMonoidHom.fst_comp_inr, ambMap_id, ambMap_zero]
  exact add_zero _

lemma snd_ambPair (x : Amb p D) (y : Amb p E) :
    ambMap p (snd D E) (ambPair x y) = y := by
  rw [ambPair, map_add, ← ambMap_comp_apply, ← ambMap_comp_apply,
    AddMonoidHom.snd_comp_inl, AddMonoidHom.snd_comp_inr, ambMap_id, ambMap_zero]
  exact zero_add _

lemma ambPair_fst_snd (z : Amb p (D × E)) :
    ambPair (ambMap p (fst D E) z) (ambMap p (snd D E) z) = z := by
  have e : (inl D E).comp (fst D E) + (inr D E).comp (snd D E) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    exact Prod.ext (add_zero x) (zero_add y)
  rw [ambPair, ← ambMap_comp_apply, ← ambMap_comp_apply, ← LinearMap.add_apply,
    ← ambMap_add, e, ambMap_id, LinearMap.id_apply]

lemma ambPair_smul (r : Ainf p) (x : Amb p D) (y : Amb p E) :
    ambPair (r • x) (r • y) = r • ambPair x y := by
  rw [ambPair, map_smul, map_smul, ← smul_add]
  rfl

end prod

/-! ## Shift identities -/

variable {L' : Lat p D}

lemma mem_shift {x : Amb p D} :
    x ∈ shift L a ↔ ∃ y ∈ L, theta p a • y = x :=
  Submodule.mem_map

lemma smul_mem_shift {x : Amb p D} (hx : x ∈ L) :
    theta p a • x ∈ shift L a :=
  mem_shift.mpr ⟨x,hx,rfl⟩

lemma shift_le_iff :
    shift L a ≤ L' ↔ ∀ ⦃x⦄, x ∈ L → theta p a • x ∈ L' := by
  constructor
  · exact fun h _ hx => h (smul_mem_shift hx)
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := mem_shift.mp hx
    exact h hy

lemma shift_mono (h : L ≤ L') : shift L a ≤ shift L' a :=
  Submodule.map_mono h

lemma shift_le (L : Lat p D) (a : ℝ) : shift L a ≤ L :=
  shift_le_iff.mpr (fun _ hx => L.smul_mem _ hx)

lemma shift_zero (L : Lat p D) : shift L 0 = L := by
  apply le_antisymm (shift_le ..)
  intro x hx
  have h : (1 : Ainf p) • x ∈ shift L 0 :=
    smul_mem_of_dvd (Attain.unit_zero p).dvd (smul_mem_shift hx)
  rwa [one_smul] at h

lemma shift_anti (ha : Attain p a) (hb : Attain p b) (hab : a ≤ b) :
    shift L b ≤ shift L a :=
  shift_le_iff.mpr (fun _ hx => smul_mem_of_dvd (ha.dvd hb hab) (smul_mem_shift hx))

lemma shift_add (L : Lat p D) (ha : Attain p a) (hb : Attain p b) :
    shift L (a + b) = shift (shift L b) a := by
  apply le_antisymm
  · refine shift_le_iff.mpr (fun x hx => smul_mem_of_dvd (ha.assoc_add hb).symm.dvd ?_)
    rw [mul_smul]
    exact smul_mem_shift (smul_mem_shift hx)
  · apply shift_le_iff.mpr
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_shift.mp hy
    rw [← mul_smul]
    exact smul_mem_of_dvd (ha.assoc_add hb).dvd (smul_mem_shift hx)

lemma shift_sup : shift (L ⊔ L') a = shift L a ⊔ shift L' a :=
  Submodule.map_sup ..

lemma shift_comap_le (K : Lat p E) (f : Amb p D →ₗ[Ainf p] Amb p E) (a : ℝ) :
    shift (K.comap f) a ≤ (shift K a).comap f := by
  apply shift_le_iff.mpr
  intro x hx
  rw [Submodule.mem_comap, map_smul]
  exact smul_mem_shift hx

lemma shift_comap (K : Lat p E) (f : Amb p D →ₗ[Ainf p] Amb p E)
    (hf : Function.Bijective f) (a : ℝ) :
    shift (K.comap f) a = (shift K a).comap f := by
  apply le_antisymm (shift_comap_le ..)
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_shift.mp (show f x ∈ shift K a from hx)
  obtain ⟨z,rfl⟩ := hf.2 y
  exact mem_shift.mpr ⟨z,hy,hf.1 (by rw [map_smul, hxy])⟩

lemma shift_prodLat :
    shift (prodLat L K) a = prodLat (shift L a) (shift K a) := by
  apply le_antisymm
  · apply shift_le_iff.mpr
    intro z hz
    rw [mem_prodLat] at hz ⊢
    rw [map_smul, map_smul]
    exact ⟨smul_mem_shift hz.1, smul_mem_shift hz.2⟩
  · intro z hz
    rw [mem_prodLat, mem_shift, mem_shift] at hz
    obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := hz
    refine mem_shift.mpr ⟨ambPair x y, ?_, ?_⟩
    · rw [mem_prodLat, fst_ambPair, snd_ambPair]
      exact ⟨hx,hy⟩
    · rw [← ambPair_smul, ex, ey, ambPair_fst_snd]

end OAI.NumberTheory.BSD.RADCOM.Witt
