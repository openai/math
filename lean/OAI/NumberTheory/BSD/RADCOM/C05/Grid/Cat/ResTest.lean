module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ResTest
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
# Naturality and length inequalities for restriction tests

Restriction matrices are natural in fixed-width diagrams. Thus kernel lengths
are monotone for monomorphisms, invariant under isomorphism and subadditive
in left-exact sequences, pointwise in the tested diagrams.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open scoped Classical

variable {C : Sheet}

namespace ResSq

open OAI.NumberTheory.HeckeWeil.AR

structure Sq (a b f g : C.Arr) : Prop where
  top : f :ₒ a.src ⟶ b.src
  bot : g :ₒ a.tgt ⟶ b.tgt
  comm : g ⊚ a = b ⊚ f

variable {a b c f g f' g' : C.Arr}

theorem Sq.map_ker_le (h : Sq a b f g) : f.map a.ker ≤ b.ker := by
  rw [Arr.map_le_iff_inf_le_comap, ← Arr.ker_comp h.top.2, ← h.comm]
  exact le_trans inf_le_left (Arr.ker_le_ker_comp ..)

theorem Sq.comap_ker (h : Sq a b f g) (m : g.Mono) : f.comap b.ker = a.ker := by
  rw [← Arr.ker_comp h.top.2, ← h.comm, m.ker_comp h.bot.1.symm]

theorem Sq.map_ker (h : Sq a b f g) (i : f.Iso) (m : g.Mono) :
    f.map a.ker = b.ker := by
  rw [← h.comap_ker m, i.epi.map_comap (by rw [h.top.2]; wt)]

variable [C.Length]

theorem Sq.len_le (h : Sq a b f g) (m : f.Mono) : len a.ker ≤ len b.ker := by
  rw [← m.len_map (by rw [h.top.1]; wt : a.ker ≤ _)]
  exact len_mono h.map_ker_le

theorem Sq.len_eq (h : Sq a b f g) (i : f.Iso) (m : g.Mono) :
    len a.ker = len b.ker := by
  rw [← h.map_ker i m, i.mono.len_map (by rw [h.top.1]; wt)]

theorem Sq.len_le_add (h : Sq a b f g) (k : Sq b c f' g') (m : g.Mono)
    (ex : Exact f f') :
    len b.ker ≤ len a.ker + len c.ker := by
  rw [← f'.len_map_add (by rw [k.top.1]; wt : b.ker ≤ _), add_comm]
  apply add_le_add _ (len_mono k.map_ker_le)
  rw [inf_comm, ← ex.eq, ← Arr.map_comap, h.comap_ker m]
  exact f.len_map_le _

end ResSq

variable {T : Tower} {d : Face → Prop}
variable {W V Z : Grid T C} {A B L : HMat ℕ} {D : GridDom}

namespace Grid

/-- Morphism of restriction diagrams at single widths. No typing hypotheses
on grids needed for matrix naturality. -/
structure ResHom (d : Face → Prop) (W : Grid T C) (A : HMat ℕ)
    (V : Grid T C) (B : HMat ℕ) (f : Face → C.Arr) : Prop where
  on {F} : d F → f F :ₒ W.X F A ⟶ V.X F B
  comm {F G} : d F → d G → G.Refines F → f G ⊚ W.res F G A = V.res F G B ⊚ f F

theorem Hom.resHom {f} (hf : W.Hom D V f) (hA : D.Valid A) :
    ResHom D.Node W A V A (fun F => f F A) where
  on hF := hf.on hF hA
  comm hF hG e := hf.comm (.res hF hG e hA)

section
variable [C.Linear KB]

theorem Laws.d_resHom (h : W.Laws D) {p : Wall ℤ} (hp : D.Step p) (hA : D.Valid A) :
    ResHom D.Node W A W (A + p.wt) (fun F => W.d F p A) where
  on hF := h.typed.d hF hA hp
  comm hF hG e := (h.res_d hF hG e hA hp).symm

theorem Laws.mark_resHom (h : W.Laws D) {H t} (hH : D.Allows H)
    (ht : t ∈ T.H H) (hA : D.Valid A) :
    ResHom D.Node W A W (A + H) (fun F => W.mark F H A t) where
  on hF := h.typed.mark hF hA hH ht
  comm hF hG e := (h.res_mark hF hG e hA hH ht).symm
end

end Grid

open Grid ResSq

namespace ResTest

variable {τ : ResTest}

theorem Valid.mono {e : Face → Prop} (h : τ.Valid d) (g : ∀ ⦃F⦄, d F → e F) :
    τ.Valid e :=
  ⟨fun i => g (h.src i), fun j => g (h.tgt j), @h.refines⟩

theorem Valid.freeze {e : Face → Prop} {F : Face} (h : τ.Valid d)
    (g : ∀ ⦃G⦄, d G → e (F ∪ G)) :
    (τ.freeze F).Valid e where
  src i := g (h.src i)
  tgt j := g (h.tgt j)
  refines nz := Face.Refines.union (by exact .refl _) (h.refines nz)

section
variable (τ W A)

@[simp, wt] theorem domain_part (i) : (τ.domain W A).part i = W.X (τ.src i) A := rfl

@[simp, wt] theorem range_part (j) : (τ.range W A).part j = W.X (τ.tgt j) A := rfl

theorem matrix_on :
    τ.matrix W A :ₒ (τ.domain W A).total ⟶ (τ.range W A).total :=
  Stack.mat_on ..

@[simp, wt] theorem matrix_src : (τ.matrix W A).src = (τ.domain W A).total :=
  (matrix_on ..).1

@[simp, wt] theorem matrix_tgt : (τ.matrix W A).tgt = (τ.range W A).total :=
  (matrix_on ..).2

@[wt] theorem ker_le : τ.ker W A ≤ (τ.domain W A).total.full := by
  unfold ker
  wt

theorem len_nonneg [C.Length] : 0 ≤ τ.len W A := Cut.len_nonneg _

theorem len_le_rk [C.Length] : τ.len W A ≤ (τ.domain W A).total.rk :=
  OAI.NumberTheory.HeckeWeil.AR.len_mono (ker_le ..)

theorem len_bound [C.Length] [Fintype τ.α] :
    τ.len W A ≤ ∑ i, (W.X (τ.src i) A).rk := by
  refine (len_le_rk ..).trans ?_
  rw [Stack.rk_total]; exact le_rfl

end

theorem Valid.entry_on (h : τ.Valid D.Node) (w : W.Typed D) (a : D.Valid A) (j i) :
    τ.entry W A j i :ₒ W.X (τ.src i) A ⟶ W.X (τ.tgt j) A := by
  have t (e : τ.coef j i ≠ .zero) := w.res (h.src i) (h.tgt j) (h.refines e) a
  unfold entry
  cases e : τ.coef j i with
  | zero => wt
  | pos => exact t (by rw [e]; decide)
  | neg => have := t (by rw [e]; decide); wt

namespace Valid

variable {f g : Face → C.Arr}

theorem entry_naturality (h : τ.Valid d) (hf : ResHom d W A V B f) (j i) :
    f (τ.tgt j) ⊚ τ.entry W A j i = τ.entry V B j i ⊚ f (τ.src i) := by
  have t (e : τ.coef j i ≠ .zero) :=
    hf.comm (h.src i) (h.tgt j) (h.refines e)
  unfold entry
  cases e : τ.coef j i with
  | zero => rw [Arr.comp_zero, Arr.zero_comp, (hf.on (h.src i)).1, (hf.on (h.tgt j)).2]
  | pos => exact t (by rw [e]; decide)
  | neg => rw [Arr.comp_neg, Arr.neg_comp, t (by rw [e]; decide)]

theorem matrix_naturality (h : τ.Valid d) (hf : ResHom d W A V B f) :
    (τ.range W A).diag (τ.range V B) (fun j => f (τ.tgt j)) ⊚ τ.matrix W A =
      τ.matrix V B ⊚ (τ.domain W A).diag (τ.domain V B) (fun i => f (τ.src i)) := by
  unfold matrix
  rw [Stack.diag_mat, Stack.mat_diag]
  · simp only [h.entry_naturality hf]
  · exact fun i => hf.on (h.src i)
  · exact fun j => hf.on (h.tgt j)

theorem naturalitySq (h : τ.Valid d) (hf : ResHom d W A V B f) :
    Sq (τ.matrix W A) (τ.matrix V B)
      ((τ.domain W A).diag (τ.domain V B) (fun i => f (τ.src i)))
      ((τ.range W A).diag (τ.range V B) (fun j => f (τ.tgt j))) :=
  ⟨by wt, by wt, h.matrix_naturality hf⟩

variable [C.Length]

theorem len_le (h : τ.Valid d) (hf : ResHom d W A V B f)
    (m : ∀ ⦃F⦄, d F → (f F).Mono) :
    τ.len W A ≤ τ.len V B :=
  (h.naturalitySq hf).len_le <|
    Stack.mono_diag _ _ (fun i => hf.on (h.src i)) (fun i => m (h.src i))

theorem len_eq (h : τ.Valid d) (hf : ResHom d W A V B f)
    (i : ∀ ⦃F⦄, d F → (f F).Iso) :
    τ.len W A = τ.len V B :=
  (h.naturalitySq hf).len_eq
    (Stack.iso_diag _ _ (fun j => hf.on (h.src j)) (fun j => i (h.src j)))
    (Stack.mono_diag _ _ (fun j => hf.on (h.tgt j)) (fun j => (i (h.tgt j)).mono))

theorem len_le_add (h : τ.Valid d) (hf : ResHom d W A V B f) (hg : ResHom d V B Z L g)
    (m : ∀ ⦃F⦄, d F → (f F).Mono) (ex : ∀ ⦃F⦄, d F → Exact (f F) (g F)) :
    τ.len V B ≤ τ.len W A + τ.len Z L :=
  (h.naturalitySq hf).len_le_add (h.naturalitySq hg)
    (Stack.mono_diag _ _ (fun j => hf.on (h.tgt j)) (fun j => m (h.tgt j))) <|
    (Stack.exact_diag_iff _ _ _ (fun i => hf.on (h.src i)) (fun i => hg.on (h.src i))).mpr
      (fun i => ex (h.src i))

theorem len_iso (h : τ.Valid D.Node) {f} (i : W.Iso D V f) (a : D.Valid A) :
    τ.len W A = τ.len V A :=
  h.len_eq (i.toHom.resHom a) (fun _ n => i.iso n a)

end Valid

theorem Valid.matrix_congr (h : τ.Valid d)
    (x : ∀ ⦃F⦄, d F → W.X F A = V.X F B)
    (r : ∀ ⦃F G⦄, d F → d G → G.Refines F → W.res F G A = V.res F G B) :
    τ.matrix W A = τ.matrix V B := by
  have ed : τ.domain W A = τ.domain V B :=
    congrArg stack (funext fun i => x (h.src i))
  have er : τ.range W A = τ.range V B :=
    congrArg stack (funext fun i => x (h.tgt i))
  unfold matrix
  rw [ed, er]
  refine congrArg _ (funext fun j => funext fun i => ?_)
  have t (e : τ.coef j i ≠ .zero) := r (h.src i) (h.tgt j) (h.refines e)
  unfold entry
  cases e : τ.coef j i with
  | zero => rw [x (h.src i), x (h.tgt j)]
  | pos => exact t (by rw [e]; decide)
  | neg => rw [t (by rw [e]; decide)]

theorem Valid.len_congr [C.Length] (h : τ.Valid d)
    (x : ∀ ⦃F⦄, d F → W.X F A = V.X F B)
    (r : ∀ ⦃F G⦄, d F → d G → G.Refines F → W.res F G A = V.res F G B) :
    τ.len W A = τ.len V B := by
  unfold len ker
  rw [h.matrix_congr x r]

end ResTest

namespace ResSq

variable {ι κ : Type*} [Finite ι] [Finite κ]
variable (s : C.Stack ι) (t : C.Stack κ) (s' : C.Stack ι) (t' : C.Stack κ)
variable {m : κ → ι → C.Arr}

theorem mat_compare_sq (hm : ∀ j i, m j i :ₒ s.part i ⟶ t.part j)
    (hs : s.part = s'.part) (ht : t.part = t'.part) :
    Sq (s.mat t m) (s'.mat t' m) (s.compare s') (t.compare t') := by
  refine ⟨by wt, by wt, ?_⟩
  unfold Stack.compare
  rw [Stack.diag_mat, Stack.mat_diag]
  · refine congrArg _ (funext fun j => funext fun i => ?_)
    rw [Arr.id_comp (hm j i).2, Arr.comp_id (hm j i).1]
  · intro; rw [← hs]; wt
  · intro; rw [← ht]; wt

theorem len_mat_ker [C.Length] (hm : ∀ j i, m j i :ₒ s.part i ⟶ t.part j)
    (hs : s.part = s'.part) (ht : t.part = t'.part) :
    OAI.NumberTheory.HeckeWeil.AR.len (s.mat t m).ker = OAI.NumberTheory.HeckeWeil.AR.len (s'.mat t' m).ker :=
  (mat_compare_sq s t s' t' hm hs ht).len_eq (s.iso_compare s' hs) (t.iso_compare t' ht).mono

end ResSq

end OAI.NumberTheory.BSD.RADCOM.C05
