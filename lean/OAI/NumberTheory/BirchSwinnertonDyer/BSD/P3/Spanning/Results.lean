module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Ladder


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
open Common Function
open _root_.CategoryTheory CategoryTheory Limits

variable {p : Nat.Primes} {A T : Type} [AddCommGroup A] [AddCommGroup T]
    {C : Type*} [Category* C] [Abelian C]

private def kIso {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    [Mono f] (e : ExactPair f g) : kernel g ≅ X :=
  (kernelIsKernel g).conePointUniqueUpToIso e.isKernel

private def qIso {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    [Epi g] (e : ExactPair f g) : cokernel f ≅ Z :=
  (cokernelIsCokernel f).coconePointUniqueUpToIso e.isCokernel

section
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

private abbrev arr (f : M →+ N) : ModuleCat.of ℤ M ⟶ ModuleCat.of ℤ N :=
  arrow f

private lemma kpair (f : M →+ N) : ExactPair (arr f.ker.subtype) (arr f) :=
  ExactPair.of_module (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩)

private lemma qpair (f : M →+ N) :
    ExactPair (arr f) (arr (QuotientAddGroup.mk' f.range)) :=
  ExactPair.of_module (fun _ => QuotientAddGroup.eq_zero_iff _)

end

namespace Screen
open Sequences

variable {s : Sequences p A T} (D : Screen s C)

def num (X : C) : ℝ := D.len X / Real.log p.val

/-- The object is a wire on a known finite group; in particular
length is used only where normalized and finite. -/
def Shows (X : C) (M : Type) [AddCommGroup M] : Prop :=
  Finite M ∧ Nonempty (X ≅ D.W.obj (ModuleCat.of ℤ M))

namespace Shows

variable {D} {X : C} {M : Type} [AddCommGroup M]

lemma measured (e : D.Shows X M) : D.Measured X :=
  ⟨ModuleCat.of ℤ M, e⟩

lemma len (e : D.Shows X M) : D.len X = Real.log (Nat.card M) :=
  have := e.1
  D.norm _ e.2.some

lemma num (e : D.Shows X M) : D.num X = wt p M := by
  rw [Screen.num, e.len, wt]

lemma ntors (e : D.Shows X M) (n : ℕ) :
    D.Shows (kernel (n • 𝟙 X)) (ntors M n) := by
  let f : M →+ M := nsmulAddMonoidHom n
  have : arr f = n • 𝟙 _ := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_nsmul]
    rfl
  have mon : Mono (arr f.ker.subtype) :=
    (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  have fin := e.1
  let z := kIso ((kpair f).map D.W)
  exact ⟨inferInstance, ⟨kernel.mapIso _ (D.W.map (arr f)) e.2.some e.2.some (by
    rw [this, Functor.map_nsmul, D.W.map_id]
    simp) ≪≫ z⟩⟩

lemma body_count (e : D.Shows X (body p M)) {l} (h : Elementary p M l) (j : ℕ) :
    (l.count (j+1) : ℝ) =
      2 * D.num (kernel (p.val ^ (j+1) • 𝟙 X)) -
        D.num (kernel (p.val ^ j • 𝟙 X)) -
        D.num (kernel (p.val ^ (j+2) • 𝟙 X)) := by
  rw [(e.ntors _).num, (e.ntors _).num, (e.ntors _).num, h.count]
  rw [← wt_layer_body, ← wt_layer_body p M j, ← wt_layer_body p M (j+2)]

lemma elementary (e : D.Shows X (body p M)) : ∃ l, Elementary p M l :=
  have := e.1
  elementary_exists ..

end Shows

variable {d : ℕ} (x : Fin d → A) (g : s.Steps)

abbrev upKer (j : ℕ) := kernel (D.up x g (Nat.le_succ j))
abbrev downCoker (j : ℕ) := cokernel (D.down x g (Nat.le_succ j))

def aNum (j : ℕ) : ℝ := D.num (D.upKer x g j)
def cNum (j : ℕ) : ℝ := D.num (D.downCoker x g j)

lemma upKer_shows [Module.Finite ℤ A] (j : ℕ) :
    D.Shows (D.upKer x g j) (asc p (gap x) (Nat.le_succ j)).ker := by
  have := finite_gap x
  let f := asc p (gap x) (Nat.le_succ j)
  have : Mono (arr f.ker.subtype) := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  let z := D.kernel_up x g _ ((kpair f).map D.W)
  exact ⟨inferInstance, ⟨kIso z⟩⟩

lemma downCoker_shows (j : ℕ) :
    D.Shows (D.downCoker x g j) (layer p T j ⧸ (drop p T (Nat.le_succ j)).range) := by
  have := s.finite_t j
  let f := drop p T (Nat.le_succ j)
  have : Epi (arr (QuotientAddGroup.mk' f.range)) :=
    (ModuleCat.epi_iff_surjective _).mpr (QuotientAddGroup.mk'_surjective _)
  let z := D.cokernel_down x g _ ((qpair f).map D.W)
  exact ⟨inferInstance, ⟨qIso z⟩⟩

lemma a_formula [Module.Finite ℤ A] (j : ℕ) :
    D.aNum x g j =
      wt p (layer p (gap x) 1) + wt p (layer p (gap x) j) - wt p (layer p (gap x) (j+1)) := by
  have := finite_gap x
  rw [aNum, (D.upKer_shows x g j).num, wt_ker_asc]

lemma c_formula (j : ℕ) :
    D.cNum x g j =
      wt p (layer p T 1) + wt p (layer p T j) - wt p (layer p T (j+1)) := by
  have := s.finite_t j
  have := s.finite_t j.succ
  rw [cNum, (D.downCoker_shows x g j).num, wt_coker_drop]

private lemma switch {X Y Z X' Z' : C}
    {i : X ⟶ Y} {o : Y ⟶ Z} {a : X' ⟶ Y} {b : Y ⟶ Z'}
    (e : ExactPair i o) (u : ExactPair i b) (d : ExactPair a o) : ExactPair a b :=
  ⟨e.comp_eq_zero d.zero u.zero,
    (ShortComplex.exact_iff_exact_up_to_refinements _).mpr fun _ x hx =>
      d.exact.exact_up_to_refinements x (u.comp_eq_zero hx e.zero)⟩

private lemma image_pair {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (e : ExactPair f g) : ExactPair (image.ι f) g := by
  rw [← exactPair_epi_comp_iff (factorThruImage f), image.fac]
  exact e

abbrev I (m : ℕ) := image (D.down x g (Nat.le_add_right m m))

abbrev Iι (m : ℕ) : D.I x g m ⟶ D.B m x := image.ι _

variable [Module.Finite ℤ A]

lemma pivot_pt {m : ℕ} (h : Settled p (gap x) T m) :
    ExactPair (D.pt x m) (D.up x g (Nat.le_add_right m m)) := by
  have := finite_gap x
  have e : ExactPair (𝟙 _) (ptUp p (gap x) (Nat.le_add_right m m)) := by
    apply ExactPair.of_module
    intro z
    exact ⟨fun _ => ⟨z, rfl⟩, fun _ => DFunLike.congr_fun (h.pt.asc_zero h.rk) z⟩
  have z := D.kernel_up x g _ (e.map D.W)
  rwa [D.W.map_id, Category.id_comp] at z

omit [Module.Finite ℤ A] in
lemma pivot_obs {m : ℕ} (h : Settled p (gap x) T m) :
    ExactPair (D.Iι x g m) (D.obs x m) := by
  have e : ExactPair (obsDown p T (Nat.le_add_right m m)) (𝟙 _) := by
    apply ExactPair.of_module
    intro z
    constructor
    · intro hz
      exact ⟨0, (map_zero _).trans hz.symm⟩
    · rintro ⟨y, rfl⟩
      exact DFunLike.congr_fun h.sha.drop_zero y
  have z := D.cokernel_down x g _ (e.map D.W)
  rw [D.W.map_id, Category.comp_id] at z
  exact image_pair z

lemma pivot_kernel {m : ℕ} (h : Settled p (gap x) T m) :
    ExactPair (D.Iι x g m) (D.up x g (Nat.le_add_right m m)) :=
  switch (D.ses x m).toExactPair (D.pivot_pt x g h) (D.pivot_obs x g h)

lemma I_shows {m : ℕ} (h : Settled p (gap x) T m) :
    D.Shows (D.I x g m) (body p (gap x)) := by
  have := finite_gap x
  let f : ModuleCat.of ℤ (body p (gap x)) ⟶ boxMod p (gap x) m := arrow (bodyMk p _ m)
  have : IsIso f :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (h.pt.bodyMk_bijective h.rk)
  exact ⟨finite_body .., ⟨(kIso (D.pivot_obs x g h)).symm ≪≫
    kIso (D.ses x m).toExactPair ≪≫ D.W.mapIso (asIso f).symm⟩⟩

omit [Module.Finite ℤ A] in
lemma quot_shows {m : ℕ} (h : Settled p (gap x) T m) :
    D.Shows (cokernel (D.Iι x g m)) (body p T) := by
  rw [h.sha.eq]
  exact ⟨s.finite_t m, ⟨qIso (D.pivot_obs x g h)⟩⟩

lemma rank_from {m : ℕ} (h : Settled p (gap x) T m)
    {H : C} (k : D.Shows H (layer p A 1)) :
    (Module.finrank ℤ A : ℝ) = D.num (D.K 1) - D.num H - D.cNum x g m := by
  have c : D.cNum x g m = wt p (layer p T 1) := by
    rw [c_formula, ← h.sha.eq, ← (h.sha.mono (Nat.le_succ m)).eq, add_sub_cancel_right]
  have z : D.num (D.K 1) = wt p (s.sel 1) := by
    rw [num, wt, D.norm _ (D.iso 1).symm]
  have := s.finite_t 1
  rw [z, c, k.num, wt_of_card p (s.card_sel 1), wt_mod]
  ring

structure Recovery (D : Screen s C) (g : s.Steps) (H : C) : Prop where
  degree_zero_weight : D.num H = torsDimension A p
  finite_h : D.Measured H
  finite_a {d : ℕ} (x : Fin d → A) (j : ℕ) : D.Measured (D.upKer x g j)
  finite_c {d : ℕ} (x : Fin d → A) (j : ℕ) : D.Measured (D.downCoker x g j)
  points {d : ℕ} (x : Fin d → A) {l} : Elementary p (gap x) l → ∀ j : ℕ,
    (l.count (j+1) : ℝ) = D.aNum x g (j+1) - D.aNum x g j
  obstruction {d : ℕ} (x : Fin d → A) {l} : Elementary p T l → ∀ j : ℕ,
    (l.count (j+1) : ℝ) = D.cNum x g (j+1) - D.cNum x g j
  pivot {d : ℕ} (x : Fin d → A) (m : ℕ) : D.b (m+1) x = D.b m x →
    Settled p (gap x) T m ∧
    ExactPair (D.Iι x g m) (D.up x g (Nat.le_add_right m m)) ∧
    D.Shows (D.I x g m) (body p (gap x)) ∧
    D.Shows (cokernel (D.Iι x g m)) (body p T) ∧
    (Module.finrank ℤ A : ℝ) = D.num (D.K 1) - D.num H - D.cNum x g m

theorem recovery {H : C} (h : D.Shows H (layer p A 1)) : Recovery D g H where
  degree_zero_weight := h.num.trans (wt_layer_one p A)
  finite_h := h.measured
  finite_a x j := (D.upKer_shows x g j).measured
  finite_c x j := (D.downCoker_shows x g j).measured
  points _ _ e j := by rw [e.count, a_formula, a_formula]; ring
  obstruction _ _ e j := by rw [e.count, c_formula, c_formula]; ring
  pivot x _ b :=
    have z := D.settled x b
    ⟨z, D.pivot_kernel x g z, D.I_shows x g z, D.quot_shows x g z, D.rank_from x g z h⟩

end Screen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
