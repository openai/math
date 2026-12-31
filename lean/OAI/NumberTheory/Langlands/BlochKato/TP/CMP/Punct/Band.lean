module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Radial.Rewrite

/-!
# Truncated rewrites

Discarding high total exponents. All laws on the ambient Laurent
module (no systems of graded quotients).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

section Invariance

variable {R X : Type*} [Ring R] [AddCommGroup X] [Module R X]

/-- Stability under an operator. -/
def Stable (p : Submodule R X) (F : Module.End R X) : Prop :=
  ∀ ⦃x⦄, x ∈ p → F x ∈ p

namespace Stable

variable {p q : Submodule R X} {F G : Module.End R X} {x y : X}

theorem mod (h : Stable p F) (he : x ≡ y [SMOD p]) : F x ≡ F y [SMOD p] := by
  rw [SModEq.sub_mem] at *
  rw [← map_sub]
  exact h he

theorem comp (h : Stable p F) (hg : Stable p G) : Stable p (F * G) :=
  fun _ hx => h (hg hx)

theorem pow (h : Stable p F) (n : ℕ) : Stable p (F^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ => id
  | succ n ih => rw [pow_succ]; exact ih.comp h

theorem sup (hp : Stable p F) (hq : Stable q F) : Stable (p ⊔ q) F := by
  intro x hx
  obtain ⟨_,hp',_,hq',rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (hp hp') (hq hq')

theorem inf (hp : Stable p F) (hq : Stable q F) : Stable (p ⊓ q) F :=
  fun _ hx => ⟨hp hx.1, hq hx.2⟩

end Stable

theorem stable_iSup {ι : Sort*} {p : ι → Submodule R X} {F : Module.End R X}
    (h : ∀ i, Stable (p i) F) : Stable (⨆ i, p i) F :=
  show (⨆ i, p i) ≤ Submodule.comap F (⨆ i, p i) from
    iSup_le (fun i _ hx => le_iSup p i (h i hx))

theorem stable_ker {F G : Module.End R X} (h : ∀ x, F (G x) = G (F x)) :
    Stable F.ker G :=
  fun x hx => show F (G x) = 0 by rw [h, LinearMap.mem_ker.mp hx, map_zero]

end Invariance

theorem Screen.Keeps.stable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] {Ω : Type} [TopologicalSpace Ω]
    {D : Screen E X Ω} {F : Module.End E.R X} {s} (h : D.Keeps F s) :
    Stable (D.part s) F := fun _ hx => (h (D.mem_part.mp hx)).mem

/-- Upper total cutoff. -/
structure Cap {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι) where
  b : ℝ

namespace Cap

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} (C : Cap D)
  {i j k l : ι} {a b r t : ℝ} {x y : X}

/-- Retained region. -/
abbrev below := low (total (ι := ι)) C.b

/-- Total band of width η. -/
abbrev band (η : ℝ) := strip (total (ι := ι)) (C.b - η) C.b

/-- Discarded summand. -/
def highPart := D.part (high total C.b)

/-- Cut. -/
def cut := D.below total C.b

theorem on_cut (x) : D.On (C.cut x) C.below := D.on_below ..

theorem cut_eq (hx : D.On x C.below) : C.cut x = x := hx

theorem keeps_cut (s) : D.Keeps C.cut s := fun _ hx => hx.below ..

theorem mod_cut (x) : C.cut x ≡ x [SMOD C.highPart] :=
  (SModEq.sub_mem.mpr (D.above cont_total C.b x).mem).symm

theorem zero_cut : C.cut x = 0 ↔ x ∈ C.highPart :=
  ⟨fun he => SModEq.zero.mp (he ▸ (C.mod_cut x).symm),
   fun hx => (D.mem_part.mp hx).below_zero⟩

/-- Edge kernel after truncation. -/
def K (i j : ι) (r : ℝ) := D.K i j r ⊔ C.highPart

theorem base_le : D.K i j r ≤ C.K i j r := le_sup_left

theorem high_le : C.highPart ≤ C.K i j r := le_sup_right

theorem sym (i j r) : C.K i j r = C.K j i r := by rw [K,K,D.sym]

theorem selfK (i r) : C.K i i r = C.highPart := by rw [K,D.selfK,bot_sup_eq]

theorem anti : Antitone (C.K i j) := fun _ _ h => sup_le_sup_right (D.anti h) _

theorem tri (i k j : ι) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    C.K i j (r+t) ≤ C.K i k r ⊔ C.K k j t :=
  sup_le ((D.tri i k j hr ht).trans (sup_le_sup C.base_le C.base_le))
    (C.high_le.trans le_sup_left)

theorem stable_cut {p : Submodule E.R X} (hp : C.highPart ≤ p) : Stable p C.cut :=
  fun x hx => SModEq.zero.mp (((C.mod_cut x).mono hp).trans (SModEq.zero.mpr hx))

/-- Rewrite with truncation after. -/
def R (i j : ι) (r a : ℝ) := C.cut * D.R i j r a

theorem mod_R (i j r a x) : C.R i j r a x ≡ x [SMOD C.K i j r] :=
  ((C.mod_cut _).mono C.high_le).trans ((D.mod_R ..).mono C.base_le)

theorem below_R (i j r a x) : D.On (C.R i j r a x) C.below := C.on_cut _

theorem gate_R (h : i ≠ j) (r a x) : D.On (C.R i j r a x) (gate i a r) :=
  C.keeps_cut _ (D.gate_R h ..)

theorem cut_R (j) (hg : D.On x (gate i a r)) :
    C.R i j r a x = C.cut x :=
  congrArg C.cut (D.fix_R _ hg)

theorem fix_R (j) (hg : D.On x (gate i a r)) (hx : D.On x C.below) :
    C.R i j r a x = x :=
  (C.cut_R _ hg).trans (C.cut_eq hx)

theorem zero_R : C.R i j r a x = 0 ↔ x ∈ C.K i j r := by
  refine ⟨fun h => SModEq.zero.mp (h ▸ (C.mod_R ..).symm), fun h => ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
  change C.cut (D.R _ _ _ _ _) = 0
  rw [map_add, D.zero_R.mpr hu, zero_add, C.zero_cut]
  exact (D.total_R.keeps _).stable hv

theorem ker_R (i j r a) : (C.R i j r a).ker = C.K i j r :=
  Submodule.ext (fun _ => C.zero_R)

theorem congr_R : C.R i j r a x = C.R i j r a y ↔ x ≡ y [SMOD C.K i j r] := by
  rw [← sub_eq_zero, ← map_sub, C.zero_R, SModEq.sub_mem]

theorem eq_R (hg : D.On y (gate i a r)) (hy : D.On y C.below)
    (h : x ≡ y [SMOD C.K i j r]) : C.R i j r a x = y :=
  (C.congr_R.mpr h).trans (C.fix_R j hg hy)

theorem separate (hg : D.On x (gate i a r)) (hx : D.On x C.below)
    (h : x ∈ C.K i j r) : x = 0 :=
  (C.fix_R j hg hx).symm.trans (C.zero_R.mpr h)

theorem unique (hg : D.On x (gate i a r)) (hg' : D.On y (gate i a r))
    (hx : D.On x C.below) (hy : D.On y C.below)
    (h : x ≡ y [SMOD C.K i j r]) : x = y :=
  (C.fix_R j hg hx).symm.trans (C.eq_R hg' hy h)

theorem watch_R (hi : k ≠ i) (hj : k ≠ j) : D.Watches (C.R i j r a) (axis k) :=
  (D.watches_cut (cont_axis k) C.below).comp (D.watch_R hi hj)

theorem rest_R : D.Watches (C.R i j r a) (rest i j) :=
  (D.watches_cut (cont_rest i j) C.below).comp D.rest_R

theorem duo_R : D.Ascends (C.R i j r a) (duo i j) :=
  ⟨cont_duo _ _, fun _ _ hx => C.keeps_cut _ (D.duo_R.on hx)⟩

theorem total_R : D.Ascends (C.R i j r a) total :=
  ⟨cont_total, fun _ _ hx => C.keeps_cut _ (D.total_R.on hx)⟩

/-- Only requires the lower threshold on input. -/
theorem band_R {η} (hx : D.On x (high total (C.b-η))) :
    D.On (C.R i j r a x) (C.band η) :=
  (C.total_R.on hx).inter (C.below_R ..)

theorem stable_R (hk : i ≠ k) (hl : i ≠ l) :
    Stable (C.K k l t) (C.R i j r a) :=
  (C.stable_cut C.high_le).comp
    (Stable.sup (fun _ hx => D.preserve_R hk hl hx) (D.total_R.keeps _).stable)

theorem stable_slice (hi : k ≠ i) (hj : k ≠ j) (a w) :
    Stable (C.K i j r) (D.slice (axis k) a w) := by
  rw [← C.ker_R _ _ _ 0]
  exact stable_ker ((C.watch_R hi hj).slice a w)

theorem stable_slice_rest (a w) :
    Stable (C.K i j r) (D.slice (rest i j) a w) := by
  rw [← C.ker_R _ _ _ 0]
  exact stable_ker (C.rest_R.slice a w)

theorem kill_mod {p : Submodule E.R X} (hp : Stable p (C.R i j r a))
    (hx : x ∈ C.K i j r ⊔ p) : C.R i j r a x ∈ p := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, C.zero_R.mpr hu, zero_add]
  exact hp hv

/-- Peel a leaf from a sum of kernels. -/
theorem peel {p : Submodule E.R X} (hp : Stable p (C.R i j r a)) (hh : C.highPart ≤ p)
    (hg : D.On x (gate i a r)) (hx : x ∈ C.K i j r ⊔ p) : x ∈ p := by
  have hr := C.kill_mod hp hx
  rw [C.cut_R _ hg] at hr
  exact SModEq.zero.mp (((C.mod_cut x).mono hh).symm.trans (SModEq.zero.mpr hr))

theorem peel_K (hk : i ≠ k) (hl : i ≠ l) (hg : D.On x (gate i a r))
    (hx : x ∈ C.K i j r ⊔ C.K k l t) : x ∈ C.K k l t :=
  C.peel (C.stable_R hk hl) C.high_le hg hx

theorem commute_R (h : i ≠ j) (hk : i ≠ k) (hl : i ≠ l) (h' : k ≠ j)
    (r a t b x) :
    C.R i j r a (C.R k l t b x) = C.R k l t b (C.R i j r a x) :=
  C.eq_R ((C.watch_R hk hl).on (C.gate_R h ..)) (C.below_R ..)
    ((C.stable_R hk.symm h').mod (C.mod_R ..).symm)

/-! ## Weight of gates -/

variable {p : Submodule E.R X}

theorem wt_gate (hp : p ≤ D.part C.below) (h : i ≠ j)
    (hs : Stable p (C.R i j r a)) :
    wt (p ⊓ D.part (gate i a r)) = wt (p.map (C.K i j r).mkQ) := by
  let q := p ⊓ D.part (gate i a r)
  let f := (C.K i j r).mkQ
  have hd : Disjoint q f.ker := by
    rw [Submodule.ker_mkQ, disjoint_iff]
    exact bot_unique (fun x hx => C.separate (D.mem_part.mp hx.1.2)
      (D.mem_part.mp (hp hx.1.1)) hx.2)
  have eq : q.map f = p.map f := by
    refine le_antisymm (Submodule.map_mono inf_le_left) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, ⟨hs hx, (C.gate_R h ..).mem⟩, C.mod_R ..⟩
  rw [← wt_map q f hd, eq]

/-! ## Displacements -/

theorem move_up (h : i ≠ j) (r a) {c u : ℝ}
    (hi : D.On x (high (axis i) u)) (hj : D.On x (high (axis j) c)) :
    D.On (C.R i j r a x) (high (axis j) (c + u - (a+r))) := by
  have hu : D.On x (high (duo i j) (u+c)) :=
    (hi.inter hj).mono (fun _ hp => add_le_add (mem_high.mp hp.1) (mem_high.mp hp.2))
  refine ((C.duo_R.on hu).inter (C.gate_R h ..).right).mono ?_
  simp only [Set.subset_def, Set.mem_inter_iff, mem_high, mem_low, duo_apply, axis_apply]
  rintro p ⟨hp,hp'⟩
  linarith

theorem move_down (h : i ≠ j) (r a) {d v η : ℝ}
    (hi : D.On x (low (axis i) v)) (hj : D.On x (low (axis j) d))
    (hx : D.On x (high total (C.b-η))) :
    D.On (C.R i j r a x) (low (axis j) (d + v - a + η)) := by
  have hu : D.On x (high (rest i j) (C.b - η - v - d)) := by
    refine ((hi.inter hj).inter hx).mono ?_
    simp only [Set.subset_def, Set.mem_inter_iff, mem_high, mem_low, axis_apply]
    rintro p ⟨⟨hp,hp'⟩,hT⟩
    linarith [total_pair h p]
  refine (((C.rest_R.up.on hu).inter (C.gate_R h ..).left).inter (C.below_R ..)).mono ?_
  simp only [Set.subset_def, Set.mem_inter_iff, below, mem_high, mem_low, axis_apply]
  rintro p ⟨⟨hp,hp'⟩,hT⟩
  linarith [total_pair h p]

theorem move (h : i ≠ j) {c s w}
    (hi : D.On x (gate i (a+s) r)) (hj : D.On x (gate j c w))
    (hx : D.On x (high total (C.b-r))) (hr : 0 ≤ r) :
    D.On (C.R i j r a x) (gate j (c+s-2*r) (w+4*r)) :=
  ((C.move_up h _ _ hi.left hj.left).hi (by linarith)).inter
    ((C.move_down h _ _ hi.right hj.right hx).lo (by linarith))

end Cap
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
