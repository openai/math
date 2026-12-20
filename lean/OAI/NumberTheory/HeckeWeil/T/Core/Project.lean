module
public import OAI.NumberTheory.HeckeWeil.T.Core.Times

/-!
# Projections and atoms

Boxes give cheap projections; lower bound by charge of any entry.
Tensors on one site, in fact all pure tensors, cost at most mass.
For one site and full tariff derive matching lower bound by norming.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

section Box

variable {S X Y : Type} {V : View S X} {W : View S Y} {A B : Set X}

/-- Box hull. -/
def hull (V : View S X) (A : Set X) : Set X :=
  {x | ∀ a, ∃ y ∈ A, V.rel a x y}

lemma subset_hull (V : View S X) (A : Set X) : A ⊆ hull V A :=
  fun x hx _ => ⟨x, hx, V.refl ..⟩

lemma box_hull (V : View S X) (A : Set X) : Box V (hull V A) := by
  intro x hx a
  obtain ⟨y, hy, hxy⟩ := hx a
  obtain ⟨z, hz, hyz⟩ := hy a
  exact ⟨z, hz, V.trans hxy hyz⟩

lemma Box.hull_subset (h : Box V B) (hab : A ⊆ B) : hull V A ⊆ B :=
  fun x hx => h x fun a => (hx a).imp fun _ => And.imp_left (@hab _)

lemma box_univ (V : View S X) : Box V Set.univ :=
  fun x _ => Set.mem_univ x

lemma Box.inter (h : Box V A) (k : Box V B) : Box V (A ∩ B) :=
  fun _ hx => ⟨h.hull_subset Set.inter_subset_left hx, k.hull_subset Set.inter_subset_right hx⟩

lemma Box.pull (h : Box V B) {f : Y → X} (hf : V.comap f ≤ W) : Box W (f ⁻¹' B) := by
  intro x hx
  refine h (f x) fun a => ?_
  obtain ⟨y, hy, hxy⟩ := hx a
  exact ⟨f y, hy, hf hxy⟩

lemma Box.extend (h : Box V B) {f : X → Y} (hf : V ≤ W.comap f) :
    ∃ D, Box W D ∧ B = f ⁻¹' D := by
  refine ⟨_, box_hull W (f '' B), Set.Subset.antisymm
    (fun x hx => subset_hull W _ (Set.mem_image_of_mem f hx)) (fun x hx => h x (fun a => ?_))⟩
  change f x ∈ hull W (f '' B) at hx
  obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hx a
  exact ⟨y, hy, hf hxy⟩

lemma box_singleton (hv : V.Separates) (x : X) : Box V {x} := by
  intro y hy
  apply hv
  intro a
  obtain ⟨z, hz, hyz⟩ := hy a
  rwa [← Set.mem_singleton_iff.mp hz]

lemma box_at (a : S) (h : ∀ x y, V.rel a x y → y ∈ A → x ∈ A) : Box V A := by
  intro x hx
  obtain ⟨y, hy, e⟩ := hx a
  exact h _ _ e hy

lemma box_has {Z : Type*} {a : S} {f : X → Z} (h : V.Has a f) (b : Set Z) :
    Box V (f ⁻¹' b) :=
  box_at a fun _ _ e => by simp [h e]

lemma box_fiber {Z : Type*} {a : S} {f : X → Z} (h : V.Has a f) (z : Z) :
    Box V {x | f x = z} :=
  box_has h {z}

end Box

variable {E K X Y : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X]

lemma push_indicator (f : X → Y) (B : Set Y) (T : X → K) :
    View.push f ((f ⁻¹' B).indicator T) = B.indicator (View.push f T) := by
  let := Fintype.ofFinite X
  ext y
  by_cases h : y ∈ B
  · rw [Set.indicator_of_mem h, View.push_apply, View.push_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases e : f x = y
    · simp [e, h]
    · simp [e]
  · rw [Set.indicator_of_notMem h, View.push_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases e : f x = y
    · rw [ite_eq_left e, Set.indicator_of_notMem (by simpa [e] using h)]
    · simp [e]

namespace Rules

variable (h : Rules C p)
include h

lemma val_mul {L : Layout E X} {d : X → K} (hd : L.Pure d)
    {c} (he : ∀ x, C.scalar (d x) ≤ c) (T : X → K) :
    p.val L (fun x => d x * T x) ≤ p.val L T + c := by
  rw [← mv_diagonal]
  exact (h.val_mv (.diagonal hd) T).trans (add_le_add le_rfl (C.feeOp_diagonal he))

lemma project {L : Layout E X} {B : Set X} (hb : Box L.view B) (T) :
    p.val L (B.indicator T) ≤ p.val L T := by
  rw [show B.indicator T = fun x => B.indicator (fun _ => (1 : K)) x * T x by
    ext; simp [Set.indicator]]
  apply (h.val_mul (box_pure hb) (c := 0) _ T).trans (add_zero _).le
  intro x; simp only [Set.indicator]; split <;> simp

lemma vproject {V : View E X} {B : Set X} (hb : Box V B) (T) :
    p.vval V (B.indicator T) ≤ p.vval V T := by
  obtain ⟨D, hd, rfl⟩ := hb.extend (W := V.layout.view) (f := V.encode)
    (fun _ _ _ e => (V.rel_layout_encode ..).mp e)
  unfold Book.vval View.expand
  rw [push_indicator]
  exact h.project hd _

lemma ventry {V : View E X} (hv : V.Separates) (T : X → K) (x) :
    C.scalar (T x) ≤ p.vval V T := by
  have eq : ({x} : Set X).indicator T = Pi.single x (T x) := by
    ext y
    by_cases e : y = x <;> simp [e]
  simpa only [eq, h.vval_single] using h.vproject (box_singleton hv x) T

lemma entry (L : Layout E X) (T : X → K) (x) : C.scalar (T x) ≤ p.val L T := by
  rw [← h.vval_view]
  exact h.ventry L.separates_view ..

lemma pure_upper {L : Layout E X} {T : X → K} (hT : L.Pure T) :
    p.val L T ≤ C.mass T := by
  let M := Layout.subsingle E Unit
  let A : Matrix X Unit K := Matrix.of fun x _ => T x
  have ha : IsLocal M L A := hT.pull (L.local_fst M)
  have e : mv A 1 = T := by ext; simp [mv_apply, A]
  have g := h.val_mv ha 1
  rw [e, h.times.one, zero_add] at g
  exact g.trans ((C.feeOp_bound _).trans (C.mass_equiv (Equiv.prodUnique X Unit) T).le)

lemma atom_upper (a : E) (T : X → K) : p.val (Layout.atom a X) T ≤ C.mass T :=
  h.pure_upper (Layout.at_atom a T).pure

lemma atom [C.Full] (a : E) (T : X → K) : p.val (Layout.atom a X) T = C.mass T := by
  apply le_antisymm (h.atom_upper ..)
  by_cases ht : T = 0
  · simp [ht]
  obtain ⟨U, hu, he⟩ := C.exists_norming ht
  let A : Matrix Unit X K := Matrix.of fun _ x => U x
  have hf : C.feeOp A ≤ C.mass U :=
    C.feeOp_rows (fun _ _ _ _ _ => rfl) fun _ => le_rfl
  apply (WithBot.add_le_add_iff_left (show C.mass U ≠ ⊥ by simpa)).mp
  rw [he, add_comm]
  exact (h.entry (Layout.atom a Unit) (mv A T) ()).trans
    ((h.val_mv (.atom ..) T).trans (add_le_add le_rfl hf))

lemma vatom [C.Full] (a : E) (T : X → K) : p.vval (View.atom a X) T = C.mass T := by
  rw [← Layout.view_atom, h.vval_view, h.atom]

end Rules

end OAI.NumberTheory.HeckeWeil.T
