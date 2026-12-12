import OAI.Geometry.Skein.Lee.TangleMatrices

/-!
Pointwise meet of two colorings descends to movie states. The atoms of the Boolean lattice recover
the individual circles of a resolution.
-/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Complexes Lee.Complexes.Matching
open scoped Classical

namespace StateMeet
variable {A B C X Y U : Type} {M : Complexes.Matching A B}

def zip (s : M.Coloring X) (t : M.Coloring Y) : M.Coloring (X×Y) where
  L i := (s.L i, t.L i)
  R i := (s.R i, t.R i)
  inside i := (s.inside i, t.inside i)
  agrees i := by
    apply Prod.ext
    · simpa only [apply_elim] using s.agrees i
    simpa only [apply_elim] using t.agrees i
where
  apply_elim {A B X Y : Type} (f : A → X) (g : B → X) (p : A → Y) (q : B → Y)
      (i : A⊕B) :
      (Sum.elim (fun a => (f a, p a)) (fun b => (g b, q b)) i) =
      (Sum.elim f g i,Sum.elim p q i) := by cases i <;> rfl

def meet (s t : M.State) : M.State := (zip s t).recolor (fun p => p.1 && p.2)

lemma map_fst_zip (s : M.Coloring X) (t : M.Coloring Y) : (zip s t).recolor Prod.fst = s :=
  Coloring.ext_of_eq (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma map_snd_zip (s : M.Coloring X) (t : M.Coloring Y) : (zip s t).recolor Prod.snd = t :=
  Coloring.ext_of_eq (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

variable {k : A≃B} (w : M.Components k C)

lemma loop_map (x : M.Coloring X) (f : X→Y) : w.loop (x.recolor f) = f ∘ w.loop x := by
  obtain ⟨⟨g, h⟩, rfl⟩ := (w.coloringEquiv X).surjective x
  simp only [w.natural, Components.loop, Equiv.symm_apply_apply]

lemma loop_meet (s t : M.State) :
    w.loop (meet s t) = w.loop s ⊓ w.loop t := by
  rw [meet, loop_map]
  conv_rhs => rw [← map_fst_zip s t, loop_map w]
  conv_rhs => rhs; rw [← map_snd_zip s t, loop_map w]
  funext x; rfl

/-- Transport naming by an equivalence. -/
def rename (e : C≃X) : M.Components k X where
  coloringEquiv Y := (Equiv.prodCongr (.refl _) (Equiv.arrowCongr e.symm (.refl _))).trans
    (w.coloringEquiv Y)
  left_extend f _ := w.left_extend f _
  right_eq := w.right_eq
  natural f i _ := w.natural f i _

namespace BooleanPower

lemma isAtom_iff_true (x : Bool) : IsAtom x ↔ x = true := by
  rw [isAtom_iff_le_of_ge]
  simp

abbrev Atoms (X : Type) := {f : X → Bool // IsAtom f}

def singletonEquiv (X : Type) : X ≃ Atoms X :=
  let f (x : X) : Atoms X := ⟨fun y => decide (y = x), by
    rw [Pi.isAtom_iff]
    exact ⟨x, by simp [isAtom_iff_true], by simp_all⟩⟩
  Equiv.ofBijective f <| by
    constructor
    · intro x y e
      simpa [f] using (congrFun (congrArg Subtype.val e) x).symm
    rintro ⟨g, h⟩
    obtain ⟨x, a, t⟩ := Pi.isAtom_iff.mp h
    rw [isAtom_iff_true] at a
    refine ⟨x, Subtype.ext (funext fun y => ?_)⟩
    by_cases e : y = x
    · simp [f, e, a]
    simp [f, e, t y e]

lemma singleton_le_iff (x : X) (f : X → Bool) : (singletonEquiv X x).val ≤ f ↔ f x := by
  classical
  change (∀ y, decide (y = x) ≤ f y) ↔ f x = true
  constructor
  · intro h; refine top_le_iff.mp ?_; simpa using h x
  intro h y
  by_cases e : y = x <;> simp [e, h]

lemma orderIso_induced (o : (X→Bool) ≃o (Y→Bool)) :
     ∃ e : X≃Y, ∀ f y, o f y = f (e.symm y) := by
  let mc := Equiv.subtypeEquiv o.toEquiv (fun x => (o.isAtom_iff x).symm)
  let e := (singletonEquiv X).trans (mc.trans (singletonEquiv Y).symm)
  refine ⟨e, ?_⟩

  intros f y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.symm_apply_apply, Bool.eq_iff_iff, ← singleton_le_iff, ← singleton_le_iff]
  have he : (singletonEquiv Y (e x)).val = o (singletonEquiv X x).val :=
    congrArg Subtype.val ((singletonEquiv Y).apply_symm_apply (mc (singletonEquiv X x)))
  rw [he, o.le_iff_le]

end BooleanPower

theorem exists_componentEquiv [IsEmpty A] [IsEmpty B] (s : A≃B)
    (c : M.State ≃ (X→Bool))
    (e : ∀ x y, c (meet x y) = c x ⊓ c y) :
    ∃ W : M.Components s X, ∀ x : M.State, W.loop x = c x := by
  obtain ⟨L, n, k, ⟨z⟩⟩ := Components.exists_components M
  have : k = s := Subsingleton.elim ..; subst k
  let m : M.State ≃ (L→Bool) := Equiv.ofBijective z.loop ⟨
    fun _ _ w => z.coloring_ext (Subsingleton.elim ..) w,
    fun f => ⟨z.coloringEquiv _ ((fun s => (isEmptyElim s)), f), z.loop_at _ _⟩⟩
  let o : (L→Bool) ≃o (X→Bool) := {
    toEquiv := m.symm.trans c
    map_rel_iff' := by
      rintro x y
      obtain ⟨x, rfl⟩ := m.surjective x
      obtain ⟨y, rfl⟩ := m.surjective y
      simp only [Equiv.trans_apply, m.symm_apply_apply]
      have hm : m x ⊓ m y = m (meet x y) := (loop_meet z x y).symm
      rw [← inf_eq_left, ← inf_eq_left, hm, ← e, m.apply_eq_iff_eq, c.apply_eq_iff_eq]
  }

  obtain ⟨v, h⟩ := BooleanPower.orderIso_induced o
  refine ⟨rename z v, fun x => ?_⟩
  have u : o (m x) = c x := congrArg c (m.symm_apply_apply x)
  rw [← u]
  exact funext fun y => (h _ y).symm

end StateMeet

end

end OAI.Geometry.Skein.SignedMovie
