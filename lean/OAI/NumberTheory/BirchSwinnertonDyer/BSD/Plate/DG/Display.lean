module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.TruncH

/-!
# Decomposing a complex by a family of maps

A "display" of A is an identification with a product of complexes,
up to global shift, via indicated projections. We use the actual
product on underlying additive groups, not a graded product (so for
infinite families a display imposes joint finite degree support on
each tuple).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

open Function

variable {I : Type} {A A' : DG} {B B' : I → DG} {k k' n m : ℤ}

/-- The indicated projections give a product decomposition (up to shift). -/
def Display (u : ∀ i, A.Hom (B i) k) : Prop :=
  Bijective (fun a i => u i a)

namespace Display

variable {u : ∀ i, A.Hom (B i) k} {x y : A}

theorem ext (h : Display u) (e : ∀ i, u i x = u i y) : x = y :=
  h.1 (funext e)

theorem eq_zero (h : Display u) (e : ∀ i, u i x = 0) : x = 0 :=
  h.ext (fun i => (e i).trans (map_zero _).symm)

theorem lift (h : Display u) (b : ∀ i, B i) : ∃ a, ∀ i, u i a = b i := by
  obtain ⟨a, e⟩ := h.2 b
  exact ⟨a, congrFun e⟩

theorem mk (inj : ∀ x, (∀ i, u i x = 0) → x = 0)
    (surj : ∀ b : ∀ i, B i, ∃ a, ∀ i, u i a = b i) : Display u :=
  ⟨fun _ _ h => sub_eq_zero.mp (inj _ (fun i => by rw [map_sub, sub_eq_zero]; exact congrFun h i)),
    fun b => (surj b).imp fun _ => funext⟩

theorem deg (h : Display u) (e : ∀ i, (B i).Deg (n+k) (u i x)) : A.Deg n x :=
  h.ext fun i => by rw [Hom.map_part, (e i).eq]

theorem cycle (h : Display u) (e : ∀ i, (B i).Cycle (u i x)) : A.Cycle x :=
  h.eq_zero fun i => by rw [Hom.map_d, (e i).eq, tw_zero]

theorem boundary (h : Display u) (e : ∀ i, (B i).Boundary (u i x)) : A.Boundary x := by
  obtain ⟨y, hy⟩ := h.lift (fun i => (e i).choose)
  exact ⟨tw k y, h.ext fun i => by
    rw [map_tw, map_tw, Hom.map_d, hy, tw_tw]
    exact (e i).choose_spec⟩

theorem H (h : Display u) : Display (fun i => (u i).H) := by
  apply mk
  · intro x e
    obtain ⟨a, ca, rfl⟩ := A.exists_cl x
    rw [cl_eq_zero]
    exact h.boundary (fun i => by simpa using e i)
  · intro b
    choose y cy ey using fun i => (B i).exists_cl (b i)
    obtain ⟨x, ex⟩ := h.lift y
    exact ⟨A.cl x (h.cycle (fun i => by rw [ex]; exact cy i)), fun i => by
      rw [Hom.H_cl, ← ey i]; exact cl_congr (ex i)⟩

theorem single (h : Display u) (e : ∀ i, (B i).Single m) (nm : n+k = m) : A.Single n :=
  fun _ => h.deg (fun i => (e i _).cast nm.symm)

theorem restrict (h : Display u) (s : A.Sub) (t : ∀ i, (B i).Sub)
    (e : ∀ i x, x ∈ s → u i x ∈ t i)
    (reflect : ∀ x, (∀ i, u i x ∈ t i) → x ∈ s) :
    Display (fun i => (u i).restrict s (t i) (e i)) := by
  apply mk
  · exact fun x hx => Sub.dg_ext (h.eq_zero (fun i => congrArg (t i).ι (hx i)))
  · intro b
    obtain ⟨a, ha⟩ := h.lift (fun i => (b i : B i))
    exact ⟨⟨a, reflect a (fun i => by rw [ha]; exact (b i).prop)⟩,
      fun i => Sub.dg_ext (ha i)⟩

theorem tail (h : Display u) (e : n+k = m) :
    Display (fun i => (u i).tailMap n m e.ge) := by
  unfold Hom.tailMap
  apply h.restrict
  intro x hx j hj
  exact h.eq_zero (fun i => by rw [Hom.map_part]; exact hx i _ (by omega))

theorem tau (h : Display u) (e : n+k = m) :
    Display (fun i => (u i).tauMap n m e.le) := by
  unfold Hom.tauMap
  apply h.restrict
  intro x hx j hj
  exact ⟨h.eq_zero (fun i => by rw [Hom.map_part]; exact (hx i _ (by omega)).1),
    h.eq_zero (fun i => by
      rw [Hom.map_part, Hom.map_d, map_tw, (hx i _ (by omega)).2, tw_zero])⟩

theorem post (h : Display u)
    {v : ∀ i, A.Hom (B' i) k'} (g : ∀ i, B i → B' i)
    (bij : ∀ i, Bijective (g i)) (e : ∀ i x, g i (u i x) = v i x) :
    Display v := by
  constructor
  · intro a b hab
    exact h.ext (fun i => (bij i).1 (by rw [e, e]; exact congrFun hab i))
  · intro b
    choose y ey using fun i => (bij i).2 (b i)
    obtain ⟨a, ea⟩ := h.lift y
    exact ⟨a, funext fun i => (e _ _).symm.trans (by rw [ea, ey])⟩

theorem pre_iff (h : Display u) {v : ∀ i, A'.Hom (B i) k'}
    (f : A' → A) (e : ∀ i x, u i (f x) = v i x) :
    Display v ↔ Bijective f := by
  unfold Display
  rw [← h.of_comp_iff' f]
  have q : (fun a i => u i a) ∘ f = fun a i => v i a :=
    funext fun _ => funext fun _ => e _ _
  rw [q]

theorem change (h : Display u) {v : ∀ i, A'.Hom (B' i) k'}
    (f : A → A') (g : ∀ i, B i → B' i)
    (bf : Bijective f) (bg : ∀ i, Bijective (g i))
    (e : ∀ i x, g i (u i x) = v i (f x)) : Display v := by
  let b := Equiv.piCongrRight (fun i => Equiv.ofBijective (g i) (bg i))
  unfold Display
  rw [← bf.of_comp_iff]
  have q : b ∘ (fun x i => u i x) = (fun y i => v i y) ∘ f :=
    funext fun _ => funext fun _ => e _ _
  rw [← q]
  exact b.bijective.comp h

theorem refine {J : I → Type} {C : Sigma J → DG} {w : ∀ s, A.Hom (C s) k'}
    (u : ∀ i, A.Hom (B i) k)
    (g : ∀ i j, (B i).Hom (C ⟨i, j⟩) m) (h : ∀ i, Display (g i))
    (e : ∀ i j x, g i j (u i x) = w ⟨i, j⟩ x) :
    Display w ↔ Display u := by
  constructor
  · intro d
    apply mk
    · intro x hx
      apply d.eq_zero
      rintro ⟨i, j⟩; rw [← e, hx, map_zero]
    · intro b
      obtain ⟨a, ha⟩ := d.lift (fun s => g s.1 s.2 (b s.1))
      exact ⟨a, fun i => (h i).ext (fun j => (e i j a).trans (ha ⟨i, j⟩))⟩
  · intro d
    apply mk
    · exact fun x hx => d.eq_zero (fun i => (h i).eq_zero
        (fun j => (e i j x).trans (hx ⟨i, j⟩)))
    · intro c
      choose b hb using fun i => (h i).lift (fun j => c ⟨i, j⟩)
      obtain ⟨a, ha⟩ := d.lift b
      refine ⟨a, ?_⟩
      rintro ⟨i, j⟩; rw [← e, ha, hb]

theorem of_empty [IsEmpty I] (h : ∀ x : A, x = 0) : Display u :=
  mk (fun x _ => h x) (fun _ => ⟨0, fun i => isEmptyElim i⟩)

theorem of_subsingleton [Subsingleton I] (i : I) (h : Bijective (u i)) : Display u := by
  constructor
  · exact fun _ _ e => h.1 (congrFun e i)
  · intro b
    obtain ⟨x, hx⟩ := h.2 (b i)
    exact ⟨x, funext fun j => Subsingleton.elim i j ▸ hx⟩

private theorem sum_axis [Fintype I] (a : I → A) (za : ∀ i j, j ≠ i → u j (a i) = 0) (i : I) :
    u i (∑ j, a j) = u i (a i) := by
  rw [map_sum]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => za j i (Ne.symm h))

theorem mk_single [Finite I] (inj : ∀ x, (∀ i, u i x = 0) → x = 0)
    (single : ∀ i (b : B i), ∃ a, u i a = b ∧ ∀ j, j ≠ i → u j a = 0) :
    Display u := by
  let := Fintype.ofFinite I
  refine mk inj (fun b => ?_)
  choose a ha za using fun i => single i (b i)
  exact ⟨∑ i, a i, fun i => by
    rw [sum_axis a za, ha]⟩

theorem lift_single (h : Display u) (i : I) (b : B i) :
    ∃ a, u i a = b ∧ ∀ j, j ≠ i → u j a = 0 := by
  classical
  obtain ⟨a, ha⟩ := h.lift (Pi.single i b)
  exact ⟨a, by simp [ha], fun j hj => by simp [ha, hj]⟩

theorem mem_of_single [Finite I] (h : Display u) (s : AddSubgroup A) (x : A)
    (hs : ∀ i, ∃ a ∈ s, u i a = u i x ∧ ∀ j, j ≠ i → u j a = 0) : x ∈ s := by
  let := Fintype.ofFinite I
  choose a ma ea za using hs
  have : ∑ i, a i = x := h.ext (fun i => by
    rw [sum_axis a za, ea])
  rw [← this]
  exact Finset.sum_induction _ (· ∈ s) (fun _ _ => s.add_mem) s.zero_mem (fun i _ => ma i)

theorem of_split [Fintype I] (v : ∀ i, B i → A) (z : ∀ i, v i 0 = 0)
    (diag : ∀ i x, u i (v i x) = x)
    (off : ∀ i j, i ≠ j → ∀ x, u i (v j x) = 0)
    (total : ∀ x, ∑ i, v i (u i x) = x) :
    Display u := by
  refine mk_single (fun x hx => ?_) (fun i b => ⟨v i b, diag i b, fun _ h => off _ _ h _⟩)
  rw [← total x]
  simp [hx, z]

theorem lift_deg (h : Display u) (b : ∀ i, B i) (hb : ∀ i, (B i).Deg (n+k) (b i)) :
    ∃ a, A.Deg n a ∧ ∀ i, u i a = b i := by
  obtain ⟨a, ha⟩ := h.lift b
  exact ⟨a, h.deg (fun i => by rw [ha]; exact hb i), ha⟩

end Display

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
