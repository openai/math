module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Parameters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Partial
public import Mathlib.CategoryTheory.Preadditive.Comma


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Raw P2 P4 SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} {i : ℝ}


/-- Binary splitting additivity. -/
structure Balances (i : ℝ) (g : Sheet C → ℝ) : Prop where
  nonneg D : 0 ≤ g D
  add {D E F} : Sheet.Split i D E F → g D = g E + g F

variable {g : Sheet C → ℝ}

lemma Balances.same (h : Balances i g) (hi : i ∈ C.model.axes) (D : Sheet C)
    {a b : Pole} (ha : 0 < a.width) (hb : 0 < b.width) (e : a.width = b.width) :
    g (D.update hi ha) = g (D.update hi hb) := by
  -- common complement as in Rect.Binary.iso_nonneg
  let d := a ⊔ b
  have ad : a ≤ d := le_sup_left
  have bd : b ≤ d := le_sup_right
  have w : a.width < d.width ∨ a = b := by
    rcases ad.eq_or_lt with h|h
    · right
      rcases bd.eq_or_lt with k|k
      · exact h.trans k.symm
      · exact False.elim ((Pole.strictMono_width k).ne (by rw [← h, e]))
    · exact Or.inl (Pole.strictMono_width h)
  rcases w with w|rfl
  swap; · rfl
  have l := sub_nonneg.mpr ad
  have r := sub_nonneg.mpr bd
  obtain ⟨p,k,m⟩ := Rect.fresh (add_nonneg l r) ha.le
  have t := (k.mono_left l (le_add_of_nonneg_right r)).tile_sub
  have u := (k.mono_left r (le_add_of_nonneg_left l)).tile_sub
  have s : Box.UnarySplit d (d - p) a :=
    ⟨t.sup_eq, by rw [t.inf_eq, map_sub, m]; exact sub_self _⟩
  have s' : Box.UnarySplit d (d - p) b :=
    ⟨u.sup_eq, by rw [u.inf_eq, map_sub, m, e]; exact sub_self _⟩
  have hd := ha.trans w
  have hp : (0 : ℝ) < mass (d - p) := by rw [map_sub, m]; exact sub_pos.mpr w
  exact add_left_cancel ((h.add (D.update_split s hi hd hp ha)).symm.trans
    (h.add (D.update_split s' hi hd hp hb)))

lemma Balances.slope (h : Balances i g) (hi : i ∈ C.model.axes) (D : Sheet C) :
    ∃ k, ∀ (a : Pole) (ha : 0 < a.width), g (D.update hi ha) = k * a.width := by
  choose a ha using Rect.exists_mass (P := Pole)
  let f (x : ℝ) := if hx : 0 < x then g (D.update hi (p := a x) (by simpa [← Pole.mass_eq_width, ha])) else 0
  have val (p : Pole) (hp : 0 < p.width) : f p.width = g (D.update hi hp) := by
    dsimp [f]; rw [dite_eq_left hp]
    exact h.same hi D _ _ (ha _)
  refine ⟨f 1, fun p hp => (val p hp).symm.trans (Rect.linear_nonneg f ?_ ?_ _ hp.le)⟩
  swap
  · intro x _
    unfold f
    split
    · exact h.nonneg _
    · simp
  intro x y hx hy
  rcases hx.eq_or_lt with rfl|hx
  · simp [f]
  rcases hy.eq_or_lt with rfl|hy
  · simp [f]
  obtain ⟨q,q0,w⟩ := Rect.fresh (le_refl (0 : Pole)) hx.le
  obtain ⟨r,off,v⟩ := Rect.fresh q0.right hy.le
  have s : Box.UnarySplit (q ⊔ r) q r := ⟨rfl, by rw [off, map_zero]⟩
  have w' : (q ⊔ r).width = x + y := s.mass_eq.trans (by rw [w,v])
  change q.width = x at w
  change r.width = y at v
  rw [← w', ← w, ← v, val _ (by rw [w']; positivity), val _ (by simpa [w]), val _ (by simpa [v])]
  exact h.add (D.update_split s hi _ _ _)

/-- Entropy/volume scaling from passive binary splittings. -/
theorem scale (h : ∀ i ∈ C.model.axes, Balances i g) (D : Sheet C) :
    g D = g (.base C) * D.volume := by
  let B := Sheet.base C
  suffices ∀ J : Finset ℝ, ↑J ⊆ C.model.axes → ∀ D : Sheet C,
      D.box.live ⊆ (J : Set ℝ) → g D = g B * D.volume by
    exact this D.box.finite_live.toFinset (by simpa using D.live) D (by simp)
  intro J
  induction J using Finset.induction with
  | empty =>
    intro _ E hE
    have : E = B := by
      ext i : 1
      exact of_not_not (fun h => Finset.notMem_empty i (hE h))
    simp [this, B]
  | @insert i J hii ih =>
    intro hJ E hE
    have hi := hJ (Finset.mem_insert_self i _)
    let F := E.update hi (B.pos i)
    have hF : F.box.live ⊆ (J : Set ℝ) := by
      intro j hj
      rcases eq_or_ne j i with rfl|ne
      · simp [F, B] at hj
      · have hj' : j ∈ E.box.live := by simpa [F, ne] using hj
        simpa [ne] using hE hj'
    have vf : E.volume = F.volume * (E.width i / C.R.b) := by
      rw [E.volume_eq _ hE, F.volume_eq _ hF, Finset.prod_insert hii, mul_comm]
      congr 1
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have : j ≠ i := ne_of_mem_of_not_mem hj hii
      simp [F,this]

    obtain ⟨k,hk⟩ := (h i hi).slope hi E
    have kF : g F = k * C.R.b := by
      have w : (B i).width = C.R.b := Sheet.base_width i
      exact (hk _ (B.pos i)).trans (by rw [w])
    rw [vf, ← mul_assoc,
      ← ih (fun j hj => hJ (Finset.mem_insert_of_mem hj)) F hF, kF,
      mul_assoc, mul_div_cancel₀ _ C.R.b_pos.ne']
    simpa [Sheet.width] using hk _ (E.pos i)

lemma exists_width (J : Finset ℝ) (hj : (J : Set ℝ) ⊆ C.model.axes)
    (w : ℝ → ℝ) (hw : ∀ i ∈ J, 0 < w i) :
    ∃ D : Sheet C, ∀ i ∈ J, D.width i = w i := by
  induction J using Finset.induction with
  | empty => exact ⟨Sheet.base C, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨D,hD⟩ := ih (fun _ e => hj (Finset.mem_insert_of_mem e))
      (fun _ e => hw _ (Finset.mem_insert_of_mem e))
    obtain ⟨p,hp⟩ := Rect.exists_mass (P := Pole) (w i)
    have hm := Finset.mem_insert_self i J
    refine ⟨D.update (hj hm) (p := p) ((hw i hm).trans_eq hp.symm), ?_⟩
    intro j hj'
    rcases Finset.mem_insert.mp hj' with rfl|e
    · rw [Sheet.update_width]; exact hp
    · simpa [ne_of_mem_of_not_mem e hi] using hD j e

/-! ### Stabilization -/

/-- In stable range for compact degree k. -/
structure Wide (C : Context) (J : Finset ℝ) (k : ℤ) : Prop where
  live : (J : Set ℝ) ⊆ C.model.axes
  lt : k < J.card

variable {k : ℤ} {J K : Finset ℝ}

lemma Wide.lower (h : Wide C J k) {j} (le : j ≤ k) : Wide C J j :=
  ⟨h.live, le.trans_lt h.lt⟩

lemma Room.wide (h : Room C J k) : Wide C J k :=
  ⟨h.live, by have := h.le; omega⟩

lemma wide_bulk (C : Context) (k : ℤ) : Wide C (bulk C k) k :=
  (room_bulk C k).wide

lemma Wide.union (h : Wide C J k) (l : (K : Set ℝ) ⊆ C.model.axes) :
    Wide C (J ∪ K) k :=
  ⟨by simpa using Set.union_subset h.live l,
    h.lt.trans_le (by exact_mod_cast Finset.card_le_card Finset.subset_union_left)⟩

/-- Stable lengths from omission and passive splitting. -/
theorem stabilize {A : Type*} [Category* A] [Abelian A] [PartialLength A]
    (X : Finset ℝ → Sheet C → A)
    (fin : ∀ {J}, Wide C J k → ∀ D, FinLen (X J D))
    (along : ∀ {J K}, Wide C J k → Wide C K k → J ⊆ K →
      ∀ D, Nonempty (X K D ≅ X J D))
    (split : ∀ {J i}, Wide C J k → i ∉ J → ∀ {D E F}, Sheet.Split i D E F →
      ∃ (f : X J E ⟶ X J D) (g : X J F ⟶ X J D), Rect.Duo f g)
    (j : Wide C J k) (D : Sheet C) :
    flen (X J D) = flen (X (bulk C k) (.base C)) * D.volume := by
  have move {K} (l : Wide C K k) (E : Sheet C) : flen (X J E) = flen (X K E) := by
    have u := j.union l.live
    rw [← flen_iso (along j u Finset.subset_union_left E).some,
      ← flen_iso (along l u Finset.subset_union_right E).some]
  rw [← move (wide_bulk ..)]
  refine scale (g := fun E => flen (X J E)) (fun i _ => ⟨fun _ => flen_nonneg _, ?_⟩) D
  obtain ⟨K,l,dis⟩ := fresh_room C {i} k
  intro G E F s
  rw [move l.wide, move l.wide, move l.wide,
    ← flen_biprod (fin l.wide E) (fin l.wide F)]
  obtain ⟨f,g,t⟩ := split l.wide (by simpa using dis) s
  have := Rect.duo_iff.mp t
  exact flen_iso (asIso (biprod.desc f g)).symm

/-! ### Comparisons -/

variable {A : Type*} [Category* A]

lemma arrow_duo [Preadditive A] {X Y Z : Arrow A} {f : X ⟶ Z} {g : Y ⟶ Z}
    (l : Rect.Duo f.left g.left) (r : Rect.Duo f.right g.right) : Rect.Duo f g :=
  ⟨Arrow.homMk _ _ (l.fst_natural r _ _ _ (Arrow.w f) (Arrow.w g)),
    Arrow.homMk _ _ (l.snd_natural r _ _ _ (Arrow.w f) (Arrow.w g)),
    Arrow.hom_ext _ _ l.ll r.ll,
    Arrow.hom_ext _ _ l.lr r.lr,
    Arrow.hom_ext _ _ l.rl r.rl,
    Arrow.hom_ext _ _ l.rr r.rr,
    Arrow.hom_ext _ _ l.sums.total r.sums.total⟩

variable [Abelian A]

lemma ker_additive : (ker (C := A)).Additive where
  map_add {X Y} f g := by
    have : Mono ((ker.ι A).app Y) := inferInstanceAs (Mono (kernel.ι Y.hom))
    rw [← cancel_mono ((ker.ι A).app Y), Preadditive.add_comp]
    rw [(ker.ι A).naturality, (ker.ι A).naturality, (ker.ι A).naturality]
    rw [Functor.map_add, Preadditive.comp_add]

lemma coker_additive : (coker (C := A)).Additive where
  map_add {X Y} f g := by
    have : Epi ((coker.π A).app X) := inferInstanceAs (Epi (cokernel.π X.hom))
    rw [← cancel_epi ((coker.π A).app X), Preadditive.comp_add]
    rw [← (coker.π A).naturality, ← (coker.π A).naturality, ← (coker.π A).naturality]
    rw [Functor.map_add, Preadditive.add_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
