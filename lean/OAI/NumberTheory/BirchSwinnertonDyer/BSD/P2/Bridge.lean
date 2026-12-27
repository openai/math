module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Split
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Binary utilities

Compatibility with unary rectangular diagrams; splitness of increases;
additive change of coefficient category.
-/

namespace BSD.P2.Box

variable {I P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}

variable {D E F : Box I r} {i : I} {p q z : P}

variable {C : Type*} [Category C] [Preadditive C]

section
variable {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}

lemma IsSum.duo (h : IsSum f g) : Rect.Duo f g := by
  obtain ⟨p,q,a,b,c,d,e⟩ := h
  exact ⟨p,q,a,b,c,d,e⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Duo.isSum (h : Rect.Duo f g) : IsSum f g := by
  obtain ⟨p,q,a,b,c,d,e⟩ := h
  exact ⟨p,q,a,b,c,d,e⟩

variable [HasBinaryBiproduct X Y]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.duo_biprod (X Y : C) [HasBinaryBiproduct X Y] :
    Rect.Duo (biprod.inl : X ⟶ X ⊞ Y) biprod.inr :=
  ⟨_, _, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, biprod.total⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.duo_iff : Rect.Duo f g ↔ IsIso (biprod.desc f g) := by
  constructor
  · intro h
    exact ⟨h.desc biprod.inl biprod.inr,
      biprod.hom_ext' _ _ (by simp) (by simp),
      h.desc_ext (by simp) (by simp)⟩
  · intro h
    refine (Rect.duo_biprod X Y).of_iso (𝟙 _) (𝟙 _) (inv (biprod.desc f g)) ?_ ?_ <;>
      rw [← cancel_mono (biprod.desc f g)] <;> simp

lemma isSum_iff : IsSum f g ↔ IsIso (biprod.desc f g) :=
  Iff.trans ⟨IsSum.duo,Rect.Duo.isSum⟩ Rect.duo_iff
end

variable (V : Box I r ⥤ C) [Binary V]

section
variable {C' : Type*} [Category C'] [Preadditive C'] (G : C ⥤ C') [G.Additive]

instance : Binary (V ⋙ G) where
  vanishes D i h := G.map_isZero (Binary.vanishes D i h)
  split h := ((Binary.split (V := V) h).duo.map G).isSum

lemma Split.map_proj (h : Split i D E F) : G.map (h.proj V) = h.proj (V ⋙ G) := by
  refine h.ext (V ⋙ G) ?_ ?_
  · erw [h.left_proj (V ⋙ G)]
    change G.map (inc V h.left) ≫ _ = _
    rw [← G.map_comp, h.left_proj V, G.map_id]
    rfl
  · erw [h.right_proj (V ⋙ G)]
    change G.map (inc V h.right) ≫ _ = _
    rw [← G.map_comp, h.right_proj V, G.map_zero]

lemma Valid.map_eval {u : Route I P} (h : u.Valid D E) :
    G.map (h.eval V) = h.eval (V ⋙ G) := by
  induction u using route_induction generalizing D with
  | empty => rw [eval_base, eval_base]; rfl
  | cons i s u ih =>
      rw [eval_cons, eval_cons, G.map_comp, G.map_comp, Split.map_proj, ih]
      rfl

end

instance [Rect.Flexible P] : Fresh P where
  get {_} hf {_} ha := by
    obtain ⟨h, _, hm, hi⟩ := Rect.Flexible.fresh _ hf _ ha
    exact ⟨h,hi,hm⟩

variable [IsOrderedAddMonoid P]

lemma UnarySplit.mass_eq (h : UnarySplit p q z) :
    (mass p : ℝ) = mass q + mass z := by
  have e := congrArg (fun x => (mass x : ℝ)) (inf_add_sup q z)
  rwa [map_add, map_add, h.zero, zero_add, h.sup_eq] at e

variable [Fresh P]

lemma complement (h : p ≤ q) (hp : (0 : ℝ) ≤ mass p) : ∃ z, UnarySplit q p z := by
  obtain ⟨c, hc, hm⟩ := Fresh.get (sub_nonneg.mpr h) hp
  have e := sub_inf (q-p) c q
  rw [hc, sub_zero, sub_sub_cancel] at e
  exact ⟨q-c, Geometry.split e.symm (by rw [map_sub, hm, add_sub_cancel])⟩

/-- Unary diagram with spectators fixed at D. -/
@[instance_reducible]
def axis (V : Box I r ⥤ C) (D : Box I r) (i : I) : P ⥤ C :=
  (show Monotone (D.update i) from fun _ _ h => update_le_update_iff.mpr h).functor ⋙ V

lemma binary_axis (D : Box I r) (i : I) : Rect.Binary (0 : ℝ) (axis V D i) := by
  have z (p : P) (hp : mass p ≤ (0 : ℝ)) : IsZero (V.obj (D.update i p)) :=
    Binary.vanishes _ i (by simpa)
  constructor
  · exact fun p hp => z p (by simpa using hp)
  · intro _ b c d t hm
    have hu : UnarySplit d b c := ⟨t.sup_eq, by simpa [t.inf_eq] using hm⟩
    exact (Binary.split (V:=V) (hu.update D i)).duo
  · intro a b h hm
    rw [add_zero, add_zero] at hm
    change IsIso (inc V (update_le_update_iff (D:=D) (i:=i) |>.mpr h))
    rcases le_total (mass a) (0 : ℝ) with ha|ha
    · exact (z _ ha).isIso (z _ (posPart_eq_zero.mp (hm.symm.trans (posPart_eq_zero.mpr ha)))) _
    obtain ⟨c, hc⟩ := complement h ha
    have mc : mass c = (0 : ℝ) := by
      rw [posPart_of_nonneg ha, posPart_of_nonneg (ha.trans (OrderHomClass.monotone mass h)), hc.mass_eq] at hm
      simpa using hm.symm
    exact (Binary.split (V:=V) (hc.update D i)).duo.isIso (z _ mc.le)

omit [IsOrderedAddMonoid P] [Fresh P] in
lemma Valid.eval_eq_inc {u : Route I P} (h : u.Valid D E) (e : D ≤ E)
    (hh : ∀ i s, s ∈ u i → D i ≤ s.left) : h.eval V = inc V e := by
  induction u using route_induction with
  | empty => exact h.eval_base V
  | cons i s u ih =>
      have el := le_update_self.mpr (hh i s (by simp))
      rw [eval_cons, ← inc_trans_assoc V el (s.split.update D i).left,
        (s.split.update D i).left_proj_assoc V, inc_eval]
      exact ih _ (fun j s hs => hh _ _ (by simp [hs]))

/-- Data of a return path for a positive-width increase. -/
structure Return (D E : Box I r) where
  route : Route I P
  valid : route.Valid E D
  size (i : I) : (route i).length ≤ 1
  same (i : I) : D i = E i → route i = []
  node (i : I) (s) : s ∈ route i → s.top = E i ∧ s.left = D i

open scoped Classical

lemma hasReturn (e : D ≤ E) (hD : ∀ i, (0 : ℝ) ≤ mass (D i)) : Nonempty (Return D E) := by
  choose z hz using fun i => complement (e i) (hD i)
  let u (i) : List (Node P) := if D i = E i then [] else [⟨_, _, _, hz i⟩]
  have hu i : D i = E i → u i = [] := fun h => _root_.ite_eq_left h
  refine ⟨⟨⟨u,(D.finite.union E.finite).subset ?_⟩, ?_, ?_, hu, ?_⟩⟩
  · intro i hi
    by_cases hd : D i = r
    · exact Or.inr (fun he => hi (hu i (hd.trans he.symm)))
    · exact Or.inl hd
  · intro i
    change Through (u i) _ _
    by_cases hi : D i = E i
    · rw [hu i hi, hi]; exact le_rfl
    · simp [u,hi]
  · intro i; change (u i).length ≤ 1
    unfold u; split <;> simp
  · intro i s; change s ∈ u i → _
    unfold u; split <;> simp
    rintro rfl; exact ⟨rfl,rfl⟩

omit [IsOrderedAddMonoid P] [Fresh P] in
lemma Return.live_subset (ret : Return D E) : ret.route.live ⊆ D.live ∪ E.live := by
  intro i hi
  by_cases hd : D i = r
  · exact Or.inr (fun he => hi (ret.same i (hd.trans he.symm)))
  · exact Or.inl hd

omit [IsOrderedAddMonoid P] [Fresh P] in
lemma Return.retract (ret : Return D E) (e : D ≤ E) :
    inc V e ≫ ret.valid.eval V = 𝟙 _ := by
  rw [Valid.inc_eval, Valid.eval_eq_inc V _ le_rfl (fun i s hs => (ret.node i s hs).2.ge), inc_id]

/-- Chosen retraction by return when available. -/
def back (e : D ≤ E) : V.obj E ⟶ V.obj D :=
  if h : (∀ i, (0 : ℝ) ≤ mass (D i)) then (hasReturn e h).some.valid.eval V else 0

lemma inc_back (e : D ≤ E) : inc V e ≫ back V e = 𝟙 _ := by
  unfold back
  split
  · exact Return.retract ..
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (Binary.vanishes _ i (le_of_not_ge hi)).eq_of_src ..

lemma splitMono_inc (e : D ≤ E) : IsSplitMono (inc V e) := .mk' ⟨_, inc_back V e⟩

omit [IsOrderedAddMonoid P] [Fresh P] in
lemma Index.pos [Positive r] (k : D.Index) (i) : (0 : ℝ) < mass (D i) :=
  lt_of_not_ge (mt (count_zero (r:=r) _).mpr (Nat.ne_zero_of_lt (k i).isLt))

lemma back_eval [Positive r] (e : D ≤ E) (k : D.Index) :
    ∃ ret : Return D E, back V e = ret.valid.eval V := by
  have h := fun i => (k.pos i).le
  exact ⟨_, _root_.dite_eq_left h⟩

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
