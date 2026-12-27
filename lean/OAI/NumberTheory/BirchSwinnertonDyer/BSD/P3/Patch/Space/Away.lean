module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Subspace

/-!
# Inverting a shift

`X.away a` is `X` with shift `a` inverted. We construct this as germs of
sequences satisfying `x(n+1) = shift a (x(n))`, then work through a fractions API.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {d : T}

@[expose] public section
/-- Localization property of a map. -/
structure IsAway (a : Cut T) (f : Map X Y) : Prop where
  degree : f.Degree 0
  unit : Bijective (Y.shift a)
  clear (y : Y) : ∃ (n : ℕ) (x : X), Y.shift (n • a) y = f x
  torsion {x : X} : f x = 0 → ∃ n : ℕ, X.shift (n • a) x = 0
end

namespace AwayImpl

def seqs (X : Space C T) (a : Cut T) : Space C T where
  carrier := ℕ → X
  shift' b :=
    { toFun := fun x n => X.shift b (x n)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add .. }
  peek h t :=
    { toFun := fun x n => X.peek h (t + (n • a : Cut T)) (x n)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add .. }
  shift_zero' x := funext fun n => X.shift_zero_apply (x n)
  shift_add' b c x := funext fun n => X.shift_add_apply b c (x n)
  shift_peek' b _ _ h t x := funext fun n => (X.shift_peek b h _ (x n)).trans (by
    rw [add_right_comm]; rfl)

variable (X) (a : Cut T)

def coherent : Subspace (seqs X a) where
  group :=
    { carrier := {x | ∃ N, ∀ n ≥ N, X.shift a (x n) = x (n + 1)}
      zero_mem' := ⟨0, fun _ _ => map_zero _⟩
      add_mem' := by
        rintro x y ⟨i, hi⟩ ⟨j, hj⟩
        refine ⟨max i j, fun n hn => ?_⟩
        exact (map_add (X.shift a) (x n) (y n)).trans
          (congrArg₂ (· + ·) (hi n ((le_max_left ..).trans hn))
            (hj n ((le_max_right ..).trans hn)))
      neg_mem' := by
        rintro x ⟨i, hi⟩
        exact ⟨i, fun n hn => (map_neg (X.shift a) (x n)).trans (congrArg Neg.neg (hi n hn))⟩ }
  shift_mem b x hx := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, fun n hn => (X.shift_comm a b (x n)).trans (congrArg (X.shift b) (hi n hn))⟩
  peek_mem h t x hx := by
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, fun n hn => ?_⟩
    change X.shift a (X.peek h (t + (n • a : Cut T)) (x n)) =
      X.peek h (t + ((n + 1) • a : Cut T)) (x (n + 1))
    rw [shift_peek, hi n hn, succ_nsmul, Nonneg.coe_add, add_assoc]

def small : Subspace (coherent X a).sub where
  group :=
    { carrier := {x | ∃ N, ∀ n ≥ N, x.val n = 0}
      zero_mem' := ⟨0, fun _ _ => rfl⟩
      add_mem' := by
        rintro x y ⟨i, hi⟩ ⟨j, hj⟩
        refine ⟨max i j, fun n hn => ?_⟩
        change x.val n + y.val n = 0
        rw [hi n ((le_max_left ..).trans hn), hj n ((le_max_right ..).trans hn), add_zero]
      neg_mem' := by
        rintro x ⟨i, hi⟩
        refine ⟨i, fun n hn => ?_⟩
        change -x.val n = 0
        rw [hi n hn, neg_zero] }
  shift_mem b x hx := by
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, fun n hn => ?_⟩
    change X.shift b (x.val n) = 0
    rw [hi n hn, map_zero]
  peek_mem h t x hx := by
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, fun n hn => ?_⟩
    change X.peek h _ (x.val n) = 0
    rw [hi n hn, map_zero]

def stage : Map X (coherent X a).sub :=
  Map.of
    { toFun := fun x => ⟨fun n => X.shift (n • a) x, 0, fun n _ => by
        dsimp only
        rw [succ_nsmul', shift_add_apply]⟩
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add ..) }
    (fun b x => Subtype.ext (funext fun n => X.shift_comm (n • a) b x))

theorem degree_stage : (stage X a).Degree 0 :=
  (Map.degree_zero_iff _).mpr fun _ _ h t x =>
    Subtype.ext (funext fun n => X.shift_peek (n • a) h t x)

theorem proj_eq (x y : (coherent X a).sub) (N) (h : ∀ n ≥ N, x.val n = y.val n) :
    (small X a).proj x = (small X a).proj y := by
  rw [← sub_eq_zero, ← map_sub, Subspace.proj_eq_zero]
  exact ⟨N, fun n hn => sub_eq_zero.mpr (h n hn)⟩

theorem injective : Injective ((small X a).quotient.shift a) := by
  intro u v huv
  rw [← sub_eq_zero, ← map_sub] at huv
  apply sub_eq_zero.mp
  obtain ⟨x, hx⟩ := (small X a).surjective_proj (u - v)
  rw [← hx, ← Map.map_shift, Subspace.proj_eq_zero] at huv
  rw [← hx, Subspace.proj_eq_zero]
  obtain ⟨i, hi⟩ := huv
  obtain ⟨j, hj⟩ := x.prop
  refine ⟨max i j + 1, ?_⟩
  rintro (_ | n) hn
  · omega
  · exact (hj n (by omega)).symm.trans (hi n (by omega))

theorem surjective : Surjective ((small X a).quotient.shift a) := by
  intro u
  obtain ⟨x, rfl⟩ := (small X a).surjective_proj u
  obtain ⟨i, hi⟩ := x.prop
  let y : (coherent X a).sub := ⟨fun n => x.val (n - 1), i + 1, by
    rintro (_ | n) hn
    · omega
    · exact hi n (by omega)⟩
  refine ⟨(small X a).proj y, ?_⟩
  rw [← Map.map_shift]
  apply proj_eq X a _ _ (i + 1)
  rintro (_ | n) hn
  · omega
  · exact hi n (by omega)

theorem isAway : IsAway a ((small X a).proj.comp (stage X a)) where
  degree := (small X a).degree_proj.comp_zero (degree_stage X a)
  unit := ⟨injective X a, surjective X a⟩
  clear u := by
    obtain ⟨x, rfl⟩ := (small X a).surjective_proj u
    obtain ⟨i, hi⟩ := x.prop
    refine ⟨i, x.val i, ?_⟩
    rw [← Map.map_shift, Map.comp_apply]
    apply proj_eq X a _ _ i
    intro n hn
    change X.shift (i • a) (x.val n) = X.shift (n • a) (x.val i)
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [← hi n hn, shift_comm, ih, succ_nsmul', shift_add_apply]
  torsion {x} hx := by
    rw [Map.comp_apply, Subspace.proj_eq_zero] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, hi i le_rfl⟩

end AwayImpl

@[expose] public section

theorem exists_away (X : Space.{u} C T) (a : Cut T) :
    ∃ Y : Space.{u} C T, ∃ f : Map X Y, IsAway a f :=
  ⟨_, _, AwayImpl.isAway X a⟩

variable {a : Cut T}

namespace IsAway

variable {f : Map X Y}

theorem unit_pow (h : IsAway a f) (n : ℕ) : Bijective (Y.shift (n • a)) :=
  bijective_shift_nsmul h.unit n

theorem eq_zero (h : IsAway a f) (x) :
    f x = 0 ↔ ∃ n : ℕ, X.shift (n • a) x = 0 := by
  refine ⟨h.torsion, ?_⟩
  rintro ⟨n, hn⟩
  apply (h.unit_pow n).1
  rw [← f.map_shift, hn, map_zero, map_zero]

theorem injective (h : IsAway a f) (hi : Injective (X.shift a)) : Injective f := by
  intro x y he
  rw [← sub_eq_zero, ← map_sub] at he
  obtain ⟨n, hn⟩ := h.torsion he
  rw [map_sub, sub_eq_zero] at hn
  exact (injective_shift_nsmul hi n) hn

theorem surjective (h : IsAway a f) (hs : Surjective (X.shift a)) : Surjective f := by
  intro y
  obtain ⟨n, x, hx⟩ := h.clear y
  obtain ⟨x, rfl⟩ := surjective_shift_nsmul hs n x
  exact ⟨x, (h.unit_pow n).1 (by rw [hx, f.map_shift])⟩

theorem clear_two (h : IsAway a f) (y z) :
    ∃ (n : ℕ) (v w : X), Y.shift (n • a) y = f v ∧ Y.shift (n • a) z = f w := by
  obtain ⟨n, v, hv⟩ := h.clear y
  obtain ⟨m, w, hw⟩ := h.clear z
  refine ⟨m + n, X.shift (m • a) v, X.shift (n • a) w, ?_, ?_⟩
  · rw [add_nsmul, shift_add_apply, hv, f.map_shift]
  · rw [add_comm, add_nsmul, shift_add_apply, hw, f.map_shift]

theorem hom_ext (h : IsAway a f) {g₁ g₂ : Map Y Z} (hi : Injective (Z.shift a))
    (he : ∀ x, g₁ (f x) = g₂ (f x)) : g₁ = g₂ := by
  ext y
  obtain ⟨n, x, hx⟩ := h.clear y
  apply injective_shift_nsmul hi n
  rw [← g₁.map_shift, ← g₂.map_shift, hx, he]

theorem congr (h : IsAway a f) (hi : Injective (Z.shift a))
    (g : Map X Z) {x y} (he : f x = f y) : g x = g y := by
  rw [← sub_eq_zero, ← map_sub] at he
  obtain ⟨n, hn⟩ := h.torsion he
  rw [map_sub, sub_eq_zero] at hn
  apply injective_shift_nsmul hi n
  rw [← g.map_shift, ← g.map_shift, hn]

theorem exists_desc (h : IsAway a f) (g : Map X Z) (hb : Bijective (Z.shift a)) :
    ∃ k : Map Y Z, ∀ x, k (f x) = g x := by
  have hex (y : Y) : ∃ z : Z, ∀ (n : ℕ) (x : X),
      Y.shift (n • a) y = f x → Z.shift (n • a) z = g x := by
    obtain ⟨m, u, hu⟩ := h.clear y
    obtain ⟨z, hz⟩ := surjective_shift_nsmul hb.2 m (g u)
    refine ⟨z, fun n x hx => ?_⟩
    apply injective_shift_nsmul hb.1 m
    rw [shift_comm, hz, ← g.map_shift, ← g.map_shift]
    apply h.congr hb.1
    rw [f.map_shift, f.map_shift, ← hu, ← hx, shift_comm]
  choose k hk using hex
  have h0 x : k (f x) = g x := by
    simpa using hk (f x) 0 x (by simp)
  have hadd y z : k (y + z) = k y + k z := by
    obtain ⟨n, v, w, hv, hw⟩ := h.clear_two y z
    apply injective_shift_nsmul hb.1 n
    rw [map_add, hk y n v hv, hk z n w hw, ← map_add]
    exact hk _ _ _ (by rw [map_add, hv, hw, map_add])
  have hshift b y : k (Y.shift b y) = Z.shift b (k y) := by
    obtain ⟨n, v, hv⟩ := h.clear y
    apply injective_shift_nsmul hb.1 n
    rw [Z.shift_comm _ b, hk y n v hv, ← g.map_shift]
    exact hk _ _ _ (by rw [shift_comm, hv, f.map_shift])
  have hz : k 0 = 0 := by simpa using h0 0
  exact ⟨Map.of ⟨⟨k, hz⟩, hadd⟩ hshift, h0⟩

/-- Extend a map to localization. -/
def desc (h : IsAway a f) (g : Map X Z) (hb : Bijective (Z.shift a)) : Map Y Z :=
  (h.exists_desc g hb).choose

@[simp] theorem desc_apply (h : IsAway a f) (g : Map X Z) (hb : Bijective (Z.shift a)) (x) :
    h.desc g hb (f x) = g x :=
  (h.exists_desc g hb).choose_spec x

theorem degree_of_comp (h : IsAway a f) {g : Map Y Z} (hi : Injective (Z.shift a))
    (hd : (g.comp f).Degree d) : g.Degree d := by
  intro i j hle t y
  obtain ⟨n, x, hx⟩ := h.clear y
  apply injective_shift_nsmul hi n
  rw [← g.map_shift, shift_peek, shift_peek, ← g.map_shift, hx, ← h.degree.peek,
    ← Map.comp_apply, hd, Map.comp_apply, add_right_comm]

theorem degree_desc (h : IsAway a f) {g : Map X Z} (hd : g.Degree d)
    (hb : Bijective (Z.shift a)) : (h.desc g hb).Degree d := by
  apply h.degree_of_comp hb.1
  rwa [show (h.desc g hb).comp f = g from Map.ext (h.desc_apply g hb)]

theorem bijective_of_comp (h : IsAway a f) {g : Map Y Z} (hg : IsAway a (g.comp f)) :
    Bijective g := by
  constructor
  · intro u v he
    obtain ⟨n, x, hx⟩ := h.clear (u - v)
    have h0 : g.comp f x = 0 := by rw [Map.comp_apply, ← hx, g.map_shift, map_sub, he,
      sub_self, map_zero]
    have hfx : f x = 0 := (h.eq_zero _).mpr (hg.torsion h0)
    exact sub_eq_zero.mp ((h.unit_pow n).1 (by rw [hx, hfx, map_zero]))
  · intro z
    obtain ⟨n, x, hx⟩ := hg.clear z
    obtain ⟨y, hy⟩ := (h.unit_pow n).2 (f x)
    exact ⟨y, (hg.unit_pow n).1 (by rw [← g.map_shift, hy, hx, Map.comp_apply])⟩

theorem bijective_desc (h : IsAway a f) {g : Map X Z} (hg : IsAway a g) :
    Bijective (h.desc g hg.unit) := by
  apply h.bijective_of_comp
  rwa [show (h.desc g hg.unit).comp f = g from Map.ext (h.desc_apply g hg.unit)]

end IsAway

/-- Localization at a shift. -/
def away (X : Space C T) (a : Cut T) : Space C T := (exists_away X a).choose

/-- Map to localization. -/
def toAway (X : Space C T) (a : Cut T) : Map X (X.away a) :=
  (exists_away X a).choose_spec.choose

theorem isAway (X : Space C T) (a : Cut T) : IsAway a (X.toAway a) :=
  (exists_away X a).choose_spec.choose_spec

namespace Map

/-- Localized map. -/
def away (f : Map X Y) (a : Cut T) : Map (X.away a) (Y.away a) :=
  (X.isAway a).desc ((Y.toAway a).comp f) (Y.isAway a).unit

@[simp] theorem away_toAway (f : Map X Y) (a) (x) :
    f.away a (X.toAway a x) = Y.toAway a (f x) := by simp [away]

theorem Degree.away {f : Map X Y} (h : f.Degree d) (a : Cut T) : (f.away a).Degree d :=
  (X.isAway a).degree_desc ((Y.isAway a).degree.zero_comp h) _

theorem away_comp (g : Map Y Z) (f : Map X Y) (a) :
    (g.comp f).away a = (g.away a).comp (f.away a) := by
  apply (X.isAway a).hom_ext (Z.isAway a).unit.1
  intro x
  simp

@[simp] theorem away_id (X : Space C T) (a) : (Map.id X).away a = Map.id _ := by
  apply (X.isAway a).hom_ext (X.isAway a).unit.1
  intro x
  simp

@[simp] theorem away_zero (a) : (0 : Map X Y).away a = 0 := by
  apply (X.isAway a).hom_ext (Y.isAway a).unit.1
  intro x
  simp

theorem away_add (f g : Map X Y) (a) : (f + g).away a = f.away a + g.away a := by
  apply (X.isAway a).hom_ext (Y.isAway a).unit.1
  intro x
  simp

@[simp] theorem away_shift (X : Space C T) (b a) :
    (X.shift b).away a = (X.away a).shift b := by
  apply (X.isAway a).hom_ext (X.isAway a).unit.1
  intro x
  rw [away_toAway, map_shift]

theorem injective_away_iff (f : Map X Y) (a) :
    Injective (f.away a) ↔ ∀ x : X, f x = 0 → ∃ n : ℕ, X.shift (n • a) x = 0 := by
  constructor
  · intro h x hx
    apply (X.isAway a).torsion
    apply h
    rw [away_toAway, hx, map_zero, map_zero]
  · intro h u v he
    obtain ⟨n, x, hx⟩ := (X.isAway a).clear (u - v)
    have hf : Y.toAway a (f x) = 0 := by
      rw [← away_toAway, ← hx, map_shift, map_sub, he, sub_self, map_zero]
    obtain ⟨m, hm⟩ := (Y.isAway a).torsion hf
    have h0 : X.toAway a (X.shift (m • a) x) = 0 :=
      ((X.isAway a).eq_zero _).mpr (h _ (by rw [map_shift, hm]))
    apply sub_eq_zero.mp
    apply ((X.isAway a).unit_pow n).1
    apply ((X.isAway a).unit_pow m).1
    rw [hx, map_zero, map_zero, ← map_shift, h0]

theorem injective_away {f : Map X Y} (hi : Injective f) (a) : Injective (f.away a) :=
  (injective_away_iff ..).mpr fun _ hx =>
    ⟨0, by rw [hi (hx.trans (map_zero f).symm), map_zero]⟩

theorem surjective_away_iff (f : Map X Y) (a) :
    Surjective (f.away a) ↔ ∀ y : Y, ∃ (n : ℕ) (x : X), f x = Y.shift (n • a) y := by
  constructor
  · intro h y
    obtain ⟨u, hu⟩ := h (Y.toAway a y)
    obtain ⟨n, x, hx⟩ := (X.isAway a).clear u
    have he : Y.toAway a (f x - Y.shift (n • a) y) = 0 := by
      rw [map_sub, ← away_toAway, ← hx, map_shift, hu, map_shift, sub_self]
    obtain ⟨m, hm⟩ := (Y.isAway a).torsion he
    rw [map_sub, sub_eq_zero] at hm
    exact ⟨m + n, X.shift (m • a) x, by rw [map_shift, hm, add_nsmul, shift_add_apply]⟩
  · intro h v
    obtain ⟨n, y, hy⟩ := (Y.isAway a).clear v
    obtain ⟨m, x, hx⟩ := h y
    obtain ⟨u, hu⟩ := ((X.isAway a).unit_pow (m + n)).2 (X.toAway a x)
    refine ⟨u, ((Y.isAway a).unit_pow (m + n)).1 ?_⟩
    rw [← map_shift, hu, away_toAway, hx, map_shift, add_nsmul, shift_add_apply, hy]

theorem surjective_away {f : Map X Y} (hs : Surjective f) (a) : Surjective (f.away a) :=
  (surjective_away_iff ..).mpr fun _ => ⟨0, hs _⟩

theorem bijective_away {f : Map X Y} (hb : Bijective f) (a) : Bijective (f.away a) :=
  ⟨injective_away hb.1 a, surjective_away hb.2 a⟩

end Map

/-- Additive map to localized morphisms. -/
def awayAdd (a) : Map X Y →+ Map (X.away a) (Y.away a) where
  toFun f := f.away a
  map_zero' := Map.away_zero a
  map_add' f g := Map.away_add f g a

@[simp] theorem awayAdd_apply (a) (f : Map X Y) : awayAdd a f = f.away a := rfl

/-- Ring map to localized endomorphisms. -/
def awayEnd (X : Space C T) (a) : Map X X →+* Map (X.away a) (X.away a) where
  __ := awayAdd a
  map_one' := Map.away_id X a
  map_mul' f g := Map.away_comp f g a

@[simp] theorem awayEnd_apply (a) (f : Map X X) : X.awayEnd a f = f.away a := rfl

end
end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
