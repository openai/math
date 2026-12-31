module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Motion
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Term

/-! Placing tensors at turn configurations: adjacent exchange and rotation. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

variable {n : ℕ} [NeZero n] {E R : Type} [CommRing R]
variable {d : Lists n E} {θ : Equiv.Perm E}
variable (x : D n E R) {A B : List (Letter E)}

/-- `u` turns at each leg. -/
def routes (d : Lists n E) (θ : Equiv.Perm E) (x : D n E R) (u : d.Leg → ℤ)
    (i : d.Leg) : Sq n R :=
  leg (d.letter i).down (travel θ x (u i) (d.letter i).factor)

/-- Placement map on tensors. -/
def placement (t : TurnConfig d θ A) : Mat (initialWord d) (steps n A) R :=
  slots (home d) (atConfig t) (routes d θ x t.turn)

lemma placement_initial (d : Lists n E) (θ : Equiv.Perm E) (x : D n E R) :
    placement x (d.initial θ) = 1 := by
  have i : atConfig (d.initial θ) = home d := by
    apply Equiv.ext
    intro c
    exact Idxs.coords_injective (by rw [coords_atConfig, coords_home]; rfl)
  have e : routes d θ x (d.initial θ).turn = 1 := by
    funext l
    change leg _ (travel θ x 0 _) = 1
    rw [travel_zero, leg_one]
  rw [placement, i, e, slots_one]

lemma placement_move (s t : TurnConfig d θ A) (k)
    (ho : t.order = s.order) (ht : t.turn = s.turn + d.fullTurns θ k) :
    placement x s * motion d θ x k = placement x t := by
  have e : atConfig t = atConfig s := by
    apply Equiv.ext
    intro c
    exact Idxs.coords_injective (by rw [coords_atConfig, coords_atConfig, ho])
  rw [placement, motion, slots_mul, placement, ht, e]
  apply congrArg (slots _ _)
  funext i
  cases i <;> simp [routes, wheel, Lists.fullTurns, lap, travel_add, travel_period_mul,
    zpow_period_mul, leg_mul]

/-- Cast in `steps`. -/
lemma steps_app (n : ℕ) [NeZero n] (A B : List (Letter E)) :
    steps n (A ++ B) = steps n A ++ steps n B := List.map_append ..

/-- Split component of a basis position, using only the list of legs. -/
private def seat (c : Colors d) (l : List d.Leg) (A : List (Letter E))
    (h : l.length = A.length) : Idxs (steps n A) :=
  Idxs.ofCoords _ (l.map fun i => {c i}) (by simp [steps, Function.comp_def, h])

private lemma coords_seat (c : Colors d) (l) (h : l.length = A.length) :
    Idxs.coords (seat c l A h) = l.map (fun i => {c i}) :=
  Idxs.coords_ofCoords ..

/-- One-letter slot. -/
private def oneAt (a : Letter E) (k : Fin n) : Idxs [a.toStep n] :=
  Idxs.singleton _ (singlePick k)

private lemma coords_oneAt (a : Letter E) (k : Fin n) :
    Idxs.coords (oneAt a k) = [{k}] :=
  Idxs.coords_singleton _ _

/-! ### Crossing -/

/-- `crossing` exposing concatenations. -/
def crossing' (A : Word n E) (a b : Step n E) (B : Word n E) :
    Mat (A ++ (([a] ++ [b]) ++ B)) (A ++ (([b] ++ [a]) ++ B)) R :=
  tensor (1 : Mat A A R) (tensor (swap [a] [b]) (1 : Mat B B R))

lemma cross_app (n : ℕ) [NeZero n] (A : List (Letter E)) (a b : Letter E)
    (B : List (Letter E)) :
    steps n (A ++ a :: b :: B) =
      steps n A ++ (([a.toStep n] ++ [b.toStep n]) ++ steps n B) :=
  steps_app n A (a :: b :: B)

omit [NeZero n] in
private lemma crossing_entry {A B : Word n E} {a b : Step n E} (p u v q)
    (j : Idxs (A ++ (([b] ++ [a]) ++ B))) :
    crossing' (R := R) A a b B j (p ⊕ₜ ((u ⊕ₜ v) ⊕ₜ q)) =
      if j = p ⊕ₜ ((v ⊕ₜ u) ⊕ₜ q) then 1 else 0 := by
  obtain ⟨p', z, rfl⟩ := split j
  obtain ⟨w, q', rfl⟩ := split z
  rw [crossing', tensor_apply, tensor_apply, swap_apply]
  simp only [Matrix.one_apply, join_eq]
  simp only [ite_and, ite_mul, one_mul, zero_mul]

private lemma cross_split {a b : Letter E} (s : TurnConfig d θ (A ++ a :: b :: B))
    (l : List d.Leg) (i j : d.Leg) (r : List d.Leg) (h : s.order = l ++ i :: j :: r)
    (hl : l.length = A.length) (hr : r.length = B.length) (c) :
    Idxs.cast (cross_app ..) (atConfig s c) =
      seat c l A hl ⊕ₜ ((oneAt a (c i) ⊕ₜ oneAt b (c j)) ⊕ₜ seat c r B hr) := by
  refine Idxs.coords_injective ?_
  rw [Idxs.coords_cast, coords_atConfig, h, List.map_append]
  rw [Idxs.coords_join, coords_seat _ _ hl, Idxs.coords_join, Idxs.coords_join,
    coords_oneAt, coords_oneAt, coords_seat _ _ hr]
  rfl

/-- Crossing with the casts assembled. -/
def placeCross (n : ℕ) [NeZero n] (A : List (Letter E)) (a b : Letter E) (B : List (Letter E)) :
    Mat (steps n (A ++ a :: b :: B)) (steps n (A ++ b :: a :: B)) R :=
  ident (R := R) (cross_app n A b a B).symm *
    (crossing' (R := R) (steps n A) (a.toStep n) (b.toStep n) (steps n B) *
      ident (R := R) (cross_app n A a b B))

omit [NeZero n] in
private lemma cast_both {U V U' V' : Word n E} (h : U = U') (k : V = V')
    (f : Mat U' V' R) (i j) :
    (ident (R := R) k.symm * (f * ident (R := R) h)) i j =
      f (Idxs.cast k i) (Idxs.cast h j) := by
  cases h
  cases k
  rw [ident_rfl, ident_rfl, Matrix.mul_one, Matrix.one_mul]
  rfl

lemma placement_cross {a b : Letter E} (s : TurnConfig d θ (A ++ a :: b :: B))
    (t : TurnConfig d θ (A ++ b :: a :: B))
    (l : List d.Leg) (i j : d.Leg) (r : List d.Leg)
    (hl : l.length = A.length)
    (hs : s.order = l ++ i :: j :: r) (ht : t.order = l ++ j :: i :: r)
    (hturn : t.turn = s.turn) :
    placeCross (R := R) n A a b B * placement x s = placement x t := by
  have hr : r.length = B.length := by
    have h := congrArg List.length s.word
    simpa [hs, hl] using h
  have e : placeCross (R := R) n A a b B = slots (atConfig s) (atConfig t) 1 := by
    ext p q
    obtain ⟨c, rfl⟩ := (atConfig t).surjective p
    obtain ⟨c', rfl⟩ := (atConfig s).surjective q
    rw [slots_one_entry, placeCross, cast_both (cross_app ..) (cross_app ..),
      cross_split s _ _ _ _ hs hl hr, crossing_entry,
      ← cross_split t _ _ _ _ ht hl hr]
    simp
  rw [e, placement, placement, slots_mul, one_mul, hturn]

/-! ### Rotation -/

/-- Rotation with the cast assembled. -/
def placeTurn (θ : Equiv.Perm E) (x : D n E R) (A : List (Letter E)) (a : Letter E) :
    Mat (steps n (A ++ [a])) (steps n (a.map θ :: A)) R :=
  turn θ (steps n A) [a.toStep n] x *
    ident (R := R) (show steps n (A ++ [a]) = steps n A ++ [a.toStep n] from steps_app n A [a])

private lemma turn_entry {a : Letter E} (s : TurnConfig d θ (A ++ [a]))
    (t : TurnConfig d θ (a.map θ :: A))
    (l : List d.Leg) (i : d.Leg)
    (hs : s.order = l ++ [i]) (ht : t.order = i :: l)
    (hl : l.length = A.length)
    (c z) :
    placeTurn θ x A a (atConfig t c) (atConfig s z) =
      leg a.down (x a.factor) (c i) (z i) *
        (if seat c l A hl = seat z l A hl then 1 else 0) := by
  have e : steps n (A ++ [a]) = steps n A ++ [a.toStep n] := steps_app n A [a]
  have es : Idxs.cast e (atConfig s z) = seat z l A hl ⊕ₜ oneAt a (z i) := by
    refine Idxs.coords_injective ?_
    rw [Idxs.coords_cast, coords_atConfig, hs, List.map_append, Idxs.coords_join,
      coords_seat _ _ hl, coords_oneAt]
    rfl
  have et : atConfig t c =
      Idxs.rename θ [a.toStep n] (oneAt a (c i)) ⊕ₜ seat c l A hl := by
    refine Idxs.coords_injective ?_
    erw [coords_atConfig, ht, Idxs.coords_join, Idxs.coords_rename, coords_oneAt,
      coords_seat _ _ hl]
    rfl
  erw [placeTurn, mul_ident_apply e, es, et, turn_apply]
  erw [oneAt, oneAt, rho_single]
  exact congrArg (· * _) (compound_single _ _ _)

private lemma turn_slots {a : Letter E} (s : TurnConfig d θ (A ++ [a]))
    (t : TurnConfig d θ (a.map θ :: A))
    (l : List d.Leg) (i : d.Leg)
    (hs : s.order = l ++ [i]) (ht : t.order = i :: l)
    (hl : l.length = A.length) :
    placeTurn θ x A a =
      slots (atConfig s) (atConfig t)
        (fun j => if j = i then leg a.down (x a.factor) else 1) := by
  have mem (j) : j ∈ l ↔ j ≠ i := by
    have hn := t.perm.nodup_iff.mpr d.nodup_order
    have hm := t.perm.mem_iff.mpr (d.mem_order j)
    rw [ht, List.nodup_cons] at hn
    rw [ht, List.mem_cons] at hm
    exact ⟨fun h e => hn.1 (e ▸ h), fun h => hm.resolve_left h⟩
  ext p q
  obtain ⟨c, rfl⟩ := (atConfig t).surjective p
  obtain ⟨z, rfl⟩ := (atConfig s).surjective q
  rw [turn_entry x s t l i hs ht hl, slots_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ite_eq_left rfl]
  apply congrArg (_ * ·)
  calc
    _ = ∏ j ∈ Finset.univ.erase i, if c j = z j then (1 : R) else 0 := by
      simp [Finset.prod_ite_zero, ← Idxs.coords_injective.eq_iff,
        coords_seat, List.map_inj_left, mem]
    _ = _ := Finset.prod_congr rfl (fun j hj => by
      rw [ite_eq_right (Finset.mem_erase.mp hj).1, Matrix.one_apply])

lemma placement_turn {a : Letter E} (s : TurnConfig d θ (A ++ [a]))
    (t : TurnConfig d θ (a.map θ :: A))
    (l : List d.Leg) (i : d.Leg)
    (hs : s.order = l ++ [i]) (ht : t.order = i :: l)
    (hturn : t.turn = s.turn + Pi.single i 1) :
    placeTurn θ x A a * placement x s = placement x t := by
  have h := s.word
  rw [hs, List.map_append] at h
  have hl : l.length = A.length := by simpa using congrArg List.length h
  have ha : d.turned θ s.turn i = a := by
    simpa using (List.append_inj h (by simpa)).2
  rw [turn_slots x s t l i hs ht hl, placement, placement, slots_mul, hturn]
  apply congrArg (slots _ _)
  funext j
  by_cases e : j = i
  · subst j
    simp only [routes, Pi.mul_apply, Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
    rw [add_comm, travel_step, leg_mul]
    have only_a : leg a.down (x a.factor) = leg (d.letter i).down
        (x ((θ ^ s.turn i) (d.letter i).factor)) :=
      congrArg (fun u : Letter E => leg u.down (x u.factor)) ha.symm
    rw [only_a]
  · simp [routes, e]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
