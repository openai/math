module

public import OAI.NumberTheory.Beal.Bose.Query

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {i : ι B} {u v : B}
variable {E F : Type} [Finite E]
variable (S T V : Shape)

/-- Chosen lift coordinatewise. -/
def select (x : S.X (L.R i)) : S.X (L.S i) :=
  S.coord.symm (fun d => ⟨L.lift i (S.coord x d), L.lift_mem _⟩)

theorem coord_select (x : S.X (L.R i)) (d : S.D) :
    (S.coord (select S x) d).val = L.lift i (S.coord x d) := by
  simp [select]

@[simp] theorem π_select (x : S.X (L.R i)) :
    S.map (L.π i) (select S x) = x := by
  apply S.ext
  intro d
  rw [S.coord_map, ← red_coe, coord_select, red_lift]

/-- Scaled observation, one coordinate. -/
@[expose] def obs (u : B) (x : S.X (L.S i)) (d : S.D) : B :=
  u ^ S.w d * (S.coord x d).val

theorem coord_obs (u : B) (x : S.X (L.S i)) (d : S.D) :
    S.coord (S.scale u (S.map (L.S i).subtype x)) d = obs S u x d := by
  rw [S.coord_scale, S.coord_map]
  rfl

theorem int_obs (hu : L.av u ≤ 1) (x : S.X (L.S i)) (d : S.D) :
    L.av (obs S u x d) ≤ 1 :=
  L.int.mul_mem (L.int.pow_mem hu _) (L.av_le_one_of_mem (S.coord x d).property)

/-- Power leg of chosen lifts. -/
def weighted (u : B) (x : E → S.X (L.S i)) : Leg L.lab E :=
  L.powerLeg S u (fun d e => (S.coord (x e) d).val)

theorem weighted_eq [Fintype S.D] (u : B) (x : E → S.X (L.S i)) :
    weighted S u x = ∑ d, Leg.power L.lab (fun e => obs S u (x e) d) := by
  cases Subsingleton.elim (inferInstance : Fintype S.D) (Fintype.ofFinite S.D)
  rfl

theorem queryLeg_eq (L : LocalModel B p) (s : ℝ) (i : ι B) :
    L.queryLeg S s i = weighted S (L.lab.scl s) (select S) := by
  unfold weighted queryLeg
  simp_rw [coord_select]

theorem weighted_id (u : B) (x : E → L.S i) :
    weighted Shape.id u x = Leg.power L.lab (fun e => u * (x e).val) := by
  rw [weighted_eq, Fintype.sum_unique]
  simp [Shape.id, obs]

theorem closed_weighted (u : B) (x : E → S.X (L.S i)) :
    (weighted S u x).Closed := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact Leg.Closed.sum (fun _ _ => Leg.closed_power ..)

theorem le_tap (u : B) (x : E → S.X (L.S i)) :
    weighted S u x ≤ Leg.tap L.lab id := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact (Leg.closed_tap _).sum_le (fun _ _ => Leg.power_le_tap (by simp))

omit [Finite E] in
theorem atSite_sum {D : Type*} (s : Finset D) (f : D → Leg L.lab E) (c : Plane) :
    (∑ d ∈ s, f d).atSite c = ∑ d ∈ s, (f d).atSite c :=
  map_sum (AddMonoidHom.mk ⟨(Leg.atSite · c), Leg.atSite_zero c⟩
    (fun _ _ => Leg.atSite_add ..)) f s

theorem comap_weighted [Finite F] (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) (f : F → E) :
    (weighted S u x).comap f = weighted S u (x ∘ f) := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  refine (map_sum (AddMonoidHom.mk ⟨(Leg.comap · f), Leg.comap_zero f⟩
    (fun _ _ => Leg.comap_add ..)) _ _).trans ?_
  exact Finset.sum_congr rfl (fun _ _ => Leg.comap_power (fun _ => int_obs S hu _ _) f)

theorem weighted_mono (hv : L.av v ≤ 1) (huv : L.av u ≤ L.av v)
    (x : E → S.X (L.S i)) :
    weighted S u x ≤ weighted S v x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  refine Finset.sum_le_sum (fun d _ => ?_)
  refine Leg.power_smul_le (L := L.lab) (a := u ^ S.w d) (b := v ^ S.w d)
      (f := fun e => (S.coord (x e) d).val) ?_ (fun e => int_obs S hv (x e) d)
  rw [map_pow, map_pow]
  exact pow_le_pow_left₀ (L.av.nonneg _) huv _

theorem weighted_congr (hu : L.av u ≤ 1) (huv : L.av u = L.av v)
    (x : E → S.X (L.S i)) : weighted S u x = weighted S v x :=
  le_antisymm (weighted_mono S (huv ▸ hu) huv.le x) (weighted_mono S hu huv.ge x)

theorem weighted_scale (u : B) (v : L.S i) (x : E → S.X (L.S i)) :
    weighted S u (fun e => S.scale v (x e)) = weighted S (u * (v : B)) x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  simp [obs, mul_pow, mul_assoc]

theorem component_le (u : B) (x : E → S.X (L.S i)) (d : S.D) :
    Leg.power L.lab (fun e => obs S u (x e) d) ≤ weighted S u x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact Finset.single_le_sum (f := fun d => Leg.power L.lab (fun e => obs S u (x e) d))
    (fun _ _ => Leg.nonneg _) (Finset.mem_univ d)

section witness
variable {M : Leg L.lab E} (hM : M.Closed)

private def eval (e : E) : hM.subring →+* B :=
  (Pi.evalRingHom (fun _ => B) e).comp hM.subring.subtype

private def Presents (u : B) (x : E → S.X (L.S i)) (x' : S.X hM.subring) : Prop :=
  ∀ e, S.map (eval hM e) x' = S.scale u (S.map (L.S i).subtype (x e))

private theorem le_of_presents {x : E → S.X (L.S i)}
    (x' : S.X hM.subring) (hx : Presents S hM u x x') :
    weighted S u x ≤ M := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  refine hM.sum_le (fun d _ => hM.power_le ?_)
  have heq : (fun e => obs S u (x e) d) = (S.coord x' d).val := by
    funext e
    rw [← coord_obs, ← hx e, S.coord_map]
    rfl
  rw [heq]
  exact (S.coord x' d).property

private theorem presents_of_le (hu : L.av u ≤ 1)
    {x : E → S.X (L.S i)} (h : weighted S u x ≤ M) :
    ∃ x', Presents S hM u x x' := by
  let f (d : S.D) : hM.subring :=
    ⟨(fun e => obs S u (x e) d), h (component_le S u x d
      (Leg.mem_power (fun e => int_obs S hu (x e) d)))⟩
  exact ⟨S.coord.symm f, fun e => S.ext fun d => by
    rw [coord_obs, S.coord_map, Equiv.apply_symm_apply]
    rfl⟩

end witness

theorem weighted_neg_le (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) :
    weighted S u (fun e => -(x e)) ≤ weighted S u x := by
  have h := closed_weighted S u x
  obtain ⟨x', hx⟩ := presents_of_le S h hu le_rfl
  refine le_of_presents S h (-x') (fun e => ?_)
  rw [map_neg, hx e, map_neg, map_neg]

theorem weighted_add_le (hu : L.av u ≤ 1) (x y : E → S.X (L.S i)) :
    weighted S u (fun e => x e + y e) ≤ weighted S u x + weighted S u y := by
  have h := (closed_weighted S u x).add (closed_weighted S u y)
  obtain ⟨x', hx⟩ := presents_of_le S h hu (Leg.le_add_left ..)
  obtain ⟨y', hy⟩ := presents_of_le S h hu (Leg.le_add_right ..)
  refine le_of_presents S h (x' + y') (fun e => ?_)
  rw [map_add, hx e, hy e, map_add, map_add]

variable {S T V}
variable {m n : ℕ}

theorem weighted_unary_le (g : Shape.Unary m n S T)
    (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) :
    weighted T (u ^ n) (fun e => g.f (x e)) ≤ weighted S (u ^ m) x := by
  have h := closed_weighted S (u ^ m) x
  obtain ⟨x', hx⟩ := presents_of_le S h (L.int.pow_mem hu m) le_rfl
  refine le_of_presents T h (g.f x') (fun e => ?_)
  rw [g.map_f, hx e, g.f_scale, g.map_f]

theorem weighted_bilin_le (g : Shape.Bilin S T V)
    (hu : L.av u ≤ 1) (hv : L.av v ≤ 1) (x : E → S.X (L.S i)) (y : E → T.X (L.S i)) :
    weighted V (u*v) (fun e => g.f (x e) (y e)) ≤ weighted S u x + weighted T v y := by
  have h := (closed_weighted S u x).add (closed_weighted T v y)
  obtain ⟨x', hx⟩ := presents_of_le S h hu (Leg.le_add_left ..)
  obtain ⟨y', hy⟩ := presents_of_le T h hv (Leg.le_add_right ..)
  refine le_of_presents V h (g.f x' y') (fun e => ?_)
  rw [g.map_f, hx e, hy e, g.scale_l, g.scale_r, g.map_f, V.scale_mul_apply]

theorem le_weighted_unary {g : Shape.Unary m n S T}
    (hg : g.Reflects) (u : B) (x : E → S.X (L.S i)) :
    weighted S (u ^ m) x ≤ weighted T (u ^ n) (fun e => g.f (x e)) := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  refine (closed_weighted T _ _).sum_le (fun d _ => ?_)
  obtain ⟨j, hw, hj⟩ := hg d
  simpa only [obs, ← pow_mul, hj, hw] using
    component_le T (u ^ n) (fun e => g.f (x e)) j

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
