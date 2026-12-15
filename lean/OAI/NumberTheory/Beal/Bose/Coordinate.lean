module

public import OAI.NumberTheory.Beal.Bose.Floor

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {I : Sector} {S : Shape} {s t : ℝ} {a c : Plane}

open Real

theorem score_mul {u v : B} (hu : L.av u = exp (-s)) (hv : L.av v = exp (-t)) :
    L.av (u * v) = exp (-(s+t)) := by
  rw [map_mul, hu, hv, ← exp_add]
  congr 1
  ring

theorem score_pow {u : B} (hu : L.av u = exp (-s)) (m : ℕ) :
    L.av (u ^ m) = exp (-(m*s)) := by
  rw [map_pow, hu, ← mul_neg, exp_nat_mul]

variable [Costs]

section
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)}

theorem realizes_scalar (hs : 0 ≤ s) {u : B} (hu : L.av u = exp (-s))
    {f : ∀ i, X i → L.R i} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    {x : ∀ i, X i → L.S i} (hx : ∀ᶠ i in U B, ∀ z, L.π i (x i z) = f i z) :
    ((L.ask I 0 c s).read f : Read L.series A).Realizes (fun i =>
      (Leg.power L.lab (fun z => u * (x i z).val)).atSite c) :=
  (realizes_weighted hs hu hf hx).congr (.of_forall fun _ => by rw [weighted_id])

theorem realizes_select (hs : 0 ≤ s) {u : B} (hu : L.av u = exp (-s))
    {f : ∀ i, X i → S.X (L.R i)} (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      (fun i => (weighted S u (fun z => select S (f i z))).atSite c) :=
  realizes_weighted hs hu hf (.of_forall fun _ _ => π_select ..)

theorem read_coord [Fintype S.D] (hs : 0 ≤ s)
    {f : ∀ i, X i → S.X (L.R i)} (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S 0 c s).read f : Read L.series A) =
      Finset.univ.sup (fun d =>
        (L.ask I 0 c (S.w d * s)).read (fun i z => S.coord (f i z) d)) := by
  refine eq_of_realizes (realizes_select hs (av_scl L s) hf)
    (Read.realizes_finset_sup (fun d _ => realizes_scalar (by positivity)
      (score_pow (av_scl L s) _) ?_
      (x := fun i z => S.coord (select S (f i z)) d) ?_)) ?_
  · exact hf.mono fun _ hi => hi.post (fun x => S.coord x d)
  · exact .of_forall fun _ _ => by rw [← S.coord_map, π_select]
  · exact .of_forall fun _ => by rw [weighted_eq, atSite_sum]; rfl

end

theorem tap_le_ask (hs : 0 ≤ s) : Probe.tap a ≤ L.ask I a c s :=
  tap_le_query (S := Shape.id) hs

private theorem has_coord_zero {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S 0 c s) x ↔
      ∀ d, W.Has (L.ask I 0 c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
  let := Fintype.ofFinite S.D
  let A (i) := Env.atom I (S.X (L.R i))
  have h (hx : W.Assigns A x) :
      W.Has (L.query I S 0 c s) x ↔
        ∀ d, W.Has (L.ask I 0 c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
    have e : W.Has (L.query I S 0 c s) x ↔ W.Sees (test (L.query I S 0 c s)) x := by
      rw [test, World.sees_read etype, and_iff_right hx]
      rfl
    rw [e, test, read_coord hs etype, World.sees_finset_sup, and_iff_right hx]
    refine forall_congr' fun d => ?_
    rw [imp_iff_right (Finset.mem_univ _), World.sees_read etype, and_iff_right hx]
    rfl
  constructor
  · intro hx
    have ha := World.has_tap.mp (hx.mono (tap_le_query hs))
    exact (h (World.assigns_atom.mpr ha)).mp hx
  · intro hx
    have ha (d) := World.has_tap.mp ((hx d).mono (tap_le_ask (by positivity)))
    refine (h (World.assigns_atom.mpr ?_)).mpr hx
    have ht : W.Typed I (fun i z => S.coord (x i z)) :=
      World.typed_pi.mpr fun d => (ha d).1
    have hu : W.At 0 (fun i z => S.coord (x i z)) :=
      World.at_pi.mpr fun d => (ha d).2
    constructor
    · simpa using ht.map (fun _ => S.coord.symm)
    · simpa using hu.map (fun _ => S.coord.symm)

theorem has_query_coord {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔
      ∀ d, W.Has (L.ask I a c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
  rw [has_shift_query hs, has_coord_zero hs]
  exact forall_congr' fun d =>
    (has_shift_query (S := Shape.id) (show 0 ≤ (S.w d : ℝ) * s by positivity)).symm

section

omit [Costs]
variable {ι : Type} {u : Ultrafilter ι} {K : Series u}
variable {X Y : ι → Type}

theorem iso_atom (I : Sector) (e : ∀ i, X i ≃ Y i) :
    ∀ᶠ i in u, (Env.atom I (X i)).IsIso (Env.atom I (Y i)) (e i) :=
  .of_forall fun i J x y => by simp

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem len_eq_of_equiv {P : Probe K I X} {Q : Probe K I Y}
    (hp : Probe.tap 0 ≤ P) (hq : Probe.tap 0 ≤ Q)
    (e : ∀ i, X i ≃ Y i)
    (h : ∀ (W : World K) (x : W.Val X), W.Has P x ↔ W.Has Q (fun i z => e i (x i z))) :
    P.len = Q.len := by
  rw [← cost_test hp, ← cost_test hq, ← Read.cost_comap (iso_atom I e)]
  congr 1
  rw [test, test, Read.comap_read ((iso_atom I e).mono fun _ hi => hi.local) etype]
  refine Read.ext fun W x _ => ?_
  rw [World.sees_read etype, World.sees_read etype]
  exact and_congr_right' (h W x)

end

private theorem len_coord (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S 0 c s).len = ∑ d, (L.ask I 0 c (S.w d * s)).len := by
  rw [← Probe.len_pi]
  refine len_eq_of_equiv (tap_le_query hs) ?_ (fun _ => S.coord) ?_
  · refine Probe.le_iff.mpr fun W y hy => World.has_tap.mpr ⟨hy.typed, World.at_pi.mpr ?_⟩
    intro d
    exact (World.has_tap.mp ((World.has_pi.mp hy d).mono (tap_le_ask (by positivity)))).2
  · intro W x
    rw [has_coord_zero hs, World.has_pi]

theorem cap_eq_len_query (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = (L.query I S 0 (c-a) s).len := by
  rw [← cap_shift_query hs (-a), add_neg_cancel, Probe.cap_zero, sub_eq_add_neg]

theorem cap_eq_len_ask (hs : 0 ≤ s) :
    (L.ask I a c s).cap a = (L.ask I 0 (c-a) s).len :=
  cap_eq_len_query (S := Shape.id) hs

theorem cap_query (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = ∑ d, (L.ask I a c (S.w d * s)).cap a := by
  rw [cap_eq_len_query hs, len_coord S hs]
  exact Finset.sum_congr rfl fun _ _ => (cap_eq_len_ask (by positivity)).symm

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
