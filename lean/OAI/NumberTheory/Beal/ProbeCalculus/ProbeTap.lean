module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeDefect

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

variable {b : ∀ i, Body (L.lab i) (X i)}

/-- Seedless port context. -/
def naked (I : Sector) (h : Valid L b) : Ctx L X where
  A i := Env.atom I (X i)
  b := b
  sep := valid_sep h

theorem naked_iso (I : Sector) (h : Valid L b) :
    (naked I h).Iso ((ofBody h).port I) (fun _ => Equiv.prodPUnit _) where
  env := .of_forall fun _ _ _ _ =>
    ⟨fun k => k.1, fun k => ⟨k, Env.rel_refl⟩⟩
  body := .of_forall fun _ => rfl

end Raw

variable [Costs]

namespace Probe
section
variable {b : ∀ i, Body (L.lab i) (X i)}

theorem defect_mk_ofBody (I : Sector) (P : Raw L X) (h : Valid L b) :
    (mk I P).defect (ofBody L I b) = (Raw.naked I h).inc P (fun _ => id) := by
  rw [← mk_ofBody h, defect_mk]
  exact (Raw.naked_iso I h).inc P (fun _ => id)

theorem len_ofBody (I : Sector) (h : Valid L b) :
    (ofBody L I b).len = Asymptotic.mk u (fun i => (b i).cost (Env.atom I (X i))) := by
  rw [← mk_ofBody h, len_mk, Raw.len, (Raw.naked_iso I h).price,
    Raw.seed_price_ofBody, sub_zero]
  rfl

omit [Costs] in
theorem res_ofBody (h : Valid L b) (hji : J ≤ I) :
    (ofBody L I b).res J = ofBody L J b := by
  rw [← mk_ofBody h, ← mk_res _ hji, mk_ofBody]

theorem shiftSeq_ofBody (I : Sector) (h : Valid L b) (s : ι → Plane) :
    (ofBody L I b).shiftSeq s = ofBody L I (fun i => (b i).shift (s i)) := by
  rw [← mk_ofBody h, ← mk_ofBody (valid_shift h s), ← mk_shift]
  simp [Raw.ofBody, Raw.shift]

theorem ofBody_congr (I : Sector) (h : Valid L b)
    {c : ∀ i, Body (L.lab i) (X i)} (hbc : ∀ᶠ i in u, b i = c i) :
    ofBody L I b = ofBody L I c := by
  have hc : Valid L c := fun ε hε =>
    ((h _ hε).and hbc).mono fun _ hi => hi.2 ▸ hi.1
  refine ext fun W x => ?_
  rw [World.has_ofBody h, World.has_ofBody hc]
  unfold World.Free
  refine and_congr Iff.rfl (and_congr Iff.rfl (eventually_congr (.of_forall fun d => ?_)))
  constructor
  · exact fun hd => hd.congr (hbc.mono fun i hi => by rw [hi])
  · exact fun hd => hd.congr (hbc.mono fun i hi => by rw [hi])

end

abbrev tapPort (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] (s : ι → Plane) : Ctx L X :=
  Raw.naked I (valid_tap s)

omit [Costs] in
theorem ofBody_tap (s : ι → Plane) :
    ofBody L I (fun i => Body.tap _ (s i) (id : X i → X i)) = tapSeq s :=
  (mk_ofBody (valid_tap s)).symm

theorem defect_mk_tap (I : Sector) (P : Raw L X) (s : ι → Plane) :
    (mk I P).defect (tapSeq s) = (tapPort L I X s).inc P (fun _ => id) := by
  rw [← ofBody_tap]
  exact defect_mk_ofBody _ _ _

section

variable {a b : ι → Plane}

theorem len_tapSeq (a : ι → Plane) :
    (tapSeq a : Probe L I X).len =
      Asymptotic.mk u (fun i => I.dot (a i) * Real.log (Nat.card (X i))) := by
  rw [← ofBody_tap, len_ofBody _ (valid_tap a)]
  refine congrArg (Asymptotic.mk u) (funext fun i => ?_)
  rw [Costs.drift_tap, drift_atom (L.lab i)]

theorem defect_tapSeq (a b : ι → Plane) :
    (tapSeq a : Probe L I X).defect (tapSeq b) =
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) * Real.log (Nat.card (X i))) := by
  rw [← mk_tap a, defect_mk_tap, Ctx.inc_tap, Ctx.price, Ctx.price, ← Asymptotic.mk_sub]
  refine congrArg (Asymptotic.mk u) (funext fun i => ?_)
  simp only [Ctx.more_A, Ctx.more_b, tapPort, Raw.naked]
  have hp := Body.taps_union (L.lab i) {a i} {b i} (id : X i → X i)
  rw [Body.taps_singleton, Body.taps_singleton, Finset.singleton_union] at hp
  rw [add_comm, ← hp, Costs.cost_atom _ _ _ (Finset.insert_nonempty ..),
    Costs.drift_tap, drift_atom (L.lab i), ← sub_mul, Sector.w_pair_sub,
    Sector.w_pair]
  simp

theorem tapSeq_mono (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) :
    (tapSeq a : Probe L I X) ≤ tapSeq b := by
  rw [le_iff]
  intro W x
  rw [World.has_tapSeq, World.has_tapSeq]
  exact fun k => ⟨k.1, k.2.cool_on k.1 h⟩

end

theorem len_tap (a : Plane) :
    (tap a : Probe L I X).len =
      Asymptotic.mk u (fun i => I.dot a * Real.log (Nat.card (X i))) :=
  len_tapSeq _

theorem defect_tap (a b : Plane) :
    (tap a : Probe L I X).defect (tap b) =
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) * Real.log (Nat.card (X i))) :=
  defect_tapSeq _ _

theorem tap_mono (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ tap b :=
  tapSeq_mono (.of_forall fun _ => h)

@[simp] theorem len_tap_zero : (tap 0 : Probe L I X).len = 0 := by
  simp [len_tap]
  exact map_zero (Asymptotic.mk u)

@[simp] theorem cap_zero (P : Probe L I X) : P.cap 0 = P.len := by simp [cap]

theorem exists_tapSeq_le (P : Probe L I X) :
    ∃ t : ι → ℝ, tapSeq (fun i => up (t i)) ≤ P := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨t,ht⟩ := (P.port I).exists_at
  exact ⟨t, (port_inc_eq_zero (P := Raw.tap _)).mp (Ctx.supplies_tap.mpr
    (ht.map (fun _ => Prod.fst))).inc⟩

theorem exists_le_tapSeq (P : Probe L I X) :
    ∃ t : ι → ℝ, P ≤ tapSeq (fun i => up (t i)) := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨t,ht⟩ := P.exists_high I
  exact ⟨t, (mk_le_mk (Q := Raw.tap _)).mpr
    (fun _ _ _ _ _ hx hs => ht hx (Ctx.supplies_tap.mp hs))⟩

end Probe

namespace World

omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

theorem assigns_shiftSeq_iff (hx : W.Assigns A x) :
    (W.shiftSeq s).Assigns A x ↔ W.AtSeq (-s) x := by
  rw [assigns_shift, and_iff_right hx.loc]

theorem assigns_shift_iff (hx : W.Assigns A x) :
    (W.shift a).Assigns A x ↔ W.At (-a) x :=
  assigns_shiftSeq_iff hx

end World

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
