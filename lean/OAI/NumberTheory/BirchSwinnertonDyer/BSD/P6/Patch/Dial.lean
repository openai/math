module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tracks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Rotor

/-!
# Auxiliary tapes and their exponent limits

For a returning tape, `dial` is the p-adic limit of the auxiliary
exponents. Modulo each fixed power of p, the finite-stage exponents
eventually agree with the limit.

Includes finitary manipulation of
mobile tapes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common

namespace BSD.P6.Patch

open Nat (Primes)
open Topology Filter Brand

variable {p : Primes} {S : Finset Primes} {m n : Finset Tape} {q r : Tape}

/-- Everything is an auxiliary tape, all eventually distinct. -/
structure Mobile (p : Primes) (m : Finset Tape) : Prop where
  ret : ∀ ⦃q⦄, q ∈ m → Returning p q
  apart : ∀ ⦃q r⦄, q ∈ m → r ∈ m → q ≠ r → Apart q r

theorem Mobile.empty (p) : Mobile p ∅ := ⟨by simp, by simp⟩

theorem Mobile.singleton (h : Returning p q) : Mobile p {q} :=
  ⟨by simpa, by simp⟩

theorem Mobile.insert (h : Mobile p m) (ha : Away q m) (hq : Returning p q) :
    Mobile p (insert q m) := by
  constructor <;> simp only [Finset.mem_insert]
  · rintro r (rfl | hr)
    · exact hq
    exact h.ret hr
  rintro x y (rfl|hx) (rfl|hy) hne
  · exact (hne rfl).elim
  · exact ha.apart hy
  · exact (ha.apart hx).symm
  exact h.apart hx hy hne

theorem Mobile.subset (h : Mobile p m) (e : n ⊆ m) : Mobile p n :=
  ⟨fun _ hq => h.ret (e hq), fun _ _ hq hr => h.apart (e hq) (e hr)⟩

theorem Mobile.static (h : Mobile p m) (x) : Away (tape x) m :=
  away_iff.mpr fun _ hq => ((h.ret hq).moving.apart x).symm

def arena (S : Finset Primes) (m : Finset Tape) : Finset Tape :=
  grid S ∪ m

@[simp] theorem arena_empty (S) : arena S ∅ = grid S := by simp [arena]

theorem arena_mono (S) (h : m ⊆ n) : arena S m ⊆ arena S n :=
  Finset.union_subset_union_right h

theorem sub_arena (S m) : m ⊆ arena S m := Finset.subset_union_right

theorem grid_sub_arena (S m) : grid S ⊆ arena S m := Finset.subset_union_left

theorem mem_arena : q ∈ arena S m ↔ q ∈ grid S ∨ q ∈ m := Finset.mem_union

theorem Mobile.tape_arena (h : Mobile p m) {x} : tape x ∈ arena S m ↔ x ∈ S := by
  simp [mem_arena, (h.static x).notMem]

theorem Mobile.arena_sdiff (h : Mobile p m) (S n) :
    arena S m \ arena S n = m \ n := by
  ext q
  simp only [Finset.mem_sdiff, mem_arena, not_or]
  constructor
  · rintro ⟨hq, hs, hn⟩; exact ⟨hq.resolve_left hs, hn⟩
  rintro ⟨hq, hn⟩
  exact ⟨.inr hq, ((h.ret hq).moving.away S).notMem, hn⟩

@[simp] theorem slice_arena (S m i) :
    slice (arena S m) i = S ∪ slice m i := by simp [arena]

theorem Mobile.valid (h : Mobile p m) (hp : p ∈ S) : Valid p (arena S m) := by
  apply Valid.of_apart (h.tape_arena.mpr hp)
  simp only [mem_arena]
  rintro q (hq|hq) r (hr|hr) hne
  · exact (Valid.grid hp).apart hq hr hne
  · exact (((h.ret hr).moving.away S).apart hq).symm
  · exact ((h.ret hq).moving.away S).apart hr
  exact h.apart hq hr hne

theorem Mobile.inj (h : Mobile p m) :
    ∀ᶠ i in haze, Set.InjOn (fun q : Tape => q i) m :=
  (h.valid (S := {p}) (by simp)).inj.mono fun _ hi => hi.mono (sub_arena _ _)

theorem Mobile.away (h : Mobile p m) (e : n ⊆ m) (hq : q ∈ m) (hn : q ∉ n) :
    Away q n := away_iff.mpr fun _ hr => h.apart hq (e hr) fun he => hn (he ▸ hr)

theorem Mobile.away_arena (h : Mobile p m) (e : n ⊆ m) (hq : q ∈ m) (hn : q ∉ n) (S) :
    Away q (arena S n) :=
  away_union.mpr ⟨(h.ret hq).moving.away S, h.away e hq hn⟩

/-! ## Adding tape pairs -/

def enlarge (m : Finset Tape) (x : Bool → Tape) : Finset Tape :=
  m ∪ Finset.univ.image x

structure Fresh (m : Finset Tape) (x : Bool → Tape) : Prop where
  inj : Function.Injective x
  new (i) : x i ∉ m

variable {x y : Bool → Tape}

theorem mem_enlarge : q ∈ enlarge m x ↔ q ∈ m ∨ ∃ i, x i = q := by
  simp only [enlarge, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]

theorem sub_enlarge (m x) : m ⊆ enlarge m x := Finset.subset_union_left

theorem enlarge_mem (m x i) : x i ∈ enlarge m x := mem_enlarge.mpr (.inr ⟨_,rfl⟩)

theorem enlarge_mono (e : m ⊆ n) (x) : enlarge m x ⊆ enlarge n x :=
  Finset.union_subset_union_left e

theorem Fresh.sdiff (h : Fresh m x) : enlarge m x \ m = Finset.univ.image x := by
  ext q
  simp only [Finset.mem_sdiff, mem_enlarge, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hq,hn⟩; exact hq.resolve_left hn
  · rintro ⟨i,rfl⟩; exact ⟨.inr ⟨i,rfl⟩, h.new i⟩

theorem Fresh.mono (h : Fresh m x) (e : n ⊆ m) : Fresh n x :=
  ⟨h.inj, fun i hq => h.new i (e hq)⟩

theorem enlarge_comm (m x y) : enlarge (enlarge m y) x = enlarge (enlarge m x) y := by
  unfold enlarge
  rw [Finset.union_assoc, Finset.union_comm (.image y _), ← Finset.union_assoc]

theorem Fresh.comm (hy : Fresh m y) (hx : Fresh (enlarge m y) x) : Fresh (enlarge m x) y := by
  refine ⟨hy.inj, fun i hq => ?_⟩
  obtain ⟨j,e⟩ := (mem_enlarge.mp hq).resolve_left (hy.new i)
  exact hx.new j (e ▸ enlarge_mem ..)

theorem arena_enlarge (S m x) : arena S (enlarge m x) = enlarge (arena S m) x :=
  (Finset.union_assoc ..).symm

theorem Mobile.fresh_arena (h : Mobile p (enlarge m x)) (hx : Fresh m x) (S) :
    Fresh (arena S m) x :=
  ⟨hx.inj, fun _ => (h.away_arena (sub_enlarge ..) (enlarge_mem ..) (hx.new _) S).notMem⟩

theorem Mobile.pick {P : Bool → Tape → Prop} (hm : Mobile p m)
    (h : ∀ i (t : Finset Tape), ∃ q, Returning p q ∧ Away q t ∧ P i q) :
    ∃ x, Mobile p (enlarge m x) ∧ Fresh m x ∧ ∀ i, P i (x i) := by
  obtain ⟨a, ha, ham, hfa⟩ := h false m
  obtain ⟨b, hb, hbm, hfb⟩ := h true (Insert.insert a m)
  let x : Bool → Tape := fun i => cond i b a
  have e : enlarge m x = Insert.insert b (Insert.insert a m) := by
    ext q
    simp [mem_enlarge, x, eq_comm, or_assoc, or_left_comm, or_comm]
  refine ⟨x, e ▸ (hm.insert ham ha).insert hbm hb, ⟨?_,?_⟩,?_⟩
  · have hne := (away_insert.mp hbm).1.ne
    intro i j
    cases i <;> cases j <;> simp [x, hne, Ne.symm hne]
  · rintro (_|_)
    · exact ham.notMem
    · exact (away_insert.mp hbm).2.notMem
  · rintro (_|_)
    · exact hfa
    · exact hfb

/-! ## The exponents -/

theorem Returning.power (h : Returning p q) (i : ℕ) :
    ∀ᶠ n in haze, i ≤ Brand.power p (q n) :=
  (power_tendsto p h).eventually (eventually_ge_atTop i)

/-- Raw auxiliary exponent as an integer. -/
def teeth (p q : Primes) (g : Γ) : ℕ := (tip p q g).toAdd.val

theorem lc_teeth (p q) : IsLocallyConstant (teeth p q) :=
  fun s => (isOpen_discrete {x : Disc p q | x.toAdd.val ∈ s}).preimage (continuous_tip p q)

theorem teeth_cast (p q g) :
    red p (power p q) (teeth p q g) = (tip p q g).toAdd := by simp [teeth]

theorem red_teeth (p q g) (i) (hi : i ≤ power p q) :
    red p i (teeth p q g) =
      ZMod.castHom (pow_dvd_pow p.val hi) _ (tip p q g).toAdd := by
  rw [← teeth_cast, cast_red p hi]

open Classical in
def dial (p : Primes) (q : Tape) (g : G) : ℤ_[p] :=
  if Returning p q then fog (fun n => (teeth p (q n) (g n) : ℤ_[p])) else 0

variable {g : G}

theorem tendsto_dial (hq : Returning p q) (g) :
    Tendsto (fun n => (teeth p (q n) (g n) : ℤ_[p])) haze (𝓝 (dial p q g)) := by
  rw [dial, _root_.ite_eq_left hq]
  apply tendsto_fog

theorem red_dial (hq : Returning p q) (g) (i) :
    ∀ᶠ n in haze, red p i (teeth p (q n) (g n)) = red p i (dial p q g) :=
  (red_basis p _).tendsto_right_iff.mp (tendsto_dial hq g) i trivial

private theorem red_ext {x y : ℤ_[p]} (h : ∀ i, red p i x = red p i y) : x = y :=
  PadicInt.ext_of_toZModPow.mp h

theorem dial_mul (p q g h) : dial p q (g*h) = dial p q g + dial p q h := by
  by_cases hq : Returning p q
  · apply red_ext
    intro i
    obtain ⟨n,hi,hg,hh,hgh⟩ := ((hq.power i).and ((red_dial hq g i).and
      ((red_dial hq h i).and (red_dial hq (g*h) i)))).exists
    rw [map_add, ← hg, ← hh, ← hgh,
      red_teeth _ _ _ _ hi, red_teeth _ _ _ _ hi, red_teeth _ _ _ _ hi]
    rw [Pi.mul_apply, map_mul, toAdd_mul, map_add]
  simp [dial,hq]

theorem dial_of_tip (hq : Returning p q) {x : ℤ_[p]}
    (hg : ∀ᶠ n in haze, (tip p (q n) (g n)).toAdd = red p (power p (q n)) x) :
    dial p q g = x := by
  apply red_ext
  intro i
  obtain ⟨n,h,hi,hn⟩ := (hg.and ((hq.power i).and (red_dial hq g i))).exists
  rw [← hn, red_teeth _ _ _ _ hi, h, cast_red p hi]

theorem dial_zero (hg : ∀ᶠ n in haze, tip p (q n) (g n) = 1) :
    dial p q g = 0 := by
  by_cases hq : Returning p q
  · apply dial_of_tip hq
    exact hg.mono fun _ h => by simp [h]
  simp [dial,hq]

@[simp] theorem dial_one (p q) : dial p q 1 = 0 := dial_zero (.of_forall (by simp))

def dialHom (p : Primes) (q : Tape) : G →* Multiplicative ℤ_[p] where
  toFun g := Multiplicative.ofAdd (dial p q g)
  map_one' := by simp
  map_mul' g h := by simp [dial_mul]

@[simp] theorem dial_inv (p q g) : dial p q (g⁻¹) = -dial p q g :=
  congrArg Multiplicative.toAdd (map_inv (dialHom p q) _)

theorem dial_conj (p q u g) : dial p q (u*g*u⁻¹) = dial p q g := by
  simp [dial_mul,add_comm]

@[simp] theorem dial_mirror (p q) : dial p q mirror = 0 :=
  dial_zero (.of_forall fun _ => tip_conj ..)

theorem Inertia.dial_zero (hg : Inertia r g) (h : Apart r q) (p) : dial p q g = 0 :=
  Patch.dial_zero ((h.and hg).mono fun _ hn => tip_unram _ _ hn.1 hn.2)

theorem dial_rotor (hq : Returning p q) : dial p q (fun i => rotor p (q i)) = 1 :=
  dial_of_tip hq (.of_forall (by simp [cog]))

theorem Returning.dial_full (hq : Returning p q) (x : ℤ_[p]) :
    ∃ g : G, Inertia q g ∧ dial p q g = x := by
  choose g hg he using fun n => tip_full p (q n) (Multiplicative.ofAdd (red p _ x))
  exact ⟨g, .of_forall hg, dial_of_tip hq (.of_forall (by simp [he]))⟩

theorem fine_dial (p q g) : ∀ᶠ h in fine g, dial p q h = dial p q g := by
  by_cases hq : Returning p q
  · refine eventually_fine.mpr
      ⟨fun i => {x | teeth p (q i) x = teeth p (q i) (g i)},
       fun _ => (lc_teeth _ _).eventually_eq _, fun h hh => ?_⟩
    exact tendsto_nhds_unique (tendsto_dial hq h) <| (tendsto_dial hq g).congr' <|
      hh.mono fun _ hx => congrArg _ (Eq.symm hx)
  simp [dial,hq]

theorem returning_frob {P : G → Prop} (hg : cycG p g = 1)
    (h : ∀ᶠ x in fine g, P x) (m : Finset Tape) :
    ∃ q, Returning p q ∧ Away q m ∧ ∃ u : G, P (u * frob q * u⁻¹) := by
  obtain ⟨q,hq,ha,u,hb,hp⟩ := fine_frob ((fine_blur g).and h) m
  refine ⟨q, ((Frob.frob q).returning_iff (hq.apart p)).mpr ?_, ha, u, hp⟩
  have : cycG p (u * frob q * u⁻¹) = 1 := by rw [cycG_apply, hb]; exact hg
  rwa [mul_assoc, map_mul, map_mul, mul_left_comm, ← map_mul, mul_inv_cancel, map_one,
    mul_one] at this

end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
