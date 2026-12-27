module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Base
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-! # Galois elements and primes in patches -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Topology Filter Common

/-- The filter of indices. -/
abbrev haze : Filter ℕ := hyperfilter ℕ

section
variable {X : Type*} [TopologicalSpace X]

def fog (f : ℕ → X) : X := ((hyperfilter ℕ).map f).lim

theorem tendsto_fog [CompactSpace X] (f : ℕ → X) :
    Tendsto f haze (𝓝 (fog f)) := Ultrafilter.le_nhds_lim _

end

/-- Product group (we need not quotient). -/
abbrev G := ℕ → Γ

def still : Γ →* G where
  toFun x _ := x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem still_apply (x : Γ) (n : ℕ) : still x n = x := rfl

def blur : G →* Γ where
  toFun := fog
  map_one' := tendsto_nhds_unique (tendsto_fog _) tendsto_const_nhds
  map_mul' g h := tendsto_nhds_unique (tendsto_fog _) ((tendsto_fog g).mul (tendsto_fog h))

theorem tendsto_blur (g : G) : Tendsto g haze (𝓝 (blur g)) := tendsto_fog _

@[simp]
theorem blur_still (x : Γ) : blur (still x) = x :=
  tendsto_nhds_unique (tendsto_blur _) tendsto_const_nhds

def mirror : G := still qbarConj

theorem mirror_apply (n : ℕ) : mirror n = qbarConj := rfl

@[simp]
theorem blur_mirror : blur mirror = qbarConj := blur_still _

def cycG (p : Primes) : G →* ℤ_[p.val] :=
  (Units.coeHom _).comp ((cyc ℚ p).comp blur)

theorem cycG_apply (p : Primes) (g : G) : cycG p g = (cyc ℚ p (blur g)).val := rfl

theorem tendsto_cycG (p : Primes) (g : G) :
    Tendsto (fun n => (cyc ℚ p (g n)).val) haze (𝓝 (cycG p g)) :=
  (Units.continuous_val.comp (cyc_continuous ℚ p)).continuousAt.tendsto.comp (tendsto_blur g)

abbrev Tape := ℕ → Primes

scoped instance : DecidableEq Tape := Classical.decEq _

def tape (q : Primes) : Tape := fun _ => q

@[simp] theorem tape_apply (q : Primes) (n : ℕ) : tape q n = q := rfl

theorem tape_injective : Function.Injective tape := fun _ _ h => congrFun h 0

@[simp] theorem tape_inj {p q : Primes} : tape p = tape q ↔ p = q :=
  tape_injective.eq_iff

def grid (s : Finset Primes) : Finset Tape := s.image tape

def slice (S : Finset Tape) (n : ℕ) : Finset Primes := S.image (· n)

def Apart (q r : Tape) : Prop := ∀ᶠ n in haze, q n ≠ r n

def Away (q : Tape) (S : Finset Tape) : Prop := ∀ᶠ n in haze, q n ∉ slice S n

structure Valid (p : Primes) (S : Finset Tape) : Prop where
  mem : tape p ∈ S
  inj : ∀ᶠ n in haze, Set.InjOn (fun q : Tape => q n) S

structure Qualified (p : Primes) (S B : Finset Tape) : Prop where
  sub : B ⊆ S
  notMem : tape p ∉ B

def opposite (p : Primes) (S B : Finset Tape) : Finset Tape := S \ insert (tape p) B

variable {S S' B : Finset Tape} {s : Finset Primes} {p l : Primes} {q r : Tape}

theorem mem_grid : q ∈ grid s ↔ ∃ l ∈ s, tape l = q := Finset.mem_image

@[simp] theorem tape_mem_grid : tape p ∈ grid s ↔ p ∈ s := by simp [mem_grid]

theorem mem_slice {n : ℕ} : p ∈ slice S n ↔ ∃ q ∈ S, q n = p := Finset.mem_image

theorem apply_mem_slice (hq : q ∈ S) (n : ℕ) : q n ∈ slice S n :=
  mem_slice.mpr ⟨q, hq, rfl⟩

theorem mem_slice_of_tape (hp : tape p ∈ S) (n : ℕ) : p ∈ slice S n := apply_mem_slice hp n

theorem slice_mono (e : S ⊆ S') (n : ℕ) : slice S n ⊆ slice S' n := Finset.image_subset_image e

@[simp] theorem slice_grid (s : Finset Primes) (n : ℕ) : slice (grid s) n = s := by
  rw [slice, grid, Finset.image_image]; exact Finset.image_id

@[simp] theorem slice_insert (S : Finset Tape) (q : Tape) (n : ℕ) :
    slice (insert q S) n = insert (q n) (slice S n) := Finset.image_insert ..

@[simp] theorem slice_union (S S' : Finset Tape) (n : ℕ) :
    slice (S ∪ S') n = slice S n ∪ slice S' n := Finset.image_union ..

theorem apart_iff : Apart q r ↔ ¬q =ᶠ[haze] r := Ultrafilter.eventually_not

theorem Apart.symm (h : Apart q r) : Apart r q := h.mono fun _ => Ne.symm

theorem Apart.ne (h : Apart q r) : q ≠ r := by
  obtain ⟨n,hn⟩ := h.exists
  exact fun e => hn (congrFun e n)

theorem Away.apart (h : Away q S) (hr : r ∈ S) : Apart q r :=
  h.mono fun n hn e => hn (e ▸ apply_mem_slice hr n)

theorem away_iff : Away q S ↔ ∀ r ∈ S, Apart q r := by
  refine ⟨fun h _ hr => h.apart hr, fun h => ?_⟩
  filter_upwards [(eventually_all_finite S.finite_toSet).mpr h] with n hn
  rintro hq
  obtain ⟨r, hr, e⟩ := mem_slice.mp hq
  exact hn r hr e.symm

theorem away_or (q : Tape) (S : Finset Tape) : Away q S ∨ ∃ r ∈ S, q =ᶠ[haze] r := by
  rw [or_iff_not_imp_left, away_iff]
  simp [apart_iff]

theorem Away.notMem (h : Away q S) : q ∉ S := fun he => (h.apart he).ne rfl

theorem Away.mono (h : Away q S') (e : S ⊆ S') : Away q S :=
  away_iff.mpr fun _ hr => h.apart (e hr)

@[simp] theorem away_empty (q : Tape) : Away q ∅ := away_iff.mpr (by simp)

@[simp] theorem away_insert : Away q (insert r S) ↔ Apart q r ∧ Away q S := by
  simp [away_iff]

@[simp] theorem away_union : Away q (S ∪ S') ↔ Away q S ∧ Away q S' := by
  simp [away_iff, or_imp, forall_and]

@[simp] theorem away_grid : Away (tape p) (grid s) ↔ p ∉ s := by simp [Away]

theorem Valid.apart (h : Valid p S) (hq : q ∈ S) (hr : r ∈ S) (hne : q ≠ r) :
    Apart q r :=
  h.inj.mono fun _ hn e => hne (hn hq hr e)

theorem Valid.away (h : Valid p S) (hq : q ∈ S) (e : S' ⊆ S) (hn : q ∉ S') :
    Away q S' :=
  away_iff.mpr fun _ hr => h.apart hq (e hr) (fun he => hn (he ▸ hr))

theorem Valid.of_apart (h : tape p ∈ S)
    (ha : ∀ q ∈ S, ∀ r ∈ S, q ≠ r → Apart q r) : Valid p S := by
  refine ⟨h, ?_⟩
  simp only [Set.InjOn, SetLike.mem_coe]
  rw [eventually_all_finset]
  intro q hq
  rw [eventually_all_finset]
  intro r hr
  by_cases e : q = r
  · exact Eventually.of_forall fun _ _ => e
  · exact (ha q hq r hr e).mono fun _ hne he => (hne he).elim

theorem Valid.subset (h : Valid p S) (e : S' ⊆ S) (hm : tape p ∈ S') :
    Valid p S' :=
  ⟨hm, h.inj.mono fun _ hn => hn.mono e⟩

theorem Valid.insert (h : Valid p S) (hq : Away q S) : Valid p (insert q S) := by
  refine .of_apart (Finset.mem_insert_of_mem h.mem) ?_
  simp only [Finset.mem_insert]
  rintro q' (rfl | he) r (rfl | hr) hne
  · contradiction
  · exact hq.apart hr
  · exact (hq.apart he).symm
  · exact h.apart he hr hne

theorem Valid.grid (h : p ∈ s) : Valid p (grid s) := by
  refine ⟨tape_mem_grid.mpr h, Eventually.of_forall ?_⟩
  intro n q hq r hr he
  obtain ⟨a,_,rfl⟩ := mem_grid.mp hq
  obtain ⟨b,_,rfl⟩ := mem_grid.mp hr
  exact congrArg tape he

theorem Qualified.mono (h : Qualified p S B) (e : S ⊆ S') : Qualified p S' B :=
  ⟨h.sub.trans e, h.notMem⟩

theorem Qualified.empty : Qualified p S ∅ := ⟨Finset.empty_subset _, Finset.notMem_empty _⟩

theorem mem_opposite : q ∈ opposite p S B ↔ q ∈ S ∧ q ≠ tape p ∧ q ∉ B := by
  simp [opposite]

theorem Qualified.opposite : Qualified p S (opposite p S B) :=
  ⟨fun _ h => (mem_opposite.mp h).1, by simp [mem_opposite]⟩

theorem Qualified.opposite_opposite (h : Qualified p S B) :
    Patch.opposite p S (Patch.opposite p S B) = B := by
  ext q
  simp only [mem_opposite]
  constructor
  · rintro ⟨hq,hn,hb⟩
    by_contra hh
    exact hb ⟨hq,hn,hh⟩
  · intro hb
    exact ⟨h.sub hb, fun e => h.notMem (e ▸ hb), fun hh => hh.2.2 hb⟩

def Moving (q : Tape) : Prop := Tendsto q haze cofinite

def Returning (p : Primes) (q : Tape) : Prop :=
  Tendsto (fun n => ((q n).val : ℤ_[p.val])) haze (𝓝 1)

theorem Moving.apart (h : Moving q) (p : Primes) : Apart q (tape p) :=
  h.eventually (eventually_cofinite_ne p)

theorem Moving.away (h : Moving q) (s : Finset Primes) : Away q (grid s) := by
  simp only [away_iff, mem_grid]
  rintro r ⟨l,_,rfl⟩
  exact h.apart _

theorem moving_iff : Moving q ↔ ∀ p, Apart q (tape p) := by
  refine ⟨Moving.apart, fun hm s hs => ?_⟩
  have h : ∀ᶠ n in haze, ∀ p ∈ sᶜ, q n ≠ p :=
    (eventually_all_finite hs).mpr fun p _ => hm p
  exact h.mono fun n hn => of_not_not fun e => hn _ e rfl

theorem moving_or (q : Tape) : Moving q ∨ ∃ p, q =ᶠ[haze] tape p := by
  rw [or_iff_not_imp_left, moving_iff]
  simp [apart_iff]

theorem Returning.moving (h : Returning p q) : Moving q := by
  apply moving_iff.mpr
  intro l
  apply apart_iff.mpr
  intro e
  have he : (1 : ℤ_[p.val]) = l.val :=
    tendsto_nhds_unique (h.congr' (e.fun_comp fun t => (t.val : ℤ_[p.val]))) tendsto_const_nhds
  have : l.val = 1 := by exact_mod_cast he.symm
  exact l.prop.ne_one this

def DecAt (q : Tape) (g : G) : Prop :=
  ∀ᶠ n in haze, g n ∈ (ratPlace (q n)).decomp

def Inertia (q : Tape) (g : G) : Prop :=
  ∀ᶠ n in haze, g n ∈ (ratPlace (q n)).inertia

def frob (q : Tape) : G := fun n => (ratPlace (q n)).arithFrob

/-- Arithmetic Frobenius coset. -/
def Frob (q : Tape) (g : G) : Prop := Inertia q (g * (frob q)⁻¹)

variable {g h : G}

theorem DecAt.mul (hg : DecAt q g) (hh : DecAt q h) : DecAt q (g * h) :=
  hg.mp (hh.mono fun n hn hm => (ratPlace (q n)).decomp.mul_mem hm hn)

theorem DecAt.inv (hg : DecAt q g) : DecAt q (g⁻¹) :=
  hg.mono fun n => (ratPlace (q n)).decomp.inv_mem

theorem DecAt.still {x : Γ} (h : x ∈ (ratPlace p).decomp) : DecAt (tape p) (still x) :=
  Eventually.of_forall fun _ => h

theorem DecAt.blur (hg : DecAt (tape p) g) : blur g ∈ (ratPlace p).decomp :=
  (ratPlace p).isClosed_decomp.mem_of_tendsto (tendsto_blur _) hg

theorem Inertia.decAt (hg : Inertia q g) : DecAt q g :=
  hg.mono fun n hn => (ratPlace (q n)).inertia_le_decomp hn

theorem Inertia.one : Inertia q 1 :=
  Eventually.of_forall fun n => (ratPlace (q n)).inertia.one_mem

theorem Inertia.mul (hg : Inertia q g) (hh : Inertia q h) : Inertia q (g * h) :=
  hg.mp (hh.mono fun n hn hm => (ratPlace (q n)).inertia.mul_mem hm hn)

theorem Inertia.inv (hg : Inertia q g) : Inertia q (g⁻¹) :=
  hg.mono fun n => (ratPlace (q n)).inertia.inv_mem

theorem Inertia.congr (hg : Inertia q g) (e : q =ᶠ[haze] r) : Inertia r g :=
  (hg.and e).mono fun _ hn => hn.2 ▸ hn.1

theorem Inertia.still {x : Γ} (h : x ∈ (ratPlace p).inertia) : Inertia (tape p) (still x) :=
  Eventually.of_forall fun _ => h

theorem Inertia.blur (hg : Inertia (tape p) g) : blur g ∈ (ratPlace p).inertia :=
  (ratPlace p).isClosed_inertia.mem_of_tendsto (tendsto_blur _) hg

theorem Inertia.blur_eq_one (hg : Inertia q g) (hq : Moving q) : Patch.blur g = 1 := by
  apply tendsto_nhds_unique (tendsto_blur _)
  intro s hs
  have he : ∀ᶠ p in cofinite, ((ratPlace p).inertia : Set Γ) ⊆ s :=
    FPlace.eventually_inertia_subset hs
  exact (hg.and (hq.eventually he)).mono fun _ hn => hn.2 hn.1

theorem frob_apply (q : Tape) (n : ℕ) : frob q n = (ratPlace (q n)).arithFrob := rfl

@[simp]
theorem frob_tape (p : Primes) : frob (tape p) = still (ratPlace p).arithFrob := rfl

theorem Frob.frob (q : Tape) : Frob q (frob q) := by rw [Frob, mul_inv_cancel]; exact .one

theorem DecAt.frob (q : Tape) : DecAt q (frob q) :=
  Eventually.of_forall fun n => (ratPlace (q n)).arithFrob_mem_decomp

theorem Frob.decAt (h : Frob q g) : DecAt q g := by
  simpa using (Inertia.decAt h).mul (.frob q)

theorem Inertia.cycG_eq_one (hg : Inertia q g) (hq : Apart q (tape p)) : cycG p g = 1 := by
  apply tendsto_nhds_unique (tendsto_cycG p g) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hg, hq] with n hn hn'
  simp [cyc_inertia _ (show (ratPlace (q n)).p ≠ p from hn') hn]

theorem Frob.tendsto (h : Frob q g) (hq : Apart q (tape p)) :
    Tendsto (fun n => ((q n).val : ℤ_[p.val])) haze (𝓝 (cycG p g)) := by
  have e := Inertia.cycG_eq_one h hq
  have e' : cycG p g = cycG p (Patch.frob q) := by
    rw [← inv_mul_cancel_right g (Patch.frob q), map_mul, e, one_mul]
  rw [e']
  refine (tendsto_cycG _ _).congr' ?_
  filter_upwards [hq] with n hn
  exact cyc_arithFrob _ (show (ratPlace (q n)).p ≠ p from hn)

theorem Frob.returning_iff (h : Frob q g) (hq : Apart q (tape p)) :
    Returning p q ↔ cycG p g = 1 :=
  ⟨fun h' => tendsto_nhds_unique (h.tendsto hq) h',
   fun e => by simpa [Returning,e] using h.tendsto hq⟩

theorem Frob.cycG_eq_one (h : Frob q g) (hq : Returning p q) : cycG p g = 1 :=
  (h.returning_iff (hq.moving.apart _)).mp hq

def QuietOn (S : Finset Tape) {X : Type*} (f : G → X) (a : X) : Prop :=
  ∀ q, Away q S → ∀ g, Inertia q g → f g = a

variable {X : Type*} {f : G → X} {a : X}

theorem QuietOn.mono (h : QuietOn S f a) (e : S ⊆ S') : QuietOn S' f a :=
  fun _ hq => h _ (hq.mono e)

/-- Descend by checking the old tapes which aren't close. -/
theorem QuietOn.of_forall (h : QuietOn S f a)
    (h' : ∀ q ∈ S, Away q S' → ∀ g, Inertia q g → f g = a) : QuietOn S' f a := by
  intro q hq g hg
  rcases away_or q S with h0 | ⟨r,hr,e⟩
  · exact h q h0 g hg
  · exact h' r hr ((hq.and e).mono fun _ hn => hn.2 ▸ hn.1) g (hg.congr e)

theorem QuietOn.reduce (h : QuietOn S f a)
    (h' : ∀ q ∈ S, q ∉ S' → ∀ g, Inertia q g → f g = a) : QuietOn S' f a :=
  h.of_forall fun _ hq he => h' _ hq he.notMem

theorem QuietOn.cycG (h : tape p ∈ S) : QuietOn S (cycG p) 1 :=
  fun _ hq _ hg => hg.cycG_eq_one (hq.apart h)

theorem Quiet.one {w : Γ → X} (h : Quiet s w a) : w 1 = a := by
  obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset s
  exact h p hp _ (ratPlace p).inertia.one_mem

theorem Quiet.blur {w : Γ → X} (h : Quiet s w a) :
    QuietOn (grid s) (w ∘ Patch.blur) a := by
  intro q hq g hg
  rcases moving_or q with h0 | ⟨p,e⟩
  · rw [Function.comp_apply, hg.blur_eq_one h0, h.one]
  · exact h p (fun hp => apart_iff.mp (hq.apart (tape_mem_grid.mpr hp)) e)
      _ ((hg.congr e).blur)

theorem QuietOn.still (h : QuietOn (grid s) f a) : Quiet s (f ∘ still) a :=
  fun _ hp _ hg => h _ (away_grid.mpr hp) _ (.still hg)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
