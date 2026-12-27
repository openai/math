module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Tint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Labels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight

/-!
# Coloring labels by multipliers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

variable {d D : ℕ} {g h : Γ}

def read (u : Paint d) : Γ := (chip_onto u).choose

theorem read_mem (u : Paint d) : read u ∈ gSub := (chip_onto u).choose_spec.1
theorem chip_read (u : Paint d) : chip d (read u) = u := (chip_onto u).choose_spec.2

theorem chip_flip (d) (g : Γ) : chip d (flip g) = star (chip d g) := by
  rw [flip, chip_mul, chip_mul, chip_conj, skewPaint_conj, one_mul, map_one, mul_one]

def Through (T : Tint R) (d : ℕ) : Prop :=
  ∀ {g h}, g ∈ gSub → h ∈ gSub → chip d g = chip d h → T.val g = T.val h

variable {T : Tint R}

theorem Through.more (ht : Through T d) [NeZero D] (e : d ∣ D) : Through T D := by
  intro g h hg hh he
  exact ht hg hh (by rw [← dropPaint_chip e, he, dropPaint_chip])

theorem Through.eq (ht : Through T d) (hg : g ∈ gSub) :
    T.val (read (chip d g)) = T.val g := ht (read_mem _) hg (chip_read _)

theorem Through.mul (ht : Through T d) (hg : g ∈ gSub) (u : Paint d) :
    T.val (read (chip d g * u)) = T.val g * T.val (read u) := by
  rw [← T.product hg]
  exact ht (read_mem _) (mul_mem hg (read_mem _)) (by
    rw [chip_read, chip_mul, chip_read, skewPaint_pos hg])

theorem Through.starred (ht : Through T d) (u : Paint d) :
    T.val (read (star u)) = star (T.val (read u)) := by
  rw [← T.vic (read_mem u), ← ht.eq (flip_mem (read_mem u)), chip_flip, chip_read]

theorem Through.drop (ht : Through T d) [NeZero D] (e : d ∣ D) (u : Paint D) :
    T.val (read u) = T.val (read (dropPaint e u)) :=
  ht (read_mem _) (read_mem _) (by rw [chip_read, ← dropPaint_chip e, chip_read])

variable [TopologicalSpace R]

open Filter Topology

section Height
omit [Palette]

def height (p : Primes) (t n : ℕ) : ℕ := t * p.val ^ n

variable {p : Primes} {t t' : ℕ}

instance [NeZero t] {n} : NeZero (height p t n) := by unfold height; infer_instance

theorem dvd_height (p : Primes) (t n) : t ∣ height p t n := dvd_mul_right ..

theorem height_mono (p : Primes) (t) {m n} (h : m ≤ n) :
    height p t m ∣ height p t n :=
  mul_dvd_mul_left _ (pow_dvd_pow _ h)

end Height
variable {p : Primes} {t t' : ℕ}

structure Sight (p : Primes) (T : Tint R) (t : ℕ) : Prop where
  continuous : Continuous T.val
  factors : ∀ {g h}, g ∈ gSub → h ∈ gSub → beta p g = beta p h →
    chip t g = chip t h → T.val g = T.val h

theorem Sight.mono [NeZero t'] (ht : Sight p T t) (e : t ∣ t') :
    Sight p T t' :=
  ⟨ht.continuous, fun hg hh hb he => ht.factors hg hh hb
    (by rw [← dropPaint_chip e, he, dropPaint_chip])⟩

theorem Sight.move [TopologicalSpace S] (ht : Sight p T t)
    {f : R →+* S} (hf : Continuous (gMap f)) :
    Sight p (T.move f) t :=
  ⟨hf.comp ht.continuous, fun hg hh hb he => congrArg (gMap f) (ht.factors hg hh hb he)⟩

theorem Sight.eventually [NeZero t] [DiscreteTopology R] (ht : Sight p T t) :
    ∀ᶠ n in atTop, Through T (height p t n) := by
  let s n := {x : Γ × Γ | x.1 ∈ gSub ∧ x.2 ∈ gSub ∧
    chip (height p t n) x.1 = chip (height p t n) x.2}
  have cl n : IsClosed (s n) := by
    apply (gSub.isClosed.preimage continuous_fst).inter
    apply (gSub.isClosed.preimage continuous_snd).inter
    exact isClosed_eq ((lc_chip _).continuous.comp continuous_fst)
      ((lc_chip _).continuous.comp continuous_snd)
  have a : Antitone s := fun i j h x hx =>
    ⟨hx.1,hx.2.1,by rw [← dropPaint_chip (height_mono p t h), hx.2.2, dropPaint_chip]⟩
  have op : IsOpen {x : Γ × Γ | T.val x.1 = T.val x.2} :=
    (isOpen_discrete {x : Gauss R × Gauss R | x.1 = x.2}).preimage
      (ht.continuous.prodMap ht.continuous)
  obtain ⟨n,hn⟩ := Tight.compact_directed s cl a.directed_ge op (by
    intro x hx
    refine ht.factors (hx 0).1 (hx 0).2.1 (redLabel_ext p (fun k => ?_)) ?_
    · rw [redLabel_beta, redLabel_beta, ← val_chip, ← val_chip,
        ← dropPaint_chip (show p.val ^ k ∣ height p t k from dvd_mul_left ..),
        (hx k).2.2, dropPaint_chip]
    rw [← dropPaint_chip (dvd_height p t 0), (hx 0).2.2, dropPaint_chip])
  filter_upwards [eventually_ge_atTop n] with k hk
  exact fun {g h} hg hh he => @hn (g,h) (a hk ⟨hg, hh, he⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
