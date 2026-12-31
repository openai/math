module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Rim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Equipped.BoxPulse

/-!
# Coins in the rim

Currency witness and its tag (through representatives). At
every price the full lattice has a residue map. Repeatedly
interpret mint expressions as tags, along T reps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh

open Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (m : ℕ) [NeZero m]

local notation "R" => rim B.bass T

abbrev Coins (d : ℕ →₀ Pole K) := T.copy (D.tower d).Full

abbrev mint {d} : Coins (D := D) T d →ₗ[T.target.R] (R).wire d :=
  (B.bass d).lat T

lemma mint_L {d} (x : Coins (D := D) T d) : mint B T x ∈ (R).L d := ⟨x,rfl⟩

def tag {d} (x : Coins (D := D) T d) (ω : T.Ω) : D.M (.pair m) :=
  ((D.tower d).proj m (T.rep x ω)).val

def Tab {d} (z : (R).wire d) (f : T.Ω → D.M (.pair m)) : Prop :=
  ∃ x, mint B T x = z ∧ tag T m x =ᶠ[T.env] f

structure Slides : Prop where
  rise {d v} (le : d ≤ v) (x : Coins (D := D) T d) :
    Tab B T m ((R).rise d v (mint B T x)) (tag T m x)

lemma tab {d} (x : Coins (D := D) T d) :
    Tab B T m (mint B T x) (tag T m x) :=
  ⟨x,rfl,EventuallyEq.refl _ _⟩

lemma tab_zero {d} : Tab B T m (d := d) 0 (fun _ => 0) := by
  refine ⟨0,map_zero _,?_⟩
  filter_upwards [T.rep_zero (X := fun _ => (D.tower d).Full)] with ω h
  simp [tag,h]

variable {B T m}
  {d} {x y : (rim B.bass T).wire d} {f g : T.Ω → D.M (.pair m)}

namespace Tab

lemma lattice (h : Tab B T m x f) : x ∈ (R).L d := by
  obtain ⟨x,rfl,_⟩ := h
  exact mint_L B T x

lemma mem (h : Tab B T m x f) :
    ∀ᶠ ω in T.env, f ω ∈ D.X (.pair m) d := by
  obtain ⟨x,rfl,e⟩ := h
  exact e.mono fun ω h => h ▸ ((D.tower d).proj m _).property

lemma uniq (h : Tab B T m x f) (k : Tab B T m x g) :
    f =ᶠ[T.env] g := by
  obtain ⟨x,rfl,e⟩ := h
  obtain ⟨y,h,d⟩ := k
  obtain rfl := (B.bass _).lat_injective T h
  exact e.symm.trans d

lemma change (h : Tab B T m x f) (e : f =ᶠ[T.env] g) : Tab B T m x g := by
  obtain ⟨x,rfl,a⟩ := h
  exact ⟨x,rfl,a.trans e⟩

lemma add (h : Tab B T m x f) (k : Tab B T m y g) :
    Tab B T m (x + y) (fun ω => f ω + g ω) := by
  obtain ⟨x,rfl,e⟩ := h
  obtain ⟨y,rfl,c⟩ := k
  refine ⟨_,map_add ..,?_⟩
  filter_upwards [T.rep_add x y,e,c] with ω h e c
  simp [← e, ← c, tag, h]

lemma sub (h : Tab B T m x f) (k : Tab B T m y g) :
    Tab B T m (x - y) (fun ω => f ω - g ω) := by
  obtain ⟨x,rfl,e⟩ := h
  obtain ⟨y,rfl,c⟩ := k
  refine ⟨_,map_sub ..,?_⟩
  filter_upwards [T.rep_sub x y,e,c] with ω h e c
  simp [← e, ← c, tag, h]

lemma rise (h : Tab B T m x f) (s : Slides B T m) {v} (le : d ≤ v) :
    Tab B T m ((R).rise d v x) f := by
  obtain ⟨x,rfl,e⟩ := h
  exact (s.rise le x).change e

lemma nat (h : Tab B T m x f) (n : ℕ) :
    Tab B T m (n • x) (fun ω => n • f ω) := by
  induction n with
  | zero => simpa using tab_zero B T m (d := d)
  | succ n ih => simp_rw [succ_nsmul]; exact ih.add h

lemma int (h : Tab B T m x f) (n : ℤ) :
    Tab B T m (n • x) (fun ω => n • f ω) := by
  rw [show n = n.toNat - ((-n).toNat : ℤ) by omega]
  simp only [sub_smul,natCast_zsmul]
  exact (h.nat _).sub (h.nat _)

lemma sum {J : Type} (t : Finset J) {z : J → (R).wire d} {f : J → T.Ω → D.M (.pair m)}
    (h : ∀ j, Tab B T m (z j) (f j)) :
    Tab B T m (∑ j ∈ t, z j) (fun ω => ∑ j ∈ t, f j ω) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tab_zero B T m (d := d)
  | @insert a t ht ih =>
    simp only [Finset.sum_insert ht]
    exact (h a).add ih

lemma killed (h : Tab B T m x f) :
    (∃ t ∈ (R).L d, x = m • t) ↔ ∀ᶠ ω in T.env, f ω = 0 := by
  let V := (D.tower d).Full
  obtain ⟨x,rfl,e⟩ := h
  suffices (∃ t, x = m • t) ↔ ∀ᶠ ω in T.env, f ω = 0 by
    rw [← this]
    constructor
    · rintro ⟨_,⟨t,rfl⟩,h⟩
      exact ⟨t, (B.bass _).lat_injective T (h.trans (map_nsmul (mint B T) m t).symm)⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_, mint_L B T t, map_nsmul ..⟩
  suffices (∃ t, x = m • t) ↔ ∀ᶠ ω in T.env, ∃ a, T.rep x ω = m • a by
    rw [this]
    refine eventually_congr (e.mono fun ω h => ?_)
    rw [← h, ← (B.bass_ok d).ker]
    exact Subtype.ext_iff
  constructor
  · rintro ⟨t,rfl⟩
    exact (ProLattice.rep_copy_nsmul T t m).mono fun ω h => ⟨_,h⟩
  · intro h
    have stab : D.E.Stable {p : V × V | p.1 = m • p.2} := by
      intro g p e
      exact (congrArg (g • ·) e).trans (smul_comm ..)
    obtain ⟨t,a⟩ := T.solve (fun _ => _) (.of_forall fun _ => stab) x h
    exact ⟨t, T.eq_of_eventually ((a.and (ProLattice.rep_copy_nsmul T t m)).mono
      fun ω ⟨h,e⟩ => Eq.trans h e.symm)⟩

end Tab

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh
