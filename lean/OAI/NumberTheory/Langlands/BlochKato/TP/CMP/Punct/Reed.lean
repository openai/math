module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Seat

/-!
# From radial links to noise
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped _root_.Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a : ℝ}

abbrev reed (_F : Oven K) (X : Test) (i : ℕ) := Rail.voice K (X.tint i) (X.win i)

abbrev paid (A : Finset ℕ) (a : ℝ) (i j : ℕ) (p : Rail K) :=
  F.box A (F.spray A a - p.toll i j)

abbrev arm (X : Test) (a : ℝ) (i : ℕ) := F.paid X.face a i X.root (F.reed X i)

section
omit [Stabilizers K]

theorem paid_page (p : Rail K) : F.paid A a i j p ≤ F.page A a :=
  F.box_less (Eventually.of_forall (p.toll_nonneg _ _))

theorem paid_anti : Antitone (F.paid A a i j) := fun _ _ h =>
  F.box_mono le_rfl (Eventually.of_forall (sub_le_sub_left (Rail.toll_mono i j h) _))

variable {X : Test}

theorem noise_le {p} (h : ∀ i ∈ X.leaves, F.arm X a i ≤ p) :
    F.noise X (F.spray X.face a) ≤ p :=
  iSup₂_le fun _ hc => by obtain ⟨_,hi,rfl⟩ := hc; exact h _ hi

theorem arm_noise (hi : i ∈ X.leaves) :
    F.arm X a i ≤ F.noise X (F.spray X.face a) :=
  le_iSup₂_of_le _ (show _ ∈ X.cut K from ⟨_,hi,rfl⟩) le_rfl

theorem hush_arm (hi : i ∈ X.leaves) (ha : 0 ≤ a) {x} (hx : x ∈ F.arm X a i) :
    F.Hush X x :=
  ⟨_,ha,F.paid_page _ hx,F.arm_noise hi hx⟩

end

structure Beat (A : Finset ℕ) (i j : ℕ) : Prop extends F.Row A where
  hi : i ∈ A
  hj : j ∈ A
  sep : i ≠ j

namespace Beat

variable {F} [F.Oiled] (b : F.Beat A i j)
include b

omit [F.Oiled] [Stabilizers K] in
theorem both (g : F.Good (F.plus A) d) : F.Pair (F.plus A) d i j :=
  b.pair g b.hi b.hj b.sep

omit [F.Oiled] [Stabilizers K] in
theorem paid_pair (a) : F.Pair (F.plus A) (F.spray A a) i j :=
  b.both (b.good a).perm

theorem toll (p : Rail K) : F.Pass A (p.toll i j) :=
  p.tight.pass F.oil b.sub b.hi b.hj b.sep (b.ne b.hi)

theorem pay_perm (p : Rail K) :
    F.box (F.plus A) (F.spray A a - p.toll i j) = F.paid A a i j p :=
  ((b.good a).less (b.toll p)).with_perm

end Beat

variable {F}

omit [Stabilizers K] in
theorem Row.leaf {X : Fan} (b : F.Row X.face) (hi : i ∈ X.leaves) :
    F.Beat X.face i X.root :=
  ⟨b,(Finset.mem_erase.mp hi).2,X.rooted,(Finset.mem_erase.mp hi).1⟩

theorem reed_test (O : Octave K F.v) (X : Fan) (i) :
    F.reed X.test i = O.line Set.univ (X.win i) := rfl

end Oven

namespace Octave.Tile

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {v : Place ℚ} {O : Octave K v}
  (T U : O.Tile) (w : Win)

def Alone : Prop :=
  ∀ (k : ℤ), k ≠ 0 → ∀ x ∈ T.zone, ∀ y ∈ U.zone, x-y+k*v.period ∉ footprint w

variable {T U w}

theorem Alone.dark (h : T.Alone U w) : T.Obscure U ({T.mix U}ᶜ) w :=
  fun k f => h k (by rintro rfl; simp at f)

theorem split_wire :
    O.line univ w ≤ T.wire U w + O.line ({T.mix U}ᶜ) w := by
  intro z
  change O.line univ w z ≤ T.wire U w z + O.line ({T.mix U}ᶜ) w z
  by_cases h : O.tint z = T.mix U <;> simp [wire,O.line_val,h]

end Octave.Tile

namespace Oven.Stripe

open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} (S : Stripe O)
  {A B : Finset ℕ} {i j k l : ℕ} {a r t : ℝ} {d e : ℕ → Paint K} {x : F.Y}

theorem keeps_paid (b : F.Beat A i j) (p) : (S.band A).Keeps (F.paid A a i j p) :=
  S.keeps_box ((b.good a).less (b.toll p))

theorem quiet {X : Test} (p : F.Row X.face) (h : F.Hush X x) :
    F.Hush X ((S.band X.face).op x) := by
  obtain ⟨a,u,v,g⟩ := h
  refine ⟨a,u,S.keeps_box (p.good a) v,?_⟩
  have e : F.noise X (F.spray X.face a) ≤
      (F.noise X (F.spray X.face a)).comap (S.band X.face).op :=
    F.noise_le fun _ hi _ t => F.arm_noise hi (S.keeps_paid (p.leaf hi) _ t)
  exact e g

abbrev voice (i j) := (S.tile i).wire (S.tile j)
abbrev chord (i j) := (S.tile i).key i * (S.tile j).key j

section
variable (b : F.Beat A i j) {w : Win}
include b

theorem band_pair : S.band A ≤ S.chord i j :=
  Key.le_mul (S.through b.hi (b.ne b.hi)) (S.through b.hj (b.ne b.hj))

theorem absent (h : (S.tile i).Obscure (S.tile j) Set.univ w) (hx : x ∈ F.page A a) :
    (S.band A).op x ∈ F.paid A a i j (O.line Set.univ w) := by
  rw [←b.pay_perm]
  exact h.absent (b.paid_pair a)
    ⟨_,(b.good a).with_perm.ge (S.keeps_box (b.good a) hx),Key.after (S.band_pair b) _⟩

theorem spread (h : (S.tile i).Alone (S.tile j) w) (hx : x ∈ F.paid A a i j (S.voice i j w)) :
    (S.band A).op x ∈ F.paid A a i j (O.line Set.univ w) := by
  rw [←b.pay_perm]
  exact h.dark.compare (b.paid_pair a) split_wire
    ⟨_,(b.pay_perm _).ge (S.keeps_paid b _ hx),Key.after (S.band_pair b) _⟩

variable {J : Finset ℕ} (R : F.Room O J) (p : A ⊆ J)
include p

theorem perch_link :
    S.perch A a ⊓ S.rope (R.mark i) (R.mark j) r =
      S.net (F.plus A) (S.lift A a) i j r := by
  rw [S.perch_rope b.toRow, R.val (p b.hi), R.val (p b.hj)]
  · rw [R.val (p b.hi)]; exact b.hi
  · rw [R.val (p b.hj)]; exact b.hj
  · exact fun e => b.sep (R.inj (p b.hi) (p b.hj) e)

theorem tight (h : (S.tile i).Tall (S.tile j) r w) (ha : 0 ≤ a) :
    S.all.part (F.paid A a i j (O.line Set.univ w)) ≤ S.rope (R.mark i) (R.mark j) r := by
  obtain ⟨t,_,s⟩ := S.raise_pole b.toRow ha
  have m := b.both (S.lift_good b.toRow t)
  rintro _ ⟨x,hx,rfl⟩
  have u : x ∈ F.paid A a i j (S.voice i j w) :=
    F.paid_anti (O.line_mono (Set.subset_univ _) le_rfl) hx
  have v := (s.less (m.toll _)).cast b.perm ((b.pay_perm _).ge u)
  apply ((S.perch_link (a := t) b R p).ge.trans inf_le_right)
  rw [←Key.through (S.anti b.perm)]
  exact S.through_net m (spawn (refl _) (refl _) h (Key.mem_part _ v))

theorem slack (h : (S.tile i).Short (S.tile j) r w) (hr : 0 < r)
    (hx : x ∈ F.folio .laurent A) (hy : S.all.op x ∈ S.rope (R.mark i) (R.mark j) r) :
    ∃ a, 0 ≤ a ∧ (S.band A).op x ∈ F.paid A a i j (O.line Set.univ w) := by
  obtain ⟨t,ht,u⟩ := S.hoist b.toRow hx
  obtain ⟨a,ha,s⟩ := S.lower_post b.toRow ht
  have m := b.both (S.lift_good b.toRow t)
  rw [←Key.through (S.anti b.sub)] at hy
  have g := S.reflects_net m u ((S.perch_link b R p).le ⟨Key.mem_part _ u,hy⟩)
  have v := h.contact m hr g
  have y := (b.pay_perm _).le ((s.less (m.toll _)).cast b.perm v)
  exact ⟨a,ha,by simpa [Key.idem] using S.spread b h.alone y⟩

end

variable {X : Fan}

theorem heard (p : F.Row X.face) (hx : x ∈ F.folio .laurent X.face)
    (h : ¬ F.Hush X.test ((S.band X.face).op x)) (hi : i ∈ X.leaves) :
    ¬ (S.tile i).Obscure (S.tile X.root) Set.univ (X.win i) := by
  obtain ⟨a,u,v⟩ := F.pages hx
  exact fun y => h (F.hush_arm (X := X.test) hi u (S.absent (p.leaf hi) y v))

def tinted (X : Fan) : Test := ⟨X,fun i => O.single ((S.tile i).mix (S.tile X.root))⟩

omit [F.Oiled] in
theorem tinted_le : S.tinted X ≤ X.test := ⟨le_rfl,by simp [X.test_labels]⟩

omit [F.Oiled] in
theorem tinted_color {g} (h : g ∈ (S.tinted X).labels) (hi : i ∈ X.face) (hj : j ∈ X.face) :
    O.color (g i * (g j)⁻¹) = (S.tile i).hue / (S.tile j).hue := by
  have l {k} (hk : k ∈ X.face) :
      O.color (g k * (g X.root)⁻¹) = (S.tile k).hue / (S.tile X.root).hue := by
    by_cases e : k = X.root
    · simp [e]
    exact h _ (mem_erase.mpr ⟨e,hk⟩)
  rw [show g i * (g j)⁻¹ = (g i * (g X.root)⁻¹) / (g j * (g X.root)⁻¹) by rw [div_eq_mul_inv,mul_inv_rev,inv_inv, mul_assoc, inv_mul_cancel_left],
    map_div,l hi,l hj,div_div_div_cancel_right]

theorem tinted_hush (p : F.Row X.face)
    (g : ∀ i ∈ X.leaves, (S.tile i).Alone (S.tile X.root) (X.win i))
    (h : F.Hush (S.tinted X) x) :
    F.Hush X.test ((S.band X.face).op x) := by
  obtain ⟨a,u,v,d⟩ := h
  have e : F.noise (S.tinted X) (F.spray X.face a) ≤
      (F.noise X.test (F.spray X.face a)).comap (S.band X.face).op :=
    F.noise_le fun _ hi _ t =>
      F.arm_noise (X := X.test) hi (S.spread (p.leaf hi) (g _ hi) t)
  exact ⟨a,u,S.keeps_box (p.good _) v,e d⟩

namespace Exhibit

variable {S} {J : Finset ℕ} {R : F.Room O J}
  (D : S.Exhibit R) (p : X.face ⊆ J)
include p

theorem fine (w : D.rig.ι → ℝ)
    (g : ∀ i ∈ X.leaves, (S.tile i).Tall (S.tile X.root)
      (w (D.rig.B.mark i) + w (D.rig.B.mark X.root)) (X.win i))
    (h : F.Hush X.test x) :
    D.rig.photo x ∈ (D.rig.B.kern w X.face).map D.rig.incl := by
  obtain ⟨a,u,_,d⟩ := h
  rw [D.photo]
  suffices F.noise X.test (F.spray X.face a) ≤
      ((D.rig.B.kern w X.face).map D.rig.incl).comap S.all.op from this d
  refine F.noise_le fun i hi => Submodule.map_le_iff_le_comap.mp ?_
  have b := (R.mono p).leaf hi
  apply (S.tight b R p (g i hi) u).trans
  rw [←D.links]
  exact Submodule.map_mono (D.rig.D.le_clique (D.rig.B.marked b.hi) (D.rig.B.marked b.hj) w)

theorem coarse (hi : i ∈ X.leaves)
    (g : (S.tile i).Short (S.tile X.root) r (X.win i)) (hr : 0 < r)
    (hx : x ∈ F.folio .laurent X.face)
    (h : D.rig.photo x ∈
      (D.rig.D.K (D.rig.B.mark i) (D.rig.B.mark X.root) r).map D.rig.incl) :
    F.Hush X.test ((S.band X.face).op x) := by
  rw [D.photo,D.links] at h
  obtain ⟨_,u,v⟩ := S.slack ((R.mono p).leaf hi) R p g hr hx h
  exact F.hush_arm hi u v

end Exhibit

end Oven.Stripe
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
