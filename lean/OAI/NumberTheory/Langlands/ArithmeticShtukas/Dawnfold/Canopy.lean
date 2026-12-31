module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Launch

/-!
# Panel-centered binary test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold


open LatticeModifications Slot Filter FieldSetup Scope.Quake MGL
open scoped Ac
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

abbrev Paint (S : FieldSetup F) (p : Nat.Primes) :=
  S.clock.Panel → StringTag p

/-- One port and shape test. Coupled to another through contact. -/
structure Canopy (l : S.Scope p) (a : S.QuakeShape) where
  allows (t : Paint S p) (B : (a.play l t).Pair) : Prop
  left : Set (AutoSpace S.n F)
  right : Set (AutoSpace S.n F)
  f : (a.profile false).BoxIdx → ℝ

namespace Canopy

open CategoryTheory.Langlands

variable (c d : Canopy l a)

structure Relays (dc : ℝ) : Prop where
  move {t B t' B'} : c.allows t B → Grip dc B B' → d.allows t' B'
  left : c.left ⊆ d.left
  right : c.right ⊆ d.right
  native : Profile.Native p c.f
  native' : Profile.Native p d.f
  lt i : d.f i < c.f i

abbrev Row (t : Paint S p) (N : ℕ) :=
  Fin N → Pose (a.play l t)

abbrev wage (q : Gears) (L : Lot S) :=
  L.P.unit L.A q L.s L.x L.lens.micro

abbrev Pays (q : Gears) (L : Lot S) (b : ℝ) (N : ℕ) :=
  N * L.dose ≤ b * wage q L

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]
    {D : Vox R p C} {q : Gears}
def Test (D : Vox R p C) (q : Gears) (n : ℕ) (L M : Lot S)
    (t : Paint S p)
    (x : Sb (gen C (L.wire D ⊗ₒ M.wire D))) (b ε H : ℝ) : Prop :=
  ∀ B, c.allows t B → ∀ N N', Pays q L b N → Pays q M b N' →
  ∀ (P : Row t N) (Q : Row t N'),
    L.Staged n H c.f B P → M.Staged n H c.f B Q →
    (∀ i, (P i).pair.label ∈ c.left) → (∀ i, (Q i).pair.label ∈ c.right) →
    gap ((L.sum D H P).tensor (M.sum D H Q)) (genRed H x) / H ≤ ε * (wage q L * wage q M)

variable {c d} {n : ℕ} {dc b ε η : ℝ}

omit [GenericKit] in
private lemma prepay (hb : 0 < b) (hp : η < ε) :
    ∃ r > 0, η + r*b^2 < ε := by
  obtain ⟨r,hr,h⟩ := exists_between (div_pos (sub_pos.mpr hp) (pow_pos hb 2))
  exact ⟨r,hr,by linarith [(lt_div_iff₀ (pow_pos hb 2)).mp h]⟩

lemma roll {L M : Lot S} {t : ℤ → Paint S p} {x r}
    (g : c.Relays d dc)
    (bin : Binary D l a t L M x dc (r * (L.dose * M.dose)) n)
    (hr : 0 < r) (refine_gap : η + r*b^2 < ε)
    (far : ∃ᶠ k in atTop, ∀ H ≥ 1, d.Test D q n L M (t k) (x k) b η H) :
    ∀ᶠ H in atTop, c.Test D q n L M (t 0) (x 0) b ε H := by
  let e := wage q L * wage q M
  have ep : 0 < e := by unfold e wage; positivity
  let s := (ε - (η + r*b^2)) * e
  let dl : Slot.Depths p a := ⟨_,_,g.native,g.native',g.lt⟩
  filter_upwards [bin s (mul_pos (sub_pos.mpr refine_gap) ep), eventually_ge_atTop 1] with H test big
  intro B hB N N' u u' P Q sP sQ lP lQ
  obtain ⟨k,hfar,H',big',B',P',Q',grip,sP',sQ',mark,mark',cmp⟩ :=
    (far.and_eventually (test dl dl B N N' P Q sP sQ)).exists
  have bound := hfar H' (big.trans big') B' (g.move hB grip) N N' u u' P' Q' sP' sQ'
    (fun i => g.left ((mark i).label ▸ lP i)) (fun i => g.right ((mark' i).label ▸ lQ i))
  apply cmp.trans
  have pay : N * N' * (r * (L.dose * M.dose)) ≤ r*b^2*e := by
    calc
      _ = r * ((N*L.dose) * (N'*M.dose)) := by ring
      _ ≤ r * ((b * wage q L) * (b * wage q M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul u u'
          (mul_nonneg (Nat.cast_nonneg _) M.dose_pos.le)
          ((mul_nonneg (Nat.cast_nonneg _) L.dose_pos.le).trans u)) hr.le
      _ = _ := by unfold e; ring
  exact (add_le_add_left (add_le_add bound pay) _).trans (le_of_eq (by unfold s e; ring))


local notation "T" => Terrain l (fun _ => a)

/-- Canopy test on a terrain with homogeneous venue. -/
def Here (c : Canopy l a) (D : Vox R p C) (q : Gears) (n : ℕ)
    (A B : Badges) (z : Badge → ℕ) (t : T)
    (x : Sb (gen C (D.parcel S (A.withZoom z) ⊗ₒ D.parcel S (B.withZoom z)))) (b ε H : ℝ) : Prop :=
  (∀ s, t.venue.tag s = t.venue.tag 0) ∧
  c.Test D q n (lot t A z) (lot t B z) (t.venue.tag 0) x b ε H

variable [Subsingleton (Eval C)]

lemma spin (g : c.Relays d dc) (hp : η < ε) (hb : 0 < b) (ord : a.Ordinary)
    {I : Type} {U : UFrame I} {t : I → T} {t' : I → ℤ → T}
    {z : I → Badge → ℕ} {base : T} {A B : Badges}
    (vl : (Terrain.land t base z).Valid U A) (vr : (Terrain.land t base z).Valid U B)
    (e : ∀ᶠ i in U.f, t i = t' i 0)
    {x : ∀ i, ℤ → Sb (gen C
      (D.parcel S (A.withZoom (z i)) ⊗ₒ D.parcel S (B.withZoom (z i)) )) }
    (hot : Launches D U t' x dc)
    (far : ∀ᶠ i in U.f, ∃ᶠ k in atTop,
      (∀ s, (t' i k).venue.tag s = (t' i k).venue.tag 0) →
      ∀ H ≥ 1, d.Here D q n A B (z i) (t' i k) (x i k) b η H) :
    ∀ᶠ i in U.f, ∀ᶠ H in atTop, c.Here D q n A B (z i) (t i) (x i 0) b ε H := by
  have sl : Slot.Stable p U a (fun i => lot (t i) A (z i)) :=
    stable_visit vl (fun _ _ => rfl) (fun _ => ⊤)
  have sr : Slot.Stable p U a (fun i => lot (t i) B (z i)) :=
    stable_visit vr (fun _ _ => rfl) (fun _ => ⊤)
  obtain ⟨r,w,su,ad,h⟩ := hot
  obtain ⟨u,hu,less⟩ := prepay hb hp
  filter_upwards [h, su.binary U sl sr n u hu, e, far] with i hi ok eq far
  rw [eq] at ok ⊢
  obtain ⟨eng⟩ := hi.engine
  have apply := roll (q := q) g (ok ord D w ad (x i) hi.target _ dc eng) hu less
  refine (apply (far.mono ?_)).mono fun H h => ⟨hi.tag _,h⟩
  intro k fk H big
  have h := (fk (hi.tag k) H big).2
  unfold lot at h
  rw [hi.sched k] at h
  exact h

end Canopy

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
