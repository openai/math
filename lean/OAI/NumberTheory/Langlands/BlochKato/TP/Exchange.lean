module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Exchanging two cuts, even when not pair-regular

For a slot and two individually monic cuts `a,b`:
* ↑a monic modulo b iff ↑b monic modulo a.
* `Quiet i` is the LES criterion for vanishing of the cone at i.
  The two arrows have the same quiet degrees, even without the second
  monicity (e.g. after another leg is marked).

Internally pass both arrows through the common longer window
(slot modulo cut `a+b`); this avoids building double cones.

Used to transport inertia bounds even when the modified axis
is paid by the forest.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.DC

open Function

variable {R : Type} [Ring R]
  {A B A' B' P : DC R} {i : ℤ}

structure Hom.Quiet (f : A ⟶d B) (i : ℤ) : Prop where
  surj : Surjective (f.H i)
  inj : Injective (f.H (i + 1))

theorem Hom.Quiet.of_van {f : A ⟶d B}
    (ha : A.Van (i + 1)) (hb : B.Van i) : f.Quiet i :=
  ⟨fun _ => ⟨0, hb.elim ..⟩, fun _ _ _ => ha.elim ..⟩

theorem Hom.Quiet.of_quasi {f : A ⟶d B} {g : A' ⟶d B'}
    {u : A ⟶d A'} {v : B ⟶d B'}
    (h : g.Quiet i) (hu : u.Quasi) (hv : v.Quasi)
    (hc : g.comp u = v.comp f) : f.Quiet i := by
  have comm j x : g.H j (u.H j x) = v.H j (f.H j x) := by
    simpa using congrArg (fun t => Hom.H t j x) hc
  constructor
  · intro y
    obtain ⟨x, hx⟩ := h.surj (v.H i y)
    obtain ⟨x, rfl⟩ := (hu i).2 x
    exact ⟨x, (hv i).1 ((comm ..).symm.trans hx)⟩
  · intro x y e
    apply (hu _).1
    apply h.inj
    rw [comm, comm, e]

theorem Short.quiet_iff {f : A ⟶d P} {g : P ⟶d B}
    (s : Short f g) : f.Quiet i ↔ B.Van i := by
  constructor
  · intro h
    have hz (z : B.H i) : z = 0 := by
      have hd : s.δ i _ rfl z = 0 := h.inj (by
        rw [(s.exact_δ_H i _ rfl).apply_apply_eq_zero, map_zero])
      obtain ⟨y, rfl⟩ := ((s.exact_H_δ i _ rfl) z).mp hd
      obtain ⟨x, rfl⟩ := h.surj y
      exact (s.exact_H i).apply_apply_eq_zero x
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro h
    refine ⟨fun y => (s.exact_H i y).mp (h.elim ..), ?_⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (s.exact_δ_H i _ rfl x).mp hx
    rw [h.elim y 0, map_zero]

theorem Hom.Quiet.cross {a : A ⟶d P} {b : P ⟶d B} {a' : A' ⟶d P} {b' : P ⟶d B'}
    (q : (b'.comp a).Quiet i)
    (s : Short a b) (s' : Short a' b') : (b.comp a').Quiet i := by
  rcases q with ⟨surj, inj⟩
  rw [comp_H] at surj inj
  constructor <;> rw [comp_H]
  · intro y
    have hd : s.δ i _ rfl y = 0 := inj (by
      rw [LinearMap.comp_apply, (s.exact_δ_H i _ rfl).apply_apply_eq_zero, map_zero, map_zero])
    obtain ⟨p, rfl⟩ := (s.exact_H_δ i _ rfl y).mp hd
    obtain ⟨x, hx⟩ := surj (b'.H i p)
    rw [LinearMap.comp_apply] at hx
    obtain ⟨x', hx'⟩ := (s'.exact_H i (p - a.H i x)).mp (by rw [map_sub, hx, sub_self])
    exact ⟨x', by rw [LinearMap.comp_apply, hx', map_sub, (s.exact_H i).apply_apply_eq_zero, sub_zero]⟩
  · rw [injective_iff_map_eq_zero]
    intro x' hx
    obtain ⟨x, hx⟩ := (s.exact_H _ _).mp hx
    obtain rfl : x = 0 := inj (by rw [LinearMap.comp_apply, hx, (s'.exact_H _).apply_apply_eq_zero, map_zero])
    obtain ⟨y, rfl⟩ := (s'.exact_δ_H i _ rfl _).mp (by rw [← hx, map_zero])
    obtain ⟨x, rfl⟩ := surj y
    exact (s'.exact_H_δ i _ rfl).apply_apply_eq_zero _

end OAI.NumberTheory.Langlands.BlochKato.TP.DC

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K : Set D} {a b c : D}

/-- Splice two windows. -/
theorem splice_window (ha : 0 ≤ a) (hb : F.Monic K b) (hc : c = a + b) (d : D) :
    ∃ (i : F.To (insert a K) (d - b) (insert c K) d)
      (p : F.To (insert c K) d (insert b K) d), SES i.map.f p.map.f := by
  have hc0 : 0 ≤ c := hc ▸ add_nonneg ha hb.nonneg
  have hl : d - b ≤ d := sub_le_self _ hb.nonneg
  have he : d - b - a = d - c := by rw [sub_sub, hc, add_comm b]
  let i : F.To (insert a K) (d - b) (insert c K) d :=
    ⟨F.mono hl, by rw [F.den_insert ha, F.den_insert hc0, he]; exact sup_le_sup le_rfl (F.den_mono K hl)⟩
  have hcb : d - c ≤ d - b := he ▸ sub_le_self _ ha
  let p : F.To (insert c K) d (insert b K) d :=
    ⟨le_rfl, by rw [F.den_insert hc0, F.den_insert hb.nonneg]; exact sup_le_sup (F.mono hcb) le_rfl⟩
  have isq x : i.map.f ((F.cut K a _).f x) = (F.cut K c d).f ((F.up K hl).f x) := by
    exact ((F.to_res (Set.subset_insert ..) _).map_trans i x).trans
      ((F.to_up _ hl).map_trans (F.to_res (Set.subset_insert ..) _) x).symm
  have psq y : p.map.f ((F.cut K c d).f y) = (F.cut K b d).f y := by
    exact (F.to_res (Set.subset_insert ..) _).map_trans p y
  refine ⟨i, p, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x, rfl⟩ := F.cut_surj K a _ x
    rw [isq, F.exact_cut K hc0, F.exact_cut K ha]
    rintro ⟨y, hy⟩
    refine ⟨(F.up K he.ge).f y, hb.inj d ?_⟩
    rw [up_up, up_up, hy]
  · intro x
    constructor
    · obtain ⟨x, rfl⟩ := F.cut_surj K c d x
      rw [psq, F.exact_cut K hb.nonneg]
      rintro ⟨y, rfl⟩
      exact ⟨_, isq y⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := F.cut_surj K a _ y
      rw [isq, psq, (F.exact_cut K hb.nonneg d).apply_apply_eq_zero]
  · intro y
    obtain ⟨y, rfl⟩ := F.cut_surj K b d y
    exact ⟨_, psq y⟩

theorem quiet_exchange (ha : F.Monic K a) (hb : F.Monic K b) {d : D} {i : ℤ}
    (q : (F.up (insert a K) (sub_le_self d hb.nonneg)).Quiet i) :
    (F.up (insert b K) (sub_le_self d ha.nonneg)).Quiet i := by
  obtain ⟨u, v, s⟩ := splice_window ha.nonneg hb rfl d
  obtain ⟨u', v', s'⟩ := splice_window hb.nonneg ha (add_comm ..) d
  rw [← show v'.map.comp u.map = F.up _ _ from Hom.ext_apply (u.map_trans v')] at q
  rw [← show v.map.comp u'.map = F.up _ _ from Hom.ext_apply (u'.map_trans v)]
  exact q.cross (.ofSES s) (.ofSES s')

theorem Monic.exchange (ha : F.Monic K a) (hb : F.Monic K b)
    (h : F.Monic (insert a K) b) : F.Monic (insert b K) a where
  nonneg := ha.nonneg
  inj d := by
    obtain ⟨u, v, s⟩ := splice_window ha.nonneg hb rfl d
    obtain ⟨u', v', s'⟩ := splice_window hb.nonneg ha (add_comm ..) d
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, hx⟩ := (s.ex _).mp ((u'.map_trans v y).trans hy)
    have hz : x = 0 := h.inj d (by
      rw [map_zero]
      exact (u.map_trans v' x).symm.trans (by rw [hx, s'.zero]))
    exact s'.inj (by rw [map_zero, ← hx, hz, map_zero])

/-- To extend a regular set, check monicity of the new cut on every face.
Then all orders work. -/
theorem Reg.extend (h : F.Reg K) (ha : ∀ L ⊆ K, F.Monic L a) :
    F.Reg (insert a K) := by
  intro b hb L hs hn
  have hx : L \ {a} ⊆ K := fun x hx => Or.resolve_left (hs hx.1) hx.2
  by_cases hm : a ∈ L
  · have hb : b ∈ K := Or.resolve_left hb (by rintro rfl; contradiction)
    rw [← Set.insert_eq_of_mem hm, ← Set.insert_sdiff_singleton]
    exact Monic.exchange (h hb hx (fun z => hn z.1)) (ha _ hx) (ha _ (Set.insert_subset hb hx))
  · rw [Set.sdiff_singleton_eq_self hm] at hx
    rcases hb with rfl|hb
    · exact ha _ hx
    exact h hb hx hn

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
