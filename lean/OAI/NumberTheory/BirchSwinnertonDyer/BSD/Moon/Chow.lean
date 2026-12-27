module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.CompactPoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Fiber

/-! Chow's lemma for reducing proper maps to towers (finite maps and projective lines). -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace BSD.Moon
open Land

variable {X Y U V W Z P : Land} {f : X ⟶ Y}

namespace Chow

/-!
A finite cover by affines. On each member, finitely many coordinates
separate points within fibers (`Sight.finite`). First construct some
nonempty open with finitely many coordinates, restricting to those
chosen coordinates on each member it meets.
-/

private structure Window (X : Land) where
  U : Land
  i : U ⟶ X
  op : Op i
  aff : IsAffine U.scm

private lemma cover (X : Land) :
    ∃ s : Finset (Window X), ∀ x : X.Pt, ∃ a ∈ s, x ∈ Set.range a.i := by
  choose V hv using fun a : Window X => a.op.et.locus
  have cov : Set.univ ⊆ ⋃ a, (V a : Set X.scm) := by
    intro z _
    obtain ⟨x, rfl⟩ := X.top_surjective z
    obtain ⟨D, hd, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x.top)
    let a : Window X := ⟨_, X.ι D, X.op_ι _, hd⟩
    have m : x ∈ Set.range a.i := by change x ∈ Set.range (X.ι D); rwa [range_ι]
    rw [hv] at m
    exact Set.mem_iUnion.mpr ⟨a, m⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun a => (V a).isOpen) cov
  refine ⟨s, fun x => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x.top))
  obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
  exact ⟨a, m, by rw [hv]; exact ha⟩

private def Agree (i : U ⟶ X) (j : V ⟶ X) (c : U ⟶ ruler) (d : V ⟶ ruler) : Prop :=
  ∀ a b, i a = j b → c a = d b

private def Good (f : X ⟶ Y) (j : V ⟶ X) (s : Finset (V ⟶ ruler)) (i : U ⟶ X) : Prop :=
  ∀ a b, a ≠ b → f (i a) = f (i b) →
    ∃ c d, d ∈ s ∧ Agree i j c d ∧ c a ≠ c b

private lemma Good.restrict {j : V ⟶ X} {s : Finset (V ⟶ ruler)} {i : U ⟶ X}
    (h : Good f j s i) (g : W ⟶ V) (t : Finset (W ⟶ ruler))
    (ht : ∀ d ∈ s, g ≫ d ∈ t) : Good f (g ≫ j) t i := by
  intro a b ne e
  obtain ⟨c, d, hd, ag, hc⟩ := h a b ne e
  exact ⟨c, g ≫ d, ht d hd, fun _ w => ag _ (g w), hc⟩

private lemma step (hf : Ft f) (x : Window X) (j : V ⟶ X) (ne : Nonempty V.Pt)
    (s : Finset (V ⟶ ruler)) :
    ∃ (W : Land) (g : W ⟶ V) (t : Finset (W ⟶ ruler)),
      Op g ∧ Nonempty W.Pt ∧ (∀ d ∈ s, g ≫ d ∈ t) ∧ Good f (g ≫ j) t x.i := by
  classical
  have := x.aff
  obtain ⟨s', separate⟩ := (Sight.affine (x.i ≫ f)).finite (x.op.ft.comp hf)
  obtain ⟨W, h, g, sq⟩ := x.op.ft.pb j
  by_cases nw : Nonempty W.Pt
  · refine ⟨W, g, s.image (g ≫ ·) ∪ s'.image (h ≫ ·), x.op.bc sq, nw,
      fun d hd => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd), ?_⟩
    intro a b n e
    obtain ⟨c, hc, m⟩ := separate a b n e
    refine ⟨c, h ≫ c, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc), ?_, m⟩
    intro u w eq
    exact congrArg c (x.op.injective (eq.trans (sq.apply w).symm))
  · let d : V ⟶ ruler := ofSection 0
    refine ⟨_, 𝟙 V, insert d s, .id _, ne, fun b hb => Finset.mem_insert_of_mem hb, ?_⟩
    intro a b n e
    obtain ⟨c, _, m⟩ := separate a b n e
    refine ⟨c, d, Finset.mem_insert_self .., ?_, m⟩
    intro u v eq
    obtain ⟨w, -⟩ := sq.exists_pt u v eq
    exact (nw ⟨w⟩).elim

private lemma preview (hf : Ft f) (ne : Nonempty X.Pt) (xs : Finset (Window X)) :
    ∃ (V : Land) (j : V ⟶ X) (s : Finset (V ⟶ ruler)),
      Op j ∧ Nonempty V.Pt ∧ ∀ x ∈ xs, Good f j s x.i := by
  classical
  induction xs using Finset.induction with
  | empty => exact ⟨_, 𝟙 X, ∅, .id _, ne, by simp⟩
  | @insert x _ _ ih =>
    obtain ⟨V, j, s, hj, nv, h⟩ := ih
    obtain ⟨W, g, t, hg, nw, ht, hx⟩ := step hf x j nv s
    refine ⟨W, g ≫ j, t, hg.comp hj, nw, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact (h y hy).restrict g t ht

/-! On closing up, coordinates still agree on overlaps. -/

private lemma Agree.extend {i : U ⟶ X} (hi : Op i) (q : Z ⟶ X) (k : V ⟶ Z)
    (den : IsDominant k.scm) (c : U ⟶ ruler) (w : Z ⟶ ruler)
    (ag : Agree i (k ≫ q) c (k ≫ w)) : Agree i q c w := by
  obtain ⟨P, a, b, sq⟩ := hi.ft.pb q
  obtain ⟨D, hd⟩ := ruler_mismatch (a ≫ c) (b ≫ w)
  obtain ⟨E, hE⟩ := ((P.op_ι D).comp (hi.bc sq)).et.locus
  intro u z e
  by_contra ne
  obtain ⟨p, rfl, rfl⟩ := sq.exists_pt u z e
  obtain ⟨t, rfl⟩ : p ∈ Set.range (P.ι D) := by rw [range_ι]; exact (hd p).mpr ne
  have ran (z : Z.Pt) : z ∈ Set.range (P.ι D ≫ b) ↔ z.top ∈ E := by rw [hE]; rfl
  obtain ⟨_, hz, v, rfl⟩ := den.denseRange.inter_open_nonempty E E.isOpen
    ⟨_, (ran _).mp ⟨t, rfl⟩⟩
  obtain ⟨v, rfl⟩ := V.top_surjective v
  obtain ⟨t', et⟩ := (ran (k v)).mpr (by rw [apply_top]; exact hz)
  let p := P.ι D t'
  have : p.top ∈ D := by
    have m : p ∈ Set.range (P.ι D) := ⟨_, rfl⟩
    rwa [range_ι] at m
  change b p = k v at et
  apply (hd p).mp this
  rw [comp_apply, comp_apply, et]
  exact ag (a p) v ((sq.apply p).trans (congrArg q et))

private lemma Good.mono {i : U ⟶ X} (hi : Op i) (q : Z ⟶ X) (k : V ⟶ Z)
    (r : Z ⟶ P) (p : P ⟶ Y) (e : q ≫ f = r ≫ p) (den : IsDominant k.scm)
    {s : Finset (V ⟶ ruler)} (h : Good f (k ≫ q) s i)
    (fac : ∀ d ∈ s, ∃ w, k ≫ r ≫ w = d)
    (z z' : Z.Pt) (hz : q z ∈ Set.range i) (hz' : q z' ∈ Set.range i)
    (eq : r z = r z') : q z = q z' := by
  obtain ⟨a, ha⟩ := hz
  obtain ⟨b, hb⟩ := hz'
  rw [← ha, ← hb]
  apply congrArg i
  by_contra n
  obtain ⟨c, d, hd, ag, ne⟩ := h a b n (by
    rw [ha, hb, ← comp_apply, ← comp_apply, e]
    exact congrArg p eq)
  obtain ⟨w, rfl⟩ := fac d hd
  have ag' := ag.extend hi q k den c (r ≫ w)
  exact ne (by rw [ag' a z ha, ag' b z' hb]; exact congrArg w eq)

lemma modify (hf : Proper f) (ne : Nonempty X.Pt) :
    ∃ (V Z : Land) (k : V ⟶ Z) (q : Z ⟶ X),
      Op k ∧ Op (k ≫ q) ∧ Nonempty V.Pt ∧ Beam q ∧ Beam (q ≫ f) := by
  obtain ⟨s, cov⟩ := cover X
  obtain ⟨V, j, t, hj, nv, good⟩ := preview hf.ft ne s
  obtain ⟨P, v, p, w, hp, fac⟩ := Beam.pack (j ≫ f) t
  obtain ⟨T, a, b, sq⟩ := hf.ft.pb p
  obtain ⟨g, ga, rfl⟩ := sq.exists_lift j v w.symm
  subst j
  obtain ⟨Z, k, c, hk, hc, rfl, den⟩ := hj.imm.of_comp.closure
  let q := c ≫ a
  let r := c ≫ b
  have e : q ≫ f = r ≫ p := by rw [Category.assoc, sq.w, Category.assoc]
  have hq : Beam q := (Beam.finite hc.finMap).comp (hp.bc sq.flip)
  refine ⟨V, Z, k, q, hk, hj, nv, hq, ?_⟩
  rw [e]
  suffices FinMap r from (Beam.finite this).comp hp
  have hr : Proper r := hc.proper.comp (hf.bc sq)
  apply FinMap.ofProper hr
  intro y
  classical
  choose i hi m using cov
  let assign (z : r ⁻¹' {y}) : {x // x ∈ s} := ⟨i (q z), hi _⟩
  suffices Function.Injective assign from Set.finite_coe_iff.mp (Finite.of_injective assign this)
  rintro ⟨z, hz⟩ ⟨u, hu⟩ eq
  refine Subtype.ext (hc.injective (sq.pt_ext ?_ (hz.trans hu.symm)))
  have ie : i (q z) = i (q u) := congrArg Subtype.val eq
  exact (good _ (hi (q z))).mono (i (q z)).op q k r p e den fac z u
    (m _) (by rw [ie]; exact m _) (hz.trans hu.symm)

end Chow

/-- Reduction of a property of proper maps to finite and projective-line cases.
The dévissage step: one can assume the property after

* restricting the source to a closed subset, and
* precomposing with some proper map having a section on the
  complementary open (open into the new source); this proper map
  also known to satisfy the property. -/
lemma proper_elim (P : ∀ ⦃X Y : Land⦄, (X ⟶ Y) → Prop)
    (finite : ∀ {X Y} {f : X ⟶ Y}, FinMap f → P f)
    (ray : ∀ {X Y} {f : X ⟶ Y}, IsP f → P f)
    (comp : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z},
      Proper f → Proper g → P f → P g → P (f ≫ g))
    (devissage : ∀ {X Y C V Z} {f : X ⟶ Y} {i : C ⟶ X} {k : V ⟶ Z} {q : Z ⟶ X},
      Proper f → Cl i → Op k → Proper q → Op (k ≫ q) →
      Set.range i = (Set.range (k ≫ q))ᶜ → P q → P (q ≫ f) → P (i ≫ f) → P f)
    (hf : Proper f) : P f := by
  have beam {X Y} {f : X ⟶ Y} (h : Beam f) : P f := by
    induction h with
    | finite hf => exact finite hf
    | ray hf => exact ray hf
    | comp hf hg ih ik => exact comp hf.proper hg.proper ih ik
  suffices ∀ S : Closeds X.scm, ∀ {W} (j : W ⟶ X), Cl j →
      Set.range j = {x | x.top ∈ S} → P (j ≫ f) by
    obtain ⟨S, h⟩ := (Cl.id X).locus
    exact this S (𝟙 _) (.id _) h
  intro S
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    intro W j hj eq
    have hp := hj.proper.comp hf
    cases isEmpty_or_nonempty W.Pt
    · apply finite
      apply FinMap.ofProper hp
      exact fun y => Set.toFinite _
    obtain ⟨V, Z, k, q, hk, hkq, ⟨v⟩, hq, hq'⟩ := Chow.modify hp ‹_›
    obtain ⟨C, i, hi, e⟩ := hkq.complement
    apply devissage hp hi hk hq.proper hkq e (beam hq) (beam hq')
    obtain ⟨T, eq'⟩ := (hi.comp hj).locus
    refine ih T ?_ (i ≫ j) (hi.comp hj) eq'
    have le : T ≤ S := by
      intro x hx
      obtain ⟨x, rfl⟩ := X.top_surjective x
      obtain ⟨c, rfl⟩ : x ∈ Set.range (i ≫ j) := by rw [eq']; exact hx
      have m : j (i c) ∈ Set.range j := ⟨_, rfl⟩
      rw [eq] at m
      exact m
    apply lt_of_le_of_ne le
    rintro rfl
    obtain ⟨c, hc⟩ : j (q (k v)) ∈ Set.range (i ≫ j) := by rw [eq', ← eq]; exact ⟨_, rfl⟩
    have m : q (k v) ∈ Set.range i := ⟨c, hj.injective hc⟩
    rw [e] at m
    exact m ⟨v, rfl⟩

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
