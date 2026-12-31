module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Column
public import OAI.NumberTheory.Langlands.AF.Covers

/-!
# Lifting columns through an exact faithful functor

It suffices to lift at high widths, compatibly with the radices; at lower widths use a
pullback square to lift the object. Any remaining liftability of arrows then follows
by radix comparison to higher widths and cancellation. This file handles a single low
width and lifting all radices up to sufficiently high widths.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D : Ac} {F : AF C D}
    {X Y Z : C} {x y z : D} {i : Mor (F X) x} {j : Mor (F Y) y} {k : Mor (F Z) z}

theorem Covers.neg {f : Mor X Y} {u : Mor x y} (h : F.Covers i j f u) :
    F.Covers i j (-f) (-u) :=
  ⟨h.src,h.tgt,by rw [F.map_neg,Mor.neg_seq,h.eq,Mor.seq_neg]⟩

@[expose] def bipCmp (F : AF C D) {x y : D} (i : Mor (F X) x) (j : Mor (F Y) y) :
    Mor (F (bip X Y)) (bip x y) :=
  (F.bipIso X Y).hom ≫ₐ bip.map i j

private theorem bip_cmp (hi : i.IsIso) (hj : j.IsIso) : (F.bipCmp i j).IsIso :=
  ((F.bipIso X Y).trans (bip.iso hi.iso hj.iso)).hom_isIso

theorem Covers.fst (hi : i.IsIso) (hj : j.IsIso) : F.Covers (F.bipCmp i j) i bip.fst bip.fst :=
  ⟨bip_cmp hi hj,hi,by simp [bipCmp]⟩

theorem Covers.bip_lift {f : Mor X Y} {g : Mor X Z} {u : Mor x y} {v : Mor x z}
    (h : F.Covers i j f u) (h' : F.Covers i k g v) :
    F.Covers i (F.bipCmp j k) (bip.lift f g) (bip.lift u v) := by
  refine ⟨h.src,bip_cmp h.tgt h'.tgt,?_⟩
  rw [bipCmp,← Mor.seq_assoc,F.bipIso_lift,bip.map,bip.seq_lift,bip.seq_lift]
  simp [h.eq,h'.eq]

theorem Covers.bip_desc {f : Mor X Z} {g : Mor Y Z} {u : Mor x z} {v : Mor y z}
    (h : F.Covers i k f u) (h' : F.Covers j k g v) :
    F.Covers (F.bipCmp i j) k (bip.desc f g) (bip.desc u v) := by
  refine ⟨bip_cmp h.src h'.src,h.tgt,?_⟩
  apply (F.bipIso X Y).inv_isIso.cancel_left.mp
  rw [← Mor.seq_assoc,F.bipIso_desc,bipCmp,Mor.seq_assoc]
  simp [bip.map_eq_desc,bip.desc_seq,h.eq,h'.eq]

variable [Abel C] [Abel D]

theorem Covers.kernel {g : Mor Y Z} {u : Mor x y} {v : Mor y z} (h : F.Covers j k g v)
    (hf : F.Exact) (m : u.Monic) (e : ExactA u v) :
    ∃ p, F.Covers p j g.ker.incl u := by
  let t := F.map g.ker.incl ≫ₐ j
  have a : ExactA t v :=
    (hf.map_exact g.exact_ker).of_iso (IsoA.refl _) h.src.iso h.tgt.iso
      (Mor.aid_seq t).symm h.eq
  have b := (hf.map_monic g.ker.incl_monic).seq h.src.monic
  let α := b.iso m (a.range.trans e.range.symm)
  exact ⟨α.hom,α.hom_isIso,h.src,(Mor.Monic.iso_hom ..).symm⟩

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Column

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {F : AF C D}
  {B : Column D} {s : Set ℝ} {P : Set Nat.Primes} {p q : Nat.Primes}
  {K : C → Prop}

theorem Regular.lift (h : B.Regular P s) (up : ∀ ⦃x y⦄, x ∈ s → x ≤ y → y ∈ s)
    (hf : F.Exact) (faith : F.Faithful) (hp : p ∈ P) (hq : q ∈ P) (d : p ≠ q)
    (stable : ∀ {X Y : C}, K X → ∀ f : Mor (bip X X) Y, K f.ker.obj)
    {X : ℝ → C} (i : ∀ w, Mor (F (X w)) (B w)) (b : ℝ)
    (hb : ∀ w, w ∈ s → b < w → K (X w))
    (liftable : ∀ {u w r}, u ∈ s → b < u → u ≤ w → r ∈ P →
      F.Liftable (i u) (i w) (B.rad r u w))
    {u} (hu : u ∈ s) :
    ∃ (A : C) (j : Mor (F A) (B u)), K A ∧ j.IsIso ∧
      ∀ {r w}, b < w → u ≤ w → r ∈ P → F.Liftable j (i w) (B.rad r u w) := by
  obtain ⟨v,uv,bv⟩ : ∃ v, u ≤ v ∧ b < v := ⟨max u (b+1),le_max_left ..,
    lt_max_of_lt_right (lt_add_one _)⟩
  have hv := up hu uv
  have vv : v ≤ v + v - u := le_sub_iff_add_le.mpr (by gcongr)
  have exact := h.square hp hq d hu uv uv (w := v + v - u)
    (by rw [sub_right_comm (v+v), add_sub_cancel_right])
  have mon : (bip.lift (B.rad p u v) (B.rad q u v)).Monic := by
    apply Mor.Monic.of_seq (g := bip.fst)
    rw [bip.lift_fst]; exact h.monic hp hu uv
  obtain ⟨f,sf⟩ := liftable hv bv vv hq
  obtain ⟨g,sg⟩ := liftable hv bv vv hp
  obtain ⟨j,t⟩ := (sf.bip_desc sg.neg).kernel hf mon exact
  refine ⟨_, j,stable (hb v hv bv) _,t.src,?_⟩
  have a := (t.seq (.fst sf.src sg.src)).liftable
  rw [bip.lift_fst] at a
  intro r w bw uw hr
  have vw : v ≤ v+w-u := le_sub_iff_add_le.mpr (by gcongr)
  have wv : w ≤ v+w-u := le_sub_iff_add_le.mpr (by rw [add_comm w]; gcongr)
  exact AF.Liftable.of_post (by
    rw [← h.comm hp hr hu uv uw (w := v+w-u) (by rw [sub_right_comm (v+w),add_sub_cancel_right])]
    exact a.seq (liftable hv bv vw hr)) (liftable (up hu uw) bw wv hp)
    faith (h.monic hp (up hu uw) wv)


@[expose, instance_reducible]
def map (A : Column C) (F : AF C D) : Column D where
  obj w := F (A w)
  rad p u v := F.map (A.rad p u v)

theorem Regular.map {A : Column C} (h : A.Regular P s) (hf : F.Exact) :
    (A.map F).Regular P s where
  self hp hw := by simp [Column.map,h.self hp hw]
  trans hp hu l m := by simp only [Column.map, ← F.map_seq,h.trans hp hu l m]
  comm hp hq hu l m e := by simp only [Column.map, ← F.map_seq,h.comm hp hq hu l m e]
  monic hp hu l := hf.map_monic (h.monic hp hu l)
  square hp hq d hu l m e := by
    refine (hf.map_exact (h.square hp hq d hu l m e)).of_iso
      (IsoA.refl _) (F.bipIso ..) (IsoA.refl _) ?_ ?_
    · rw [F.bipIso_lift]
      exact (Mor.aid_seq _).symm
    · apply (F.bipIso ..).inv_isIso.cancel_left.mp
      simp [Column.map,F.bipIso_desc]

theorem Regular.mono (h : B.Regular P s) {t : Set ℝ} (l : t ⊆ s) : B.Regular P t where
  self hp hw := h.self hp (l hw)
  trans hp hu := h.trans hp (l hu)
  comm hp hq hu := h.comm hp hq (l hu)
  monic hp hu := h.monic hp (l hu)
  square hp hq d hu := h.square hp hq d (l hu)

end OAI.NumberTheory.Langlands.FundamentalCurve.Column
