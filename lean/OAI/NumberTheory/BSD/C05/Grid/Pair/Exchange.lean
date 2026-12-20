module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Coord

/-!
# Point and curve exchange

Faces of smaller dimension have larger independent sets, hence supply
free walls. Any two points are connected via a sequence of exchanges
through curves. We formulate this as a propagation lemma with an
arbitrary success predicate on points: remove a wall where the current
point and target disagree; one can cut the resulting curve by some wall
in the target, matching a new thickness; if one can do so maintaining
success, eventually success at the target follows.

See `Point.propagate`, `PCFace.conn`.

Also `DWidth.span_cost`, `DWidth.constant` since widths are spanned by wall costs,
for propagation along wall directions.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.C05
namespace DFace

variable {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {f g r p q : DFace ι} {w v : DWall ι} {t : ℝ}

theorem card_le_iff : f.support.card ≤ g.support.card ↔ g.dim ≤ f.dim := by
  have := dim_add_card f
  have := dim_add_card g
  omega

theorem card_eq_iff : f.support.card = g.support.card ↔ f.dim = g.dim := by
  simp only [le_antisymm_iff, card_le_iff]; exact and_comm

theorem dim_eq_of_support_eq (he : f.support = g.support) : f.dim = g.dim :=
  card_eq_iff.mp (congrArg _ he)

theorem dim_eq_support_eq (h : f.support ⊆ g.support) :
    f.dim = g.dim ↔ f.support = g.support :=
  ⟨fun he => Finset.eq_of_subset_of_card_le h (card_le_iff.mpr he.le),
    dim_eq_of_support_eq⟩

theorem Point.support_eq (hp : p.Point) (h : p.support ⊆ g.support) :
    p.support = g.support :=
  Finset.eq_of_subset_of_card_le h (card_le_iff.mpr (hp.le.trans (Nat.zero_le _)))

omit [∀ b, Finite (ι b)] in
theorem Subset.eq_of_support (h : f.Subset g) (hg : g.support ⊆ f.support) : f = g := by
  refine ext fun w => ?_
  by_cases hw : w ∈ f.support
  · exact (h _ hw).symm
  · have : w ∉ g.support := fun hn => hw (hg hn)
    rw [thick_zero hw, thick_zero this]

theorem Subset.eq_of_dim (h : f.Subset g) (he : f.dim = g.dim) : f = g :=
  h.eq_of_support ((dim_eq_support_eq h.support).mp he).ge

theorem Point.eq_of_subset (hp : p.Point) (h : p.Subset g) : p = g :=
  h.eq_of_support (hp.support_eq h.support).ge

theorem Point.not_free (hp : p.Point) (w) : ¬ p.Free w := by
  intro hw
  have := hw.dim_add zero_lt_one
  unfold Point at hp
  omega

theorem Cuts.curve_iff_point (h : f.Cuts g w t) : f.Curve ↔ g.Point := by
  simp [Curve, Point, ← h.dim]

theorem Cuts.curve (h : f.Cuts g w t) (hg : g.Point) : f.Curve :=
  h.curve_iff_point.mpr hg

theorem Cuts.point (h : f.Cuts g w t) (hf : f.Curve) : g.Point :=
  h.curve_iff_point.mp hf

theorem Cuts.curve_of_tiny (h : f.Cuts g w t) (hf : f.Tiny) : f.Curve := by
  unfold Tiny Curve at *
  rw [← h.dim] at *
  omega

theorem Curve.add (hf : f.Curve) (hw : f.Free w) (ht : 0 < t) : (f.add w t).Point :=
  (hw.cuts ht).point hf

theorem Point.erase (hp : p.Point) (hw : w ∈ p.support) : (p.erase w).Curve :=
  (cuts_erase hw).curve hp

theorem exists_point (ι : Bool → Type) [∀ b, Finite (ι b)] :
    ∃ p : DFace ι, p.Point :=
  ⟨coord (fun _ _ => 1), point_coord.mpr (fun _ _ => zero_lt_one)⟩

theorem exists_mem_free (hdim : g.dim < f.dim) : ∃ w ∈ g.support, f.Free w := by
  by_contra! h
  have hsub (b : Bool) : (g b).span ≤ (f b).span := by
    rw [Face.span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact not_not.mp (h ⟨b, u⟩ (mk_mem_support.mpr hu))
  have hle (b) : (g b).support.card ≤ (f b).support.card := by
    rw [← Face.finrank_span, ← Face.finrank_span]
    exact Submodule.finrank_mono (hsub b)
  apply hdim.not_ge
  rw [← card_le_iff, support_card, support_card]
  exact add_le_add (hle _) (hle _)

theorem exists_free (hdim : 0 < f.dim) : ∃ w, f.Free w := by
  obtain ⟨p, hp⟩ := exists_point ι
  obtain ⟨w, _, hw⟩ := exists_mem_free (hp.trans_lt hdim)
  exact ⟨w, hw⟩

theorem point_iff_not_free : p.Point ↔ ∀ w, ¬ p.Free w :=
  ⟨Point.not_free, fun h => by
    by_contra hp
    obtain ⟨w, hw⟩ := exists_free (Nat.pos_of_ne_zero hp)
    exact h w hw⟩

theorem Curve.exists_free (hf : f.Curve) : ∃ w, f.Free w :=
  DFace.exists_free (hf.symm ▸ Nat.zero_lt_one)

theorem Curve.exists_mem_free (hf : f.Curve) (hp : p.Point) :
    ∃ w ∈ p.support, f.Free w :=
  DFace.exists_mem_free (by rw [hp, hf]; decide)

/-- Extend by walls of a given basis, matching its thickness on new walls. -/
theorem extend_from_point (f : DFace ι) {p : DFace ι} (hp : p.Point) :
    ∃ q : DFace ι, q.Point ∧ f.Subset q ∧
      ∀ w ∈ q.support, w ∉ f.support → q.thick w = p.thick w := by
  induction hn : f.dim generalizing f with
  | zero => exact ⟨f, hn, .refl _, fun _ hw h => (h hw).elim⟩
  | succ n ih =>
    obtain ⟨w, hw, hfree⟩ := exists_mem_free (g := p) (f := f)
      (by rw [hp, hn]; exact Nat.succ_pos _)
    have cut := hfree.cuts (thick_pos hw)
    obtain ⟨q, hq, hs, ht⟩ := ih (f.add w (p.thick w)) (Nat.succ.inj (cut.dim.trans hn))
    refine ⟨q, hq, cut.subset.trans hs, fun v hv h => ?_⟩
    by_cases e : v = w
    · subst v; rw [hs _ cut.mem, cut.thick]
    · apply ht v hv
      rw [hfree.mem_support_add (thick_pos hw)]
      exact not_or.mpr ⟨e, h⟩

theorem extend_point (f : DFace ι) : ∃ p, DFace.Point p ∧ f.Subset p := by
  obtain ⟨q, hq⟩ := exists_point ι
  obtain ⟨p, hp, h, _⟩ := f.extend_from_point hq
  exact ⟨p, hp, h⟩

private def mismatch (r q : DFace ι) : Finset (DWall ι) :=
  r.support.filter (fun w => r.thick w ≠ q.thick w)

omit [∀ b, Finite (ι b)] in
private theorem mismatch_exchange (hw : w ∈ mismatch r q)
    (hv : v ∈ q.support) (hf : (r.erase w).Free v) :
    mismatch ((r.erase w).add v (q.thick v)) q ⊂ mismatch r q := by
  have ha : ∀ x ∈ mismatch ((r.erase w).add v (q.thick v)) q,
      x ≠ w ∧ x ∈ mismatch r q := by
    intro x hx
    rw [mismatch, Finset.mem_filter] at hx ⊢
    have hxv : x ≠ v := by
      rintro rfl
      exact hx.2 (hf.add_self (thick_pos hv).le)
    rw [hf.mem_support_add (thick_pos hv), or_iff_right hxv, mem_support_erase,
      add_of_ne _ hxv] at hx
    rw [erase_of_ne _ hx.1.1] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  exact ⟨fun x hx => (ha x hx).2, fun h => (ha _ (h hw)).1 rfl⟩

/-- To propagate goodness from `p` to `q`, it suffices that whenever `r` is
a good point and disagrees with `q` at a wall, goodness can be maintained
when replacing that wall with *some* free wall from `q`.
The predicate can encode constraints on walls and thicknesses. -/
theorem Point.propagate (hp : p.Point) (q : DFace ι)
    (Good : DFace ι → Prop) (start : Good p)
    (step : ∀ (r : DFace ι), r.Point → Good r →
      ∀ w ∈ r.support, r.thick w ≠ q.thick w →
        ∃ v ∈ q.support,
          (r.erase w).Free v ∧ Good ((r.erase w).add v (q.thick v))) :
    Good q := by
  induction hn : (mismatch p q).card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hs : p.Subset q
    · rwa [← hp.eq_of_subset hs]
    unfold Subset at hs
    push Not at hs
    obtain ⟨w, hw, he⟩ := hs
    have hm : w ∈ mismatch p q := Finset.mem_filter.mpr ⟨hw, he.symm⟩
    obtain ⟨v, hv, hf, hg⟩ := step p hp start w hw he.symm
    exact ih _ ((Finset.card_lt_card (mismatch_exchange hm hv hf)).trans_eq hn)
      ((hp.erase hw).add hf (thick_pos hv)) hg rfl

/-- To propagate goodness to every point, it suffices to retain goodness under
replacing one wall by any free wall with any positive thickness. -/
theorem Point.propagate_all (hp : p.Point)
    (Good : DFace ι → Prop) (start : Good p)
    (step : ∀ (r : DFace ι), r.Point → Good r →
      ∀ w ∈ r.support, ∀ v t, (r.erase w).Free v → 0 < t →
        Good ((r.erase w).add v t))
    (hq : q.Point) : Good q := by
  apply hp.propagate q Good start
  intro r hr hg w hw _
  obtain ⟨v, hv, hf⟩ := (hr.erase hw).exists_mem_free hq
  exact ⟨v, hv, hf, step r hr hg w hw v _ hf (thick_pos hv)⟩

end DFace

namespace PCFace

variable {ι : Bool → Type} [∀ b, Finite (ι b)]

theorem nonempty (ι : Bool → Type) [∀ b, Finite (ι b)] : Nonempty (PCFace ι) := by
  obtain ⟨p, hp⟩ := DFace.exists_point ι
  exact ⟨⟨p, hp.tiny⟩⟩

/-- Points and curves are connected by successive cuts (in either direction). -/
theorem conn {X : Sort*} (F : PCFace ι → X)
    (step : ∀ (f g : PCFace ι) (w t), f.val.Cuts g.val w t → F f = F g)
    (f g : PCFace ι) : F f = F g := by
  obtain ⟨p, hp⟩ := DFace.exists_point ι
  let x := F ⟨p, hp.tiny⟩
  have point (q : DFace ι) (hq : q.Point) : F ⟨q, hq.tiny⟩ = x := by
    refine hp.propagate_all (fun r => ∀ h, F ⟨r, h⟩ = x) (fun _ => rfl) ?_ hq hq.tiny
    intro r hr hg w hw v t hv ht h
    let a : PCFace ι := ⟨r.erase w, (hr.erase hw).tiny⟩
    exact (step a _ _ _ (hv.cuts ht)).symm.trans
      ((step a ⟨r, hr.tiny⟩ _ _ (DFace.cuts_erase hw)).trans (hg hr.tiny))
  have all (r : PCFace ι) : F r = x := by
    rcases DFace.tiny_iff.mp r.property with h|h
    · exact point r.val h
    obtain ⟨w, hw⟩ := h.exists_free
    exact (step r ⟨_, (h.add hw zero_lt_one).tiny⟩ _ _
      (hw.cuts zero_lt_one)).trans (point _ (h.add hw zero_lt_one))
  exact (all f).trans (all g).symm

end PCFace

end OAI.NumberTheory.BSD.C05

/-! ## Wall costs span -/

namespace OAI.NumberTheory.BSD

namespace Col

theorem span_sq (ι R : Type*) [Field R] [StarRing R] [TrivialStar R] [CharZero R]
    [Finite ι] :
    Submodule.span R (Set.range (fun c : Col ι => c.sq R)) = ⊤ := by
  classical
  let := Fintype.ofFinite ι
  let S := Submodule.span R (Set.range (fun c : Col ι => c.sq R))
  have base (c : Col ι) : c.sq R ∈ S := Submodule.subset_span ⟨c, rfl⟩
  let P (i j : ι) : Herm ι R :=
    if i = j then (axis i).sq R + (axis i).sq R
    else (pair i j).sq R - (axis i).sq R - (axis j).sq R
  have hP (i j : ι) : P i j ∈ S := by
    unfold P
    split
    · exact S.add_mem (base _) (base _)
    · exact S.sub_mem (S.sub_mem (base _) (base _)) (base _)
  have app (i j m n : ι) : P i j m n =
      ((axis i m : R) * (axis j n : R)) + ((axis j m : R) * (axis i n : R)) := by
    unfold P
    split
    · subst j; rw [Herm.add_apply, sq_apply]
    · rename_i h
      simp only [Herm.sub_apply, sq_apply, pair_apply h, Int.cast_add]
      ring
  apply top_le_iff.mp
  intro A _
  have sum_apply (f : ι → Herm ι R) (m n) :
      (∑ i, f i) m n = ∑ i, f i m n := by
    rw [Herm.mat_sum, Matrix.sum_apply]
  have he : (∑ i, ∑ j, (A i j / 2) • P i j) = A := by
    ext m n
    simp only [sum_apply, Herm.smul_apply, app, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    simp [axis_apply, apply_ite, A.symm n m]
  rw [← he]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (hP i j)

end Col

theorem Wall.span_sq (ι R : Type*) [Field R] [StarRing R] [TrivialStar R] [CharZero R]
    [Finite ι] :
    Submodule.span R (Set.range (fun w : Wall ι => w.sq R)) = ⊤ := by
  apply top_le_iff.mp
  rw [← Col.span_sq ι R]
  refine Submodule.span_mono ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨c.wall 0, rfl⟩

namespace C05
namespace DWidth

@[expose] def singleLin {ι : Bool → Type} (b : Bool) : Herm (ι b) ℝ →ₗ[ℝ] DWidth ι where
  toFun := single b
  map_add' := single_add b
  map_smul' r := single_smul r b

@[simp] theorem singleLin_apply {ι : Bool → Type} (b) (A : Herm (ι b) ℝ) :
    singleLin b A = single b A := rfl

theorem span_cost (ι : Bool → Type) [∀ b, Finite (ι b)] :
    Submodule.span ℝ (Set.range (DWall.cost (ι := ι))) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (DWall.cost (ι := ι)))
  have h (b : Bool) : ⊤ ≤ S.comap (singleLin b) := by
    rw [← Wall.span_sq _ ℝ, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact Submodule.mem_comap.mpr (Submodule.subset_span ⟨⟨b, w⟩, rfl⟩)
  have hs (b) (A : Herm (ι b) ℝ) : single b A ∈ S :=
    Submodule.mem_comap.mp (h b (Submodule.mem_top (x := A)))
  refine top_le_iff.mp ?_
  intro W _
  have e : W = pair (W false) (W true) := dpair_ext rfl rfl
  rw [e, pair_single_add]
  exact S.add_mem (hs _ _) (hs _ _)

variable {ι : Bool → Type} [∀ b, Finite (ι b)]

theorem propagate (P : DWidth ι → Prop)
    (step : ∀ W (w : DWall ι) (t : ℝ), P W → P (W + t • w.cost))
    {U} (hU : P U) (V) : P V := by
  have hmove (A : DWidth ι) : ∀ (t : ℝ) (W), P W → P (W + t • A) := by
    have ha : A ∈ Submodule.span ℝ (Set.range DWall.cost) := by rw [span_cost]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact fun t W => step W w t
    | zero => intro t W; rw [smul_zero, add_zero]; exact id
    | add x y _ _ hx hy =>
      intro t W h
      rw [smul_add, ← add_assoc]
      exact hy _ _ (hx _ _ h)
    | smul r x _ hx =>
      intro t W
      rw [smul_smul]
      exact hx _ W
  simpa using hmove (V - U) 1 U hU

theorem constant {X : Sort*} (F : DWidth ι → X)
    (step : ∀ W (w : DWall ι) (t : ℝ), 0 < t → F (W + t • w.cost) = F W)
    (U V) : F U = F V := by
  refine propagate (fun W => F W = F V) ?_ rfl U
  intro W w t h
  refine Eq.trans ?_ h
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · exact step _ _ _ ht
  · rw [zero_smul, add_zero]
  · simpa using (step (W + t • w.cost) w (-t) (neg_pos.mpr ht)).symm

end DWidth
end C05
end OAI.NumberTheory.BSD
