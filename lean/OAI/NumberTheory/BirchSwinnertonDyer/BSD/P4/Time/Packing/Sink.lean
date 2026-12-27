module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing.Rules

/-!
# Detect disjoint sums and color pieces with compensation

An atom in `Saved` permits adding a compensation monically and
subtracting the atom to get a cheap allowance. We can therefore
kill sections with lower inertia at sufficiently negative widths
on both axes, by the slot sequence. `Saved` tracks this conclusion
also through splitting (pay a guard at y) and through disjoint
sums. The transfer argument in Rules then reduces to negative x
shift only (`Pilot` from `Rudder`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat LegTwist QSlot
open scoped Cut

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}

inductive Saved (s : Seam) : ℝ → Seam → Prop
  | zero {h} : Saved s h 0
  | add {h u v} (hu : Saved s h u) (hv : Saved s h v)
      (r : apart u v) : Saved s h (u + v)
  | split {h H u v f} (pu : 0 ≤ u) (pv : 0 ≤ v) (cv : v.Compact)
      (r : apart v u) (pf : (0 : Pole) ≤ f)
      (test : costEdges v u f) (le : h + mass f ≤ H)
      (save : Saved s h (u + v)) : Saved s H u
  | atom {h u q a b} (pu : 0 ≤ u) (pq : 0 ≤ q) (cq : q.Compact)
      (r : apart q u) (allow : Allowance (s + q - u) a b)
      (ha : mass q + a ≤ h) (hb : mass (rev q) + b ≤ h) : Saved s h u

lemma Saved.nonneg {s u h} (k : Saved s h u) : 0 ≤ u := by
  induction k with
  | zero => exact le_rfl
  | add _ _ _ a b => exact add_nonneg a b
  | split pu => exact pu
  | atom pu => exact pu

private abbrev slab (W : WX C) {u : Seam} (pu : 0 ≤ u) : Cut W.S :=
  ⟨Ctrl.const W.b.u u, fun _ => pu⟩

private def halyard (x y : W.I) {u : Seam} (pu : 0 ≤ u) : Cut W.T :=
  edgeCut x y (slab W pu)

variable {x y : W.I} {u v : Seam}

private lemma hal {pu : 0 ≤ u} :
    (halyard x y pu).val = pair x y (Ctrl.constOrderHom W.b.u u) := rfl

private lemma hal_add (pu : 0 ≤ u) (pv : 0 ≤ v) :
    halyard x y (add_nonneg pu pv) = halyard x y pu + halyard x y pv :=
  Subtype.ext (by change _ = (halyard x y pu).val + (halyard x y pv).val; simp [hal])

variable (hw : W.Valid w) (ne : x ≠ y)
include hw ne

private lemma halves (pu : 0 ≤ u) (pv : 0 ≤ v)
    (cu : u.Compact) (cv : v.Compact) (r : apart v u)
    {f : Cut Pole} (test : costEdges v u f.val) :
    Regular (ship W w) [halyard x y pv, halyard x y pu] ∧
    Killed (cabin W w [halyard x y pv, halyard x y pu]) (tie y f) := by
  have eq {a : Seam} (p : 0 ≤ a) :
      halyard x y p = plainCut (seamCut x y (slab W p)) := rfl
  rewrite [eq, eq, show tie y f = plainCut (unaryCut y (frozen W f)) from rfl]
  exact rule hw (.costEdges ne (s := slab W pv) (t := slab W pu) (p := frozen W f)
    (Seam.Short.const _ cv) (Seam.Short.const _ cu) (fun _ => r) (fun _ => test))

private lemma hal_reg (pu : 0 ≤ u) (pv : 0 ≤ v)
    (cu : u.Compact) (cv : v.Compact) (r : apart v u) :
    Regular (ship W w) [halyard x y pv, halyard x y pu] :=
  let ⟨_, test⟩ := RefinesPole.exists_costEdges Pole (s := ⟨_, pv⟩) (t := ⟨_, pu⟩) cv cu r
  (halves hw ne pu pv cu cv r test).1

private lemma guard_reg (pu : 0 ≤ u) (cu : u.Compact) (f) :
    Regular (ship W w) [tie y f, halyard x y pu] := by
  let e : Crossing W := { x, y, ne, p := (slab W pu).val, nonneg := (slab W pu).2,
                            short := Seam.Short.const _ cu }
  rewrite [show halyard x y pu = e.cut from rfl]
  exact edge_against hw e y f

omit hw in
-- As in P2 Synthetic Stats.
private lemma big_pair {D : Twist W.I W.P W.S} {m a b}
    (allow : Allowance (D.seam x y) a b)
    (ha : a + m x ≤ D.width x)
    (hb : b + m y ≤ D.width y) :
    D.BigOn {x, y} m := by
  let c (i j : W.I) := if i = j then 0 else if i = x then a else b
  rw [Twist.bigOn_iff]
  refine ⟨c, ⟨?_, fun _ _ => Set.toFinite _⟩, ?_⟩
  · simp [c, ne, ne.symm, allow]; simpa using allow.rev
  · rw [show ({x, y} : Set W.I) = (({x, y} : Finset W.I) : Set W.I) by simp]
    simp only [SeamTuple.due_finset]
    simp [c, ne, ne.symm, ha, hb]

private lemma lower {d : W.T} {q} (r : Reg (ship W w) q)
    (hx : (-d.twist).BigOn {x} (W.margins hw d.leg))
    (hxy : (-(d - q).twist).BigOn {x, y} (W.margins hw (d - q).leg)) :
    EmptyAt (cabin W w [q]) d := by
  refine IsZero.of_iso ?_ (Γzero _ _).symm
  have f := W.flex_ord (.clear _) hw
  have a := f.lower hx
  have b := f.lower hxy
  rw [Kge_iff] at a b
  exact ((r.ses.mapRΓ.app d).exact₃ 0).isZero (a _ (by simp)) (b _ (by simp [ne]))

def draft (hw : W.Valid w) (d : W.T) (i : W.I) : Ctrl W.b.u ℝ :=
  d.twist.width i + W.margins hw d.leg i

private lemma atom {q s : Seam} {h : ℝ}
    (pu : 0 ≤ u) (cu : u.Compact) (pq : 0 ≤ q) (cq : q.Compact)
    (r : apart q u) {a b} (allow : Allowance (s + q - u) a b)
    (ha : mass q + a ≤ h) (hb : mass (rev q) + b ≤ h)
    (d : W.T) (hs : d.twist.seam x y = Ctrl.const W.b.u s)
    (hx : ∀ i, draft hw d x i ≤ -h) (hy : ∀ i, draft hw d y i ≤ -h) :
    EmptyAt (cabin W w [halyard x y pu]) d := by
  apply EmptyAt.pre (hal_reg hw ne pu pq cu cq r).head
  apply lower hw ne (q := halyard x y pu) (W.reg_edge _ hw _ _ _)
  all_goals simp [draft] at hx hy
  · rw [Twist.bigOn_singleton, hal]
    intro i
    simp [Twist.width_pair ne]
    linarith [hx i, allow.nonneg_left]
  · rw [hal, hal]
    apply big_pair ne (a := Ctrl.const W.b.u a) (b := Ctrl.const W.b.u b)
    · simp [ne, hs]
      rw [← neg_sub]
      exact allow.neg.map (GeoMap.const Pole Seam W.b.u)
    · intro i
      simp [Twist.width_pair ne]
      linarith [hx i, map_nonneg mass pu]
    · intro i
      simp [Twist.width_pair ne, ne.symm]
      linarith [hy i, map_nonneg mass (rev_nonneg.mpr pu)]

omit hw ne in
private lemma zero_cut (d : W.T) :
    EmptyAt (cabin W w [0]) d := by
  have k : Killed (cabin W w [0]) 0 := killed _ List.mem_cons_self
  have h := k.eq_zero (𝟙 d) (by simp)
  rw [CategoryTheory.Functor.map_id] at h
  have hz := (sections W.I _).map_isZero (IsZero.of_mono_eq_zero _ h)
  exact hz

private lemma sink_aux {h s} (save : Saved s h u) (c : u.Compact)
    (d : W.T) (hs : d.twist.seam x y = Ctrl.const W.b.u s)
    (hx : ∀ i, draft hw d x i ≤ -h) (hy : ∀ i, draft hw d y i ≤ -h) :
    EmptyAt (cabin W w [halyard x y save.nonneg]) d := by
  induction save generalizing d with
  | zero =>
    rw [show halyard x y (le_refl 0) = 0 from Subtype.ext (by simp [hal])]
    exact zero_cut d
  | atom pu pq cq r allow ha hb =>
    exact atom hw ne pu c pq cq r allow ha hb d hs hx hy
  | add hu hv r a b =>
    have cu := Seam.subcompact c hu.nonneg (le_add_of_nonneg_right hv.nonneg)
    have cv := Seam.subcompact c hv.nonneg (le_add_of_nonneg_left hu.nonneg)
    rw [hal_add hu.nonneg hv.nonneg]
    exact empty_add (hal_reg hw ne hu.nonneg hv.nonneg cu cv (Apart.symm r))
      (a cu d hs hx hy) (b cv d hs hx hy)
  | @split h H u v f pu pv cv r pf test le _ ih =>
    obtain ⟨a, b⟩ := halves hw ne pu pv c cv r (f := ⟨_, pf⟩) test
    apply empty_join a (guard_reg hw ne pu c ⟨_, pf⟩).head b
    rw [← hal_add, show (tie y ⟨_, pf⟩).val = peg y f from rfl]
    simp [draft] at hx hy
    apply ih (c.add cv)
    · simp [peg, hs]
    · intro i
      simp [draft, peg, ne]
      linarith [hx i, map_nonneg mass pf]
    · intro i
      simp [draft, peg, -Pole.mass_eq_width]
      linarith [hy i]

omit ne

/-- Certificate for detection at one endpoint.
`u` is the gap; `s` is the x-y seam of the initial twist.
`M` is an upper bound on both initial drafts. -/
structure Rudder (u s : Seam) (M L : ℝ) where
  compact : u.Compact
  h : ℝ
  saved : Saved s h u
  p : Cut Pole
  q : Cut Pole
  test : costPin (rev u) p.val q.val
  deep : M + h ≤ mass p.val
  fee : M + h + mass q.val ≤ L

lemma Rudder.pilot {u s M L} (r : Rudder u s M L)
    {e : Crossing W} {d : W.T} (he : ∀ i, e.p i = u)
    (hs : ∀ i, d.twist.seam e.x e.y i = s)
    (hx : ∀ i, draft hw d e.x i ≤ M)
    (hy : ∀ i, draft hw d e.y i ≤ M) :
    Pilot e w d L := by
  have hc : Covers e.rev w r.p r.q := covers_cost hw fun i => by
    change costPin (rev (e.p i)) _ _
    rw [he]
    exact r.test
  suffices h : Pilot e w d (M + r.h + mass r.q.val) from
    fun a b ha => h a b (ha.trans (neg_le_neg r.fee))
  refine pilot_of_transfer hw ?_ hc r.deep
  intro a b ha hb
  have eq : e.cut = halyard e.x e.y r.saved.nonneg :=
    congrArg (edgeCut e.x e.y) (Subtype.ext (by ext i : 2; exact he i))
  rw [deck, eq]
  apply sink_aux hw e.ne r.saved r.compact
  · rw [ride_seam]; ext i : 2; exact hs i
  · intro i
    specialize hx i
    simp [draft, ride_width, ride_leg, -Pole.mass_eq_width] at hx ⊢
    linarith
  · intro i
    specialize hy i
    simp [draft, ride_width, ride_leg, e.ne.symm, -Pole.mass_eq_width] at hy ⊢
    linarith

omit hw
lemma Saved.sum {s h} {ι : Type*} (l : Finset ι) {f : ι → Seam}
    (k : ∀ i ∈ l, Saved s h (f i))
    (d : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → apart (f i) (f j)) :
    Saved s h (∑ i ∈ l, f i) := by
  classical
  induction l using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i l hi ih =>
    have sub := Finset.subset_insert i l
    rw [Finset.sum_insert hi]
    refine .add (k i (by simp)) (ih (fun _ hj => k _ (sub hj))
      (fun _ hj _ ht => d _ (sub hj) _ (sub ht))) ?_
    rw [Seam.apart_def]
    intro z
    rw [show (∑ i ∈ l, f i) z = ∑ i ∈ l, f i z by simp]
    refine or_iff_not_imp_left.mpr fun hz => Finset.sum_eq_zero fun j hj => ?_
    exact ((Seam.apart_def ..).mp (d i (by simp) _ (sub hj) (by aesop)) z).resolve_left hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing
