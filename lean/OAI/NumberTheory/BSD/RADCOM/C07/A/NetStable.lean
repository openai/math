module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
public import OAI.NumberTheory.BSD.RADCOM.C07.A.BandStable

/-!
# Stable cuts and spectators

`Sideline n B sh A x`: stable for bands and for the fans on
the set A of axes. Thus spectator relative to A.

`Invariant` from `Paired` signatures is equivalent, specifying axes
by a set of pairs.

In particular an event is a spectator relative to unused axes.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Net
open Set

variable {Λ L : Type*} [Lattice L]

/-- Band stable, and stable for packets on given axes. -/
structure Sideline (n : Net Λ L) (B : Box) (sh : Shape) (A : Finset (ℕ ⊕ ℕ)) (u : L) : Prop where
  band : n.toGrid.BandStable B u
  stable ⦃k⦄ : k ∈ A → FanStable n.lo n.hi (sh.width k) (n.packet k) u

variable {n : Net Λ L} {B b : Box} {sh : Shape} {p : Pairing Λ}
  {A C : Finset (ℕ ⊕ ℕ)} {s t : Finset ℕ}
  {rank : L → ℝ} {m : ℝ} {u v : L}

namespace Sideline

theorem mem (hu : n.Sideline B sh A u) : u ∈ Icc n.lo n.hi := hu.band.mem

theorem fam (hu : n.Sideline B sh A u) :
    FamStable n.lo n.hi A sh.width n.packet u :=
  ⟨hu.mem, fun hk => hu.stable hk⟩

theorem mono (hu : n.Sideline B sh A u) (hs : C ⊆ A) :
    n.Sideline B sh C u :=
  ⟨hu.band, fun _ hk => hu.stable (hs hk)⟩

theorem sup (hu : n.Sideline B sh A u) (hv : n.Sideline B sh A v) :
    n.Sideline B sh A (u ⊔ v) :=
  ⟨hu.band.sup hv.band, fun _ hk => (hu.stable hk).sup (hv.stable hk)⟩

theorem inf [IsModularLattice L] (hu : n.Sideline B sh A u) (hv : n.Sideline B sh A v) :
    n.Sideline B sh A (u ⊓ v) :=
  ⟨hu.band.inf hv.band, fun _ hk => (hu.stable hk).inf (hv.stable hk)⟩

theorem fjoin {ι : Type*} {S : Finset ι} {f : ι → L} (hu : n.Sideline B sh A u)
    (hf : ∀ i ∈ S, n.Sideline B sh A (f i)) :
    n.Sideline B sh A (fjoin u S f) :=
  fjoin_mem (fun _ _ => sup) hu hf

variable [SupSet L] [InfSet L]
  (hb : HasBoundsOn n.lo n.hi) {S : Set L} (hn : S.Nonempty)
  (hs : ∀ x ∈ S, n.Sideline B sh A x)
include hb hn hs

theorem sSup : n.Sideline B sh A (sSup S) :=
  ⟨.sSup hb hn (fun _ hx => (hs _ hx).band),
   fun _ hk => hb.fanStable_sSup hn (fun _ hx => (hs _ hx).stable hk)⟩

theorem sInf [IsModularLattice L] : n.Sideline B sh A (sInf S) :=
  ⟨.sInf hb hn (fun _ hx => (hs _ hx).band),
   fun _ hk => hb.fanStable_sInf hn (fun _ hx => (hs _ hx).stable hk)⟩

end Sideline

theorem Sideline.invariant (hu : n.Sideline B sh (p.axes s) u) :
    n.Invariant B sh p s u :=
  ⟨hu.band, fun _ hi => hu.stable (Pairing.inl_axes.mpr hi),
    fun _ hi => hu.stable (p.inr_j_axes hi)⟩

namespace Invariant

theorem sideline (hu : n.Invariant B sh p s u) : n.Sideline B sh (p.axes s) u := by
  refine ⟨hu.band, ?_⟩
  rintro (i|j) hk
  · exact hu.vert (Pairing.inl_axes.mp hk)
  · obtain ⟨i,hi,rfl⟩ := Pairing.inr_axes.mp hk
    exact hu.horiz hi

theorem mem (hu : n.Invariant B sh p s u) : u ∈ Icc n.lo n.hi := hu.band.mem

theorem mono (hu : n.Invariant B sh p s u) (hs : t ⊆ s) :
    n.Invariant B sh p t u :=
  (hu.sideline.mono (p.axes_mono hs)).invariant

theorem sup (hu : n.Invariant B sh p s u) (hv : n.Invariant B sh p s v) :
    n.Invariant B sh p s (u ⊔ v) :=
  (hu.sideline.sup hv.sideline).invariant

theorem inf [IsModularLattice L] (hu : n.Invariant B sh p s u) (hv : n.Invariant B sh p s v) :
    n.Invariant B sh p s (u ⊓ v) :=
  (hu.sideline.inf hv.sideline).invariant

end Invariant

namespace Basic

variable (h : n.Basic B sh)
include h

theorem sideline_lo (ha : A ⊆ sh.axes) : n.Sideline B sh A n.lo :=
  ⟨h.grid.band_lo, fun _ hk => (h.fan (ha hk)).stable_lo⟩
theorem sideline_hi (ha : A ⊆ sh.axes) : n.Sideline B sh A n.hi :=
  ⟨h.grid.band_hi, fun _ hk => (h.fan (ha hk)).stable_hi⟩

variable [IsModularLattice L]

theorem sideline_box (ha : A ⊆ sh.axes) (hb : b ≤ B) :
    n.Sideline B sh A (n.box b) :=
  ⟨h.grid.band_box hb, fun _ hk => (h.stable hb).stable (ha hk)⟩

variable [Nontrivial Λ] {k : ℕ ⊕ ℕ}

theorem band_packet (hk : k ∈ sh.axes) (g d) :
    n.toGrid.BandStable B (n.packet k g d) := by
  refine ⟨(h.fan hk).mem g d, ?_⟩
  intro l r sp
  refine (h.grid.compl sp).splits ((h.fan hk).mem g d) ?_
  rw [inf_comm, inf_comm (n.packet ..),
    ← (h.fan hk).sup_inf ((h.stable sp.left).stable hk) ((h.stable sp.right).stable hk),
    (h.grid.compl sp).sup]
  exact le_inf ((h.fan hk).le_hi ..) le_rfl

theorem sideline_packet (ha : A ⊆ sh.axes) (hk : k ∈ sh.axes) (hn : k ∉ A) (g d) :
    n.Sideline B sh A (n.packet k g d) :=
  ⟨h.band_packet hk g d,
    fun _ hi => h.fans.stable (ha hi) hk (ne_of_mem_of_not_mem hi hn) ..⟩


theorem sideline_anyRect (ha : A ⊆ sh.axes) {R : Rect Λ} (hr : R.Valid B sh.axes)
    (hd : Disjoint R.axes A) :
    n.Sideline B sh A (n.anyRect R) :=
  (h.sideline_box ha hr.sub).fjoin fun _ hk =>
    h.sideline_packet ha (hr.axes hk) (Finset.disjoint_left.mp hd hk) ..

/-- A rectangle with box of full height gives a projector on spectators:
taking the supremum with the rectangle then distributes over meets. -/
theorem compl_anyRect {R : Rect Λ} (hr : R.Valid B sh.axes) (hh : R.b.h = B.h) :
    ∃ y, IsComplOn n.lo n.hi (n.anyRect R) y ∧
      ∀ w, n.Sideline B sh R.axes w → SplitsAt (n.anyRect R) y w := by
  obtain ⟨y,_,hy,cy,sy⟩ := h.grid.compl_band_aux (n.Sideline B sh R.axes)
    (h.sideline_hi hr.axes) (fun _ => h.sideline_box hr.axes)
    (fun _ _ => Sideline.inf) hr.sub hh
  have : Nonempty L := ⟨n.hi⟩
  choose! Y hp using (fun i hi => (h.fan (hr.axes hi)).exists_pair (R.g i) (R.d i))
  obtain ⟨c,s⟩ := (h.fans.subset (show (R.axes : Set _) ⊆ _ from hr.axes)).fuse cy
    (h.sideline_box hr.axes hr.sub).fam hy.fam (S := R.axes) (X := fun i =>
      n.packet i (R.g i) (R.d i)) subset_rfl hp
  exact ⟨_, c, fun w hw => s hw.fam (sy _ hw.band)⟩

end Basic

variable [InfSet L] [SupSet L] [IsModularLattice L]

namespace Law

variable (h : n.Law B sh rank m p)
include h

omit [IsModularLattice L] in
theorem invariant_hi (ht : t ⊆ p.s) : n.Invariant B sh p t n.hi :=
  (h.sideline_hi (h.pairing.axes ht)).invariant

omit [IsModularLattice L] in
theorem invariant_lo (ht : t ⊆ p.s) : n.Invariant B sh p t n.lo :=
  (h.sideline_lo (h.pairing.axes ht)).invariant

theorem invariant_box (ht : t ⊆ p.s) (hb : b ≤ B) :
    n.Invariant B sh p t (n.box b) :=
  (h.sideline_box (h.pairing.axes ht) hb).invariant

variable [Nontrivial Λ] {r : Grant Λ} {ok : Grant Λ → Prop} {e : Event} {q : Test}

theorem sideline_rect (ha : A ⊆ sh.axes) (hs : s ⊆ p.s)
    (hd : Disjoint (p.axes s) A) (hr : r.Valid B s) :
    n.Sideline B sh A (n.rect p s r) := by
  rw [h.rect_eq hs]
  exact h.sideline_anyRect ha (hr.toRect h.pairing hs) hd

theorem sideline_span (ha : A ⊆ sh.axes) (hs : s ⊆ p.s)
    (hd : Disjoint (p.axes s) A) (ho : ∀ r, ok r → r.Valid B s) :
    n.Sideline B sh A (n.span p s ok) := by
  refine .sInf h.isRank.toHasBoundsOn (insert_nonempty ..) ?_
  rintro _ (rfl | ⟨r,hr,rfl⟩)
  · exact h.sideline_hi ha
  · exact h.sideline_rect ha hs hd (ho r hr)

theorem sideline_cone (ha : A ⊆ sh.axes) (hs : q.s ⊆ p.s)
    (hd : Disjoint (p.axes q.s) A) (hb : b ≤ B) :
    n.Sideline B sh A (n.cone b p q) :=
  h.sideline_span ha hs hd fun _ hr => hr.1.mono_box hb

theorem sideline_event (ha : A ⊆ sh.axes) (hs : s ⊆ p.s)
    (hd : Disjoint (p.axes s) A) (he : e.Valid B s) :
    n.Sideline B sh A (n.event B p e) := by
  induction e with
  | var a =>
    cases a with
    | cone q =>
      have hq := (Event.valid_cone.mp he).sub
      exact h.sideline_cone ha (hq.trans hs) (hd.mono_left (p.axes_mono hq)) le_rfl
    | box => exact h.sideline_box ha (Event.valid_box.mp he)
  | top => exact h.sideline_box ha le_rfl
  | bot => exact h.sideline_hi ha
  | sup _ _ ih jh =>
    obtain ⟨he,hf⟩ := Event.valid_sup.mp he
    exact (ih he).inf (jh hf)
  | inf _ _ ih jh =>
    obtain ⟨he,hf⟩ := Event.valid_inf.mp he
    exact (ih he).sup (jh hf)

theorem invariant_rect (ht : t ⊆ p.s) (hs : s ⊆ p.s)
    (hd : Disjoint s t) (hr : r.Valid B s) :
    n.Invariant B sh p t (n.rect p s r) :=
  (h.sideline_rect (h.pairing.axes ht) hs (h.pairing.axes_disjoint hs ht hd) hr).invariant

theorem invariant_span (ht : t ⊆ p.s) (hs : s ⊆ p.s)
    (hd : Disjoint s t) (ho : ∀ r, ok r → r.Valid B s) :
    n.Invariant B sh p t (n.span p s ok) :=
  (h.sideline_span (h.pairing.axes ht) hs (h.pairing.axes_disjoint hs ht hd) ho).invariant

theorem invariant_cone (ht : t ⊆ p.s) (hs : q.s ⊆ p.s)
    (hd : Disjoint q.s t) (hb : b ≤ B) :
    n.Invariant B sh p t (n.cone b p q) :=
  (h.sideline_cone (h.pairing.axes ht) hs (h.pairing.axes_disjoint hs ht hd) hb).invariant

theorem invariant_event (ht : t ⊆ p.s) (hs : s ⊆ p.s)
    (hd : Disjoint s t) (he : e.Valid B s) :
    n.Invariant B sh p t (n.event B p e) :=
  (h.sideline_event (h.pairing.axes ht) hs (h.pairing.axes_disjoint hs ht hd) he).invariant

theorem band_event (he : e.Valid B p.s) :
    n.toGrid.BandStable B (n.event B p e) :=
  (h.sideline_event (Finset.empty_subset _) (Finset.Subset.refl _) (by simp) he).band

theorem compl_rect (hs : s ⊆ p.s) (hr : r.Valid B s) (hh : r.b.h = B.h) :
    ∃ y, IsComplOn n.lo n.hi (n.rect p s r) y ∧
      ∀ w, n.Invariant B sh p s w → SplitsAt (n.rect p s r) y w := by
  rw [h.rect_eq hs]
  obtain ⟨y,c,sy⟩ := h.compl_anyRect (hr.toRect h.pairing hs) hh
  exact ⟨y,c,fun w hw => sy w hw.sideline⟩

end Law
end OAI.NumberTheory.BSD.RADCOM.Cones.Net
