module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Lift
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel
import Mathlib.Order.Filter.Finite

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Filter

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
variable {E : Type} [AddCommGroup E] [Module R E]
variable (t : Bar P S B) (g : t.Wind)
variable (X : Twist P S → Submodule R E) (M : Twist P S → Submodule R V)

local notation "D" => Twist P S

variable {t g X M}

lemma Fueled.killed (f : t.Fueled X g) (r : Pair) {p q} (pq : t.Arms p q)
    (i : ℕ) (hi : i ∈ r.ends) (z : D) (hz : t.High z)
    (wi : g.cap ≤ t.bed.w z r.i) (wj : g.cap ≤ t.bed.w z r.j) :
    ∀ᶠ a : g.Pin in atTop, t.sat X (z + stitch r p + stitch r q) ≤
      two (t.sat X) (z + stitch r p + stitch r q + mark i a.1) (stitch r p) (stitch r q) := by
  obtain ⟨a,ha,h⟩ := f.kill r pq z hz wi wj i hi
  have h := f.toSeed.pair (stitch_nonneg.mpr pq.lp) (stitch_nonneg.mpr pq.lq)
    (mark_nonneg.mpr (g.positive ha))
    ((t.null_stitch ..).mpr pq.np) ((t.null_stitch ..).mpr pq.nq) (t.null_mark _ _) hz h
  exact (eventually_ge_atTop (⟨a,ha⟩ : g.Pin)).mono fun b hb =>
    h.trans (two_mono sat_mono (add_le_add le_rfl (mark_le_mark.mpr (show a ≤ b.1 from hb))) _ _)

namespace Start

lemma dies_null (h : Start g X M) {d : D} (nd : t.Null d) : Dies g M d := by
  intro r p q pq i hi x hx
  let a := stitch (P := P) r p
  let b := stitch (P := P) r q
  have nz : t.Null (d-a-b) :=
    (nd.sub ((t.null_stitch ..).mpr pq.np)).sub ((t.null_stitch ..).mpr pq.nq)
  obtain ⟨s,hs,go⟩ := h.toLift.test_high h.ok hx _ nz
    (Finsupp.single r.i g.cap + Finsupp.single r.j g.cap)
    (add_nonneg (Finsupp.single_nonneg.mpr g.nonneg) (Finsupp.single_nonneg.mpr g.nonneg))
  have high : ∀ᶠ u : g.Pin in atTop, ∀ t' ∈ s, t.sat X (d+rect t') ≤
      two (t.sat X) (d + mark i u.1 + rect t') a b := by
    rw [eventually_all_finset]
    intro t' ht'
    obtain ⟨hz,w⟩ := hs t' ht'
    apply (h.toFueled.killed r pq i hi _ hz
      (by simpa [r.ne] using w r.i) (by simpa [r.ne.symm] using w r.j)).mono
    intro u hu
    rw [show d-a-b+rect t'+a+b=d+rect t' by abel] at hu
    rwa [add_right_comm d (mark i _)]
  refine high.mono fun u hu => go _ _ fun t' ht' => ?_
  specialize hu t' ht'
  rw [two, add_sub_right_comm, add_sub_right_comm _ _ b] at hu
  exact hu

end Start

lemma Fueled.div_hi (f : t.Fueled X g) (r : Pair) (a : g.Pin)
    (d : D) (hz : t.High (d - mark r.i a.1))
    (wj : g.cap ≤ t.bed.w (d - mark r.i a.1) r.j) :
    ∀ᶠ ε in g.tiny, ε ≤ g.cap →
      ∀ p, 0 ≤ p → p ∈ t.null → t.bed.mass (turn p) ≤ ε →
      ∀ b, 0 ≤ b → t.bed.pole b = t.bed.mass p →
      t.sat X d ≤ two (t.sat X) (d + mark r.i b) (mark r.i a.1) (stitch r p) := by
  refine (f.pad r a.2 _ hz).mono fun ε hi εc p hp np mp b hb mb => ?_
  let z := d - mark r.i a.1
  let e := z + mark r.i b - stitch r p
  have w (i : ℕ) (ij : i ≠ r.j) : t.bed.w e i = t.bed.w z i := by
    simp [e, Bed.w_add, Bed.w_sub, ij, mb]
  have he : t.High e := by
    refine ⟨(hz.1.add (t.null_mark _ _)).sub ((t.null_stitch ..).mpr np), fun i => ?_⟩
    by_cases ij : i = r.j
    · subst i
      simp [e, Bed.w_add, Bed.w_sub, r.ne.symm]
      exact mp.trans (εc.trans wj)
    · rw [w i ij]; exact hz.2 i
  specialize hi e he (fun k hk => (w k (by rintro rfl; simp at hk)).symm) p hp np mp
  have h := f.toSeed.pair (a := mark r.i a.1) (b := stitch r p) (c := 0)
    (mark_nonneg.mpr (g.positive a.2)) (stitch_nonneg.mpr hp) le_rfl
    (t.null_mark _ _) ((t.null_stitch ..).mpr np) t.null_zero he (by rw [add_zero,add_zero]; exact hi)
  rw [add_zero, show e + mark r.i a.1 + stitch r p = d + mark r.i b by dsimp [e,z]; abel] at h
  exact (sat_mono (le_add_of_nonneg_right (mark_nonneg.mpr hb))).trans h

omit [Turn S] in
lemma two_lower (m : Monotone M) (d a b c : D) (hb : 0 ≤ b) (ac : Meet M a c)
    (cov : M (d+c-b) ≤ two M (d+c-b) a c) :
    M d ⊓ two M (d+c) a b ≤ two M d a b := by
  rintro x ⟨hx,h⟩
  obtain ⟨y,hy,z,hz,hx'⟩ := Submodule.mem_sup.mp h
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (cov hz)
  rw [show d+c-b-c=d-b by abel] at hv
  have hu' := m (sub_le_sub_right (sub_le_self (d+c) hb) a) hu
  refine Submodule.mem_sup.mpr ⟨y+u, ac (d-a) ⟨?_, ?_⟩, v,hv,by rwa [add_assoc]⟩
  · rw [sub_add_cancel]
    have hyu : y+u=x-v := by rw [← hx']; abel
    rw [hyu]
    exact (M d).sub_mem hx (m (sub_le_self d hb) hv)
  · rw [← add_sub_right_comm]
    exact (M _).add_mem hy hu'

lemma Start.div_null (h : Start g X M) {d : D} (nd : t.Null d) : Divides g M d := by
  intro r a x hx
  have nz : t.Null (d - mark r.i a.1) := nd.sub (t.null_mark _ _)
  obtain ⟨s,hs,go⟩ := h.toLift.test_high h.ok hx _ nz (Finsupp.single r.j g.cap)
    (Finsupp.single_nonneg.mpr g.nonneg)
  have high := (eventually_all_finset s).mpr fun u hu =>
    h.toFueled.div_hi r a (d + rect u)
      (by rw [add_sub_right_comm]; exact (hs u hu).1)
      (by rw [add_sub_right_comm]; simpa using (hs u hu).2 r.j)
  refine high.mono fun ε hi εc p hp np mp => ?_
  obtain ⟨b,hb,mb,ab⟩ := g.anchor _ (by simpa using h.ok.bed.mass_mono hp : 0 ≤ t.bed.mass p)
  have k : x ∈ two M (d + mark r.i b) (mark r.i a.1) (stitch r p) := by
    refine go _ _ (fun u hu => ?_)
    specialize hi u hu εc p hp np mp b hb mb
    rw [add_right_comm d, two, add_sub_right_comm, add_sub_right_comm _ _ (stitch r p)] at hi
    exact hi
  refine two_lower h.rise _ _ _ _ (stitch_nonneg.mpr hp)
    (h.meet _ _ (h.toSeed.sat_mark_meet _ (g.positive a.2) hb (ab _ a.2)))
    (h.toLift.cover_null h.toSource _ (g.positive a.2) hb (ab _ a.2) _ ?_) ⟨hx,k⟩
  exact (nd.add (t.null_mark _ _)).sub ((t.null_stitch ..).mpr np)

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
