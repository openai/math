module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Entrance

/-!
# Absolute pole comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}

local notation "ofR" => ENNReal.ofReal

variable {s : ℝ}

private lemma area_trail (hs : 0 < s) {w : ℝ} (nw : 0 ≤ w) :
    Trail s (fun t => ofR (w * area s t)) w 0 := by
  refine (Trail.area hs nw).transfer ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [area,max_eq_right ht,mul_div_assoc]

lemma Stencil.area_trail (S : Stencil E) (hs : 0 < s) (f : S.I → ℝ) :
    Trail s (fun t => ofR (S.avg (fun i => area s (t+f i)))) 1 (S.avg f) := by
  suffices ∀ a : Finset S.I, Trail s (fun t => ofR (∑ i ∈ a, S.wt i * area s (t+f i)))
      (∑ i ∈ a, S.wt i) (∑ i ∈ a, S.wt i * f i) from
    (this _).cast S.sum rfl
  classical
  intro a
  induction a using Finset.induction_on with
  | empty => simp; exact Trail.zero
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    have cell := (Sheets.area_trail hs (S.nonneg i)).shift (f i)
    rw [zero_add] at cell
    exact (cell.add ih).transfer (.of_forall fun _ => ENNReal.ofReal_add
      (mul_nonneg (S.nonneg _) (area_nn hs _)) (Finset.sum_nonneg (fun _ _ =>
        mul_nonneg (S.nonneg _) (area_nn hs _))))

namespace Glass
variable (g : Glass F E) {z : PhasePair G p} {u : Nib B} {a : Mappe P ℝ}

lemma cone_le {t T} (l : ∀ i, t + (u.foot z s - a.val i) ≤ T) :
    coneAt F p s u T ≤ g.flag z s u a t := by
  unfold coneAt
  rw [← g.flat a.s ((Quiet.base F u).tri ..)]
  exact g.bracket_mono (fun i => F.triangle_anti _ _ (l i) _)

lemma le_cone {t T} (l : ∀ i, T ≤ t + (u.foot z s - a.val i)) :
    g.flag z s u a t ≤ coneAt F p s u T := by
  unfold coneAt
  rw [← g.flat a.s ((Quiet.base F u).tri ..)]
  exact g.bracket_mono (fun i => F.triangle_anti _ _ (l i) _)

lemma window : Window p s u (g.flag z s u a) := by
  have h := Set.finite_range (fun i => u.foot z s - a.val i)
  obtain ⟨c,l⟩ := h.bddBelow
  obtain ⟨b,k⟩ := h.bddAbove
  exact ⟨b,c,fun _ =>
    ⟨g.cone_le (fun i => add_le_add le_rfl (k (Set.mem_range_self i))),
     g.le_cone (fun i => add_le_add le_rfl (l (Set.mem_range_self i)))⟩⟩

lemma rolls : F.Rolls p s (g.flag z s u a) where
  anti _ _ l := g.bracket_mono fun _ => F.triangle_anti _ _ (add_le_add l le_rfl) _
  step t _ _ hx hy := by
    unfold flag
    rw [monoCut_bracket]
    refine g.bracket_mono (fun i => ?_)
    rw [add_right_comm t _ (u.foot z s - a.val i)]
    exact (F.rolls_triangle ..).step _ hx hy

end Glass

variable {g : Glass F E} {j : Gap F} {z : PhasePair G p} {d u : Nib B}
  {a : Mappe P ℝ} {b : Mappe Q ℝ}

lemma Clear.flag (f : Clear g j p) (hs : 0 < s) (m : Antitone a.val) :
    Trail s (fun t => j (Sheets.base F u) (g.flag z s u a t)) 1
      (u.foot z s - a.mean) := by
  have w := a.s.area_trail hs (fun i => u.foot z s - a.val i)
  rw [Stencil.avg_sub, Stencil.avg_const] at w
  refine w.transfer (.of_forall fun t => ?_)
  rw [← g.flat a.s (Quiet.base F u)]
  exact f.tri hs (fun _ => u) (fun _ => rfl)
    (fun _ _ l => add_le_add le_rfl (sub_le_sub le_rfl (m l)))

lemma Reach.flag (r : Reach j z d u) (hs : 0 < s) (f : Clear g j p)
    (m : Antitone a.val) :
    Haze s j (g.flag z s d a) (fun t => base F d ⊓ g.flag z s u a t) := by
  refine Haze.of_contact (f.flag hs m) ?_ (fun _ => inf_le_left) (fun t =>
    j.inf_zero.mpr ⟨j.zero (g.window.le _), ?_⟩)
  · have w := (r.enter hs).amount g.window (f.flag (z := z) hs m)
    exact (w.transfer (.of_forall fun _ => j.inf ..)).cast rfl (by ring)
  · exact g.null j (fun i => r.hit hs (by linarith))

lemma Reach.compatible (r : Reach j z d u) (hs : 0 < s) (f : Clear g j p)
    (m : Antitone a.val) (l : M.val ≤ base F d) :
    Haze s j (g.pull M z s d a) (g.pull M z s u a) := by
  have w := Haze.inf hs (A := fun _ => M.val) Haze.refl (r.flag hs f m)
  have e : g.pull M z s u a =
      (fun _ => M.val) ⊓ (fun t => base F d ⊓ g.flag z s u a t) := by
    funext t
    change _ = M.val ⊓ (_ ⊓ _)
    rw [← inf_assoc,inf_of_le_left l]
    rfl
  rw [e]
  exact w

lemma clip_iff (r : Reach j z d u) (hs : 0 < s)
    {x : F} (l : base F d ≤ x) {A C : ℝ → F}
    (w : Window p s u A) (v : Window p s u C) :
    Thin s j (fun t => x ⊓ A t) (fun t => x ⊓ C t) ↔ Thin s j A C := by
  constructor
  · intro h
    refine (r.enter hs).reflect w v (Thin.bound hs h fun t => ?_)
    dsimp only
    rw [inf_comm _ (C t),j.trim_inf inf_le_left,
      inf_comm x (C t), j.trim_inf inf_le_left]
    exact j.mono_left (inf_le_inf l le_rfl)
  · exact Thin.inf hs (A := fun _ => x) (Thin.le le_rfl)

lemma faithful (r : Reach j z d u) (r₀ : Reach j z 0 u)
    (l : base F d ≤ M.val) (hs : 0 < s) (f : Clear g j p)
    (h : Antitone a.val) (k : Antitone b.val) :
    Thin s j (g.pull M z s u a) (g.pull M z s u b) ↔
    Thin s j (g.flag z s 0 a) (g.flag z s 0 b) := by
  unfold Glass.pull
  rw [clip_iff r hs l g.window g.window, ← clip_iff r₀ hs le_rfl g.window g.window]
  have w := r₀.flag hs f h
  have v := r₀.flag hs f k
  exact ⟨fun q => (w.1.trans hs q).trans hs v.2,fun q => (w.2.trans hs q).trans hs v.1⟩

lemma Placed.single (w : Atlas R M p) (l : M.val ≤ base F u)
    {A : Set (PhasePair G p)} {θ : PhasePair G p → m.Index → Mappe P ℝ}
    {Y : Trajectories F p m}
    (h : ∀ᵐ z ∂legMeasure G p, z ∈ A → ∀ s, Antitone (θ z s).val ∧
      Haze s.val (R.j p z) (Y z s) (g.pull M z s.val u (θ z s))) :
    Placed R M g A θ Y := by
  intro d k
  obtain ⟨v,r,t⟩ := exists_ge_ge d u
  filter_upwards [h,w.reach t,w.reach r] with z hz rv ru hzA s
  obtain ⟨m,c⟩ := hz hzA s
  have a := rv.compatible s.pos (w.clear g z) m l
  have b := ru.compatible s.pos (w.clear g z) m k
  exact ⟨(c.1.trans s.pos a.1).trans s.pos b.2,(b.1.trans s.pos a.2).trans s.pos c.2⟩

end OAI.NumberTheory.Langlands.BlochKato.Sheets
