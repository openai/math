module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Way
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Arena.Mute


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical

section

open Filter

namespace Pack

variable {Y : Yard} {A B C : Pack Y} {s s' : Finset ℝ} {t t' : ℝ → ℝ} {θ : ℝ}

theorem score_near (hs : C.r ∈ s) {ε : ℝ} (p : 0 ≤ ε) (near : Near s t ε t') :
    C.score s t ≤ C.score s t' + ε := by
  refine score_close p (fun i hi => ?_)
  rw [Pack.x_eq,Pack.x_eq,add_sub_add_right_eq_sub]
  exact (near i hi _ hs).le

theorem drop_near {ε : ℝ} (near : Near s t ε t') (ha : A.r ∈ s) (hc : C.r ∈ s) :
    C.p t - A.p t < C.p t' - A.p t' + ε := by
  have l := (abs_lt.mp (near _ hc _ ha)).1
  unfold Pack.p
  linarith only [l]

theorem score_eventually (sub : s ⊆ s') (hs : C.r ∈ s)
    (score : θ < C.score s t) : ∀ᶠ u in lagFilter s' t, θ < C.score s u := by
  apply Eventually.filter_mono (lagFilter_mono sub)
  have p : 0 < (C.score s t - θ) / 2 := by linarith only [score]
  exact lagFilter_iff.mpr ⟨_,p,fun u near => by
    linarith only [score_near hs p.le near,p]⟩

theorem drop_eventually (ha : A.r ∈ s) (hc : C.r ∈ s)
    (drop : θ < C.p t - A.p t) :
    ∀ᶠ u in lagFilter s t, θ < C.p u - A.p u := by
  exact lagFilter_iff.mpr ⟨_,sub_pos.mpr drop,fun u near => by
    linarith only [drop_near near ha hc]⟩

/-- Highly eligible donor stable through the box; strict q drop
when the root is retained. -/
theorem active_box (hs : s ⊆ Y.V) (ne : s.Nonempty) (sub : s ⊆ s')
    (a : A.Active s' t) (touched : ¬ A.U ⊆ s) :
    ∃ C : Pack Y, C.U ⊆ s ∧ (A.r ∈ s → C.q < A.q) ∧
      ∀ u, Near s' t Y.box u →
        Y.ρ / 2 < C.score s u ∧ Y.δ / 2 < C.p u - A.p u := by
  obtain ⟨C,h⟩ := exists_greedy hs ne t
  obtain ⟨d,q⟩ := h.drop a sub touched
  refine ⟨C,h.onFace,q,fun u near => ⟨?_,?_⟩⟩
  · have h' : Near s t Y.box u := near.sub sub
    linarith only [score_near h.active.root Y.box_pos.le h', h.score_eq,Y.gaps]
  · linarith only [d,drop_near near a.root (sub h.active.root),Y.gaps]

end Pack

namespace Dial.Good

variable {Y : Yard} {A B C : Pack Y} {s s' : Finset ℝ} {t t' : ℝ → ℝ}
  {k k' : Dial Y} {f : ℝ}
  {w z : Tile Y} {i : ℝ}
variable (g : k.Good f)
include g

/-- Earlier-state threshold clears the relaxed overlap threshold. -/
theorem relaxed (lt : C.q < A.q) :
    (k C).h + Y.η ≤ (k A).h - 2 * Y.η := by
  linarith only [g.stagger A C lt,Y.gaps]

theorem high (C : Pack Y) : (k C).h + Y.η ≤ Y.ρ / 2 := by
  linarith only [g.h C,Y.gaps]

/-- Relaxed trigger is active (and thus, if earlier, has q drop
and packed containment). -/
theorem relaxed_active (face : C.U ⊆ s)
    (score : (k A).h - 2 * Y.η < C.score s t) : C.Active s t :=
  ⟨face,by linarith only [score,g.clears A C,g.l C,Y.gaps]⟩

/-- Any trigger at t works as relaxed trigger throughout the box. -/
theorem trigger_box (a : A.Active s t)
    (lt : C < A) (face : C.U ⊆ s) (score : (k A).h < C.score s t) :
    C.q < A.q ∧ ∀ u, Near s t Y.box u →
      (k A).h - 2 * Y.η < C.score s u ∧ Y.δ / 2 < C.p u - A.p u := by
  have c := g.relaxed_active (A := A) (t := t) face (by linarith only [score,Y.gaps])
  refine ⟨c.q_lt a lt,fun u near => ⟨?_,?_⟩⟩
  · linarith only [Pack.score_near c.root Y.box_pos.le near,score,Y.gaps]
  · linarith only [c.time_drop a lt,Pack.drop_near near a.root c.root,Y.gaps]

end Dial.Good

end

section

open _root_.CategoryTheory CategoryTheory
universe v u

open Filter Topology

namespace Way

variable {Y : Yard} {k : Dial Y} {f : ℝ} {s s' : Finset ℝ} {C A : Pack Y}
  {z : Tile Y} {t t' : ℝ → ℝ}

private theorem tendsto_thick (hr : A.r ∈ s) {i j : ℝ} (hi : i ∈ s) (hj : j ∈ s)
    (w : Window) :
    Tendsto (fun u => thick A u i j w) (lagFilter s t) (𝓝 (thick A t i j w)) := by
  simp only [thick,Pack.x_eq]
  exact (Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_lag hj hr).add_const A.d)).mul
    (w.continuous.continuousAt.tendsto.comp (tendsto_lag hj hi))

variable (r : Way k f s C s' A z t)

/-- Strict primed margins hold a little away from t. -/
theorem eventually_priced : ∀ᶠ u in lagFilter s' t, r.Priced u := by
  have lower : ∀ᶠ u in lagFilter s' t, ∀ i ∈ s.erase C.r, ∀ m ∈ range (r.K + 1),
      Room.offer C A t i m ≤ thick A u C.r i (r.send i m) := by
    rw [eventually_all_finset]
    intro i hi
    rw [eventually_all_finset]
    intro m _
    rw [r.quote i m]
    exact (tendsto_thick r.root (r.sub r.startRoot)
      (r.sub (mem_of_mem_erase hi)) _).eventually (le_mem_nhds (sub_lt_self _ Y.σ_pos))
  have upper : ∀ᶠ u in lagFilter s' t, ∀ i ∈ s'.erase A.r,
      thick A u A.r i ((z i).window A.d) ≤ r.prime i := by
    rw [eventually_all_finset]
    intro i hi
    rw [prime, _root_.ite_eq_right (mem_erase.mp hi).1]
    exact (tendsto_thick r.root r.root (mem_of_mem_erase hi) _).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ Y.σ_pos))
  filter_upwards [lower,upper] with u l h
  exact ⟨fun i hi m le => l i hi m (mem_range.mpr (Nat.lt_succ_of_le le)),h⟩

variable {N : Type u} [Category.{v} N] [Abelian N] [SharedCat.PartialLength N]
variable (a : Arena N (Y.fielding f))

private theorem mute_small (T : Shape) (t : ℝ → ℝ)
    (x y : a.E T.face) (h : a.Mute T t x y) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ w, T.Over w → (Shape.mk T.face T.root w).Tight t ε →
      a.read ⟨T.face,T.root,w⟩ ⊤ x = a.read ⟨T.face,T.root,w⟩ ⊤ y := by
  obtain ⟨c,hc,g⟩ := h
  filter_upwards [(ge_mem_nhds hc).filter_mono nhdsWithin_le_nhds] with ε le
  exact fun w sub tight => g w sub (tight.mono le)

include r

/-- Vanishing on sender stalks implies vanishing on the receiver.
`x,y` represent through ambient lifts. With the earlier-state margin
(`Backed`) only the sender overlap readings matter. -/
theorem strict (x y : a.E s)
    (donor : ∀ z' : Tile Y, z'.On s → z'.Play C (k C) →
      (k.Backed s C t → z'.Overlap C (k C)) →
      a.Mute (z'.slot C s) t x y) :
    a.Mute (z.slot A s') t (a.via r.sub x) (a.via r.sub y) := by
  let tiles := {z' : Tile Y | z'.On s ∧ z'.Play C (k C) ∧
    (k.Backed s C t → z'.Overlap C (k C))}
  have finite : tiles.Finite :=
    (Tile.finite_play C r.good).subset (fun _ h => h.2.1)
  have small : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z' ∈ tiles, ∀ w,
      (z'.slot C s).Over w → (Shape.mk s C.r w).Tight t ε →
      a.read ⟨s,C.r,w⟩ ⊤ x = a.read ⟨s,C.r,w⟩ ⊤ y := by
    refine (eventually_all_finite finite).mpr ?_
    rintro z' ⟨o,p,ov⟩
    exact mute_small a _ _ _ _ (donor z' o p ov)
  have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,p,near⟩ := (pos.and small).exists
  obtain ⟨q,bound,tight,plateau⟩ := Shape.aperture r.startRoot t p
  let w (i : ℝ) (m : ℕ) := r.send i m * q i
  obtain ⟨c,cp,holds⟩ := lagFilter_iff.mp
    (r.eventually_priced.and (plateau.filter_mono (lagFilter_mono r.sub)))
  refine ⟨c,cp,?_⟩
  intro v over tiny
  have fund : r.Transfer v w ⊤ ⊤ := by
    refine ⟨?_,over,(fun u h => (holds u (tiny u h)).1),le_top,?_,?_,?_,?_,.inl rfl⟩
    · exact ((r.play.ready r.good r.stop r.root).rise le_top).shrink over
        (fun h => (h rfl).elim)
    · intro i _ m m' le x
      exact mul_le_mul_of_nonneg_right (Y.chain_mono _ _ le _) (Window.nonneg ..)
    · intro i _ m x
      exact mul_le_of_le_one_right (Window.nonneg ..) (bound i x)
    · intro u h i hi m
      rw [show w i m = _ * q i from rfl,Window.mul_apply,
        (holds u (tiny u h)).2 i hi,mul_one]
    · exact fun h => (h rfl).elim
  erw [← sub_eq_zero, ← map_sub, ← map_sub (a.via r.sub) x y]
  refine fund.kernel a (x-y) ?_
  intro z' o play ov n _ sub
  rw [map_sub,sub_eq_zero]
  refine near z' ⟨o,play,ov⟩ _ sub ?_
  intro u pos
  refine tight u ?_
  intro i hi
  have mul := pos i hi
  exact pos_of_mul_pos_right mul (Window.nonneg ..)

end Way

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
