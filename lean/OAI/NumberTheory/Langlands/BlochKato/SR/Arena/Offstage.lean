module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Audition
import OAI.NumberTheory.Langlands.BlochKato.SR.Encore

/-!
# Passing auditions from words to the arena
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Arena
variable {A : Arena T} (h : A.Broadcast)
    {o : Bool} {r L : ℝ} {W : Window A.toVenue} {N : Note T a}
    (au : Audition o r W N L)

include h au

lemma echo_rep (y z : A.g.X a) :
    Tendsto (fun i => W.echo o r N i (A.rep i y) (A.rep i z)) T.U.f
      (𝓝 (A.hears o r W N y z)) :=
  limit_of_bounds (tendsto_const_nhds (x := 0)) ((h.tracks a y z).const_mul (2*L))
    (.of_forall fun i => ⟨(au.whispers i).nonneg .., (au.whispers i).le ..⟩)

lemma echo_tendsto (y z : A.g.X a) {u v} (hu : A.Sees y u) (hv : A.Sees z v) :
    Tendsto (fun i => W.echo o r N i (u i) (v i)) T.U.f (𝓝 (A.hears o r W N y z)) := by
  apply (echo_rep h au y z).congr_dist
  unfold Arena.Sees at hu hv
  have t := (hu.const_mul (2*L)).add (hv.const_mul (2*L))
  rw [mul_zero, add_zero] at t
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (au.whispers i).dist_le ..) t

public lemma effort (v : N.edit.Valid) : A.Effort o r W N L where
  int := au.int
  tends _ _ := echo_tendsto h au _ _
  quiet := {
    nonneg y z := ge_of_tendsto' (echo_rep h au y z) fun i => (au.whispers i).nonneg ..
    tri x y z := le_of_tendsto_of_tendsto' (echo_rep h au x z)
      ((echo_rep h au x y).add (echo_rep h au y z)) fun i => (au.whispers i).tri ..
    le y z := le_of_tendsto_of_tendsto' (echo_rep h au y z)
      ((h.tracks a y z).const_mul _) fun i => (au.whispers i).le ..
  }
  listens := by
    intro χ α β price ha hb y hy z hz x x'
    obtain ⟨send,s⟩ := h.songs a
    obtain ⟨_,_,e⟩ := s.encore o h Edit.valid_zero
    obtain ⟨_,_,f⟩ := s.encore o h v
    rw [h.quiet] at e
    have t : Tendsto (fun p : ℕ × T.I => W.echo o r N p.2 (send y p.2) (send z p.2))
        (LayerFilter T).f (𝓝 (A.hears o r W N y z)) :=
      tendsto_prod tendsto_const_nhds (fun _ => echo_tendsto h au y z (s.sees _) (s.sees _))
    apply le_of_tendsto_of_tendsto t
      (((((e.ticket ha hb hy 0 x).add (e.ticket ha hb hz 0 x)).add
        (f.ticket ha hb hy χ x')).add (f.ticket ha hb hz χ x')).const_mul _)
    filter_upwards [e.mem hy,e.mem hz] with p hp hq
    exact au.paid _ _ ha hb (h.zero o a _ _ _) (price _ _ _) _ _ hp hq _ _

end Arena
end OAI.NumberTheory.Langlands.BlochKato.SR
