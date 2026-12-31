module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Beam
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Side
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Resolve

/-!
# Both rays of the split

We follow `../../../World/Fork`, `../../../World/Diagonal`, keeping budget and split
guarantees uniform across sections. In particular the thin-center argument below is the
same, and we still diagonalize the budget along with both directions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World

open Oscillator Literal Assembly Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {A : Family p N κ} {v w : A.World}
variable {x y : Raw p Ls} {l u d : ℝ} {a : Apt N} {h : Price}

variable [Engine] [Nontrivial N]

private lemma tracks (hx : w.AllCompact x) :
    ∃ l u d, l < 0 ∧ 0 < u ∧ w.Tracks x l u d := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Apt N))
  obtain ⟨t,b,l,u,k⟩ := hx
  obtain ⟨d,hd⟩ : ∃ d, ∀ r, (w.via r).Val 0 x d := by
    rcases le_total 0 t with h|h
    · exact ⟨_,fun r => (k r).1 _ h⟩
    · exact ⟨_,fun r => (k r).2 _ h⟩
  refine ⟨min l (-1), max u 1, d, by simp, by simp, fun r => ?_⟩
  have kc : (w.via r).Compact x := ⟨_,_,_,_,k r⟩
  have kr : (w.via r).Rails x l u d :=
    ⟨Data.Left.of_ray ((k r).1.ray a) (hd r) (fun _ _ => kc.live _),
      Data.Right.of_ray ((k r).2.ray a) (hd r) (fun _ _ => kc.live _)⟩
  exact kr.mono (min_le_left ..) (le_max_left ..) le_rfl

open Topology in
private lemma two_price {s : ℝ} (hl : l < 0) (hu : 0 < u) (hh : 0 < h.2) (hs : 0 < s) :
    CanFork A a l u d h s := by
  have hn : (-h).2 < 0 := neg_neg_of_pos hh
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have ht : ∀ᶠ e in 𝓝 (0:ℝ), e < -l ∧ e < u ∧ toll (-e) e (-h) ≤ s :=
    (eventually_lt_nhds (neg_pos.mpr hl)).and
      ((eventually_lt_nhds hu).and ((toll_thin hn).eventually (ge_mem_nhds hs)))
  obtain ⟨e,ep,h₁,h₂,h₃⟩ := (he.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  have en := neg_neg_of_pos ep
  have he : l < -e := by linarith
  rw [show s = (0+s)+0 by simp]
  exact .glue (hl.trans ep).le h₂.le ep.ne'
    (.glue he.le (en.trans ep).le en.ne (.side he (.inr en)) (.center hh h₃))
    (.side h₂ (.inl ep))

lemma wide_split (hx : w.AllCompact x) (a : Apt N) (hh : 0 < h.2) :
    ∃ v, w.Wide v ∧ ∃ y, v.AllCompact y ∧ v.AllRay a y h ∧ v.AllRay a (x-y) (-h) ∧
      ∀ r, (v.via r).Sight Set.univ y := by
  obtain ⟨l,u,d,hl,hu,k⟩ := tracks hx
  obtain ⟨s,-,hs,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have prog (i : ℕ) : ∃ v, w.Bandwidth v (s i) ∧ ∃ y, ∀ r,
      (v.via r).Fork a x l u d (((i:ℝ)+1) • h) y :=
    two_price hl hu (mul_pos (by positivity) hh) (hs i) w x k
  choose v hc y f using prog
  have hd := diag_bandwidth (fun _ hb => (ht.eventually_le_const hb).mono fun i => (hc i).mono)
  have first (i) : (v i).Tracks (y i) l u d := fun r => (f i r).rails
  have tv := diag_tracks first (fun i r => (f i r).sight)
  have p := diag_segments first (fun i r => (f i r).first)
  have second (i) : (v i).Tracks (x-y i) l u d :=
    fun r => (k.extend (hc i).le r).sub (first i r)
  have q := diag_segments (a := a) (h := -h) second
    (fun i r => by rw [smul_neg]; exact (f i r).second)
  obtain ⟨g,c,⟨t,sight⟩,p,q⟩ := (hd.and (tv.and (p.and q))).exists
  exact ⟨_,c,_,⟨0,d,l,u,fun r => ⟨(t r).left,(t r).right⟩⟩,p t,
    q (fun r => (k.extend c.le r).sub (t r)),sight⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World
