module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Rapids

/-!
# Single: local generation at normalized fees

Specialization of the one-pair span, contained
in the span of specialized dyadic rectangles.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Rapids
open ArithmeticIntersections Arith ArithmeticIntersections.Toric Shutter
open scoped Ac

def jetty (ζ : DyadRoot) : Station := ⟨.ofDyad ζ, by simp [Site.ofDyad]⟩

lemma jetty_dot {P} (p : P ∈ Station.s '' Set.range jetty) : Dot P := by
  obtain ⟨_,⟨_,rfl⟩,rfl⟩ := p
  exact dot_root _

namespace Sound
variable {B : Base} [Venue B]
variable {X Y : B.R.Bundle}
variable {w : ℝ} {r : Rapids X Y w} {a : Canal X} {b : Canal Y}
  (h : r.Sound a b) {s : Span B} (k : r.Local a b s)
  {ι : Type} [Fintype ι]
include h k

lemma vStable (t : Stencil r.mate.v.w ι) (dots : ∀ i, Dot (t.pt i)) :
    (r.mate.v.tiles t).Persists (sp s (X.tensor Y)) := by
  apply Facets.persists_of
  have part i : sp s (X.tensor Y) ((r.mate.v.tiles t).part i) =
      s.L X Y (a.wet s (t.pt i) (t.d i)) := by
    change s.sp _ (ambL X Y (r.left.pkt ..)) = _
    rw [h.vertical,ambL_eq,s.spL]
  simp only [part]
  rw [←RankHom.map_iSup,k.aGood.fill dots t.inj t.nn (t.sum.trans h.single),map_top]

lemma hStable (t : Stencil r.mate.h.w ι) (dots : ∀ i, Dot (t.pt i)) :
    (r.mate.h.tiles t).Persists (sp s (X.tensor Y)) := by
  apply Facets.persists_of
  have part i : sp s (X.tensor Y) ((r.mate.h.tiles t).part i) =
      s.R X Y (b.wet s (t.pt i) (t.d i/w)) := by
    change s.sp _ (ambR X Y (r.right.pkt ..)) = _
    rw [ambR_eq,s.spR,Canal.wet,←h.horizontal,div_mul_cancel₀ _ h.pos.ne']
  have nn i := div_nonneg (t.nn i) h.pos.le
  simp only [part]
  rw [←RankHom.map_iSup,k.bGood.fill dots t.inj nn, map_top]
  rw [←Finset.sum_div,(t.sum.trans h.broad),div_self h.pos.ne']

lemma fiber : r.mate.Fiber (sp s (X.tensor Y)) (Set.range jetty) where
  band x := by
    have i := (k.band x).codisjoint.eq_top
    apply persists_of_sup
    change s.sp _ (ambL X Y _) ⊔ s.sp _ (ambL X Y _) = ⊤
    rw [ambL_eq,ambL_eq,s.spL,s.spL,←map_sup]
    exact (congrArg _ i).trans (map_top _)
  many := Set.infinite_range_of_injective (fun _ _ e =>
    Site.ofDyad_injective (congrArg Station.s e))
  v _ _ t sites := h.vStable k t (fun _ => jetty_dot (sites _))
  h _ _ t sites := h.hStable k t (fun _ => jetty_dot (sites _))

lemma edge {e} (l : e ≤ θ*w) :
    s.sp _ (r.cone e) ≤ bank s a b θ := by
  let p := Palette.constant (θ*w)
  have sub : r.cone e ≤ r.mate.diagonal p 1 := by
    rw [h.cone_eq]
    refine r.mate.freeze_le (fun u n P y z lt => ?_)
    obtain ⟨t,lt,f⟩ := exists_between (lt.trans_le l)
    exact (r.mate.freeze_tile n P lt).trans (r.mate.le_diagonal p le_rfl f)
  refine ((sp s (X.tensor Y)).monotone sub).trans ?_
  rw [r.mate.generation p h.sharp (h.fiber k) zero_le_one]
  refine r.mate.generated_le p _ _ fun i hi t ok u n P pj y z lt => ?_
  obtain ⟨ζ,rfl⟩ := pj
  rcases eq_or_ne (r.mate.tile i u (jetty ζ).s y z) ⊥ with eq|ne
  · simp [eq]
  obtain ⟨py,pz⟩ := r.mate.rect_pos ne
  have low : w ≤ i.hi := h.lo.ge.trans (hi.1.trans i.ok)
  have x : y+z/w ≤ θ := by
    apply (mul_le_mul_iff_left₀ h.pos).mp
    rw [add_mul,div_mul_cancel₀ _ h.pos.ne']
    have q := lt.trans (show t < θ*w from ok)
    linarith only [q,mul_le_mul_of_nonneg_right low py.le,mul_nonneg (h.pos.le.trans low) n.1]
  refine le_iSup_of_le (⟨ζ, y, z/w, py.le, div_nonneg pz.le h.pos.le, x⟩ : Raft θ) (s.mono _ ?_)
  rw [mate,Loom.singlePair,alloy_tile]
  change _ ≤ (a.jet ..).tensor (b.jet ..)
  rw [←h.horizontal,div_mul_cancel₀ _ h.pos.ne',←h.vertical]
  exact Sb.tensor_mono inf_le_left le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Rapids.Sound
