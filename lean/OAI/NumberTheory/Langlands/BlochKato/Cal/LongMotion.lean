module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Cloth.Sprite

/-!
# Producing the long plane correction for a posted shear
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter EN Grant Probability.Langlands.Cov
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {Ω : Type} {p : Run Ω} {m : Type} [Fintype m] [DecidableEq m]

abbrev Run.span (p : Run Ω) := fun i => long (p.k i)

lemma Paced.unwind {P : Ω → Point m} (h : Paced p.U p.span P) :
    ∃ Q, Hue Q ∧ P = fun i => Q (p.k i) := by
  obtain ⟨f,e⟩ := h.follows
  let Q := fun k => f (long k)
  have e : P = fun i => Q (p.k i) := funext e
  refine ⟨Q,?_,e⟩
  have t : Tame (p.scale 0.81) (fun i => Q (p.k i)) := e ▸ h.tame
  exact ⟨(Run.mod_comp p.back).mp t.1,(Run.mod_comp p.back).mp t.2⟩

lemma pays_toLong_iff {x : Ω → ℝ} (hx : ∀ᶠ i in p.f, 0 ≤ x i) :
    (toLong p).Pays x ↔ Tendsto (fun i => x i / p.span i) p.f (𝓝 0) := by
  refine ⟨fun h => Pays.limit h ?_,pays_vanishing⟩
  exact hx.mono fun i hi => div_nonneg hi (by unfold Run.span long; positivity)

/-- Scene read by an eye at depth one. -/
structure Reads {g : Ground} (d w : Fogs g p)
    {X : Ω → Type} (e : ∀ i, Eye (g.G (p.k i)) (X i)) (v : ∀ i, X i) : Prop extends Scene d w where
  atOne : ∀ᶠ i in p.f, ∀ {B} (x y : State (g.G (p.k i)) B),
    (e i).δ x y 1 (v i) = (w i).gap x y

namespace Cloth

open Probability.Langlands

variable {R J : Type} {n : R → ℕ} [∀ r, NeZero (n r)]
    {W : ℕ → Type} [∀ k, Finite (W k)] [∀ k, CommRing (W k)] {g : Ground}
    {c : Cloth g (Tag.shape (J := J) n) W}
    {u z : Type} [Fintype u] [Fintype z]
    [DecidableEq u]
    {d w : Fogs g p} {b : Grant p}
    {X : Ω → Type} {e : ∀ i, Eye (g.G (p.k i)) (X i)} {v : ∀ i, X i}
variable {S : Stack (Marker.shape (J := J) n) m} {T : Stack (Marker.shape (J := J) n) u}
    {f : Glaze R J W} {A : ∀ i, Matrix u m (W (p.k i))} {D : Ω → Matrix u m ℂ}

lemma Law.delta_motion (H : c.Law) (F : c.Glazed f)
    (s : Reads d w e v) (h : c.Touched f d (toLong p) S T A D)
    {M} (hd : Tendsto D p.f (𝓝 M))
    {Q P} (q : Paced p.U p.span Q) (r : Paced p.U p.span P)
    (hqp : Tendsto (fun i => dist (lower (D i) • Q i) (P i)) p.f (𝓝 0)) :
    Tendsto (fun i => (e i).δ
        (push (Strip.shear (A i)) (H.shuttle (p.k i) (S.sum T) (Q i)))
        (H.shuttle (p.k i) (S.sum T) (P i)) 1 (v i) / p.span i) p.f (𝓝 0) := by
  obtain ⟨Q,q',rfl⟩ := Paced.unwind q
  obtain ⟨P,r',rfl⟩ := Paced.unwind r
  have a := H.motion F s.toScene vanishing_long h hd q' r' hqp
  have t := (pays_toLong_iff (.of_forall fun _ => Fog.nonneg ..)).mp a
  apply t.congr'
  filter_upwards [s.atOne] with i hi
  rw [hi]

lemma Law.reach (H : c.Law) (F : c.Glazed f)
    (s : Reads d w e v) (h : c.Touched f d (toLong p) S T A D)
    {M} (hd : Tendsto D p.f (𝓝 M)) (t : Etches c f p T) :
    ∃ (z : Type) (_ : Fintype z) (_ : DecidableEq z)
      (U : Stack (Marker.shape (J := J) n) z) (R : Matrix z m ℂ),
      Reaches p.U p.span (fun i => H.shuttle (p.k i)) e v S T U A M R D := by
  have q : Tendsto (fun i => M - D i) p.f (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).sub hd
  obtain ⟨r,_,U,Z,k⟩ := t.paint F q
  classical
  refine ⟨r,inferInstance,inferInstance,U,Z,⟨fun α ha => ?_⟩⟩
  obtain ⟨C,B,j,l,n⟩ := k α ha
  refine ⟨C,B,l,n,?_,?_⟩
  · have z : c.Touched f (clear g p) (vanishing p) S T (fun _ => 0) (fun _ => 0) := .zero F
    have b := H.binds F (z.flank j) (flank_lim (tendsto_const_nhds (x := 0)) l)
    intro Q
    have g := b Q
    rw [flank_zero, Cov.lower_zero, one_smul] at g
    exact g
  · intro P Q a b t
    exact H.delta_motion F s ((h.neg F).flank (j.clear.less vanishing_long))
      (flank_lim hd.neg l) a b t
end Cloth

end OAI.NumberTheory.Langlands.BlochKato.Cal
