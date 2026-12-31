module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Price.Bath
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Paper
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Uncap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Dip.Fountain

/-!
# Arrow transfer between layers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Pebble
variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F]
  [Clear E A] [Clear E F]

private theorem restrict_sieve {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {W : Box P → Pebble E A} {W' : Box P → Pebble E F}
    (m : Monotone (inks W)) (i j : ℕ) {test : P → P → Prop}
    (nn : ∀ x y, test x y → 0 ≤ x ∧ 0 ≤ y)
    {f} (h : Draws (inks W) (inks W') f) :
    Draws (inks (sieve W i j test)) (inks (sieve W' i j test)) f := by
  intro B
  have le : inks (sieve W i j test) B ≤ inks W B := sub_le.mpr sieve_le
  refine (h B).restrict le (fun a s => ?_)
  rw [inks,sieve,sub_meet,Submodule.mem_iInf]
  rintro (_|⟨⟨x,y⟩,g⟩)
  · exact (h B).mem (le s)
  · have hit : a ∈ inks W (cut B i x) ⊔ inks W (cut B j y) :=
      (sub_le.mpr (sieve_hit (i := i) (j := j) g)) s
    obtain ⟨b,u,c,v,rfl⟩ := Submodule.mem_sup.mp hit
    obtain ⟨l,r⟩ := nn _ _ g
    rw [(h B).add (m (cut_le l) u) (m (cut_le r) v)]
    exact Submodule.mem_sup.mpr ⟨_,(h _).mem u,_,(h _).mem v,rfl⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable [Fine K] [HaveEdgeGeometry] {R : Rates K}
  {t t' : Weight} {P : Packets K}

theorem Price.uncap {W : Box (Pole K) → Pebble E A} {W' : Box (Pole K) → Pebble E F}
    (h : Price (coin R) t W) (h' : Price (coin R) t' W')
    {i j : ℕ} (ne : i ≠ j) {p} (hs : Hush R p) :
    Uncap (inks (soak W i j p)) (inks W) (inks (soak W' i j p)) (inks W') := by
  rcases hs.1.eq_or_lt with hp|hp
  · subst p
    rw [h.toRect.soak_zero ne,h'.toRect.soak_zero ne]
    exact .refl
  have g := h.dip ne hs hp
  have g' := h'.dip ne hs hp
  exact ⟨fun _ => sub_le.mpr sieve_le,
    restrict_sieve h.toRect.inks_mono i j (fun _ _ m => ⟨m.left,m.right⟩),
    g.full g', fun l r => g.faithful g' l r⟩

theorem Paper.uncap {w : Thread K → Box (Pole K) → Pebble E A}
    {w' : Thread K → Box (Pole K) → Pebble E F}
    (h : Paper P R t w) (h' : Paper P R t' w') (f : P.Feasible R)
    (s u : Thread K) (m : Plain P s) (n : Plain P u) (le : s ≤ u) :
    Uncap (inks (w s)) (inks (w u)) (inks (w' s)) (inks (w' u)) := by
  let H d := Uncap (inks (w (u-d))) (inks (w u)) (inks (w' (u-d))) (inks (w' u))
  suffices H (u-s) by simpa only [H, sub_sub_cancel]
  refine (n.sub m).build (sub_nonneg.mpr le) (H := H) ?_ ?_
  · unfold H; rw [sub_zero]; exact .refl
  intro r p d pm pn l _ ih
  have k := n.sub l
  unfold H
  rw [add_comm,← sub_sub,h.single k r pm pn,h'.single k r pm pn]
  exact ((h.price k).uncap (h'.price k) r.ne ⟨pn,P,f,pm⟩).trans ih

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
