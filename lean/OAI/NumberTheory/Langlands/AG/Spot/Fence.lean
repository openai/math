module
public import Mathlib.Topology.Instances.Real.Lemmas

public import OAI.NumberTheory.Langlands.AG.Slice
public import OAI.NumberTheory.Langlands.AG.Bears

/-! # A neighborhood filter for realization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z : Space k}
  {G : GD X} {t : Parameter G}

structure Spot (t : Parameter G) where
  A : ValEnv k
  x : X A.R
  ne : t.val x ≠ 0
  pos : 0 < A.val (A.ι (t.val x))

namespace Spot

def scale (w : Spot t) : ℝ := w.A.val (w.A.ι (t.val w.x))

lemma scale_pos (w : Spot t) : 0 < w.scale := w.pos

lemma bears (w : Spot t) : w.A.Bears (t.val w.x) w.scale := ⟨w.ne, rfl⟩

def eval (w : Spot t) (h : VHeight t) : ℝ := h w.A ⟨w.x, w.ne⟩ / w.scale

def push (f : Y ⟶ X) (w : Spot (t.over f)) : Spot t :=
  ⟨w.A, f.app w.x, w.ne, w.pos⟩

section
variable [ChartedAPI k]

/-- A set is large if it contains all arcs from some charted space to
which our distinguished arc lifts. -/
def fence (hx : Charted X) (w : Spot t) : Filter (Spot t) where
  sets := {s | ∃ (Y : Space k) (f : Y ⟶ X), Charted Y ∧
    (∃ y, f.app y = w.x) ∧ ∀ u : Spot (t.over f), push f u ∈ s}
  univ_sets := ⟨_, 𝟙 _, hx, ⟨_, rfl⟩, fun _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨Y, f, hy, e, h⟩ sub
    exact ⟨_, f, hy, e, fun _ => sub (h _)⟩
  inter_sets := by
    rintro s t' ⟨Y, f, hy, ⟨y, ey⟩, h⟩ ⟨Z, g, hz, ⟨z, ez⟩, h'⟩
    refine ⟨_, pb.fst f g ≫ f, hy.pb hz hx .., ⟨⟨(y, z), ey.trans ez.symm⟩, ey⟩, ?_⟩
    have h'' : ∀ u, push (pb.fst f g ≫ f) u ∈ t' := by
      rw [(pb.isPullback f g).w]
      intro u
      exact h' (push (pb.snd f g) u)
    exact fun u => ⟨h (push (pb.fst f g) u), h'' u⟩

lemma descend (hx : Charted X) (hy : Charted Y) {f : Y ⟶ X}
    (w : Spot (t.over f)) {h : VHeight t}
    (conv : Tendsto (fun u => u.eval (h.over f)) (fence hy w)
      (nhds (w.eval (h.over f)))) :
    Tendsto (fun u => u.eval h) (fence hx (push f w))
      (nhds ((push f w).eval h)) := by
  intro s hs
  obtain ⟨Z, g, hz, ⟨z, ez⟩, l⟩ := conv hs
  exact ⟨Z, g ≫ f, hz, ⟨z, congrArg _ ez⟩, l⟩

variable [AmpleAPI]

lemma dvd (hx : Charted X) (w : Spot t) [IsAlgClosed w.A.K]
    (a b : (unit X).Sec) (h : a.eval w.x ∣ b.eval w.x) :
    ∀ᶠ u in fence hx w, a.eval u.x ∣ b.eval u.x := by
  obtain ⟨Y, s, sky⟩ := hx.sky Unit
  let Z := X ×ₛ Y
  let d : (unit Z).Sec := {
    eval := fun p => (b.eval p.1 : _) - (a.eval p.1 : _) * ((s ()).eval p.2 : _)
    naturality := by
      rintro R S p _ f rfl
      have ea : f.hom (a.eval p.1) = _ := a.naturality f rfl
      have eb : f.hom (b.eval p.1) = _ := b.naturality f rfl
      have es : f.hom ((s ()).eval p.2) = _ := (s ()).naturality f rfl
      change f.hom (_ - _ * _) = _
      rw [map_sub, map_mul, ea, eb, es]; rfl }
  let E := Z.red d.zeroSet
  have he := (hx.prod sky.charted).red
    (d.isClosed_zeroSet (unit_isLine _).isBundle).isLocallyClosed
  obtain ⟨c, hc⟩ := h
  obtain ⟨y, ey⟩ := sky.arc w.A (fun _ => c)
  have eq : (d.eval (w.x, y) : w.A.R) = 0 :=
    sub_eq_zero.mpr (hc.trans (by rw [ey]))
  have hm : E.mem (w.x, y) := (mem_red_iff _).mpr (d.mem_zeroSet eq)
  refine ⟨_, E.ι ≫ prod.fst, he, ⟨⟨_, hm⟩, rfl⟩, fun u => ?_⟩
  have eq' := (d.value_zero ..).mp ((mem_red_iff _).mp u.x.property ⊥)
  exact ⟨_, sub_eq_zero.mp (show (d.eval u.x.val : u.A.R) = 0 from eq')⟩

end

lemma realize [AmpleAPI] [ChartDimAPI k] [TapLiftAPI k] {hx : Charted X} {w : Spot t}
    {s : Set (Spot t)} (hs : s ∈ fence hx w)
    {C : Set X.Pt} (hc : IsLocallyClosed C) (wc : w.A.center w.x ∈ C)
    (K : ValEnv k) [IsAlgClosed K.K] (τ : K.R) (hτ : τ ≠ 0)
    (hp : 0 < K.val (K.ι τ)) :
    ∃ x : X K.R, ∃ ne pos, (⟨K, x, ne, pos⟩ : Spot t) ∈ s ∧
      t.val x = τ ∧ K.center x ∈ C := by
  obtain ⟨Y, f, hy, ⟨y, eq⟩, h⟩ := hs
  let t' := t.over f
  have ec (A : ValEnv k) (u : Y A.R) : ptMap f (A.center u) = A.center (f.app u) :=
    ptMap_point ..
  have ny : t'.val y ≠ 0 := by change t.val _ ≠ _; rw [eq]; exact w.ne
  have uy : ¬ IsUnit (t'.val y) := by
    change ¬ IsUnit (t.val (f.app y))
    rw [eq]; exact fun hh => w.pos.ne' (w.A.val_isUnit hh)
  have yc : ptMap f (w.A.center y) ∈ C := by rw [ec, eq]; exact wc
  obtain ⟨v, vc, ev⟩ := hy.anchor_arc K τ (fun hh => hp.ne' (K.val_isUnit hh))
    t'.sec y ny uy (hc.preimage (continuous_ptMap f)) yc
  have e : t'.val v = τ := ev
  have n : t'.val v ≠ 0 := by rw [e]; exact hτ
  have p : 0 < K.val (K.ι (t'.val v)) := by rw [e]; exact hp
  exact ⟨f.app v, n, p, h ⟨K, v, n, p⟩, e, by rw [← ec]; exact vc⟩

end Spot

end OAI.NumberTheory.Langlands.AG
