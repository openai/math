module

public import OAI.NumberTheory.Langlands.CarouselMotion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Tent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Seat

/-!
# The plain sector in a Cadence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

open LatticeModifications

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]
section
variable {I : Type} {X P O C E D : DGCat.{0}}
    {u : I → Enh X P} {d : Enh O P} {w : I → Enh C E} {n : Enh D E}

namespace Cadence

variable (c : Cadence r u d w n)

def ladder (H : Stage u d) (U : Stage w n) (q : r) : Ladder H U :=
  ⟨c.F q, (cells c.h).obj q, c.G q, fun i => c.yellow i q, c.green q⟩

variable {c} {H : Stage u d} {U : Stage w n}

lemma Fits.ladder (hc : c.Fits) (H : Stage u d) (U : Stage w n) (q) :
    (c.ladder H U q).Fits :=
  ⟨fun i => hc.yellow i q, hc.green q⟩

lemma Carries.ladder {b a v} (hc : c.Carries H U b a v) (q) :
    (c.ladder H U q).Realized ((cells b).obj q) (a q)
      (fun i => vertex (cpx.single r q) (v i)) where
  left := hc.left q
  right i := by
    have h := (hc.right i).cell q
    rw [send_cell,pull_cell] at h
    exact h
  square i := hc.square i q

variable {A B : DGCat.{0}} (c)

/-- Criterion on a plain-sector action to agree with the Seat via chosen
tents in the source and target. Specify comparisons on the *base* and *pin*
of the tents, then check their square on the seeds. -/
structure Plane (x : Tent H A) (y : Tent U B) (k : Act (cpx r) A B)
    (s : r → Brand (Enh A C)) (z : I → Brand (Act (cpx r) A D))
    (seed : A.Obj → Prop) : Prop where
  source : x.Fits
  target : y.Fits
  left (q) : (s q).Fits (y.base.comp ((cells k).obj q)) ((c.F q).comp x.base)
  right (i) : (z i).Fits (send (y.pin i) k) (pull (x.pin i) c.h)
  square (i q j) (hj : seed j) :
    vertex j (post (w i) (s q) * (c.ladder H U q).tunnel x i) =
      vertex j (pre ((cells k).obj q) (y.bond i) *
        post n (vertex (cpx.single r q) (z i)))

variable {c}

/-! ### Seeing the required arrow lifts -/

lemma vertex_tunnel (c : Cadence r u d w n) (x : Tent H A) (U : Stage w n) (i q j) :
    vertex j ((c.ladder H U q).tunnel x i) =
      c.flash i (x.base.ob j) ((x.pin i).ob j) (vertex j (x.bond i)) q := by
  simp only [ladder,Ladder.tunnel,flash,map_mul,vertex_pre,vertex_post]

-- As in DG.Pre; performance with nested diagram categories.
set_option backward.isDefEq.lazyProjDelta false

lemma cells_natural {k k' : Enh (cpx r) A} {z} (h : Brand.Fits z k k')
    {q q'} (f : q ⟶ q') :
    Across (vertex (cpx.single r q) z) (vertex (cpx.single r q') z)
      ((cells k).map f) ((cells k').map f) := by
  unfold cells
  rewrite [Functor.comp_map,Functor.comp_map]
  apply vertex_natural h

variable {x : Tent H A} {y : Tent U B} {k : Act (cpx r) A B}
    {s : r → Brand (Enh A C)} {z : I → Brand (Act (cpx r) A D)}
    {seed : A.Obj → Prop}

private lemma Plane.litAux (h : c.Plane x y k s z seed)
    {q q' : r} (f : q ⟶ q')
    {a : (c.F q).comp x.base ⟶ (c.F q').comp x.base}
    (ha : Across (s q) (s q') (postMap y.base ((cells k).map f)) a)
    (i : I) :
    let t (q : r) :=
      (post (w i) (s q))⁻¹ *
        (pre ((cells k).obj q) (y.bond i) * post n (vertex (cpx.single r q) (z i)))
    Across (t q) (t q') (postMap (w i) a)
      (postMap n (preMap (x.pin i) ((cells c.h).map f))) := by
  have hr := (cells_natural (h.right i) f).adapt
    (send_cell_arrow _ k f) (pull_cell_arrow _ c.h f)
  have hy := (post_natural (h.target.bond i) ((cells k).map f)).adapt
    (postMap_postMap (w i) y.base _) (postMap_postMap n (y.pin i) _)
  exact (ha.post (w i)).symm.trans (hy.trans (hr.post n))

lemma Plane.lit (h : c.Plane x y k s z seed) (j) (hj : seed j) : c.Lit (x.base.ob j) := by
  intro q q' f
  obtain ⟨a,ha⟩ := (h.left q).reach (h.left q') (postMap y.base ((cells k).map f))
  refine ⟨atV a j, fun i => ⟨(x.pin i).ob j, _, (h.source.bond i).vertex j, ?_⟩⟩
  have t := (h.litAux f ha i).vertex j
  simp only [map_mul, map_inv, atV_postMap, atV_preMap] at t
  have sq p := h.square i p j hj
  simp only [map_mul,vertex_tunnel] at sq
  rewrite [← sq q, ← sq q', inv_mul_cancel_left, inv_mul_cancel_left] at t
  exact t

lemma Lit.iso (hc : c.Fits) {x x'} (h : c.Lit x) (e : x ≅ x') : c.Lit x' := by
  intro q q' f
  obtain ⟨a,ha⟩ := h f
  obtain ⟨a',ha'⟩ := ((fits e).push (c.F q)).reach ((fits e).push (c.F q')) a
  refine ⟨a', fun i => ?_⟩
  obtain ⟨o,b,hb,hf⟩ := ha i
  refine ⟨o, _, (((fits e).push (u i)).symm.trans hb), ?_⟩
  have t r :
      c.flash i x' o ((push (u i) (sig e))⁻¹ * b) r =
        (push (w i) (push (c.F r) (sig e)))⁻¹ * c.flash i x o b r := by
    have n := naturality (hc.yellow i r) (fits e)
    unfold flash
    rw [map_mul,map_inv, ←push_comp, ←push_comp, eq_inv_mul_iff_mul_eq.mpr n]
    group
  rw [t,t]
  exact (ha'.push (w i)).symm.trans hf

/-! ### Constructing the matching -/

section

variable {b : Act (cpx r) H.cat U.cat}
    {a : r → Brand (Enh H.cat C)}
    {v : I → Brand (Act (cpx r) H.cat D)}

/-- Desired conclusion: matching along the tents, with a specified
pin (right) result. -/
structure Lyric (c : Cadence r u d w n) (x : Tent H A) (y : Tent U B)
    (k : Act (cpx r) A B) (b : Act (cpx r) H.cat U.cat)
    (z : I → Brand (Act (cpx r) A D)) (v : I → Brand (Act (cpx r) H.cat D))
    (l : Brand (Act (cpx r) A U.cat)) : Prop where
  along : l.Fits (send y.map k) (pull x.map b)
  right (i) :
    sent (U.q i) l * pulled x.map (v i) * switchIn c.h (x.right i) =
      switchOut k (y.right i) * z i

structure FullLyric (c : Cadence r u d w n) (x : Tent H A) (y : Tent U B)
    (k : Act (cpx r) A B) (b : Act (cpx r) H.cat U.cat)
    (s : r → Brand (Enh A C)) (z : I → Brand (Act (cpx r) A D))
    (a : r → Brand (Enh H.cat C)) (v : I → Brand (Act (cpx r) H.cat D))
    (l : Brand (Act (cpx r) A U.cat)) : Prop extends c.Lyric x y k b z v l where
  left (q) :
    post U.p (vertex (cpx.single r q) l) *
      pre x.map (a q) * post (c.F q) x.left =
        pre ((cells k).obj q) y.left * s q

/-- Comparison through the base leg and a cell. -/
private def wei (x : Tent H A) (c : Cadence r u d w n)
    (a : r → Brand (Enh H.cat C)) (q : r) : Brand (Enh A C) :=
  pre x.map (a q) * post (c.F q) x.left

private def zai (x : Tent H A) (c : Cadence r u d w n)
    (v : I → Brand (Act (cpx r) H.cat D)) (i : I) : Brand (Act (cpx r) A D) :=
  pulled x.map (v i) * switchIn c.h (x.right i)

private lemma zai_fits (hc : c.Carries H U b a v) (hx : x.Fits) (i : I) :
    (zai x c v i).Fits (send (U.q i) (pull x.map b)) (pull (x.pin i) c.h) := by
  have p := (hc.right i).pulled x.map
  rw [←send_pull,pull_pull] at p
  exact p.trans ((hx.right i).switchIn c.h)

private lemma wei_fits (hc : c.Carries H U b a v) (hx : x.Fits) (q : r) :
    (wei x c a q).Fits (U.p.comp ((cells (pull x.map b)).obj q))
      ((c.F q).comp x.base) := by
  have p := (hc.left q).pre x.map
  rw [DGCat.Obj.comp_assoc,DGCat.Obj.comp_assoc] at p
  rw [pull_cell]
  exact p.trans (hx.left.post _)

private lemma wei_square (fit : c.Fits) (hc : c.Carries H U b a v)
    (hx : x.Fits) (i : I) (q : r) :
    post (w i) (wei x c a q) * (c.ladder H U q).tunnel x i =
      pre ((cells (pull x.map b)).obj q) (bond U i) *
        post n (vertex (cpx.single r q) (zai x c v i)) := by
  rw [pull_cell, zai, map_mul, vertex_pulled x.map (v i), vertex_switchIn c.h]
  exact ((fit.ladder H U q).carry (hc.ladder q) hx).square i

private lemma Plane.leftFits (p : c.Plane x y k s z seed) (q) :
    (pre ((cells k).obj q) y.left * s q).Fits
      (U.p.comp ((cells (send y.map k)).obj q))
      ((c.F q).comp x.base) := by
  have h := p.target.left.pre ((cells k).obj q)
  rw [DGCat.Obj.comp_assoc] at h
  rw [send_cell]
  exact h.trans (p.left q)

-- Simple group calculation for gluing squares
private lemma glueGroup {G : Type} [Group G] (a b c d e f g h i j : G)
    (e₁ : a * b = c * d) (e₂ : e * f = b * g)
    (e₃ : h * f = i * j) :
    a * e * h⁻¹ * i = c * (d * g * j⁻¹) := by
  rw [eq_mul_inv_iff_mul_eq.mpr e₁, eq_mul_inv_iff_mul_eq.mpr e₂,
    eq_mul_inv_iff_mul_eq.mpr e₃]
  group

private lemma remix_square (fit : c.Fits) (hc : c.Carries H U b a v)
    (p : c.Plane x y k s z seed) (i : I) (q : r) (j : A.Obj) (hj : seed j) :
    vertex j (post (w i) ((pre ((cells k).obj q) y.left * s q) * (wei x c a q)⁻¹) *
      pre ((cells (pull x.map b)).obj q) (bond U i)) =
    vertex j (pre ((cells (send y.map k)).obj q) (bond U i) *
      post n (vertex (cpx.single r q)
        ((switchOut k (y.right i) * z i) * (zai x c v i)⁻¹))) := by
  rw [send_cell]
  have s₁ := congrArg (vertex j) ((p.target.under ((cells k).obj q)).square i)
  have s₂ := p.square i q j hj
  have s₃ := congrArg (vertex j) (wei_square fit hc p.source i q)
  simp only [Tent.under,map_mul,map_inv] at s₁ s₂ s₃ ⊢
  rw [vertex_switchOut k]
  exact glueGroup _ _ _ _ _ _ _ _ _ _ s₁ s₂ s₃

end
end Cadence
end

namespace Cadence

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Nonempty I]
    {Bx Bp Ba : SealBase} (X : Seal Bx) (O P : Seal Bp) (A : Seal Ba)
    {B C E D : DGCat.{0}} [Stable C] [Stable E] [Stable D]
    {u : I → Enh X.S P.S} {d : Enh O.S P.S} {w : I → Enh C E} {n : Enh D E}
    {H : Stage u d} {U : Stage w n} {c : Cadence r u d w n}
    {ac : Set (Price C.triCat)} {ae : Set (Price E.triCat)}
    {x : Tent H A.S} {y : Tent U B}
    {k : Act (cpx r) A.S B} {s : r → Brand (Enh A.S C)}
    {z : I → Brand (Act (cpx r) A.S D)} {seed : A.S.Obj → Prop}

/-- Given plane data along a plain sector, *any* Seat matches it
(assuming source Track and price displays). -/
theorem Plane.full_lyric [SeatLaw]
    (p : c.Plane x y k s z seed) (j : Judging X O P ac ae c)
    (fit : c.Fits) {m : Seal.Mode} (tr : Track A m) (cov : Covers A X x.base)
    (enough : ∀ i, seed (A.gen.ob i))
    {b a v} (hc : c.Carries H U b a v) : ∃ l, c.FullLyric x y k b s z a v l := by
  have close : ClosePack A ac (fun q => U.p.comp ((cells (send y.map k)).obj q)) :=
    closePack fun q q' => ((j.price.pair q q').pre cov).iso
      (p.leftFits q).symm.iso (p.leftFits q').symm.iso
  have ref : Refrain A U (send y.map k) (pull x.map b)
      (fun q => (pre ((cells k).obj q) y.left * s q) * (wei x c a q)⁻¹)
      (fun i => (switchOut k (y.right i) * z i) * (zai x c v i)⁻¹) := by
    refine ⟨fun q => (p.leftFits q).trans (wei_fits hc p.source q).symm,
      fun i => ?_, fun i q j => remix_square fit hc p i q _ (enough j)⟩
    rw [send_send _ y.map]
    exact (((p.target.right i).switchOut k).trans (p.right i)).trans
      (zai_fits hc p.source i).symm
  obtain ⟨l,along,left,right⟩ :=
    SeatLaw.again A U tr j.finish j.pool.toFinish j.displays close ref
  refine ⟨l, ⟨along, fun i => ?_⟩, fun q => ?_⟩
  · rw [sent,right,zai]; group
  · rw [left,wei]; group

theorem Plane.lyric [SeatLaw]
    (p : c.Plane x y k s z seed) (j : Judging X O P ac ae c)
    (fit : c.Fits) {m : Seal.Mode} (tr : Track A m) (cov : Covers A X x.base)
    (enough : ∀ i, seed (A.gen.ob i))
    {b a v} (hc : c.Carries H U b a v) : ∃ l, c.Lyric x y k b z v l := by
  obtain ⟨l,h⟩ := Plane.full_lyric X O P A p j fit tr cov enough hc
  exact ⟨l,h.toLyric⟩

/-- Also constructs a Seat if all color seeds are covered. -/
theorem Plane.seat [SeatLaw]
    (p : c.Plane x y k s z seed) (j : Judging X O P ac ae c)
    (fit : c.Fits)
    (all : ∀ i, ∃ a, seed a ∧ Nonempty (x.base.ob a ≅ X.gen.ob i)) :
    ∃ b a v, c.Carries H U b a v := by
  apply SeatLaw.seat X O P H U c j fit
  intro i
  obtain ⟨a,ha,⟨e⟩⟩ := all i
  exact Lit.iso fit (p.lit a ha) e

end Cadence
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
