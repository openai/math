module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Assemble

/-!
# The two action lifts (pin upgrade, then color)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

open LatticeModifications

namespace Cadence

set_option backward.isDefEq.lazyProjDelta false

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]
section
variable {I : Type} {X P O C E D : DGCat.{0}}
    {u : I → Enh X P} {d : Enh O P} {w : I → Enh C E} {n : Enh D E}
    {c : Cadence r u d w n}

section

/-- Pin action ascended. -/
structure Green (c : Cadence r u d w n)
    (g : Act (cpx r) P E) (e : Brand (Act (cpx r) O E)) : Prop where
  lenses : (cells g).obj = c.G
  word : Brand.Fits e (pull d g) (send n c.h)
  cell (q) : vertex (cpx.single r q) e = c.green q

/-- Color action with its pin comparisons. -/
structure Yellow (c : Cadence r u d w n)
    (f : Act (cpx r) X C) (g : Act (cpx r) P E)
    (z : I → Brand (Act (cpx r) X E)) : Prop where
  lenses : (cells f).obj = c.F
  word (i) : Brand.Fits (z i) (send (w i) f) (pull (u i) g)
  cell (i q) : vertex (cpx.single r q) (z i) = c.yellow i q

variable {g : Act (cpx r) P E} {e : Brand (Act (cpx r) O E)} (gr : c.Green g e)

include gr

lemma Green.lift {x : X.Obj} (lit : c.Lit x)
    {q q' : r} (f : q ⟶ q') :
    ∃ a : (c.F q).ob x ⟶ (c.F q').ob x, ∀ i,
      Across (vertex x (c.yellow i q)) (vertex x (c.yellow i q'))
        ((w i).h.map a) (atV ((cells (pull (u i) g)).map f) x) := by
  obtain ⟨a,h⟩ := lit f
  refine ⟨a, fun i => ?_⟩
  obtain ⟨o,b,hb,sq⟩ := h i
  have endgame := ((stride gr.word f).adapt
    (pull_cell_arrow d g f) (send_cell_arrow n c.h f)).vertex o
  rw [gr.cell, gr.cell, atV_preMap, atV_postMap] at endgame
  have halfway := natural_vertex ((cells g).map f) hb
  have t := (sq.trans endgame.symm).trans halfway.symm
  -- Only the words use the equalities of lenses
  simp only [flash, ←gr.lenses, mul_inv_cancel_right] at t
  refine t.adapt .refl ?_
  rw [←atV_preMap]
  exact (pull_cell_arrow (u i) g f).symm.vertex x

variable {f : Act (cpx r) X C} {z : I → Brand (Act (cpx r) X E)}

lemma Yellow.bridge (ye : c.Yellow f g z) (H : Stage u d) (i : I) :
    ∃ v, Brand.Fits v (send (w i) (pull H.p f)) (send n (pull (H.q i) c.h)) ∧
      ∀ q, vertex (cpx.single r q) v = c.path H i q := by
  have a := (ye.word i).pulled H.p
  have b := gr.word.pulled (H.q i)
  rw [←send_pull,pull_pull] at a b
  refine ⟨_, (a.trans ((bond_fits H i).switchIn g)).trans b, fun q => ?_⟩
  rw [map_mul, map_mul, vertex_pulled H.p (z i), ye.cell, vertex_pulled (H.q i) e,
    gr.cell, vertex_switchIn g, path, ←gr.lenses]
  rfl

/-- Intermediate data for gluing the raw action over a stage. -/
def Over (c : Cadence r u d w n) (H : Stage u d) : Prop :=
  ∃ k : Act (cpx r) H.cat C,
    (∀ q, (cells k).obj q = (c.F q).comp H.p) ∧
      ∀ i, ∃ v, Brand.Fits v (send (w i) k) (send n (pull (H.q i) c.h)) ∧
        ∀ q, vertex (cpx.single r q) v = c.path H i q

lemma Yellow.over (ye : c.Yellow f g z) (H : Stage u d) :
    c.Over H :=
  ⟨pull H.p f, fun q => by rw [pull_cell,ye.lenses], ye.bridge gr H⟩

end
end

variable [MoritaLaw] [JackLaw]
    {I : Type}
    {Bx Bp : SealBase} {x : Seal Bx} {o p : Seal Bp}
    {C E D : DGCat.{0}} [Stable C] [Stable E]
    {u : I → Enh x.S p.S} {d : Enh o.S p.S}
    {w : I → Enh C E} {n : Enh D E}
    {ac : Set (Price C.triCat)} {ae : Set (Price E.triCat)}
    {c : Cadence r u d w n}
    (j : Judging x o p ac ae c) (fit : c.Fits)

include j fit

lemma makeGreen : ∃ g e, c.Green g e := by
  have sep (q q') : Separates p (c.G q) (c.G q') :=
    JackLaw.separates j.pin.pin j.pool.toFinish (j.pinPrice.pair q q')
  have re (q q') : Returns o p d (c.G q) (c.G q') :=
    JackLaw.returns j.pin j.pool (j.pinPrice.pair q q')
  obtain ⟨g,h,e,a,b⟩ := assemble_pre c.G d (send n c.h) c.green
    (fun q q' => (sep q q').noNeg)
    (fun q q' => (re q q').before.noNeg)
    (fun q => by rw [send_cell]; exact fit.green q)
    (fun q q' => (re q q').bijective)
  exact ⟨g,e,h,a,b⟩

variable [Nonempty I] (lit : ∀ a, c.Lit (x.gen.ob a))

include lit

lemma Green.makeYellow {g e} (gr : c.Green g e) : ∃ f z, c.Yellow f g z := by
  have sep (q q') : Separates x (c.F q) (c.F q') :=
    JackLaw.separates j.color j.finish (j.price.pair q q')
  have spot (i q q') : Spots x (w i) (c.F q) (c.F q') :=
    JackLaw.spots j.color j.finish j.pool.toFinish (j.displays i) (j.price.pair q q')
  obtain ⟨f,h,v⟩ := assemble_post x c.F w (fun i => pull (u i) g) c.yellow
    (fun q q' => (sep q q').noNeg) spot
    (fun i q => by rw [pull_cell, gr.lenses]; exact fit.yellow i q)
    (fun f a => gr.lift (lit a) f)
  choose z m n using v
  exact ⟨f,z,h,m,n⟩

lemma over (H : Stage u d) : c.Over H := by
  obtain ⟨g,e,gr⟩ := makeGreen j fit
  obtain ⟨f,z,ye⟩ := gr.makeYellow j fit lit
  exact ye.over gr H

end Cadence

/-! ## Matching coherently after a price display; seat gluing -/

set_option backward.isDefEq.lazyProjDelta false

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]

variable {B : SealBase} {s : Seal B} {C E D : DGCat.{0}}

lemma Separates.word_ext {F G : Enh s.S C} (sep : Separates s F F)
    {a b : Brand (Enh s.S C)}
    (ha : a.Fits F G) (hb : b.Fits F G)
    (e : ∀ i, vertex (s.gen.ob i) a = vertex (s.gen.ob i) b) :
    a = b := by
  suffices t : a*b⁻¹ = 1 by simpa using congrArg (· * b) t
  obtain ⟨f,h⟩ := ha.trans hb.symm
  suffices f = Iso.refl F by rw [←h,this]; simp
  refine Iso.ext (sep.ext (fun i => ?_))
  have v : vertex (s.gen.ob i) (sig f) = vertex (s.gen.ob i) (sig (Iso.refl F)) := by
    rw [h,map_mul,map_inv,e,mul_inv_cancel]
    simp
  rw [←sig_vertex, ←sig_vertex] at v
  exact congrArg Iso.hom (injective v)

lemma Spots.across {p : Enh C E} {F F' G G' : Enh s.S C}
    (spot : Spots s p F F')
    {f : F ⟶ F'} {g : G ⟶ G'}
    {a b : Brand (Enh s.S C)}
    (ha : a.Fits F G) (hb : b.Fits F' G')
    (sq : Across (post p a) (post p b) (postMap p f) (postMap p g)) :
    Across a b f g := by
  obtain ⟨f',t⟩ := ha.source hb g
  rwa [spot.faithful (sq.symm.unique (t.post p).symm)]

variable {I : Type}

section
variable {b k : Act (cpx r) s.S C} {p : Enh C E}

lemma seen_on_cell (spot : ∀ q q', Spots s p ((cells b).obj q) ((cells b).obj q'))
    {z : Brand (Act (cpx r) s.S E)}
    (h : z.Fits (send p b) (send p k))
    {q} {a : Brand (Enh s.S C)}
    (ha : a.Fits ((cells b).obj q) ((cells k).obj q))
    (sq : ∀ j, vertex (s.gen.ob j) (post p a) =
      vertex (s.gen.ob j) (vertex (cpx.single r q) z)) :
    post p a = vertex (cpx.single r q) z := by
  have t := h.cell q
  rw [send_cell, send_cell] at t
  exact (spot q q).after.word_ext (ha.post p) t sq

variable [MoritaLaw] [Stable C] [Stable E] [Nonempty I]

lemma match_displays {w : I → Enh C E}
    (d : Dry (cells b).obj)
    (spot : ∀ i q q', Spots s (w i) ((cells b).obj q) ((cells b).obj q'))
    {z : I → Brand (Act (cpx r) s.S E)}
    (h : ∀ i, (z i).Fits (send (w i) b) (send (w i) k))
    {a : r → Brand (Enh s.S C)}
    (ha : ∀ q, (a q).Fits ((cells b).obj q) ((cells k).obj q))
    (sq : ∀ i q j, vertex (s.gen.ob j) (post (w i) (a q)) =
      vertex (s.gen.ob j) (vertex (cpx.single r q) (z i))) :
    ∃ u : Brand (Act (cpx r) s.S C), u.Fits b k ∧
      (∀ q, vertex (cpx.single r q) u = a q) ∧
      ∀ i, sent (w i) u = z i := by
  have seen (i q) := seen_on_cell (spot i) (h i) (ha q) (sq i q)
  obtain ⟨u,hu,e⟩ := cell_lift d ha fun {q q'} f => by
    let i : I := Classical.ofNonempty
    refine (spot i q q').across (ha q) (ha q') ?_
    rw [seen,seen]
    exact (stride (h i) f).adapt (send_cell_arrow (w i) b f) (send_cell_arrow (w i) k f)
  refine ⟨u,hu,e,fun i => cell_ext ?_ (hu.sent (w i)) (h i) ?_⟩
  · intro q q'
    rw [send_cell,send_cell]
    exact (spot i q q').after.noNeg
  · intro q
    rw [vertex_sent (w i) u, e, seen]

end

variable {w : I → Enh C E} {n : Enh D E} (U : Stage w n)

/-- What we'll need from the multi-pullback on a nested diagram. -/
structure Ringing (r : Type) [SmallCategory r] [Preadditive r] [Linear ℚ r]
    (U : Stage w n) (T : DGCat.{0}) where
  ring (b : Act (cpx r) T U.cat) (i : I) : Brand (Act (cpx r) T E)
  fits (b i) : (ring b i).Fits (send (w i) (send U.p b)) (send n (send (U.q i) b))
  cell (b i q) :
    vertex (cpx.single r q) (ring b i) = pre ((cells b).obj q) (bond U i)
  ess {b : Act (cpx r) T C} {k : I → Act (cpx r) T D} {z : I → Brand (Act (cpx r) T E)}
    (h : ∀ i, Fits (z i) (send (w i) b) (send n (k i))) :
    ∃ x a, ∃ v : I → Brand (Act (cpx r) T D), Fits a (send U.p x) b ∧ (∀ i, Fits (v i) (send (U.q i) x) (k i)) ∧
      ∀ i, sent (w i) a * z i = ring x i * sent n (v i)
  full {b k : Act (cpx r) T U.cat} {a} {v : I → Brand (Act (cpx r) T D)}
    (left : Fits a (send U.p b) (send U.p k))
    (right : ∀ i, Fits (v i) (send (U.q i) b) (send (U.q i) k))
    (sq : ∀ i, sent (w i) a * ring k i = ring b i * sent n (v i)) :
    ∃ u, Fits u b k ∧ sent U.p u = a ∧ ∀ i, sent (U.q i) u = v i

variable [MoritaLaw] [JackLaw] [Stable C] [Stable E] [Nonempty I]

theorem Ringing.again (R : Ringing r U s.S) : RepeatGoal (r := r) s U := by
  intro m ac ae b k a v tr fin fine disp close ref
  have d : Dry (cells (send U.p b)).obj := by
    intro q q'
    rw [send_cell,send_cell]
    exact (JackLaw.separates tr fin (close.pair q q')).noNeg
  have spot (i q q') : Spots s (w i) ((cells (send U.p b)).obj q)
      ((cells (send U.p b)).obj q') := by
    rw [send_cell,send_cell]
    exact JackLaw.spots tr fin fine (disp i) (close.pair q q')
  let z i := R.ring b i * sent n (v i) * (R.ring k i)⁻¹
  obtain ⟨u,hu,e,con⟩ := match_displays (k := send U.p k) (z := z) (a := a) d spot
    (fun i => ((R.fits b i).trans ((ref.right i).sent n)).trans (R.fits k i).symm)
    (fun q => by rw [send_cell,send_cell]; exact ref.left q)
    (fun i q j => by
      unfold z
      rw [map_mul,map_inv,map_mul (vertex (cpx.single r q)) (R.ring b i),
        R.cell, R.cell, vertex_sent n (v i),
        map_mul,map_inv, eq_mul_inv_iff_mul_eq, ←map_mul]
      exact ref.square i q j)
  obtain ⟨t,ht,left,right⟩ := R.full hu ref.right fun i => eq_mul_inv_iff_mul_eq.mp (con i)
  refine ⟨t,ht,fun q => ?_,right⟩
  rw [←vertex_sent U.p t,left,e]

variable {Bx Bp : SealBase} (x : Seal Bx) (o p : Seal Bp)
    {u : I → Enh x.S p.S} {d : Enh o.S p.S}

theorem Ringing.seat (H : Stage u d) (R : Ringing r U H.cat) :
    SeatGoal (r := r) x o p H U := by
  intro _ _ c j fit lit
  obtain ⟨k,l,over⟩ := Cadence.over j fit lit H
  choose z hz e using over
  obtain ⟨b,a,v,ha,hv,sq⟩ := R.ess hz
  refine ⟨b,(fun q => vertex (cpx.single r q) a),v,?_,hv,?_⟩
  · intro q
    have t := ha.cell q
    rw [send_cell,l] at t
    exact t
  · intro i q
    rw [←vertex_sent (w i) a, ←e, ←R.cell, ←vertex_sent n (v i), ←map_mul, sq, map_mul]
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
