module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See

/-!
# Plays: coherent operations run in windows

A play gives allowed arrows between box sections (indexed also by family
point). It must respect identification along any step **to a singleton
window** whenever boxes are regular, addresses match, and both arrows are
allowed. Thus, if it works over given addresses (produces an arrow on
some regular boxes, cofinally in singleton windows), all such arrows then
agree pointwise. This gives a global arrow, with an equation using any
window in which the play runs.

For construction we also give a few combinators composing plays through
specified intermediate addresses. This is useful even when no intermediate
address denotes a good cell or has been globally coordinated.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log Filter Skip

/-- A coherent operation, not necessarily available on every input. -/
structure PlayG (C : Context) (g : Glass C.R) where
  Runs {W : WX C} (i : W.α) {x y : W.Box} (f : x.secG g ⟶ y.secG g) : Prop
  step {W V : WX C} (s : W.Step V) (j : V.α) (one : Subsingleton V.α)
    {x y : W.Box} {x' y' : V.Box}
    (hx : x.BlankG g) (hy : y.BlankG g) (hx' : x'.BlankG g) (hy' : y'.BlankG g)
    (a : s.MatchBox x x') (b : s.MatchBox y y')
    {f : x.secG g ⟶ y.secG g} {f' : x'.secG g ⟶ y'.secG g}
    (p : Runs (s.r j) f) (p' : Runs j f') :
      here f ≫ₛ s.skip hy hy' b = s.skip hx hx' a ≫ₛ here f'

abbrev Play (C : Context) := PlayG C (.clear _)


namespace PlayG
variable {C : Context} {g : Glass C.R} {W V : WX C}
variable (p : PlayG C g)
variable {A B : TCell} {X Y : Dress C}
variable {i : W.α} {x y : W.Box} {f : x.secG g ⟶ y.secG g}

/-- There is a run at these addresses on regular boxes. -/
def Hit (A B : TCell) (W : WX C) (i : W.α) : Prop :=
  ∃ x y : W.Box, x.addr i = A ∧ y.addr i = B ∧ x.BlankG g ∧ y.BlankG g ∧
    ∃ f : x.secG g ⟶ y.secG g, p.Runs i f

lemma hit (ex : x.addr i = A) (ey : y.addr i = B)
    (hx : x.BlankG g) (hy : y.BlankG g)
    (h : p.Runs i f) :
    p.Hit A B W i :=
  ⟨x,y,ex,ey,hx,hy,f,h⟩

/-- The play works at these addresses. -/
def Works (A B : TCell) : Prop :=
  ∃ᶠ v in C.large, p.Hit A B v.w v.i

lemma works (h : ∀ᶠ v in C.large, p.Hit A B v.w v.i) :
    p.Works A B :=
  h.frequently

lemma works_of_covers {s} (hs : C.Block s)
    (h : ∀ (W : WX C) (i : W.α), W.Covers s i → p.Hit A B W i) :
    p.Works A B :=
  p.works (hs.eventually h)


def Candidate (X Y : Dress C) (a : X.rawG g ⟶ Y.rawG g) : Prop :=
  ∃ (W : WX C) (i : W.α) (x y : W.Box)
    (hx : x.SeesG g i X) (hy : y.SeesG g i Y)
    (f : x.secG g ⟶ y.secG g), p.Runs i f ∧ hx.send hy f = a

lemma candidate (hx : x.SeesG g i X) (hy : y.SeesG g i Y)
    (h : p.Runs i f) :
    p.Candidate X Y (hx.send hy f) :=
  ⟨W,i,x,y,hx,hy,f,h,rfl⟩

open Classical in
/-- Arrow of the play. Meaningful when the play works on these cells. -/
def arrow (X Y : Dress C) : X.rawG g ⟶ Y.rawG g :=
  if h : ∃ a, p.Candidate X Y a then h.choose else 0

lemma arrow_candidate (h : ∃ a, p.Candidate X Y a) :
    p.Candidate X Y (p.arrow X Y) := by
  rw [arrow,dite_eq_left h]; exact h.choose_spec

lemma send_extends {j : V.α} (e : V.Extends j W i)
    (hx : x.SeesG g i X) (hy : y.SeesG g i Y)
    (h : p.Runs i f) {x' y' : V.Box}
    (hx' : x'.SeesG g j X) (hy' : y'.SeesG g j Y)
    {f' : x'.secG g ⟶ y'.secG g}
    (h' : p.Runs j f') :
    hx.send hy f = hx'.send hy' f' := by
  have a := e.step.matchBox_of_addr j e.covers.one (hx.addr.trans hx'.addr.symm)
  have b := e.step.matchBox_of_addr j e.covers.one (hy.addr.trans hy'.addr.symm)

  exact WX.Box.SeesG.send_step e.step hx hy hx' hy' a b
    (p.step e.step j e.covers.one _ _ _ _ a b h h')

variable {p}

lemma Works.unique (h : p.Works X.cell Y.cell)
    {a b} (ha : p.Candidate X Y a) (hb : p.Candidate X Y b) :
    a = b := by
  obtain ⟨W,i,x,y,hx,hy,f,k,rfl⟩ := ha
  obtain ⟨V,j,x',y',hx',hy',f',k',rfl⟩ := hb
  obtain ⟨v,⟨u,w,ux,wy,hu,hw,t,ht⟩,e,e'⟩ :=
    (h.and_eventually ((W.large_extends i).and (V.large_extends j))).exists
  have su : u.SeesG g v.i X :=
    ⟨hu,hx.valid,hx.subset.trans e.covers.subset,ux⟩
  have sw : w.SeesG g v.i Y :=
    ⟨hw,hy.valid,hy.subset.trans e.covers.subset,wy⟩
  exact (p.send_extends e hx hy k su sw ht).trans
    (p.send_extends e' hx' hy' k' su sw ht).symm

/-- Local computation of the global arrow. -/
lemma Works.arrow (h : p.Works X.cell Y.cell)
    (hx : x.SeesG g i X) (hy : y.SeesG g i Y)
    (k : p.Runs i f) :
    hx.send hy f = p.arrow X Y :=
  have a := p.candidate hx hy k
  h.unique a (p.arrow_candidate ⟨_,a⟩)

lemma Works.over (h : p.Works X.cell Y.cell)
    (hx : x.SeesG g i X) (hy : y.SeesG g i Y)
    (k : p.Runs i f) :
    (p.arrow X Y).over (g.live (W.support i)) := by
  rw [← h.arrow hx hy k]
  exact hx.send_over hy f

lemma Works.sees (h : p.Works X.cell Y.cell) (hx : X.Valid) (hy : Y.Valid) :
    ∃ (W : WX C) (i : W.α) (x y : W.Box),
      x.SeesG g i X ∧ y.SeesG g i Y ∧ ∃ f : x.secG g ⟶ y.secG g, p.Runs i f := by
  obtain ⟨v,⟨x,y,ex,ey,bx,by',f,e⟩,cx,cy⟩ :=
    (h.and_eventually (hx.block.covers.and hy.block.covers)).exists
  exact ⟨v.w,v.i,x,y,⟨bx,hx,cx.subset,ex⟩,⟨by',hy,cy.subset,ey⟩,f,e⟩

lemma Works.regauge (h : p.Works X.cell Y.cell) (hx : X.Valid) (hy : Y.Valid)
    {a : Gauge X.raw} {b : Gauge Y.raw}
    (ha : a.Over (C.inBlock X.support)) (hb : b.Over (C.inBlock Y.support)) :
    p.arrow X Y ≫ g.push.map b.hom =
      g.push.map a.hom ≫ p.arrow (X.regauge a) (Y.regauge b) := by
  obtain ⟨_,_,_,_,x,y,f,k⟩ := h.sees hx hy
  have h' : p.Works (X.regauge a).cell (Y.regauge b).cell := h
  rw [← h.arrow x y k,← h'.arrow (x.regauge ha) (y.regauge hb) k,x.send_regauge y ha hb]

variable (p)

/-- Composite via the specified intermediate cell. -/
def comp (Z : TCell) (q : PlayG C g) : PlayG C g where
  Runs {W} i {x y} f :=
    ∃ z : W.Box, z.addr i = Z ∧ z.BlankG g ∧
      ∃ (a : x.secG g ⟶ z.secG g) (b : z.secG g ⟶ y.secG g),
        p.Runs i a ∧ q.Runs i b ∧ f = a ≫ b
  step {_ _} s j one {_ _ _ _} hx hy hx' hy' x y {_ _} h h' := by
    obtain ⟨z,e,k,a,b,u,v,rfl⟩ := h
    obtain ⟨z',e',k',a',b',u',v',rfl⟩ := h'
    have m := s.matchBox_of_addr j one (e.trans e'.symm)
    rw [here_comp,Skip.assoc,q.step s j one k hy k' hy' m y v v',
      reassoc (p.step s j one hx k hx' k' x m u u'),here_comp]

private lemma cancel_right {P Q : Type*} [Category* P] [Category* Q]
    {X : P} {Y Z : Q} {u v : Skip X Y} (f : Y ⟶ Z) [Mono f]
    (h : u ≫ₛ here f = v ≫ₛ here f) :
    u = v := by
  rcases u with ⟨F,a⟩
  rcases v with ⟨G,b⟩
  have e : F = G := congrArg Skip.base h
  subst G
  exact mk_inj.mpr ((cancel_mono f).mp ((mk_inj (F := F)).mp h))

/-- Right division through the specified cell. -/
def div (Z : TCell) (q : PlayG C g) : PlayG C g where
  Runs {W} i {_ y} f :=
    ∃ z : W.Box, z.addr i = Z ∧ z.BlankG g ∧
      ∃ b : y.secG g ⟶ z.secG g,
        Mono b ∧ p.Runs i (f ≫ b) ∧ q.Runs i b

  step {_ _} s j one {_ _ _ _} hx hy hx' hy' x y {_ _} h h' := by
    obtain ⟨z,e,k,b,_,u,v⟩ := h
    obtain ⟨z',e',k',b',mb,u',v'⟩ := h'
    have m := s.matchBox_of_addr j one (e.trans e'.symm)
    apply cancel_right b'
    rw [Skip.assoc,← q.step s j one hy k hy' k' y m v v',← Skip.assoc,← here_comp,
      p.step s j one hx k hx' k' x m u u',here_comp,Skip.assoc]

/-- Run the inverse. -/
def inv : PlayG C g where
  Runs {_} i {x y} f := ∃ e : x.secG g ≅ y.secG g, p.Runs i e.inv ∧ f = e.hom
  step {_ _} s j one {_ _ _ _} hx hy hx' hy' x y {_ _} h h' := by
    obtain ⟨e,k,rfl⟩ := h
    obtain ⟨e',k',rfl⟩ := h'
    apply cancel_right e'.inv
    rw [Skip.assoc,← p.step s j one hy hx hy' hx' y x k k',← Skip.assoc,← here_comp,
      Skip.assoc _ (here e'.hom),← here_comp,e.hom_inv_id,e'.hom_inv_id,id_seq,seq_id]


/-- Coefficient push of a play. -/
def more (k : g.Over) : PlayG C (g.trans k) where
  Runs {_} i {x y} f := x.BlankG g ∧ y.BlankG g ∧
    ∃ a : x.secG g ⟶ y.secG g, p.Runs i a ∧
      here a ≫ₛ y.skip g k = x.skip g k ≫ₛ here f
  step {_ _} s j one {x y x' y'} _ _ _ _ u v {_ _} h h' := by
    obtain ⟨hx,hy,a,r,e⟩ := h
    obtain ⟨hx',hy',a',r',e'⟩ := h'
    apply (x.tight_skip g k).cancel
    · change 𝟭 _ ⋙ s.obsG _ = s.obsG _ ⋙ 𝟭 _
      rw [Functor.id_comp,Functor.comp_id]
    rw [← reassoc e,← s.skip_more k hy hy' v,
      reassoc (p.step s j one hx hy hx' hy' u v r r'), e', reassoc (s.skip_more k hx hx' u)]

lemma runs_more (k : g.Over) (hx : x.BlankG g) (hy : y.BlankG g)
    (h : p.Runs i f) :
    ∃ a, (p.more k).Runs i a ∧ here f ≫ₛ y.skip g k = x.skip g k ≫ₛ here a := by
  let a := (x.moreSec g k).inv ≫ (k.change W).map f ≫ (y.moreSec g k).hom
  have e : here f ≫ₛ y.skip g k = x.skip g k ≫ₛ here a :=
    square_iff.mpr ((x.moreSec g k).hom_inv_id_assoc _).symm
  exact ⟨_,⟨hx,hy,f,h,e⟩,e⟩


variable {p}

lemma Works.more (h : p.Works A B) (k : g.Over) :
    (p.more k).Works A B := by
  apply Frequently.mono h
  rintro v ⟨x,y,e,f,hx,hy,a,u⟩
  obtain ⟨b,r,_⟩ := p.runs_more k hx hy u
  exact ⟨x,y,e,f,hx.more k,hy.more k,b,r⟩

set_option backward.isDefEq.respectTransparency false in
lemma Works.more_arrow (h : p.Works X.cell Y.cell) (hx : X.Valid) (hy : Y.Valid) (k : g.Over) :
    k.push.map (p.arrow X Y) = (p.more k).arrow X Y := by
  obtain ⟨_,_,_,_,x,y,f,u⟩ := h.sees hx hy
  obtain ⟨_,r,e⟩ := p.runs_more k x.blank y.blank u
  rw [← h.arrow x y u,x.send_more y k e]
  exact (h.more k).arrow (x.more k) (y.more k) r

lemma runs_comp {Z : TCell} {q : PlayG C g} {z : W.Box}
    {a : x.secG g ⟶ z.secG g} {b : z.secG g ⟶ y.secG g}
    (e : z.addr i = Z) (k : z.BlankG g)
    (u : p.Runs i a) (v : q.Runs i b) :
    (p.comp Z q).Runs i (a ≫ b) :=
  ⟨z,e,k,a,b,u,v,rfl⟩

lemma runs_div {Z : TCell} {q : PlayG C g} {z : W.Box}
    {b : y.secG g ⟶ z.secG g} [Mono b]
    (e : z.addr i = Z) (k : z.BlankG g)
    (u : p.Runs i (f ≫ b)) (v : q.Runs i b) :
    (p.div Z q).Runs i f :=
  ⟨z,e,k,b,inferInstance,u,v⟩


lemma runs_inv {e : x.secG g ≅ y.secG g} (h : p.Runs i e.hom) :
    p.inv.Runs i e.inv :=
  ⟨e.symm,h,rfl⟩

end PlayG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
