module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PageantVenue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.RectVenue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.VenuePane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Peak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Negative.Reveal
import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Stability for venues

* Shrinking: resolve by the kernel cube. Thresholds stay paid.
* Guarded subdivision: the paid interleaving on horizontal kernels.
* Insertion on sections and bands: negative-insertion prism.
* Insertion on slabs: LES on sections, comparing two cutoffs.
  Here at top we need detection by expansion, also given
  by the negative-insertion prism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Rect.Venue

open SharedCat P3.Stars Tail Ribbon

attribute [local instance] Abelian.hasFiniteBiproducts

variable {cat : Type*} [Category* cat] [Abelian cat]

private lemma all_zero {J : Finset ℝ} (G : Subsets J ⥤ cat)
    (h : ∀ i, IsZero (G.obj i)) (n) :
    ((cubeFr J).cochain G).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((cubeFr J).cochainFunctor ⋙ HomologicalComplex.homologyFunctor cat _ n).map_isZero
    ((Functor.isZero_iff G).mpr h)

private lemma sq_zero {U V : Square cat} (f : U ⟶ V)
    (z : IsZero V.X₁) (w : IsZero V.X₃) : Guard f :=
  Guard.of_factor 0
    ((cancel_mono (kernel.ι _)).mp (z.eq_of_tgt ..))
    ((cancel_mono (kernel.ι _)).mp (w.eq_of_tgt ..))

variable {C : Context} {p : Site} {Y : Primary}
variable {D E : Backdrop C} {A : Set ℝ}
variable {X : Raw p.cfg cat} {y : p.Admits Y} (g : Venue D E A y X)

variable {q : Spot p.cfg} {c d : ℝ} {a b : PVec p.cfg} {s t : p.cfg.Plays}
    {J : Finset ℝ}

include g

@[instance_reducible]
def post (hs : Has A s) (ha : (E.rate p).High s c a) :
    Post g.Fz (D.w Y s c) (D.pole s.val.root a) (X.high s c a) :=
  ⟨g.top hs ha,g.eTag hs ha⟩

lemma travel (hs : Has A s) (ht : Has A t) (j : (E.rate p).Trip s t c a d b)
    {f : D.w Y s c ⟶ D.w Y t d}
    (e : f = D.shift Y s t c d) :
    (g.post hs j.src).Tracks (g.post ht j.dst) f (X.carry j.le c a d b) where
  allows := e ▸ D.allowPole y (g.trip ht j) (g.here ht)
  travels := (g.carry ht j).congr (Wide.Hom.congr_onE e.symm _ _ _)

lemma rise (hs : Has A s) (ha : (E.rate p).High s c a) (ab : a ≤ b) :
    (g.post hs ha).Tracks (g.post hs (ha.mono ab)) (𝟙 _) (X.carry le_rfl c a c b) :=
  g.travel hs hs (ha.inc ab) (g.shift_id hs c).symm

lemma shrink (ha : q.Paid (E.rate p) c a) :
    AcyclicShrink (g.law.upper ha) := by
  intro J e n hn
  by_cases h : ↑e.base.face ⊆ A
  · let w : Wrd Unit := .ins (.plus Y) () (D.cut e.base.root c)
    exact (D.summit_of_shrinking w e (g.here h)).exactE (F := g.Fz) (a := D.pole e.base.root a)
      (D.squeeze w e) (g.foot h) (e.diagram (g.law.upper ha))
      (fun i => g.post h (ha (e.stars.obj i)))
      (fun f => g.travel h h (ha.go (e.stars.map f)) rfl) n hn
  exact all_zero _ (fun i => g.outE (s := q.play (e.stars.obj i)) h) _

open Common

omit g in
private lemma pole_add (l : Lens) (i : ℝ) {S} (a b : Wide.Pole (SPlace ℚ S)) :
    l.pole i (a+b) = l.pole i a + l.pole i b := by
  ext v
  rw [Finsupp.add_apply]
  by_cases h : v ∈ Splaces ℚ S
  · let w : SPlace ℚ S := ⟨v,h⟩
    change _ = l.pole i a w + l.pole i b w
    rw [l.pole_val, l.pole_val]
    exact (l.pole_val i _ w).trans (l.depth_add ..)
  · rw [l.pole_off _ _ h,l.pole_off _ _ h,l.pole_off _ _ h,add_zero]

private lemma guard (ha : q.Paid (E.rate p) c a)
    (r : BinaryCut ℝ Unit) (w : r.Within q.locus) :
    Guard (cutMap r w (g.law.raise ha (le_add_of_nonneg_right ((E.rate p).nonneg r)))) := by
  let sq := cut r w
  let P := q.play sq.X₁
  let R := q.play sq.X₃
  by_cases h : Has A P
  swap
  · exact sq_zero _ (g.outE h) (g.outE (s := R) h)
  have hl : Has A (q.play sq.X₂) := h
  have hr : Has A (q.play sq.X₃) := h
  have hm : Has A (q.play sq.X₄) := h
  have l := D.valley (.ins (.plus Y) () (D.cut r.parent.root c)) p r P.property (g.here h)
  let d i := D.play Y (q.play i) c
  let T x (hx : q.Paid (E.rate p) c x) :
      Posts g.Fz (d sq.X₁) (d sq.X₂) (d sq.X₃) (d sq.X₄)
      (D.pole r.parent.root x) (cutSquare r w (g.law.upper hx)) :=
    ⟨g.post h (hx sq.X₁), g.post hl (hx sq.X₂), g.post hr (hx sq.X₃), g.post hm (hx sq.X₄),
      g.travel h hl (hx.go sq.f₁₂) rfl, g.travel h hr (hx.go sq.f₁₃) rfl,
      g.travel hr hm (hx.go sq.f₃₄) rfl⟩
  have ab : a ≤ a + bar p r := le_add_of_nonneg_right ((E.rate p).nonneg r)
  exact l.guarded (g.foot h) _ (pole_add ..).ge
    (T _ ha) (T _ (ha.mono ab)) (g.rise h (ha sq.X₁) ab) (g.rise hr (ha sq.X₃) ab)

structure Rich (p : Site) (A : Set ℝ) (q : Spot p.cfg) (J : Finset ℝ) where
  e : Insertion q.locus J
  large : e.Large p.cfg.span p.cfg.bw
  inside : q.inside A

namespace Rich

variable (w : Rich p A q J)

omit g
abbrev point (i) := q.play (w.e.stars.obj i)
abbrev r : ℝ := w.e.base.root

lemma has (i) : Has A (w.point i) := w.inside _

lemma all (ha : q.Paid (E.rate p) c a) (i) :
    (E.rate p).High (w.point i) c a := ha _

include g
lemma neg (c : ℝ) :
    Negative (fun i => D.play Y (w.point i) c) id :=
  g.std.negative (.ins (.plus Y) () (D.cut w.r c)) w.e w.large

lemma valid (c i) : (D.play Y (w.point i) c).Valid C :=
  D.play_valid Y (g.here (w.has i)) c

lemma sup (c) :
    C.inBlock ((D.play Y (w.point (finish J)) c).axes C) ≤ C.inBlock g.S :=
  C.inBlock_mono (g.foot (w.has _))

@[instance_reducible]
def tagE (ha : q.Paid (E.rate p) c a) :
    (w.neg g c).TagE (w.valid g c) g.Fz (w.e.diagram (g.law.upper ha)) (D.pole w.r a) where
  hi i := g.top (w.has i) (w.all ha i)
  tag i := g.eTag (w.has i) (w.all ha i)
  moves _ _ f := g.carry (w.has _) (ha.go (w.e.stars.map f))

@[instance_reducible]
def tagB (c) (v : p.cfg.V) (k l) :
    (w.neg g c).TagB (w.valid g c) g.Fz (w.e.diagram (g.law.strip q v k l))
      v.val (D.depth w.r k) (D.depth w.r l) where
  tag i := g.bTag (w.has i) c v k l
  moves _ _ f := g.scroll (w.has _)
    (.elem (q.elem (w.e.stars.map f)) le_rfl le_rfl) (Aster.canSwitch_same rfl le_rfl)

lemma upper (ha : q.Paid (E.rate p) c a) (n : ℤ) (hn : n < J.card) :
    ((cubeFr J).cochain (w.e.diagram (g.law.upper ha))).ExactAt n :=
  ((w.tagE g ha).exact (X := fun i => D.play Y (w.point i) c) (w.sup g c) n hn).exactAt

lemma strip (v : p.cfg.V) (k l) (n : ℤ) (hn : n < J.card) :
    ((cubeFr J).cochain (w.e.diagram (g.law.strip q v k l))).ExactAt n :=
  ((w.tagB g 0 v k l).exact (X := fun i => D.play Y (w.point i) 0) (w.sup g 0) n hn).exactAt

def assessment (v : p.cfg.V) (ha : q.Paid (E.rate p) c a) (l) :
    w.e.diagram (g.law.upper ha) ⟶ w.e.diagram (g.law.strip q v (-a v) l) where
  app i := X.expand (w.point i) _ _ _ _ _ le_rfl
  naturality _ _ f := (g.law.expand_scroll (ha.go (w.e.stars.map f))
    (.elem (q.elem (w.e.stars.map f)) le_rfl le_rfl) le_rfl le_rfl).symm

open _root_.HomologicalComplex HomologicalComplex

lemma detect (v : p.cfg.V) (ha : q.Paid (E.rate p) c a) :
    ∃ l, ∀ n : ℤ, n ≤ J.card →
      Mono (homologyMap ((cubeFr J).cochainMap (w.assessment g v ha l)) n) := by
  have hk : D.depth w.r (-a v) = -D.pole w.r a v.val := by
    rw [Lens.pole_val, Lens.depth_neg]
    rfl
  have sd : Function.Surjective (D.depth w.r) := fun l =>
    ⟨l / D.factor w.r, by rw [Lens.depth_eq, mul_div_cancel₀ _ (D.pos _).ne']⟩
  obtain ⟨l,hl⟩ := (w.tagE g ha).detect
    (X := fun i => D.play Y (w.point i) c) (w.sup g c) v.val
  obtain ⟨l,rfl⟩ := sd l
  exact ⟨l,hl _ hk (w.tagB g c v (-a v) l) (w.assessment g v ha l)
    (fun i => g.expand (w.has i) (w.all ha i) le_rfl l)⟩

omit g in
private lemma transfer {U V K B : Subsets J ⥤ cat} {i : U ⟶ V} {j : V ⟶ K}
    (ses : IsSES i j) (r : V ⟶ B) (n : ℤ)
    (h : ((cubeFr J).cochain V).ExactAt n)
    (m : Mono (homologyMap ((cubeFr J).cochainMap (i ≫ r)) (n+1))) :
    ((cubeFr J).cochain K).ExactAt n := by
  have ses' := ses.map (cubeFr J).cochainFunctor
  change Mono (homologyMap ((cubeFr J).cochainFunctor.map (i ≫ r)) (n+1)) at m
  rw [Functor.map_comp,homologyMap_comp] at m
  have e := (ses'.exact₁ n).mono_iff.mp
    (mono_of_mono _ (homologyMap ((cubeFr J).cochainFunctor.map r) (n+1)))
  have epi := (ses'.exact₃ n).epi_iff.mpr e
  rw [exactAt_iff_isZero_homology,IsZero.iff_id_eq_zero]
  refine (cancel_epi (homologyMap ((cubeFr J).cochainFunctor.map j) n)).mp ?_
  exact h.isZero_homology.eq_of_src ..

lemma slice [Finite q.Stars] (I : Slab) (n : ℤ) (hn : n < J.card) :
    ((cubeFr J).cochain (w.e.diagram (g.sight.slice q I))).ExactAt n := by
  obtain l|l := le_total I.lo I.hi
  swap
  · exact all_zero _ (fun i => g.sight.step_empty (w.point i) I l) _
  obtain ⟨a,ha⟩ := (q.eventually_paid (E.rate p) I.hi).exists
  let v : p.cfg.V := SPlace.arch p.S
  let i : w.e.diagram (g.law.upper (ha.lower l)) ⟶ w.e.diagram (g.law.upper ha) :=
    Functor.whiskerLeft w.e.stars (g.law.pushCut ha l)
  let j : w.e.diagram (g.law.upper ha) ⟶ w.e.diagram (g.sight.slice q I) := {
    app _ := X.see _ _ _ I
    naturality _ _ f := (g.law.see_turn (ha.go (w.e.stars.map f)) _).symm
  }
  have ses : IsSES i j := .of_app (fun k => g.law.see_ses l (w.all ha k))
  obtain ⟨b,m⟩ := w.detect g v (ha.lower l)
  have comm : i ≫ w.assessment g v ha b = w.assessment g v (ha.lower l) b := by
    ext k
    have t := g.law.expand_scroll ((w.all ha k).cut l)
      (v := v) (.self le_rfl (le_refl b)) le_rfl le_rfl
    rw [g.law.scroll_id, Category.comp_id] at t
    exact t.symm
  refine transfer ses (w.assessment g v ha b) n (w.upper g ha n hn) ?_
  rw [comm]
  exact m (n+1) (by omega)

end Rich

theorem stable : StableOn X (E.rate p) A where
  toFrameLaw := g.law
  epi_skim := by exact g.epi_skim
  split := by exact fun e a h => g.split e a h
  shrink _ _ _ _ ha := g.shrink ha
  guard _ _ _ _ ha := g.guard ha
  insert_upper _ _ h _ _ ha := fun _ e he => Rich.upper g ⟨e,he,h⟩ ha
  insert_strip _ _ h v k l := fun _ e he => Rich.strip g ⟨e,he,h⟩ v k l
  insert_slice _ _ h I := fun _ e he => Rich.slice g ⟨e,he,h⟩ I
  pane_exact h := g.pane_exact h
  pane_quasi h := g.pane_quasi h

end BSD.P4.Rect.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
