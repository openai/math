module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Mantle

/-! ## Shout -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum Filter
variable {d : Drum C.R (Cab k)} {A : Artist h d}
variable {g : Case h d I} {x y z' x' y' : Tune h d I}

namespace Tune

structure Page (g : Case h d I) (x : Tune h d I) where
  leaf (i) : Read (g.lock i) (x.word i) (x.f i)

structure Rod (g : Case h d I) (x y : Tune h d I) where
  wire (i) : Signal (g.lock i) (x.word i) (x.f i) (y.word i) (y.f i)

lemma Wide.page (wx : x.Wide) : Nonempty (Page Bare x) :=
  ⟨⟨fun i => (wx i).read.some⟩⟩

lemma Ready.page (wx : Ready g x) : Nonempty (Page g x) := by
  obtain ⟨Q,w⟩ := wx
  exact ⟨⟨fun i => ((w.notch i).read (w.low i).conc (w.hi i).conc).some⟩⟩

namespace Rod
variable (a : Rod g x y) (b : Rod g y z')

abbrev note (i) := (a.wire i).tip
abbrev comp : Rod g x z' := ⟨fun i => (a.wire i).comp (b.wire i)⟩

def Flat : Prop := ∀ e : Stream d I, a.note (src e) = a.note (tgt e)
def Ivory : Prop := ∀ i, a.note i = Tip.one (x.word i).ι

lemma joined (c : a.Ivory) (d : b.Ivory) : (a.comp b).Ivory :=
  fun _ => Licence.clear_comp _ _ (c _) (d _)
end Rod

abbrev Over.rod (p : x.Over y) (g : Case h d I) : Rod g x y :=
  ⟨fun i => (p i).op _⟩

lemma Over.ivory (p : x.Over y) (g : Case h d I) :
    (p.rod g).Ivory := fun i => (p i).clear _

lemma Fits.top (p : Fits A g x y) : Fits A Bare x y :=
  fun i => (p i).top

namespace Page
variable (X : Page g x) (Y : Page g y) (Z : Page g z')

abbrev out : d.Field I := ⟨fun i j p => (X.leaf (i,j,p)).out⟩

def map (a : Rod g x y) : X.out ⟶ Y.out :=
  fun _ _ _ => Read.map _ _ (a.wire _)

lemma map_comp (a : Rod g x y) (b : Rod g y z') :
    X.map Y a ≫ Y.map Z b = X.map Z (a.comp b) := by
  funext i j p
  exact (Read.map_comp ..).symm

lemma map_eq (a b : Rod g x y) (e : a.note = b.note) :
    X.map Y a = X.map Y b := by
  funext i j p
  exact Read.map_eq _ _ _ _ (congrFun e _)

abbrev adv (p : x.Over y) := X.map Y (p.rod _)

lemma map_adv (a : Rod g x y) (c : a.Ivory) (p : x.Over y) :
    X.map Y a = X.adv Y p :=
  X.map_eq Y _ _ (funext fun i => (c i).trans (p.ivory g i).symm)

lemma adv_trans (p : x.Over y) (q : y.Over z') :
    X.adv Y p ≫ Y.adv Z q = X.adv Z (p.trans q) := by
  rw [adv,adv,map_comp]
  exact X.map_adv Z _ (Rod.joined _ _ (p.ivory _) (q.ivory _)) _

lemma adv_id : X.adv X refl = 𝟙 _ := by
  let a : Rod g x x := ⟨fun _ => .up _ _ le_rfl⟩
  rw [← X.map_adv X a (fun _ => Licence.clear_up le_rfl)]
  funext; exact Read.map_id _

def shout (u : I → ℝ) (p : Fits A g x y) : (d.tempo u).Hom X.out Y.out :=
  d.mark u (fun i j e =>
    (A.test e).call (X.leaf _) (Y.leaf _) (p (i,⟨j,e⟩)))

variable (u)
lemma shout_map (X' : Page g x') (Y' : Page g y')
    (p : Fits A g x y) (q : Fits A g x' y')
    (a : Rod g x x') (b : Rod g y y')
    (m : ∀ e : Stream d I, a.note (src e) = b.note (tgt e)) :
    (d.tempo u).Square (X.shout Y u p) (X'.shout Y' u q)
      (X.map X' a) (Y.map Y' b) := by
  rw [Bimod.Square,shout,shout,post_mark,pre_mark]
  apply congrArg
  funext i j e
  exact (Scope.call_map (A.test e) _ _ _ _ _ _ _ _
    (g.par (i,⟨j,e⟩)) (m (i,⟨j,e⟩))).symm

lemma shout_adv (X' : Page g x') (Y' : Page g y')
    (p : Fits A g x y) (q : Fits A g x' y')
    (a : x.Over x') (b : y.Over y') :
    (d.tempo u).Square (X.shout Y u p) (X'.shout Y' u q)
      (X.adv X' a) (Y.adv Y' b) :=
  X.shout_map u Y X' Y' p q _ _ (fun e => by rw [a.ivory,b.ivory,(p e).word.ι])

def hole (X : Page Bare x) (Y : Page g x) : X.out ⟶ Y.out :=
  fun _ _ _ => Read.hole _ _

lemma adv_hole (U : Page Bare x) (V : Page Bare y) (p : x.Over y) :
    U.hole X ≫ X.adv Y p = U.adv V p ≫ V.hole Y := by
  funext i j q
  exact Read.hole_map _ _ _ _ _ _ ((p.ivory _ _).trans (p.ivory _ _).symm)

lemma shout_hole (U : Page Bare x) (V : Page Bare y) (p : Fits A g x y) :
    (d.tempo u).Square (U.shout V u p.top) (X.shout Y u p)
      (U.hole X) (V.hole Y) := by
  rw [Bimod.Square,shout,shout,post_mark,pre_mark]
  apply congrArg
  funext i j e
  exact (Scope.call_hole (A.test e) _ _ _ _ (p (i,⟨j,e⟩))).symm
end Page

def Hears (X : Page g x) (a : (d.tempo u).Hom X.out X.out)
    (Y : Page g y) (r : x.Over y) (p : Fits A g x y) :=
  (d.tempo u).post a (X.adv Y r) = X.shout Y u p

/-- A temporary edge action rendering a call to a crest. -/
def Solves (A : Artist h d) (X : Page g x) (a : (d.tempo u).Hom X.out X.out) :=
  ∃ (P : Pad u s) (Y : Page g (x.crest P)) (p : Fits A g x (x.crest P)),
    Hears X a Y (over_crest _) p

variable {X : Page g x} {a : (d.tempo u).Hom X.out X.out}
lemma Hears.push {Y : Page g y} {r : x.Over y} {p : Fits A g x y}
    (ha : Hears X a Y r p)
    (Z : Page g z') (t : y.Over z') (q : Fits A g x z') :
    Hears X a Z (r.trans t) q := by
  rw [Hears, ← X.adv_trans Y Z r t,← Bimod.post_post,ha,X.shout_adv u Y X Z p q refl t,
    Page.adv_id,Bimod.id_pre]

lemma Solves.high (ha : Solves A X a) :
    ∀ᶠ P : Pad u s in atTop,
      ∀ Y p, Hears (A := A) X a Y (over_crest P) p := by
  obtain ⟨Q,_,_,h⟩ := ha
  exact (eventually_ge_atTop Q).mono fun _ l Y p => h.push Y (crest_mono l) p

end Tune

end BSD.P4.Context.Covers
end

/-! ## Clearance -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum Filter
variable {d : Drum C.R (Cab k)} {A : Artist h d}
variable {g : Case h d I} {x y z' x' y' : Tune h d I}

namespace Tune

open Function

section
variable {V : Type*} [Category V] [Preadditive V]
variable (m : Bimod V) {X Y Z X' Y' Z' : V}

structure Clears (f : X ⟶ Y) : Prop where
  post {W} : Injective (fun a : m.Hom W X => m.post a f)
  surj {W} (b : m.Hom W Y) : ∃ a, m.post a f = b

private lemma onto (p : X ⟶ Y) [IsSplitEpi p] (b : m.Hom Z Y) :
    ∃ a, m.post a p = b :=
  ⟨m.post b (section_ p), by simp⟩

lemma clears_coker
    {i : X ⟶ Y} {p : Y ⟶ Z} (e : AbsCokernel i p)
    {j : X' ⟶ Y'} {q : Y' ⟶ Z'} (e' : AbsCokernel j q)
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    (l : i ≫ y = x ≫ j) (r : p ≫ z = y ≫ q)
    (cx : Clears m x) (cy : Clears m y) : Clears m z := by
  have := e.isSplitEpi
  have := e'.isSplitEpi
  constructor
  · intro W a b h
    obtain ⟨c,g⟩ := onto m p (a-b)
    have t : m.post (m.post c y) q = 0 := by
      rw [m.post_post,← r,← m.post_post,g,m.sub_post,sub_eq_zero]
      exact h
    obtain ⟨u,v,e0⟩ := e'.weak
    obtain ⟨d,f⟩ := cx.surj (m.post (m.post c y) u)
    have : c = m.post d i := by
      apply cy.post
      dsimp only
      rw [m.post_post,l,← m.post_post,f]
      generalize m.post c y = k at *
      nth_rw 1 [← m.post_id k]
      rw [e0,m.post_add,← m.post_post _ q,t,m.zero_post,add_zero,m.post_post]
    rw [← sub_eq_zero,← g,this,m.post_post,e.zero,m.post_zero]
  · intro W b
    obtain ⟨c,rfl⟩ := onto m q b
    obtain ⟨a,rfl⟩ := cy.surj c
    exact ⟨m.post a p,by rw [m.post_post,r,m.post_post]⟩

end

section
variable {X Y Z : d.Field I}
private lemma coker (a : X ⟶ Y) (b : Y ⟶ Z)
    (h : ∀ i j p, AbsCokernel (a i j p) (b i j p)) :
    AbsCokernel a b := by
  choose r s t using fun i j p => (h i j p).weak
  refine ⟨⟨funext fun i => funext fun j => funext fun p => (h i j p).zero,
    r,s,funext fun i => funext fun j => funext fun p => t i j p⟩,⟨?_⟩⟩
  intro _ f g e
  funext i j p
  have := (h i j p).epi
  exact (cancel_epi (b i j p)).mp (congrFun (congrFun (congrFun e i) j) p)

lemma clears_narrow (f : X ⟶ Y) (g : Y ⟶ X) (e : f ≫ g = 𝟙 _)
    (c : d.Narrow u (𝟙 _ - g ≫ f)) : Clears (d.tempo u) f := by
  constructor
  · have : IsSplitMono f := ⟨⟨g,e⟩⟩
    intro _ _ _ h
    exact ((d.tempo u).cancel_post f).mp h
  · intro _ a
    have s := c.post a
    rw [Bimod.post_sub,Bimod.post_id,← Bimod.post_post,sub_eq_zero] at s
    exact ⟨_,s.symm⟩

lemma clears_tiny (f : X ⟶ Y) (e : ∀ i j p, IsSplitMono (f i j p))
    (t : Tiny (fuel d u) ash (fun i =>
      C.R.rankA.raw (𝟙 (Y.v i.1 i.2.1 i.2.2)) - C.R.rankA.raw (𝟙 (X.v i.1 i.2.1 i.2.2)))) :
    Clears (d.tempo u) f := by
  let r : Y ⟶ X := fun i j p => retraction (f i j p)
  apply clears_narrow f r (by funext i j p; exact IsSplitMono.id (f i j p))
  obtain ⟨a,w,t⟩ := t
  obtain ⟨B,_,m⟩ := w.bound
  refine ⟨_, ((((Lin.const u 1).add (Lin.refl u).abs).const_mul B).exp),fun i j p => ?_⟩
  · rw [show (𝟙 Y - r ≫ f) i j p = 𝟙 _ - r i j p ≫ f i j p from rfl,
      weight_gap _ _ _ (IsSplitMono.id (f i j p))]
    exact (t (i,j,p)).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (m _)) (ash _).2.1.le)

end

lemma Soft.clears (q : Soft u x y) (X : Page Bare x) (Y : Page Bare y) :
    Clears (d.tempo u) (X.adv Y q.over) := by
  refine clears_tiny _ (fun _ _ _ => (q.over _).split ..) ?_
  have t := q.tiny
  simp only [(X.leaf _).load_eq,(Y.leaf _).load_eq] at t
  exact t

variable {D : Key d I → ScaleD s}

abbrev Attune.rise (a : Attune g x D) (U : Page Bare (x.lo D))
    (V : Page Bare x) : U.out ⟶ V.out :=
  fun _ _ _ => (a.notch _).rise (U.leaf _) (V.leaf _)

lemma Attune.coker (a : Attune g x D) (U : Page Bare (x.lo D))
    (V : Page Bare x) (X : Page g x) :
    AbsCokernel (a.rise U V) (V.hole X) :=
  Tune.coker _ _ (fun _ _ _ => (a.notch _).k_abs (a.low _).conc _ _ _)

lemma Tight.clears (t : Tight u g x y) (X : Page g x) (Y : Page g y) :
    Clears (d.tempo u) (X.adv Y t.over) := by
  obtain ⟨_,_,p,q,r⟩ := t.bass
  obtain ⟨U⟩ := p.low.page; obtain ⟨W⟩ := q.low.page
  obtain ⟨V⟩ := p.hi.page; obtain ⟨Z⟩ := q.hi.page
  refine clears_coker _ (p.coker U V X) (q.coker W Z Y)
    ?_ (X.adv_hole Y V Z _) (r.clears ..) (t.toSoft.clears ..)
  funext i j l
  exact Lock.Notch.square _ _ _ _ _ _ _ _
    ((r.over.ivory _ _).trans (t.over.ivory _ _).symm)

lemma Song.solves (s : Song u A g x) (X : Page g x) :
    ∃ a, Solves (u := u) A X a := by
  obtain ⟨P,p,t⟩ := s.often.exists
  obtain ⟨Y⟩ := t.ready2.page
  obtain ⟨a,t⟩ := (t.clears X Y).surj (X.shout Y u p)
  exact ⟨a,P,Y,p,t⟩

lemma Song.hole (s : Song u A g x) {U : Page Bare x} {X : Page g x}
    {a : (d.tempo u).Hom U.out U.out} {b : (d.tempo u).Hom X.out X.out}
    (ha : Solves A U a) (hb : Solves A X b) :
    (d.tempo u).Equivar (U.hole X) a b := by
  obtain ⟨P,⟨p,t⟩,u1,u2⟩ := (s.often.and (ha.high.and hb.high)).exists
  obtain ⟨V⟩ := t.target.page
  obtain ⟨Y⟩ := t.ready2.page
  apply (t.clears X Y).post
  dsimp only
  rw [Bimod.post_post,Bimod.pre_post, X.adv_hole Y U V, ← Bimod.post_post,
    u1 V p.top,u2 Y p]
  exact X.shout_hole ..

variable {X : Page g x} {Y : Page g y} {a : (d.tempo u).Hom X.out X.out}
variable {b : (d.tempo u).Hom Y.out Y.out}

private lemma slopes (A : Artist h d) {j} (e : d.Ed j) :
    narrow (2 * slack k) (A.test e).test.band.slope := by
  let m := (A.test e).test.band.slope
  have a := (abs_lt.mp ((A.move e).log_error m.lo_mem)).1
  have b := (abs_lt.mp ((A.move e).log_error m.hi_mem)).2
  unfold narrow
  linarith [mul_le_of_le_one_right (slack_pos k).le (grain j).2.2]

private lemma across (X : Page g x) (Y : Page g y) (f : Rod g x y) (e : f.Flat)
    (P : Pad u s)
    (p : Fits A g x (x.crest P)) (q : Fits A g y (y.crest P))
    (U : Page g (x.crest P)) (V : Page g (y.crest P)) :
    ∃ j : U.out ⟶ V.out,
      X.map Y f ≫ Y.adv V (over_crest _) = X.adv U (over_crest _) ≫ j ∧
      (d.tempo u).Square (X.shout U u p) (Y.shout V u q) (X.map Y f) j := by
  have xu : x.Over (x.crest P) := over_crest _
  have yv : y.Over (y.crest P) := over_crest _
  choose j w using fun i => mantle (2 * slack k) (f.wire i)
    (Quiver.tilted _ (slack_pos k).le _) (yv i).climb _ (U.leaf i) (V.leaf i)
  refine ⟨fun _ _ _ => j _, ?_, ?_⟩
  · rw [Page.adv,Page.map_comp]
    funext i n t
    let k := (i,n,t)
    exact ((w k).vertex (X.leaf k) ((xu k).op _) ((f.wire k).comp ((yv k).op _))
      ((xu k).clear _) ((f.wire k).after _ ((yv k).clear _))).symm
  · rw [Bimod.Square,Page.shout,Page.shout,post_mark,pre_mark]
    apply congrArg
    funext i n z
    let u : Stream d I := (i,⟨n,z⟩)
    exact ((w (tgt u)).edge (A.test z) (slopes A z) (X.leaf _) (Y.leaf _)
      (p u) (q u) (f.wire _) (g.par u) (e u)).symm

lemma Solves.map (ha : Solves A X a) (hb : Solves A Y b)
    (s : Song u A g x) (t : Song u A g y)
    (f : Rod g x y) (e : f.Flat) :
    (d.tempo u).Equivar (X.map Y f) a b := by
  obtain ⟨P,i,l,⟨p,m⟩,q,n⟩ := (ha.high.and (hb.high.and (s.often.and t.often))).exists
  obtain ⟨U⟩ := m.ready2.page
  obtain ⟨V⟩ := n.ready2.page
  obtain ⟨j,z,r⟩ := across X Y f e P p q U V
  apply (n.clears Y V).post
  dsimp only
  rw [Bimod.post_post,z,← Bimod.post_post,Bimod.pre_post,l V q,i U p]
  exact r

lemma Rod.Ivory.flat {f : Rod g x y} (c : f.Ivory)
    (ha : Solves A X a) : f.Flat := by
  obtain ⟨P,_,p,_⟩ := ha
  intro e
  have m := (over_crest (x := x) P).ivory g (tgt e)
  rw [c,c,(p e).word.ι,(Tip.eq.mp m).2.1]

lemma Solves.ivory (ha : Solves A X a) (hb : Solves A Y b)
    (s : Song u A g x) (t : Song u A g y)
    (f : Rod g x y) (e : f.Ivory) :
    (d.tempo u).Equivar (X.map Y f) a b :=
  ha.map hb s t f (e.flat ha)

lemma Song.self (s : Song u A g x) (p : Fits A g x x) :
    Solves A X (X.shout X u p) := by
  have h : Hears X (X.shout X u p) X refl p := by rw [Hears,Page.adv_id,Bimod.post_id]
  obtain ⟨P,t,g⟩ := s.often.exists
  obtain ⟨Y⟩ := g.ready2.page
  exact ⟨P,Y,t,h.push Y (over_crest _) t⟩

-- row pull
variable (r : J → I) (l : Lin v (u ∘ r))

abbrev traceKey (i : Key d J) : Key d I := (r i.1,i.2)
abbrev traceE (e : Stream d J) : Stream d I := (r e.1,e.2)

abbrev pull (x : Tune h d I) : Tune h d J :=
  ⟨x.word ∘ traceKey r, x.f ∘ traceKey r⟩

abbrev traceCase (g : Case h d I) : Case h d J :=
  ⟨g.lock ∘ traceKey r,fun i => g.par (traceE r i)⟩

abbrev Page.pull (X : Page g x) : Page (traceCase r g) (x.pull r) :=
  ⟨fun i => X.leaf (traceKey r i)⟩

lemma Fits.pull (p : Fits A g x y) :
    Fits A (traceCase r g) (x.pull r) (y.pull r) :=
  fun i => p (traceE r i)

lemma pull_shout (p : Fits A g x y) :
    d.zip r l (X.shout Y u p) = (X.pull r).shout (Y.pull r) v (p.pull r) := by
  rw [Page.shout,zip_mark]
  rfl

lemma Hears.pull {q : x.Over y} {p : Fits A g x y} (h : Hears X a Y q p) :
    Hears (X.pull r) (d.zip r l a) (Y.pull r) (fun _ => q _) (p.pull r) := by
  rw [Hears,← pull_shout r l p,← h,zip_post]
  rfl

lemma Solves.pull (ha : Solves A X a) :
    Solves A (X.pull r) (d.zip r l a) := by
  obtain ⟨P,Y,p,h⟩ := ha
  exact ⟨P.pull r l,Y.pull r,p.pull r,h.pull r l⟩

end Tune

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
