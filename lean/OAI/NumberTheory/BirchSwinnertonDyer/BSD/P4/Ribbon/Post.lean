module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Resolutions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Triad.TriadExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Resolution

/-!
# High sections after additive realization

A `Post` tracks realization of sections at a high pole.
Using kernel resolutions on unit families:

* For a Valley, comparison of two high-pole squares gives Guard.
* Shrinking cube: exact above bottom at any jointly high pole.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log Wide

variable {C : Context} {s : Set ℝ}
variable {cat : Type*} [Category* cat]

structure Post (F : RawOver (C.inBlock s) ⥤ cat)
    (X : Wide (Place ℚ) (Raw C.R.A)) (a : Pole (Place ℚ)) (x : cat) where
  high : X.High a
  tag : Tag F x (X.E a)

variable {F : RawOver (C.inBlock s) ⥤ cat} {a b c : Pole (Place ℚ)}

namespace Post

variable {X Y Z : Wide (Place ℚ) (Raw C.R.A)} {x y z : cat}
    (p : Post F X a x) (q : Post F Y b y) (r : Post F Z c z)

structure Tracks (f : X ⟶ Y) (φ : x ⟶ y) : Prop where
  allows : f.Allows a b
  travels : p.tag.Travels q.tag φ (f.onE p.high q.high allows)

lemma tracks (f : X ⟶ Y) (hf : f.Allows a b) (ov : f.Over (C.inBlock s)) :
    ∃ φ, p.Tracks q f φ :=
  ⟨_,hf,p.tag.runs q.tag (ov.onE p.high q.high hf)⟩

lemma increase {q : Post F X b y} {φ : x ⟶ y} (ab : a ≤ b)
    (h : p.tag.Travels q.tag φ (X.inc p.high ab)) :
    p.Tracks q (𝟙 _) φ where
  allows := .id _ ab
  travels := h.congr (Wide.Hom.onE_id _ _ ab).symm

lemma id : p.Tracks p (𝟙 _) (𝟙 _) :=
  p.increase le_rfl (p.tag.id.congr (X.inc_refl p.high).symm)

variable {p q r} {f f' : X ⟶ Y} {g : Y ⟶ Z} {φ φ' : x ⟶ y} {ψ : y ⟶ z}

lemma Tracks.comp (h : p.Tracks q f φ) (k : q.Tracks r g ψ) :
    p.Tracks r (f ≫ g) (φ ≫ ψ) :=
  ⟨h.allows.comp k.allows,(h.travels.comp k.travels).congr (Wide.Hom.onE_onE ..)⟩

lemma Tracks.eq (h : p.Tracks q f φ) (h' : p.Tracks q f' φ') (e : f = f') : φ = φ' := by
  cases e; exact h.travels.eq h'.travels rfl

def adjust (p : Post F X a x) (i : z ≅ x) : Post F X a z :=
  ⟨p.high,p.tag.over,i ≪≫ p.tag.chart⟩

lemma Tracks.adjust (h : p.Tracks q f φ) (i : z ≅ x) :
    (p.adjust i).Tracks q f (i.hom ≫ φ) where
  allows := h.allows
  travels := ⟨h.travels.over,by
    rw [Category.assoc,h.travels.comm,← Category.assoc]
    rfl⟩

variable [Abelian cat] [F.Additive]

lemma Tracks.splits {q : Post F Y a y} {r : Post F Z a z}
    (h : p.Tracks q f φ) (k : q.Tracks r g ψ)
    {t : Set ℝ} (sub : t ⊆ s) (d : Basecamp.Bond C 0 (fun _ : Unit => t)
      (fun _ => f) (fun _ => g)) :
    Splits φ ψ := by
  have l : (d.ses ()).ceil ≤ deg a := by
    rw [d.ceil]
    exact max_le p.high (max_le q.high r.high)
  exact h.travels.splits k.travels ((d.over ()).mono (C.inBlock_mono sub) l)

end Post

section Ladder
variable [Abelian cat]

private lemma reidentify {x y z : cat} {f : x ⟶ y} {g : y ⟶ z} (h : IsSES f g) :
    ∃ i : kernel g ≅ x, i.hom ≫ f = kernel.ι g := by
  let := h.mono
  exact ⟨⟨h.lift _ (kernel.condition g),kernel.lift g f h.zero,
    (cancel_mono (kernel.ι g)).mp (by rw [Category.assoc,kernel.lift_ι,h.lift_f,Category.id_comp]),
    (cancel_mono f).mp (by rw [Category.assoc,h.lift_f,kernel.lift_ι,Category.id_comp])⟩,
    h.lift_f ..⟩


lemma KerLine.anchor [F.Additive] {X Y : Ribbon} {x y : cat}
    {t : Set ℝ} {i : ℝ}
    (r : KerLine C 0 (fun _ : Unit => t) (fun _ => X) (fun _ => Y) (fun _ => i))
    (sub : t ⊆ s) (same : Y.leaves ⊆ X.leaves)
    {p : Post F (X.wide C) a x} {q : Post F (Y.wide C) a y}
    {φ : x ⟶ y} (h : p.Tracks q (res C X Y) φ) :
    ∃ z : Post F (r.K.wide ()) a (kernel φ), z.Tracks p (r.kt ()) (kernel.ι φ) := by
  have hi : (r.K.wide ()).High a := by
    change (r.K.wide ()).ceil ≤ deg a
    rw [r.ceil]
    change max (X.ceil C) (Y.ceil C) + _ ≤ _
    rw [Dart.surcharge_eq_zero _ same,add_zero]
    exact max_le p.high q.high
  let init : Post F _ a _ :=
    ⟨hi,.taut F (((r.fine.over ()).mono (C.inBlock_mono sub)).obj.E hi)⟩
  obtain ⟨_,ht⟩ := init.tracks p _ ((r.travels.fits ()).refl a)
    ((r.travels.over ()).mono (C.inBlock_mono sub))
  obtain ⟨i,e⟩ := reidentify (ht.splits h sub r.bond).ses.isSES
  exact ⟨_,e ▸ ht.adjust i⟩

lemma Post.Tracks.eqMap {X X' K K' : Wide (Place ℚ) (Raw C.R.A)} {x y x' y' : cat}
    {φ : x ⟶ y} {φ' : x' ⟶ y'} {u : x ⟶ x'} {v : y ⟶ y'}
    {p : Post F X a x} {p' : Post F X' b x'}
    {t : Post F K a (kernel φ)} {t' : Post F K' b (kernel φ')}
    {k : K ⟶ X} {k' : K' ⟶ X'} {g : X ⟶ X'}
    {w : K ⟶ K'} {ω : kernel φ ⟶ kernel φ'} (hw : t.Tracks t' w ω)
    (e : φ ≫ v = u ≫ φ')
    (l : t.Tracks p k (kernel.ι φ)) (r : t'.Tracks p' k' (kernel.ι φ'))
    (h : p.Tracks p' g u) (e' : k ≫ g = w ≫ k') :
    ω = kernel.map _ _ _ _ e := by
  rw [← cancel_mono (kernel.ι φ'),kernel.lift_ι]
  exact (hw.comp r).eq (l.comp h) e'.symm

structure Posts (F : RawOver (C.inBlock s) ⥤ cat)
    (X L R M : Ribbon) (a) (U : Square cat) where
  nw : Post F (X.wide C) a U.X₁
  ne : Post F (L.wide C) a U.X₂
  sw : Post F (R.wide C) a U.X₃
  se : Post F (M.wide C) a U.X₄
  top : nw.Tracks ne (res ..) U.f₁₂
  left : nw.Tracks sw (res ..) U.f₁₃
  bot : sw.Tracks se (res ..) U.f₃₄

variable {t : Set ℝ} {X L R M : Ribbon} {i : ℝ}

theorem Valley.guarded [F.Additive]
    (l : Valley C 0 (fun _ : Unit => t) (fun _ => X) (fun _ => L) (fun _ => R)
      (fun _ => M) (fun _ => i) (fun _ => c))
    (sub : t ⊆ s) {U V : Square cat} (α : U ⟶ V) (pay : a + c ≤ b)
    (A : Posts F X L R M a U) (B : Posts F X L R M b V)
    (nw : A.nw.Tracks B.nw (𝟙 _) α.τ₁)
    (sw : A.sw.Tracks B.sw (𝟙 _) α.τ₃) :
    Guard α := by
  have flip : Valley C 0 (fun _ : Unit => t) (fun _ => X) (fun _ => R) (fun _ => L)
      (fun _ => M) (fun _ => i) (fun _ => c) :=
    ⟨l.bounded, l.top, l.right, l.left, l.low, fun _ => (l.fenced ()).flip, l.guard⟩
  obtain ⟨r⟩ := flip.bridge
  have f := l.fenced ()
  have st := f.xl.same_leaves f.leaf
  have sb := f.rm.same_leaves (f.xr.subset f.leaf)
  obtain ⟨xa,ka⟩ := r.src.anchor sub st A.top
  obtain ⟨xb,kb⟩ := r.src.anchor sub st B.top
  obtain ⟨ya,ma⟩ := r.tgt.anchor sub sb A.bot
  obtain ⟨yb,mb⟩ := r.tgt.anchor sub sb B.bot
  have over := (r.travels.over ()).mono (C.inBlock_mono sub)
  obtain ⟨ωa,ta⟩ := xa.tracks ya _ ((r.travels.fits ()).refl a) over
  obtain ⟨ωb,tb⟩ := xb.tracks yb _ ((r.travels.fits ()).refl b) over
  rw [ta.eqMap U.fac ka ma A.left (r.square ())] at ta
  rw [tb.eqMap V.fac kb mb B.left (r.square ())] at tb
  obtain ⟨δ,d⟩ := ya.tracks xb _ ((r.inverse.fits ()).allows pay)
    ((r.inverse.over ()).mono (C.inBlock_mono sub))
  refine Guard.of_factor δ
    ((ta.comp d).eqMap α.comm₁₂ ka kb nw ?_)
    ((d.comp tb).eqMap α.comm₃₄ ma mb sw ?_)
  · rw [Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Iso.inv_hom_id, Category.comp_id, Category.id_comp]

end Ladder

section Shrink

variable [Abelian cat] [F.Additive]

private lemma abs {x y z : cat} {f : x ⟶ y} {g : y ⟶ z} (h : Splits f g) :
    AbsSES f g :=
  let ⟨d⟩ := h
  AbsSES.of_split _ _ d.zero d.i_r d.s_p d.total

variable {ι : Type} [LinearOrder ι] {J : Finset ι}
variable {X : Corners J → Ribbon} {f : ι → ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts

theorem Summit.exactE {t : Set ℝ}
    (h : Summit C 0 (fun _ : Unit => t) (fun _ => X) (fun _ => f))
    (sq : Squeeze X f) (sub : t ⊆ s) (Y : Subsets J ⥤ cat)
    (p : ∀ i, Post F ((X i).wide C) a (Y.obj i))
    (moves : ∀ {i j} (g : i ⟶ j), (p i).Tracks (p j) (res ..) (Y.map g))
    (n : ℤ) (hn : 0 < n) :
    ((cubeFr J).cochain Y).ExactAt n := by
  obtain ⟨r⟩ := h.resolve
  have high (i) : (r.wide i ()).High a := by
    change ((Basecamp.vertices (fun _ => X) r.rest i).wide ()).ceil ≤ deg a
    rw [r.ceil]
    apply sq.ceil_le i
    rw [sq.activation]
    intro j
    rw [add_zero]
    exact (p j).high
  have over i := (((r.fine i).over ()).mono (C.inBlock_mono sub)).obj.E (high i)
  let x i := F.obj (RawOver.lift _ (over i))
  let q i : Post F (r.wide i ()) a (x i) := ⟨high i,.taut F (over i)⟩
  choose map step using fun {i j} (l : i ≤ j) =>
    (q i).tracks (q j) _ (((r.travels l).fits ()).refl a)
      (((r.travels l).over ()).mono (C.inBlock_mono sub))
  let X' : Triad J ⥤ cat := {
    obj := x
    map g := map g.le
    map_id _ := (step _).eq (q _).id (r.id _ ())
    map_comp _ _ := (step _).eq ((step _).comp (step _)) (r.comp _ _ ()).symm
  }
  let e : Y ≅ Triad.primal_mono.functor ⋙ X' :=
    NatIso.ofComponents (fun i => (p i).tag.chart) (by
      intro i j g
      have tr := step (Triad.primal_mono g.le)
      rw [r.primal g.le] at tr
      have w := tr.travels.comm
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at w
      rw [Category.comp_id, Category.id_comp] at w
      exact (moves g).travels.comm.trans (congrArg ((p i).tag.chart.hom ≫ ·) w.symm))
  refine HomologicalComplex.ExactAt.of_iso ?_ ((cubeFr J).cochainFunctor.mapIso e.symm)
  exact (Triad.primal_absolute X' (fun _ _ _ _ l =>
    abs ((step _).splits (step _) sub (r.bond l))) n hn).exactAt

end Shrink
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
