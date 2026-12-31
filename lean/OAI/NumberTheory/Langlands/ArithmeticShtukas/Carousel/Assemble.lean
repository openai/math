module

public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.CarouselMotion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Seat
public import OAI.NumberTheory.Langlands.DG.Presented

/-!
# Assembling coherent actions

On the cell family with negative vanishing, naturality squares suffice to compare.
To assemble a cell family into an action with given comparisons after functors,
lift the maps of cells; faithfulness controls uniqueness and additivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]

variable {C : DGCat.{0}}

section

/-- Negative vanishing as needed to compare coherent actions. -/
def Dry (X : r → C.Obj) : Prop :=
  ∀ q q', C.NoNeg (X q) (X q')

variable [MoritaLaw] [Stable C]
  {a b : Enh (cpx r) C} (d : Dry (cells a).obj)

include d

/-- Lifting a cellwise comparison between actions. -/
lemma cell_lift {w : r → Brand C.Obj}
    (fit : ∀ q, (w q).Fits ((cells a).obj q) ((cells b).obj q))
    (sq : ∀ {q q'} (f : q ⟶ q'), Across (w q) (w q') ((cells a).map f) ((cells b).map f)) :
    ∃ z : Brand (Enh (cpx r) C), z.Fits a b ∧ ∀ q, vertex (cpx.single r q) z = w q := by
  let u : cells a ≅ cells b :=
    NatIso.ofComponents (fun q => (fit q).iso) fun f => (sq f).comm
  obtain ⟨i,h⟩ := (cpx.control C).lift_iso (F := a) (G := b)
    (fun q q' => (d q q').of_iso (Iso.refl _) (fit q').iso) u
  refine ⟨_, fits i, fun q => ?_⟩
  rw [←sig_vertex, ←(fit q).sig_iso]
  exact congrArg sig (Iso.ext (h q))

lemma cell_ext {u v : Brand (Enh (cpx r) C)}
    (hu : u.Fits a b) (hv : v.Fits a b)
    (e : ∀ q, vertex (cpx.single r q) u = vertex (cpx.single r q) v) :
    u = v := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  refine congrArg sig (Iso.ext ((cpx.control C).ext
    (fun q q' => (d q q').of_iso (Iso.refl _) ((underlyingIso i).app _)) (fun q => ?_)))
  have h := e q
  rw [←sig_vertex, ←sig_vertex] at h
  exact congrArg Iso.hom (injective h)

omit d

/-- Assemble relative to several targets. -/
theorem assemble {I : Type} [Nonempty I] {D : DGCat.{0}} [Stable D]
    (X : r → C.Obj) (k : I → Enh C D) (b : I → Enh (cpx r) D)
    (w : I → r → Brand D.Obj)
    (dry : Dry X)
    (dry' : ∀ i, Dry (fun q => (k i).ob (X q)))
    (fit : ∀ i q, (w i q).Fits ((k i).ob (X q)) ((cells (b i)).obj q))
    (inj : ∀ i q q', Function.Injective (fun f : X q ⟶ X q' => (k i).h.map f))
    (lift : ∀ {q q'} (f : q ⟶ q'), ∃ v : X q ⟶ X q', ∀ i,
      Across (w i q) (w i q') ((k i).h.map v) ((cells (b i)).map f)) :
    ∃ a : Enh (cpx r) C, (cells a).obj = X ∧ ∀ i,
      ∃ z, Fits z ((k i).comp a) (b i) ∧ ∀ q, vertex (cpx.single r q) z = w i q := by
  choose v sq using @lift
  let j : I := Classical.ofNonempty
  let F : r ⥤ C.Obj :=
    { obj := X
      map := v
      map_id q := by
        apply inj j q q
        dsimp
        rw [CategoryTheory.Functor.map_id]
        have t := sq (𝟙 q) j
        rw [CategoryTheory.Functor.map_id] at t
        exact t.symm.unique (fit j q).id.symm
      map_comp {q _ q'} f g := by
        apply inj j q q'
        dsimp
        rw [Functor.map_comp]
        have t := sq (f ≫ g) j
        rw [Functor.map_comp] at t
        exact t.symm.unique ((sq f j).comp (sq g j)).symm }
  have : F.Additive := by
    constructor
    intro q q' f g
    apply inj j q q'
    dsimp
    rw [Functor.map_add (k j).h]
    have t := sq (f+g) j
    rw [Functor.map_add] at t
    exact t.symm.unique ((sq f j).add (sq g j)).symm
  obtain ⟨a,ha⟩ := cpx.enhance F dry
  change cells a = F at ha
  have hx : (cells a).obj = X := congrArg _ ha
  refine ⟨a,hx,fun i => cell_lift ?_ ?_ ?_⟩
  · change Dry (fun q => (k i).ob ((cells a).obj q))
    rw [hx]
    exact dry' i
  · change ∀ q, Fits _ ((k i).ob ((cells a).obj q)) _
    rw [hx]
    exact fit i
  · intro q q' f
    refine Across.adapt ?_ (cells_comp (k i) a f).symm .refl
    rw [ha]
    exact sq f i

lemma assemble_one {D : DGCat.{0}} [Stable D]
    (G : r → C.Obj) (k : Enh C D)
    (b : Enh (cpx r) D) (w : r → Brand D.Obj)
    (dry : Dry G) (dry' : Dry (fun q => k.ob (G q)))
    (fit : ∀ q, Fits (w q) (k.ob (G q)) ((cells b).obj q))
    (bij : ∀ q q', Function.Bijective (fun f : G q ⟶ G q' => k.h.map f)) :
    ∃ (a : Enh (cpx r) C), (cells a).obj = G ∧
      ∃ z, Fits z (k.comp a) b ∧ ∀ q, vertex (cpx.single r q) z = w q := by
  obtain ⟨a,h,t⟩ := assemble G (fun _ : Unit => k)
    (fun _ => b) (fun _ => w) dry (fun _ => dry') (fun _ => fit)
    (fun _ q q' => (bij q q').injective) (fun {q q'} f => by
      obtain ⟨g,h⟩ := (fit q).source (fit q') ((cells b).map f)
      obtain ⟨u,rfl⟩ := (bij q q').surjective g
      exact ⟨u,fun _ => h⟩)
  exact ⟨a,h,t ()⟩

end

variable {P O E : DGCat.{0}}

set_option backward.isDefEq.lazyProjDelta false

/-- Assemble an action along input restriction with bijective arrow lifting. -/
lemma assemble_pre [MoritaLaw] [Stable E]
    (G : r → Enh P E) (d : Enh O P)
    (b : Act (cpx r) O E) (w : r → Brand (Enh O E))
    (dry : Dry G)
    (dry' : Dry (fun q => (G q).comp d))
    (fit : ∀ q, Fits (w q) ((G q).comp d) ((cells b).obj q))
    (lift : ∀ q q', Function.Bijective (fun f : G q ⟶ G q' => preMap d f)) :
    ∃ (a : Act (cpx r) P E), (cells a).obj = G ∧
      ∃ z, Fits z (pull d a) b ∧ ∀ q, vertex (cpx.single r q) z = w q := by
  have bij (q q') :
      Function.Bijective (fun f : G q ⟶ G q' => (d.pre E).enh.h.map f) := by
    rw [Strict.enh_h]
    have t : (fun f : G q ⟶ G q' => (d.pre E).h.map f) =
        (fun f => preMap d f) := funext (fun f => (preMap_aligned d f).symm.eq)
    rw [t]; exact lift q q'
  refine assemble_one G (d.pre E).enh b w dry ?_ ?_ bij
  · rw [Strict.enh_ob]; exact dry'
  · rw [Strict.enh_ob]; exact fit

open LatticeModifications

variable {I : Type} [Nonempty I] {B : SealBase} (s : Seal B)

/-- Lift against several displays *at once*, given simultaneous lifts on seeds. -/
lemma spot_lift (p : I → Enh C E)
    {X X' : Enh s.S C} (spots : ∀ i, Spots s (p i) X X')
    (v : ∀ i, (p i).comp X ⟶ (p i).comp X')
    (lift : ∀ j, ∃ u : X.ob (s.gen.ob j) ⟶ X'.ob (s.gen.ob j),
      ∀ i, (p i).h.map u = atV (v i) (s.gen.ob j)) :
    ∃ f : X ⟶ X', ∀ i, postMap (p i) f = v i := by
  choose u e using lift
  let i : I := Classical.ofNonempty
  obtain ⟨f,h⟩ := (spots i).lift (v i) u (fun j => e j i)
  exact ⟨f,fun l => (spots l).after.ext fun j => by rw [atV_postMap, h, e]⟩

/-- Assemble an action along several displays. -/
lemma assemble_post [Stable C] [Stable E] [MoritaLaw] (X : r → Enh s.S C)
    (p : I → Enh C E) (b : I → Act (cpx r) s.S E)
    (w : I → r → Brand (Enh s.S E))
    (dry : Dry X)
    (spots : ∀ i q q', Spots s (p i) (X q) (X q'))
    (fit : ∀ i q, Fits (w i q) ((p i).comp (X q)) ((cells (b i)).obj q))
    (lift : ∀ {q q'} (f : q ⟶ q') (j : B.K.Obj),
      ∃ u : (X q).ob (s.gen.ob j) ⟶ (X q').ob (s.gen.ob j), ∀ i,
        Across (vertex (s.gen.ob j) (w i q)) (vertex (s.gen.ob j) (w i q'))
          ((p i).h.map u) (atV ((cells (b i)).map f) (s.gen.ob j))) :
    ∃ (a : Act (cpx r) s.S C), (cells a).obj = X ∧ ∀ i,
      ∃ z, Fits z (send (p i) a) (b i) ∧ ∀ q, vertex (cpx.single r q) z = w i q := by
  refine assemble X (fun i => (p i).post s.S.bar) b w dry
    (fun i q q' => (spots i q q').after.noNeg) fit ?_ ?_
  · intro i q q' f g e
    exact (spots i q q').faithful <| ((postMap_aligned (p i) f).trans
      ((Aligned.of_eq e).trans (postMap_aligned (p i) g).symm)).eq
  · intro q q' f
    choose v sq using fun i => (fit i q).source (fit i q') ((cells (b i)).map f)
    obtain ⟨g,h⟩ := spot_lift s p (fun i => spots i q q') v fun j => by
      obtain ⟨u,t⟩ := lift f j
      exact ⟨u,fun i => (t i).symm.unique ((sq i).vertex _).symm⟩
    refine ⟨g, fun i => ?_⟩
    have t := sq i
    rw [←h] at t
    exact t.adapt (postMap_aligned _ g) .refl

lemma stride {k k' : Enh (cpx r) C} {z} (h : Fits z k k')
    {q q'} (f : q ⟶ q') :
    Across (vertex (cpx.single r q) z) (vertex (cpx.single r q') z)
      ((cells k).map f) ((cells k').map f) :=
  vertex_natural h ((cpx.ι r).map f)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
