module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Action

/-!
# A map into a stage, with chosen left/right comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand


variable {I : Type} {X P O : DGCat.{0}} {u : I → Enh X P} {d : Enh O P}

structure Tent (H : Stage u d) (A : DGCat.{0}) where
  base : Enh A X
  pin : I → Enh A O
  bond : I → Brand (Enh A P)
  map : Enh A H.cat
  left : Brand (Enh A X)
  right : I → Brand (Enh A O)

variable {H : Stage u d} {A B : DGCat.{0}}

namespace Tent

structure Fits (x : Tent H A) : Prop where
  bond (i) : (x.bond i).Fits ((u i).comp x.base) (d.comp (x.pin i))
  left : x.left.Fits (H.p.comp x.map) x.base
  right (i) : (x.right i).Fits ((H.q i).comp x.map) (x.pin i)
  square (i) :
    post (u i) x.left * x.bond i =
      pre x.map (Carousel.bond H i) * post d (x.right i)

/-- Build a tent on given data. -/
lemma exists_tent (H : Stage u d)
    {x : Enh A X} {y : I → Enh A O} {w : I → Brand (Enh A P)}
    (e : ∀ i, (w i).Fits ((u i).comp x) (d.comp (y i))) :
    ∃ z a b, (Tent.mk (H := H) x y w z a b).Fits := by
  obtain ⟨z,a,b,ha,hb,sq⟩ := stage_ess H e
  exact ⟨z,a,b,e,ha,hb,sq⟩

def roof (H : Stage u d) : Tent H H.cat :=
  ⟨H.p, H.q, Carousel.bond H, H.cat.eta, 1, fun _ => 1⟩


lemma roof_fits (H : Stage u d) : (roof H).Fits where
  bond := bond_fits H
  left := by
    simp only [roof,DGCat.Obj.comp_eta]
    exact .refl _
  right i := by
    simp only [roof,DGCat.Obj.comp_eta]
    exact .refl _
  square i := by simp only [roof,map_one,one_mul,mul_one,pre_eta]

def under (x : Tent H A) (f : Enh B A) : Tent H B :=
  ⟨x.base.comp f, fun i => (x.pin i).comp f, fun i => pre f (x.bond i),
    x.map.comp f, pre f x.left, fun i => pre f (x.right i)⟩

lemma Fits.under {x : Tent H A} (h : x.Fits) (f : Enh B A) : (x.under f).Fits where
  bond i := ((h.bond i).pre f).adjust (DGCat.Obj.comp_assoc ..) (DGCat.Obj.comp_assoc ..)
  left := (h.left.pre f).adjust (DGCat.Obj.comp_assoc ..) rfl
  right i := ((h.right i).pre f).adjust (DGCat.Obj.comp_assoc ..) rfl
  square i := by simpa only [Tent.under,map_mul,pre_post,pre_comp] using congrArg (pre f) (h.square i)

theorem Fits.compare {x y : Tent H A} (h : x.Fits) (k : y.Fits)
    {a : Brand (Enh A X)} {b : I → Brand (Enh A O)}
    (ha : a.Fits x.base y.base) (hb : ∀ i, (b i).Fits (x.pin i) (y.pin i))
    (sq : ∀ i, post (u i) a * y.bond i = x.bond i * post d (b i)) :
    ∃ c : Brand (Enh A H.cat), c.Fits x.map y.map ∧
      post H.p c * y.left = x.left * a ∧
      ∀ i, post (H.q i) c * y.right i = x.right i * b i := by
  have p := (h.left.trans ha).trans k.left.symm
  have q i := ((h.right i).trans (hb i)).trans (k.right i).symm
  obtain ⟨c,hc,p',q'⟩ := stage_full H p (b := fun i => x.right i * b i * (y.right i)⁻¹) q
    (by
      intro i
      simp only [map_mul, map_inv]
      rw [eq_mul_inv_iff_mul_eq.mpr (h.square i).symm,
        eq_mul_inv_iff_mul_eq.mpr (k.square i).symm, eq_mul_inv_iff_mul_eq.mpr (sq i)]
      group)
  exact ⟨c,hc,eq_mul_inv_iff_mul_eq.mp p',fun i => eq_mul_inv_iff_mul_eq.mp (q' i)⟩


end Tent

variable {C E D : DGCat.{0}} {w : I → Enh C E} {n : Enh D E}

/-- A morphism of stage diagrams. Yellow and green oriented around
towards the pin, like a Seat's comparisons. -/
structure Ladder (H : Stage u d) (U : Stage w n) where
  base : Enh X C
  pin : Enh O D
  middle : Enh P E
  yellow : I → Brand (Enh X E)
  green : Brand (Enh O E)

variable {U : Stage w n}

namespace Ladder

variable (L : Ladder H U)

structure Fits : Prop where
  yellow (i) : (L.yellow i).Fits ((w i).comp L.base) (L.middle.comp (u i))
  green : L.green.Fits (L.middle.comp d) (n.comp L.pin)

def path (i : I) : Brand (Enh H.cat E) :=
  pre H.p (L.yellow i) * post L.middle (bond H i) * pre (H.q i) L.green

def tunnel (x : Tent H A) (i : I) : Brand (Enh A E) :=
  pre x.base (L.yellow i) * post L.middle (x.bond i) * pre (x.pin i) L.green

/-- Conditions on a lifting of the ladder. -/
structure Realized (f : Enh H.cat U.cat)
    (a : Brand (Enh H.cat C)) (b : I → Brand (Enh H.cat D)) : Prop where
  left : a.Fits (U.p.comp f) (L.base.comp H.p)
  right (i) : (b i).Fits ((U.q i).comp f) (L.pin.comp (H.q i))
  square (i) :
    post (w i) a * L.path i =
      pre f (bond U i) * post n (b i)


/-- Applying a ladder and chosen realization to a tent. -/
def carry (x : Tent H A) (f : Enh H.cat U.cat)
    (a : Brand (Enh H.cat C)) (b : I → Brand (Enh H.cat D)) : Tent U A where
  base := L.base.comp x.base
  pin i := L.pin.comp (x.pin i)
  bond := L.tunnel x
  map := f.comp x.map
  left := pre x.map a * post L.base x.left
  right i := pre x.map (b i) * post L.pin (x.right i)

variable {L}

lemma Fits.tunnel (h : L.Fits) {x : Tent H A} (p : x.Fits) (i : I) :
    (L.tunnel x i).Fits ((w i).comp (L.base.comp x.base))
      (n.comp (L.pin.comp (x.pin i))) := by
  have h₁ := (h.yellow i).pre x.base
  have h₂ := h.green.pre (x.pin i)
  simp only [DGCat.Obj.comp_assoc] at h₁ h₂
  exact (h₁.trans ((p.bond i).post _)).trans h₂

lemma Fits.path (h : L.Fits) (i : I) :
    (L.path i).Fits ((w i).comp (L.base.comp H.p))
      (n.comp (L.pin.comp (H.q i))) :=
  h.tunnel (Tent.roof_fits H) i

theorem Fits.realize (h : L.Fits) : ∃ f a b, L.Realized f a b := by
  obtain ⟨f,a,b,l,r,s⟩ := stage_ess U (y := fun i => L.pin.comp (H.q i)) h.path
  exact ⟨f,a,b,l,r,s⟩


lemma Fits.path_tunnel (h : L.Fits) {x : Tent H A} (p : x.Fits) (i : I) :
    post ((w i).comp L.base) x.left * L.tunnel x i =
      pre x.map (L.path i) * post (n.comp L.pin) (x.right i) := by
  unfold Ladder.path Ladder.tunnel
  rw [map_mul,map_mul, ←pre_comp, pre_post, ←pre_comp]
  have Y := interchange (h.yellow i) p.left
  have G := interchange h.green (p.right i)
  rw [eq_mul_inv_iff_mul_eq.mpr Y, eq_inv_mul_iff_mul_eq.mpr G, post_comp L.middle, post_comp L.middle,
    eq_mul_inv_iff_mul_eq.mpr (p.square i).symm, map_mul, map_mul, map_inv]
  group

theorem Fits.carry (h : L.Fits) {f a b} (r : L.Realized f a b)
    {x : Tent H A} (p : x.Fits) : (L.carry x f a b).Fits where
  bond := h.tunnel p
  left := by
    have l := r.left.pre x.map
    rw [DGCat.Obj.comp_assoc,DGCat.Obj.comp_assoc] at l
    exact l.trans (p.left.post _)
  right i := by
    have l := (r.right i).pre x.map
    rw [DGCat.Obj.comp_assoc,DGCat.Obj.comp_assoc] at l
    exact l.trans ((p.right i).post _)
  square i := by
    simp only [Ladder.carry,map_mul,←post_comp,←pre_post]
    rw [mul_assoc,h.path_tunnel p,←mul_assoc, ←map_mul, r.square, map_mul,pre_comp,mul_assoc]

end Ladder

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
