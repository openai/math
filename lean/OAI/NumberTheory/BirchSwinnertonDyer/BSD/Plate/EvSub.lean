module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Pair.EvalPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Decal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
# Filtrations on cohomology

The ordinary image construction for subtheories. The décalée filtration
for weights. Natural for maps of diagrams, in any degree.
Compatibility of filtrations with pairings.

Vertexwise filtered quasi-isomorphisms evaluate to filtered quasi-isomorphisms.
In particular they transfer adaptedness and image filtrations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Function

namespace Theory

open Dia

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n r : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]
  {s : T.Sub} {t : U.Sub}
  {w : T.Weight} {v : U.Weight}

namespace Sub

/-- The induced subspace on cohomology of the total complex. -/
abbrev ev (s : T.Sub) (D : Dia C) : (D.ev T).Sub :=
  (s.eval D).hIm

lemma ev_pre (s : T.Sub) (F : C' ⥤ C) (D : Dia C') :
    (s.pre F).ev D = s.ev (D.map F) := rfl

lemma ev_of (s : T.Sub) (X : C) :
    s.ev (of X) = (s.obj X).hIm := rfl

lemma ev_mem (s : T.Sub) (f : D.Hom E k) {x} (hx : x ∈ s.ev E) :
    f.ev T x ∈ s.ev D :=
  (f.eval T).hIm (fun _ => s.eval_mem f) hx

lemma ev_le {t : T.Sub} (h : ∀ i, s.obj (D.X i) ≤ t.obj (D.X i)) :
    s.ev D ≤ t.ev D :=
  DG.Sub.hIm_mono (eval_le h)

lemma ev_mono (D : Dia C) : Monotone (fun s : T.Sub => s.ev D) :=
  fun _ _ h => ev_le fun _ => h _

lemma ev_cl (s : T.Sub) {x} (hx : (D.eval T).Cycle x) (hs : x ∈ s.eval D) :
    (D.eval T).cl x hx ∈ s.ev D :=
  DG.Sub.cl_hIm _ hx hs

lemma mem_ev {a} :
    a ∈ s.ev D ↔ ∃ x hx, x ∈ s.eval D ∧ (D.eval T).cl x hx = a :=
  DG.Sub.mem_hIm

lemma mem_ev_deg {a} (ha : (D.ev T).Deg n a) :
    a ∈ s.ev D ↔ ∃ x hx, x ∈ s.eval D ∧ (D.eval T).Deg n x ∧ (D.eval T).cl x hx = a := by
  refine ⟨fun h => DG.Sub.hIm_deg h ha, ?_⟩
  rintro ⟨x,hx,hs,_,rfl⟩
  exact s.ev_cl hx hs

variable (s : T.Sub) (D : Dia C)

lemma evalCmp_qi : (s.evalCmp D).QI :=
  DG.Hom.qi_of_bijective _ (s.evalCmp_bijective D)

lemma ι_H_evalCmp (x) : (s.eval D).ι.H ((s.evalCmp D).H x) = s.ι.ev D x := by
  rw [← DG.Hom.comp_apply, ← DG.Hom.H_comp]
  rfl

lemma mem_ev_iff_range {y} :
    y ∈ s.ev D ↔ ∃ x, s.ι.ev D x = y := by
  rw [DG.Sub.mem_hIm_range, (s.evalCmp_qi D).bijective.surjective.exists]
  simp_rw [ι_H_evalCmp]

lemma ev_ι_mem (x) : s.ι.ev D x ∈ s.ev D :=
  (s.mem_ev_iff_range D).mpr ⟨_,rfl⟩

lemma adapted_eval_iff : (s.eval D).Adapted ↔ Injective (s.ι.ev D) := by
  have e : (s.eval D).ι.H ∘ (s.evalCmp D).H = s.ι.ev D :=
    funext (s.ι_H_evalCmp D)
  rw [← e]
  have h := (s.evalCmp_qi D).bijective
  exact ⟨fun i => Injective.comp i h.injective, fun i => Injective.of_comp_right i h.surjective⟩

lemma adapted_eval_of (X : C) :
    (s.eval (of X)).Adapted ↔ (s.obj X).Adapted := Iff.rfl

lemma along_iso {D : Dia C} (e : D.Iso E) :
    (s.eval E).Along (s.eval D) (e.hom.ev T) := by
  refine DG.along_of_bijective (e.eval_bijective T) fun x => ⟨fun h => ?_, s.eval_mem _⟩
  simpa using s.eval_mem e.inv h

end Sub

namespace Weight

/-- Décalée filtration on cohomology of a diagram. -/
abbrev ev (w : T.Weight) (D : Dia C) : ℤ → (D.ev T).Sub :=
  (D.eval T).decal (w.eval D)

lemma ev_pre (w : T.Weight) (F : C' ⥤ C) (D : Dia C') :
    (w.pre F).ev D = w.ev (D.map F) := rfl

lemma ev_of (w : T.Weight) (X : C) :
    w.ev (of X) = (T.obj X).decal (fun r => (w r).obj X) := rfl

lemma ev_mono (w : T.Weight) (D : Dia C) : Monotone (w.ev D) :=
  DG.decal_mono (w.eval_mono D)

lemma const_ev (s : T.Sub) (D : Dia C) (r) :
    (const s).ev D r = s.ev D :=
  DG.decal_const (s.eval D) r

lemma mem_ev {x} :
    x ∈ w.ev D r ↔ ∀ i, (D.ev T).part i x ∈ (w.eval D (r-i)).hIm := Iff.rfl

lemma mem_ev_of_deg {x} (hx : (D.ev T).Deg n x) :
    x ∈ w.ev D r ↔ x ∈ (w.eval D (r - n)).hIm :=
  hx.mem_decal

lemma ev_mem (w : T.Weight) (f : D.Hom E k) {x} (hx : x ∈ w.ev E r) :
    f.ev T x ∈ w.ev D r := by
  refine DG.map_decal _ ?_ x hx
  intro i a ha _
  rw [← sub_sub]
  exact (f.eval T).hIm (fun _ => w.eval_mem f) ha

lemma along_iso (w : T.Weight) (e : D.Iso E) (r) :
    (w.eval E r).Along (w.eval D r) (e.hom.ev T) := by
  refine DG.along_of_bijective (e.eval_bijective T) fun x => ⟨fun h => ?_, w.eval_mem₀ _⟩
  simpa using w.eval_mem₀ e.inv h

end Weight

namespace Hom

lemma ev_sub (α : T.Hom U k) (D : Dia C)
    (h : ∀ i, ∀ x ∈ s.obj (D.X i), α.app (D.X i) x ∈ t.obj (D.X i)) :
    ∀ x ∈ s.ev D, α.ev D x ∈ t.ev D :=
  fun _ => (α.eval D).hIm (α.eval_sub D h)

lemma Respects.ev {α : T.Hom U k} (h : α.Respects s t) (D : Dia C) :
    ∀ x ∈ s.ev D, α.ev D x ∈ t.ev D :=
  α.ev_sub D (fun _ => h _)

lemma ev_weight_add (α : T.Hom U k) (D : Dia C)
    (h : ∀ i l, ∀ x ∈ (w l).obj (D.X i), α.app (D.X i) x ∈ (v (l+m)).obj (D.X i)) :
    ∀ x ∈ w.ev D r, α.ev D x ∈ v.ev D (r+m+k) :=
  fun _ => (α.eval D).decal_add (fun _ => α.eval_weight D fun _ => by
    rw [add_right_comm]; exact h _ _)

lemma ev_weight (α : T.Hom U) (D : Dia C)
    (h : ∀ i l, ∀ x ∈ (w l).obj (D.X i), α.app (D.X i) x ∈ (v l).obj (D.X i)) :
    ∀ x ∈ w.ev D r, α.ev D x ∈ v.ev D r :=
  fun _ => (α.eval D).decal (fun _ => α.eval_weight D fun _ => h _ _)

lemma ev_ι_restrict (α : T.Hom U k) (h : α.Respects s t) (D : Dia C) (x) :
    t.ι.ev D ((α.restrict s t h).ev D x) = α.ev D (s.ι.ev D x) :=
  DG.Hom.H_comm (α.eval_ι_restrict h D) x

lemma evCmp_restrict (α : T.Hom U k) (h : α.Respects s t) (D : Dia C) (x) :
    (t.evalCmp D).H ((α.restrict s t h).ev D x) =
      ((α.eval D).restrict _ _ (h.eval D)).H ((s.evalCmp D).H x) :=
  DG.Hom.H_comm (α.evalCmp_restrict h D) x

end Hom

namespace Pair

open ProdCat

variable [ProdCat C] {p : T.Pair U V} {u : V.Sub} {a : V.Weight}

lemma Respects.outer (h : p.Respects s t u) (X Y : C) :
    ∀ x ∈ s.obj X, ∀ y ∈ t.obj Y, p.outer X Y x y ∈ u.obj (X ×ᶜ Y) :=
  fun _ hx _ hy => h _ _ (s.pull_mem _ hx) _ (t.pull_mem _ hy)

lemma Respects.eval (h : p.Respects s t u) (D E : Dia C) :
    ∀ x ∈ s.eval D, ∀ y ∈ t.eval E, p.eval D E x y ∈ u.eval (D.tensor E) := by
  intro x hx y hy
  rw [Sub.mem_eval]
  intro i
  rw [get_eval]
  exact h.outer _ _ _ (DG.Sub.par_mem _ (s.get_mem hx _) _) _ (t.get_mem hy _)

lemma Respects.ev (h : p.Respects s t u) (D E : Dia C) :
    ∀ x ∈ s.ev D, ∀ y ∈ t.ev E, p.ev D E x y ∈ u.ev (D.tensor E) :=
  fun _ hx _ hy => (p.eval D E).hIm (h.eval D E) hx hy

lemma eval_weight (p : T.Pair U V) (h : ∀ i j, p.Respects (w i) (v j) (a (i+j)))
    (D E : Dia C) (m n) :
    ∀ x ∈ w.eval D m, ∀ y ∈ v.eval E n, p.eval D E x y ∈ a.eval (D.tensor E) (m+n) := by
  intro x hx y hy
  rw [Weight.mem_eval]
  intro i
  rw [get_eval, deg_tensor, add_add_add_comm]
  exact (h _ _).outer _ _ _ (DG.Sub.par_mem _ (w.get_mem hx _) _) _ (v.get_mem hy _)

lemma ev_weight (p : T.Pair U V) (h : ∀ i j, p.Respects (w i) (v j) (a (i+j)))
    (D E : Dia C) (m n) :
    ∀ x ∈ w.ev D m, ∀ y ∈ v.ev E n, p.ev D E x y ∈ a.ev (D.tensor E) (m+n) :=
  fun _ hx _ hy => (p.eval D E).decal (p.eval_weight h D E) hx hy

end Pair
end Theory

section Pairings

open Dia Theory

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace Bipair

variable {T : Theory C} {U : Theory C'} {V : Theory (C × C')}
  {s : T.Sub} {t : U.Sub} {u : V.Sub}
  {w : T.Weight} {v : U.Weight} {a : V.Weight}
  (p : Bipair T U V) (D : Dia C) (E : Dia C')

lemma eval_sub
    (h : ∀ i j, ∀ x ∈ s.obj (D.X i), ∀ y ∈ t.obj (E.X j),
      p.app (D.X i) (E.X j) x y ∈ u.obj (D.X i, E.X j)) :
    ∀ x ∈ s.eval D, ∀ y ∈ t.eval E, p.eval D E x y ∈ u.eval (D.box E) := by
  intro x hx y hy
  rw [Sub.mem_eval]
  intro i
  rw [get_eval]
  exact h _ _ _ (DG.Sub.par_mem _ (s.get_mem hx _) _) _ (t.get_mem hy _)

lemma ev_sub
    (h : ∀ i j, ∀ x ∈ s.obj (D.X i), ∀ y ∈ t.obj (E.X j),
      p.app (D.X i) (E.X j) x y ∈ u.obj (D.X i, E.X j)) :
    ∀ x ∈ s.ev D, ∀ y ∈ t.ev E, p.ev D E x y ∈ u.ev (D.box E) :=
  fun _ hx _ hy => (p.eval D E).hIm (p.eval_sub D E h) hx hy

lemma eval_weight
    (h : ∀ i j m n, ∀ x ∈ (w m).obj (D.X i), ∀ y ∈ (v n).obj (E.X j),
      p.app (D.X i) (E.X j) x y ∈ (a (m+n)).obj (D.X i, E.X j))
    (m n) :
    ∀ x ∈ w.eval D m, ∀ y ∈ v.eval E n, p.eval D E x y ∈ a.eval (D.box E) (m+n) := by
  intro x hx y hy
  rw [Weight.mem_eval]
  intro i
  rw [get_eval, deg_box, add_add_add_comm]
  exact h _ _ _ _ _ (DG.Sub.par_mem _ (w.get_mem hx _) _) _ (v.get_mem hy _)

lemma ev_weight
    (h : ∀ i j m n, ∀ x ∈ (w m).obj (D.X i), ∀ y ∈ (v n).obj (E.X j),
      p.app (D.X i) (E.X j) x y ∈ (a (m+n)).obj (D.X i, E.X j))
    (m n) :
    ∀ x ∈ w.ev D m, ∀ y ∈ v.ev E n, p.ev D E x y ∈ a.ev (D.box E) (m+n) :=
  fun _ hx _ hy => (p.eval D E).decal (p.eval_weight D E h) hx hy

end Bipair

namespace Drum

variable {A : DG} {T U : Theory C}
  {s : A.Sub} {t : T.Sub} {u : U.Sub}
  {w : ℤ → A.Sub} {v : T.Weight} {a : U.Weight}
  (p : Drum A T U) (D : Dia C)

lemma eval_sub
    (h : ∀ i, ∀ x ∈ s, ∀ y ∈ t.obj (D.X i), p.app (D.X i) x y ∈ u.obj (D.X i)) :
    ∀ x ∈ s, ∀ y ∈ t.eval D, p.eval D x y ∈ u.eval D := by
  intro x hx y hy
  rw [Sub.mem_eval]
  intro i
  rw [get_eval]
  exact h _ _ (s.par_mem hx _) _ (t.get_mem hy _)

lemma ev_sub
    (h : ∀ i, ∀ x ∈ s, ∀ y ∈ t.obj (D.X i), p.app (D.X i) x y ∈ u.obj (D.X i)) :
    ∀ x ∈ s.hIm, ∀ y ∈ t.ev D, p.ev D x y ∈ u.ev D :=
  fun _ hx _ hy => (p.eval D).hIm (p.eval_sub D h) hx hy

lemma eval_weight
    (h : ∀ i m n, ∀ x ∈ w m, ∀ y ∈ (v n).obj (D.X i),
      p.app (D.X i) x y ∈ (a (m+n)).obj (D.X i)) (m n) :
    ∀ x ∈ w m, ∀ y ∈ v.eval D n, p.eval D x y ∈ a.eval D (m+n) := by
  intro x hx y hy
  rw [Weight.mem_eval]
  intro i
  rw [get_eval, add_assoc]
  exact h _ _ _ _ (DG.Sub.par_mem _ hx _) _ (v.get_mem hy _)

lemma ev_weight
    (h : ∀ i m n, ∀ x ∈ w m, ∀ y ∈ (v n).obj (D.X i),
      p.app (D.X i) x y ∈ (a (m+n)).obj (D.X i)) (m n) :
    ∀ x ∈ A.decal w m, ∀ y ∈ v.ev D n, p.ev D x y ∈ a.ev D (m+n) :=
  fun _ hx _ hy => (p.eval D).decal (p.eval_weight D h) hx hy

end Drum

end Pairings

/-! ## Cellular arguments -/

namespace Dia.Hom

open Theory

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]

/-- Evaluation on a weight step, unshifted. -/
def evalWeight (f : D ⟶ᵈ E) (w : T.Weight) (r : ℤ) :
    (w.eval E r).dg.Hom (w.eval D r).dg :=
  (f.eval T).restrict _ _ (fun _ => w.eval_mem₀ f)

lemma evalWeight_linear (f : D ⟶ᵈ E) (w : T.Weight) (r : ℤ)
    (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] [T.Linear R] [∀ i, (w i).Linear R] :
    (f.evalWeight w r).Linear R :=
  DG.Hom.Semilinear.restrict (f.eval_linear T R) _ _ _

lemma val_evalWeight (f : D ⟶ᵈ E) (w : T.Weight) (r : ℤ) (x) :
    (f.evalWeight w r x).val = f.eval T x.val := rfl

end Dia.Hom

namespace Theory

open Dia

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n r : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]
  {s : T.Sub} {t : U.Sub}
  {w : T.Weight} {v : U.Weight}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.SES.evalWeight {i : D ⟶ᵈ E} {p : E ⟶ᵈ K}
    (h : SES i p) (w : T.Weight) (r) :
    DG.SES (p.evalWeight w r) (i.evalWeight w r) := by
  obtain ⟨a,b,ha,hb,ia,bp,_⟩ := h.split
  constructor
  · exact fun _ _ e => Subtype.ext ((h.eval T).injective (congrArg Subtype.val e))
  · intro x
    constructor
    · intro hx
      have ix : i.eval T x.val = 0 := congrArg Subtype.val hx
      obtain ⟨y,hy⟩ := ((h.eval T).exact _).mp ix
      have hy' : y ∈ w.eval K r := by
        have hx' : p.eval T y ∈ w.eval E r := hy.symm ▸ x.property
        have he := w.pull_mem_eval₀ hb hx'
        rw [Dia.Hom.eval_apply, ← pull_seq, bp, Dia.pull_id] at he
        exact he
      exact ⟨⟨y,hy'⟩, Subtype.ext hy⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (((h.eval T).exact _).mpr ⟨y.val,rfl⟩)
  · rintro ⟨x,hx⟩
    refine ⟨⟨_,w.pull_mem_eval₀ ha hx⟩,Subtype.ext ?_⟩
    change i.eval T (E.pull D T a x) = x
    rw [Dia.Hom.eval_apply, ← pull_seq, ia, Dia.pull_id]

namespace Weight

variable (w : T.Weight) (D : Dia C) (r n : ℤ)

/-- Shifted comparison on a weight step. -/
def up : (w.eval D (r+n)).dg.Hom (w.eval (D.raise n) r).dg n :=
  ((D.up n).eval T).restrict _ _ (fun _ h => by simpa using w.eval_mem (D.up n) h)

lemma up_bijective : Bijective (w.up D r n) := by
  constructor
  · exact fun _ _ e => Subtype.ext ((D.eval_up_bijective n T).1 (congrArg Subtype.val e))
  · rintro ⟨x,hx⟩
    exact ⟨⟨(D.down n).eval T x, by simpa using w.eval_mem (D.down n) hx⟩,
      Subtype.ext (D.eval_up_down n T _)⟩

lemma up_qi : (w.up D r n).QI :=
  DG.Hom.qi_of_bijective _ (w.up_bijective ..)

lemma up_linear (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] [T.Linear R]
    [∀ i, (w i).Linear R] : (w.up D r n).Linear R :=
  DG.Hom.Semilinear.restrict ((D.up n).eval_linear T R) _ _ _

end Weight

namespace Hom

variable (α : T.Hom U k)

lemma eval_weight_qi_raise (D : Dia C) (w : T.Weight) (v : U.Weight) (r m n : ℤ)
    (h : ∀ x ∈ w.eval D (r+n), α.eval D x ∈ v.eval D (m+n))
    (q : ((α.eval D).restrict _ _ h).QI)
    (h' : ∀ x ∈ w.eval (D.raise n) r, α.eval (D.raise n) x ∈ v.eval (D.raise n) m) :
    ((α.eval (D.raise n)).restrict _ _ h').QI := by
  have b : Bijective ⇑(tw (k*n) (v.up D m n)) := by
    have ht : Involutive (tw (k*n) : (v.eval (D.raise n) m).dg → _) := tw_tw _
    have e : ⇑(tw (k*n) (v.up D m n)) = tw (k*n) ∘ (v.up D m n) :=
      funext (DG.Hom.tw_apply _ _)
    rw [e]
    exact ht.bijective.comp (v.up_bijective ..)
  apply (w.up_qi D r n).compose_right_iff.mp
  have e : ((α.eval (D.raise n)).restrict _ _ h').compose (w.up D r n) =
      ((tw (k*n) (v.up D m n)).compose ((α.eval D).restrict _ _ h)).cast (add_comm ..) := by
    ext x
    rw [DG.Hom.cast_apply, DG.Hom.compose_apply, DG.Hom.compose_apply, DG.Hom.tw_apply,
      DG.Sub.coe_tw]
    exact α.eval_natural_tw (D.up n) x.val
  rw [e, DG.Hom.qi_cast]
  exact (DG.Hom.qi_of_bijective _ b).compose q

/-- A pointwise filtered quasi-isomorphism on the weight steps in use
induces a quasi-isomorphism on the corresponding total step. -/
lemma eval_weight_qi (D : Dia C) (w : T.Weight) (v : U.Weight) (r m : ℤ)
    (h : ∀ i, ∀ x ∈ (w (r + D.deg i)).obj (D.X i),
      α.app (D.X i) x ∈ (v (m + D.deg i)).obj (D.X i))
    (q : ∀ i, ((α.app (D.X i)).restrict _ _ (h i)).QI) :
    ((α.eval D).restrict _ _ (α.eval_weight D h)).QI := by
  let P (X : C) (n : ℤ) :=
    ∃ h, ((α.app X).restrict ((w (r+n)).obj X) ((v (m+n)).obj X) h).QI
  have Ok (E : Dia C) (h : E.Every P) :
      ∀ x ∈ w.eval E r, α.eval E x ∈ v.eval E m :=
    α.eval_weight E (fun i => (h i).choose)
  refine D.cellular' (fun E => ∀ h, ((α.eval E).restrict (w.eval E r) (v.eval E m) h).QI)
    P (fun i => ⟨_,q i⟩) ?_ ?_ ?_ (α.eval_weight D h)
  · intro E _ _
    have := E.eval_subsingleton T
    have := E.eval_subsingleton U
    exact DG.Hom.qi_of_bijective _ ⟨fun _ _ _ => Subtype.ext (Subsingleton.elim _ _),
      fun _ => ⟨0,Subtype.ext (Subsingleton.elim _ _)⟩⟩
  · rintro X n ⟨h,q⟩
    exact α.eval_weight_qi_raise (of X) w v r m n h q
  · intro A B E i p s hA _ hE ihA ihE _
    refine (s.evalWeight w r).triangle.qi_middle (s.evalWeight v m).triangle _ _ _
      ?_ ?_ (ihE (Ok E hE)) (ihA (Ok A hA))
    · exact fun x => Subtype.ext (α.eval_natural₀ p x.val).symm
    · exact fun x => Subtype.ext (α.eval_natural₀ i x.val).symm

lemma eval_sub_qi (D : Dia C) (s : T.Sub) (t : U.Sub)
    (h : ∀ i, ∀ x ∈ s.obj (D.X i), α.app (D.X i) x ∈ t.obj (D.X i))
    (q : ∀ i, ((α.app (D.X i)).restrict _ _ (h i)).QI) :
    ((α.eval D).restrict _ _ (α.eval_sub D h)).QI :=
  α.eval_weight_qi D (.const s) (.const t) 0 0 h q

lemma ev_weight_along (D : Dia C) (w : T.Weight) (v : U.Weight) (r m : ℤ)
    (hq : ∀ i, (α.app (D.X i)).QI)
    (h : ∀ i, ∀ x ∈ (w (r + D.deg i)).obj (D.X i),
      α.app (D.X i) x ∈ (v (m + D.deg i)).obj (D.X i))
    (q : ∀ i, ((α.app (D.X i)).restrict _ _ (h i)).QI) :
    (w.eval D r).Along (v.eval D m) (α.ev D) :=
  (α.eval_qi D hq).along _ (α.eval_weight_qi D w v r m h q)

lemma ev_sub_along (D : Dia C) (s : T.Sub) (t : U.Sub)
    (hq : ∀ i, (α.app (D.X i)).QI)
    (h : ∀ i, ∀ x ∈ s.obj (D.X i), α.app (D.X i) x ∈ t.obj (D.X i))
    (q : ∀ i, ((α.app (D.X i)).restrict _ _ (h i)).QI) :
    (s.eval D).Along (t.eval D) (α.ev D) :=
  (α.eval_qi D hq).along _ (α.eval_sub_qi D s t h q)

lemma Respects.ev_along {α : T.Hom U k} (h : α.Respects s t) (D : Dia C)
    (hq : ∀ i, (α.app (D.X i)).QI)
    (q : ∀ i, ((α.restrict s t h).app (D.X i)).QI) :
    (s.eval D).Along (t.eval D) (α.ev D) :=
  α.ev_sub_along D s t hq (fun _ => h _) q

lemma ev_weight_iff (α : T.Hom U) (D : Dia C) (w : T.Weight) (v : U.Weight)
    (hq : ∀ i, (α.app (D.X i)).QI)
    (h : ∀ i n, ∀ x ∈ (w n).obj (D.X i), α.app (D.X i) x ∈ (v n).obj (D.X i))
    (q : ∀ i n, ((α.app (D.X i)).restrict _ _ (h i n)).QI) (n x) :
    α.ev D x ∈ v.ev D n ↔ x ∈ w.ev D n :=
  DG.decal_of_along _ (fun n =>
    α.ev_weight_along D w v n n hq (fun i => h i _) (fun i => q i _)) x

end Hom

end Theory
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
