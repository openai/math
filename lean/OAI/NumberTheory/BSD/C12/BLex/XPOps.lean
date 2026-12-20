module

public import OAI.NumberTheory.BSD.C12.BLex.XPBasicOps
public import OAI.NumberTheory.BSD.C06.XP.RelOps

/-! Further operations on external products. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open ShaFiniteness Stage AG AC

section

variable {ι : Type} [Finite ι] {S S' S'' : ι → LexChart} {T T' T'' : LexChart}
variable (p : ∀ i, AG.Hom T.X (S i).X) (p' : ∀ i, AG.Hom T'.X (S' i).X)
variable {p'' : ∀ i, AG.Hom T''.X (S'' i).X}

variable {p p'} {c : ∀ i, (S i).Pre (S' i)} {d : T.Pre T'}

variable {C : AC} [C.Tensor]

namespace XP

variable {F F' : ∀ i, BLex (S' i) C} {H H' : BLex T' C}
variable (x : XP p' F H)
variable (b : LexMod.PreSplit p p' c d)

/-- Precompose an external product. -/
def pre : XP p (fun i => (F i).pre (c i)) (H.pre d) where
  «over» := LexMod.XP.pre x.over b
  gen := LexMod.XP.pre x.gen b
  comm := x.comm.pre b

@[simp] theorem pre_over : (pre x b).over = LexMod.XP.pre x.over b := rfl
@[simp] theorem pre_gen : (pre x b).gen = LexMod.XP.pre x.gen b := rfl

theorem pre_iso (U : ∀ i, (S i).Obj) :
    (x.pre b).iso U =
      x.via (fun i => (c i).obj (U i)) (d.obj (.ofVB _)) (b.via U (.ofVB _) (.refl _)) :=
  Bundle.Iso.ext (LexMod.XP.pre_iso x.over b U)

theorem IsMap.pre {x : XP p' F H} {y : XP p' F' H'}
    {f : ∀ i, (F i).Hom (F' i)} {g : H.Hom H'}
    (w : x.IsMap y f g) :
    (x.pre b).IsMap (y.pre b) (fun i => (f i).pre (c i)) (g.pre d) :=
  LexMod.XP.IsMap.pre b w.over

theorem pre_via (U : ∀ i, (S i).Obj) (V : T.Obj) (e) :
    (x.pre b).via U V e =
      x.via (fun i => (c i).obj (U i)) (d.obj V) (b.via U V e) :=
  Bundle.Iso.ext (LexMod.XP.pre_via x.over b U V e)

@[simp] theorem pre_id :
    x.pre (.id S' T' p') = x :=
  ext (LexMod.XP.pre_id x.over)

theorem pre_comp {a : ∀ i, (S'' i).Pre (S i)} {g : T''.Pre T}
    (b' : LexMod.PreSplit p'' p a g) :
    x.pre (b.comp b') = (x.pre b).pre b' :=
  ext (LexMod.XP.pre_comp x.over b b')

theorem pre_congr {c₂ : ∀ i, (S i).Pre (S' i)} {d₂ : T.Pre T'}
    (a : ∀ i, (c i).Iso (c₂ i)) (z : d.Iso d₂) :
    x.pre (b.congr a z) =
      (x.pre b).congr (fun i => (F i).preIso (a i)) (H.preIso z) :=
  ext (LexMod.XP.pre_congr x.over b a z)

/-- Precompose via pullback by a commuting diagram. -/
abbrev pull (S : ι → LexChart) (T : LexChart) (p : ∀ i, AG.Hom T.X (S i).X)
    (u : ∀ i, AG.Hom (S' i).X (S i).X) (v : AG.Hom T'.X T.X)
    (h : ∀ i, (p i).comp v = (u i).comp (p' i)) :
    XP p (fun i => (F i).pull (S i) (u i)) (H.pull T v) :=
  x.pre (.pull S S' T T' p p' u v h)

theorem pull_base (S : ι → LexChart) (T : LexChart) (p : ∀ i, AG.Hom T.X (S i).X)
    (u : ∀ i, AG.Hom (S' i).X (S i).X) (v : AG.Hom T'.X T.X)
    (h : ∀ i, (p i).comp v = (u i).comp (p' i)) :
    (x.pull S T p u v h).base = x.base :=
  Bundle.Iso.ext (LexMod.XP.pull_base x.over S T p u v h)

abbrev twist [Fintype ι] (L : ∀ i, Line (S' i).X) (K : Line T'.X)
    (h : K = ∑ i, (L i).pull (p' i)) :
    XP p' (fun i => (F i).twist (L i)) (H.twist K) :=
  x.pre (.twist S' T' p' L K h)

end XP

end

/-! Binary precomposition uses the same `LexMod.PreSplit` at Bool. -/

variable {C : AC} [C.Tensor] {T T' : LexChart}

section

variable {S S' : Bool → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X} {p' : ∀ i, AG.Hom T'.X (S' i).X}
variable {c : ∀ i, (S i).Pre (S' i)} {d : T.Pre T'}

namespace XP₂

variable {F F' : BLex (S' false) C} {G G' : BLex (S' true) C} {H H' : BLex T' C}
variable (x : XP₂ (p' false) (p' true) F G H) (b : LexMod.PreSplit p p' c d)

def pre :
    XP₂ (p false) (p true) (F.pre (c false)) (G.pre (c true)) (H.pre d) where
  «over» := LexMod.XP₂.pre x.over b
  gen := LexMod.XP₂.pre x.gen b
  comm := x.comm.pre b

@[simp] theorem pre_over : (pre x b).over = LexMod.XP₂.pre x.over b := rfl
@[simp] theorem pre_gen : (pre x b).gen = LexMod.XP₂.pre x.gen b := rfl

theorem pre_via (U : (S false).Obj) (V : (S true).Obj) (W : T.Obj) (e) :
    (x.pre b).via U V W e =
      x.via ((c false).obj U) ((c true).obj V) (d.obj W) (b.via₂ U V W e) :=
  Bundle.Iso.ext (LexMod.XP₂.pre_via x.over b U V W e)

theorem pre_iso (U : (S false).Obj) (V : (S true).Obj) :
    (x.pre b).iso U V =
      x.via ((c false).obj U) ((c true).obj V) (d.obj (.ofVB _))
        (b.via₂ U V (.ofVB _) (.refl _)) :=
  Bundle.Iso.ext (LexMod.XP₂.pre_iso x.over b U V)

variable {x}

theorem IsMap.pre {y : XP₂ (p' false) (p' true) F' G' H'}
    {f : F.Hom F'} {g : G.Hom G'} {h : H.Hom H'}
    (w : x.IsMap y f g h) :
    (x.pre b).IsMap (y.pre b) (f.pre (c false)) (g.pre (c true)) (h.pre d) :=
  LexMod.XP₂.IsMap.pre b w.over

end XP₂

end

namespace XP₂

variable {S' R' : LexChart} {p' : AG.Hom T'.X S'.X} {q' : AG.Hom T'.X R'.X}
variable {F : BLex S' C} {G : BLex R' C} {H : BLex T' C}
variable (x : XP₂ p' q' F G H)

section Pull

variable (S R T : LexChart)
variable (p : AG.Hom T.X S.X) (q : AG.Hom T.X R.X)
variable (u : AG.Hom S'.X S.X) (v : AG.Hom R'.X R.X) (w : AG.Hom T'.X T.X)
variable (hu : p.comp w = u.comp p') (hv : q.comp w = v.comp q')

/-- Precompose via pullback by a commuting diagram. -/
abbrev pull :
    XP₂ p q (F.pull S u) (G.pull R v) (H.pull T w) :=
  x.pre (LexMod.PreSplit.pull (Bool.rec S R) (Bool.rec S' R') T T'
    (Bool.rec p q) (Bool.rec p' q') (Bool.rec u v) w (Bool.rec hu hv))

theorem pull_base :
    (x.pull S R T p q u v w hu hv).base = x.base :=
  Bundle.Iso.ext (LexMod.XP₂.pull_base x.over S R T p q u v w hu hv)

end Pull

abbrev twist (K : Line S'.X) (L : Line R'.X) (M : Line T'.X)
    (h : M = K.pull p' + L.pull q') :
    XP₂ p' q' (F.twist K) (G.twist L) (H.twist M) :=
  x.pre (LexMod.PreSplit.twist (Bool.rec S' R') T' (Bool.rec p' q') (Bool.rec K L) M
    (by rw [Fintype.sum_bool, add_comm]; exact h))

end XP₂

end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD.BLex
open ShaFiniteness Stage AG
open LexMod (PreSplit)
variable {C D : AC} [C.Tensor] [D.Tensor]
variable {P : AC.Map C D}
variable {T T' : LexChart}

namespace XP
variable {ι : Type} [Finite ι] {S S' : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X} {p' : ∀ i, AG.Hom T'.X (S' i).X}
variable {c : ∀ i, (S i).Pre (S' i)} {d : T.Pre T'}
variable {F : ∀ i, BLex (S' i) C} {F' : ∀ i, BLex (S' i) D}
variable {H : BLex T' C} {H' : BLex T' D}

theorem Rel.pre [P.Monoidal] {x : XP p' F H} {y : XP p' F' H'}
    {l : ∀ i, Link P (F i) (F' i)} {m : Link P H H'}
    (h : Rel l m x y) (b : PreSplit p p' c d) :
    Rel (fun i => (l i).pre (c i)) (m.pre d) (x.pre b) (y.pre b) :=
  h.over.pre b

end XP

namespace XP₂
variable {S S' : Bool → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X} {p' : ∀ i, AG.Hom T'.X (S' i).X}
variable {c : ∀ i, (S i).Pre (S' i)} {d : T.Pre T'}
variable {F : BLex (S' false) C} {F' : BLex (S' false) D}
variable {G : BLex (S' true) C} {G' : BLex (S' true) D}
variable {H : BLex T' C} {H' : BLex T' D}
variable {x : XP₂ (p' false) (p' true) F G H} {y : XP₂ (p' false) (p' true) F' G' H'}

theorem Rel.pre [P.Monoidal] {l : Link P F F'} {r : Link P G G'} {m : Link P H H'}
    (h : Rel l r m x y) (b : PreSplit p p' c d) :
    Rel (l.pre (c false)) (r.pre (c true)) (m.pre d) (x.pre b) (y.pre b) :=
  h.over.pre b

end XP₂
end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD.BLex.XP
open LexMod (splitVB)
open LexMod.XP (splitIso splitProjEq flattenMid splitSigma)
open ShaFiniteness Stage AG AC

variable {ι : Type} [Finite ι]

variable {C : AC} [C.Tensor] {T : LexChart}

section

variable {S : ι → LexChart} {p : ∀ i, AG.Hom T.X (S i).X}
variable {F : ∀ i, BLex (S i) C} {H : BLex T C}
variable (x : XP p F H)

/-- Use different representatives on factors when calculating `via`. -/
theorem via_splitIso (U U' : ∀ i, (S i).Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ splitVB p fun i => (U i).vb) (d : ∀ i, (U i).vb ≃ᵥ (U' i).vb) :
    x.via U' V (e.trans (splitIso p d)) =
      (x.via U V e).trans (Bundle.Iso.tensor fun i => (F i).mapIso (U i) (U' i) (d i)) :=
  Bundle.Iso.ext (LexMod.XP.via_splitIso x.over U U' V e d)

variable (p' : ∀ i, AG.Hom T.X (S i).X)

/-- Rewrite along alignment of projections. -/
def castProj (h : p' = p) : XP p' F H where
  «over» := LexMod.XP.castProj x.over p' h
  gen := LexMod.XP.castProj x.gen p' h
  comm := x.comm.castProj p' h

@[simp] theorem castProj_over (h : p' = p) :
    (castProj x p' h).over = LexMod.XP.castProj x.over p' h := rfl
@[simp] theorem castProj_gen (h : p' = p) : (castProj x p' h).gen = LexMod.XP.castProj x.gen p' h := rfl

theorem castProj_via (h : p' = p) (U : ∀ i, (S i).Obj) (V : T.Obj) (e) :
    (x.castProj p' h).via U V e =
      x.via U V (e.trans (splitProjEq h fun i => (U i).vb)) :=
  Bundle.Iso.ext (LexMod.XP.castProj_via x.over p' h U V e)

theorem castProj_iso (h : p' = p) (U : ∀ i, (S i).Obj) :
    (x.castProj p' h).iso U =
      x.via U (.ofVB _) (splitProjEq h fun i => (U i).vb) :=
  Bundle.Iso.ext (LexMod.XP.castProj_iso x.over p' h U)

theorem castProj_base (h : p' = p) : (x.castProj p' h).base = x.base :=
  Bundle.Iso.ext (LexMod.XP.castProj_base x.over p' h)

theorem isMap_castProj (h : p' = p)
    {F' : ∀ i, BLex (S i) C} {H' : BLex T C} (y : XP p F' H')
    (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H') :
    (x.castProj p' h).IsMap (y.castProj p' h) f g ↔ x.IsMap y f g :=
  LexMod.XP.isMap_castProj x.over p' h y.over (fun i => (f i).over) g.over

end

variable {κ : ι → Type} [∀ i, Finite (κ i)]

variable {R : ι → LexChart} {S : Sigma κ → LexChart}
variable {p : ∀ i, AG.Hom T.X (R i).X} {G G' : ∀ i, BLex (R i) C}
variable {H H' : BLex T C} (x : XP p G H) (x' : XP p G' H')
variable {q : ∀ i j, AG.Hom (R i).X (S ⟨i,j⟩).X}
variable (r : ∀ z, AG.Hom T.X (S z).X) (F F' : ∀ z, BLex (S z) C)
variable (y : ∀ i, XP (q i) (fun j => F ⟨i,j⟩) (G i))
variable (y' : ∀ i, XP (q i) (fun j => F' ⟨i,j⟩) (G' i))
variable (h : ∀ i j, r ⟨i,j⟩ = (q i j).comp (p i))

/-- Flatten an iterated external product. -/
def flatten : XP r F H where
  «over» := LexMod.XP.flatten x.over r (fun i => (F i).over) (fun i => (y i).over) h
  gen := LexMod.XP.flatten x.gen r (fun i => (F i).gen) (fun i => (y i).gen) h
  comm := x.comm.flatten r (fun i => (F i).link) (fun i => (y i).comm) h

@[simp] theorem flatten_over :
    (flatten x r F y h).over = LexMod.XP.flatten x.over r (fun i => (F i).over) (fun i => (y i).over) h := rfl
@[simp] theorem flatten_gen :
    (flatten x r F y h).gen = LexMod.XP.flatten x.gen r (fun i => (F i).gen) (fun i => (y i).gen) h := rfl

theorem flatten_iso (U : ∀ z, (S z).Obj) :
    (x.flatten r F y h).iso U =
    (x.via (flattenMid S R q U) (.ofVB _)
      (splitSigma (fun z => (S z).X) p q r h fun z => (U z).vb)).trans
      ((Bundle.Iso.tensor fun i => (y i).iso (fun j => U ⟨i,j⟩)).trans
        (Bundle.tensorSigma fun z => (F z).obj (U z)).symm) :=
  Bundle.Iso.ext (LexMod.XP.flatten_iso x.over r (fun i => (F i).over) (fun i => (y i).over) h U)

/-- Flexibility to use different intermediate representatives. -/
theorem flatten_via
    (U : ∀ z, (S z).Obj) (V : ∀ i, (R i).Obj) (W : T.Obj)
    (d : ∀ i, (V i).vb ≃ᵥ splitVB (q i) fun j => (U ⟨i,j⟩).vb)
    (e : W.vb ≃ᵥ splitVB p fun i => (V i).vb) :
    (x.flatten r F y h).via U W
      ((e.trans (splitIso p d)).trans
        (splitSigma (fun z => (S z).X) p q r h fun z => (U z).vb).symm) =
      (x.via V W e).trans
        ((Bundle.Iso.tensor fun i => (y i).via (fun j => U ⟨i,j⟩) (V i) (d i)).trans
          (Bundle.tensorSigma fun z => (F z).obj (U z)).symm) :=
  Bundle.Iso.ext (LexMod.XP.flatten_via x.over r (fun i => (F i).over) (fun i => (y i).over) h U V W d e)

theorem flatten_base :
    (x.flatten r F y h).base =
      x.base.trans ((Bundle.Iso.tensor fun i => (y i).base).trans
        (Bundle.tensorSigma fun z => (F z).base).symm) :=
  Bundle.Iso.ext (LexMod.XP.flatten_base x.over r (fun i => (F i).over) (fun i => (y i).over) h)

variable {x x' y y' F F'}

theorem IsMap.flatten {g : ∀ i, (G i).Hom (G' i)} {k : H.Hom H'}
    (w : x.IsMap x' g k) (f : ∀ z, (F z).Hom (F' z))
    (v : ∀ i, (y i).IsMap (y' i) (fun j => f ⟨i,j⟩) (g i)) :
    (x.flatten r F y h).IsMap (x'.flatten r F' y' h) f k :=
  LexMod.XP.IsMap.flatten r h w.over (fun i => (f i).over) (fun i => (v i).over)

end OAI.NumberTheory.BSD.BLex.XP

namespace OAI.NumberTheory.BSD.BLex.XP₂

open LexMod (splitVB splitVB₂)
open LexMod.XP₂ (splitIso midL midR splitSum)
open ShaFiniteness Stage AG AC

variable {C : AC} [C.Tensor] {R S T : LexChart}
variable {p : AG.Hom T.X R.X} {q : AG.Hom T.X S.X}
variable {F F' : BLex R C} {G G' : BLex S C} {H H' : BLex T C}
variable (x : XP₂ p q F G H)

/-! ## Swapping -/

/-- Exchange the factors. -/
def swap : XP₂ q p G F H where
  «over» := LexMod.XP₂.swap x.over
  gen := LexMod.XP₂.swap x.gen
  comm := x.comm.swap

@[simp] theorem swap_over : (swap x).over = LexMod.XP₂.swap x.over := rfl
@[simp] theorem swap_gen : (swap x).gen = LexMod.XP₂.swap x.gen := rfl

theorem swap_iso (V : S.Obj) (U : R.Obj) :
    x.swap.iso V U =
      (x.via U V (.ofVB _) (VB.tensorComm _ _)).trans (Bundle.braid _ _) :=
  Bundle.Iso.ext (LexMod.XP₂.swap_iso x.over V U)

theorem swap_via (V : S.Obj) (U : R.Obj) (W : T.Obj) (e) :
    x.swap.via V U W e = (x.via U V W (e.trans (VB.tensorComm _ _))).trans (Bundle.braid _ _) :=
  Bundle.Iso.ext (LexMod.XP₂.swap_via x.over V U W e)

theorem swap_base : x.swap.base = x.base.trans (Bundle.braid _ _) :=
  Bundle.Iso.ext (LexMod.XP₂.swap_base x.over)

@[simp] theorem swap_swap : x.swap.swap = x :=
  ext (LexMod.XP₂.swap_swap x.over)

section
variable {x} {y : XP₂ p q F' G' H'} {f : F.Hom F'} {g : G.Hom G'} {h : H.Hom H'}

theorem IsMap.swap (w : x.IsMap y f g h) : x.swap.IsMap y.swap g f h :=
  LexMod.XP₂.IsMap.swap w.over

theorem isMap_swap : x.swap.IsMap y.swap g f h ↔ x.IsMap y f g h :=
  ⟨fun w => by simpa only [swap_swap] using w.swap, IsMap.swap⟩

end

/-! ## Combining -/

theorem via_splitIso (U : R.Obj) (V : S.Obj) (U' : R.Obj) (V' : S.Obj) (W : T.Obj)
    (a : W.vb ≃ᵥ splitVB₂ p q U.vb V.vb) (e : U.vb ≃ᵥ U'.vb) (d : V.vb ≃ᵥ V'.vb) :
    x.via U' V' W (a.trans (splitIso p q e d)) =
      (x.via U V W a).trans ((F.mapIso U U' e).tens (G.mapIso V V' d)) :=
  Bundle.Iso.ext (LexMod.XP₂.via_splitIso x.over U V U' V' W a e d)

variable {ι κ : Type} [Finite ι] [Finite κ]

variable (x' : XP₂ p q F' G' H')
variable {L : ι ⊕ κ → LexChart}
variable {u : ∀ i, AG.Hom R.X (L (.inl i)).X} {v : ∀ j, AG.Hom S.X (L (.inr j)).X}
variable (r : ∀ z, AG.Hom T.X (L z).X)
variable (M M' : ∀ z, BLex (L z) C)
variable (y : XP u (fun i => M (.inl i)) F) (z : XP v (fun j => M (.inr j)) G)
variable (y' : XP u (fun i => M' (.inl i)) F') (z' : XP v (fun j => M' (.inr j)) G')
variable (hu : ∀ i, r (.inl i) = (u i).comp p) (hv : ∀ j, r (.inr j) = (v j).comp q)

/-- Combine two external products into a product indexed by the sum. -/
def combine : XP r M H where
  «over» := LexMod.XP₂.combine x.over r (fun i => (M i).over) y.over z.over hu hv
  gen := LexMod.XP₂.combine x.gen r (fun i => (M i).gen) y.gen z.gen hu hv
  comm := x.comm.combine r (fun i => (M i).link) y.comm z.comm hu hv

@[simp] theorem combine_over :
    (combine x r M y z hu hv).over = LexMod.XP₂.combine x.over r (fun i => (M i).over) y.over z.over hu hv := rfl
@[simp] theorem combine_gen :
    (combine x r M y z hu hv).gen = LexMod.XP₂.combine x.gen r (fun i => (M i).gen) y.gen z.gen hu hv := rfl

theorem combine_iso (U : ∀ t, (L t).Obj) :
    (x.combine r M y z hu hv).iso U =
    (x.via (midL L R u U) (midR L S v U) (.ofVB _)
      (splitSum (fun t => (L t).X) p q u v r hu hv fun t => (U t).vb)).trans
      (((y.iso fun i => U (.inl i)).tens (z.iso fun j => U (.inr j))).trans
        (Bundle.tensorSum fun t => (M t).obj (U t)).symm) :=
  Bundle.Iso.ext (LexMod.XP₂.combine_iso x.over r (fun i => (M i).over) y.over z.over hu hv U)

/-- Comparison using chosen representatives at the two intermediate stages. -/
theorem combine_via (U : ∀ t, (L t).Obj) (V : R.Obj) (W : S.Obj) (A : T.Obj)
    (e : V.vb ≃ᵥ splitVB u fun i => (U (.inl i)).vb)
    (d : W.vb ≃ᵥ splitVB v fun j => (U (.inr j)).vb)
    (a : A.vb ≃ᵥ splitVB₂ p q V.vb W.vb) :
    (x.combine r M y z hu hv).via U A
      ((a.trans (splitIso p q e d)).trans
        (splitSum (fun t => (L t).X) p q u v r hu hv fun t => (U t).vb).symm) =
      (x.via V W A a).trans
        (((y.via (fun i => U (.inl i)) V e).tens (z.via (fun j => U (.inr j)) W d)).trans
          (Bundle.tensorSum fun t => (M t).obj (U t)).symm) :=
  Bundle.Iso.ext (LexMod.XP₂.combine_via x.over r (fun i => (M i).over) y.over z.over hu hv U V W A e d a)

theorem combine_base :
    (x.combine r M y z hu hv).base =
      x.base.trans ((y.base.tens z.base).trans (Bundle.tensorSum fun t => (M t).base).symm) :=
  Bundle.Iso.ext (LexMod.XP₂.combine_base x.over r (fun i => (M i).over) y.over z.over hu hv)

variable {x x' y z y' z' M M'}

theorem IsMap.combine {f : F.Hom F'} {g : G.Hom G'} {h : H.Hom H'}
    (w : x.IsMap x' f g h) (m : ∀ t, (M t).Hom (M' t))
    (wl : y.IsMap y' (fun i => m (.inl i)) f)
    (wr : z.IsMap z' (fun j => m (.inr j)) g) :
    (x.combine r M y z hu hv).IsMap (x'.combine r M' y' z' hu hv) m h :=
  LexMod.XP₂.IsMap.combine r hu hv w.over (fun i => (m i).over) wl.over wr.over

end OAI.NumberTheory.BSD.BLex.XP₂

namespace OAI.NumberTheory.BSD.BLex
open ShaFiniteness Stage AG

variable {C D : AC} [C.Tensor] [D.Tensor] {P : AC.Map C D} [P.Monoidal]
variable {T : LexChart} {ι : Type} [Finite ι]

namespace XP
variable {R : ι → LexChart} {p : ∀ i, AG.Hom T.X (R i).X}
variable {G : ∀ i, BLex (R i) C} {G' : ∀ i, BLex (R i) D} {H : BLex T C} {H' : BLex T D}
variable {x : XP p G H} {x' : XP p G' H'} {l : ∀ i, Link P (G i) (G' i)} {m : Link P H H'}

theorem Rel.castProj (w : Rel l m x x') (p') (h : p' = p) :
    Rel l m (x.castProj p' h) (x'.castProj p' h) := w.over.castProj p' h

variable {κ : ι → Type} [∀ i, Finite (κ i)] {S : Sigma κ → LexChart}
variable {q : ∀ i j, AG.Hom (R i).X (S ⟨i,j⟩).X}
variable {F : ∀ z, BLex (S z) C} {F' : ∀ z, BLex (S z) D}
variable {y : ∀ i, XP (q i) (fun j => F ⟨i,j⟩) (G i)}
variable {y' : ∀ i, XP (q i) (fun j => F' ⟨i,j⟩) (G' i)}

theorem Rel.flatten (w : Rel l m x x') (r) (n : ∀ z, Link P (F z) (F' z))
    (v : ∀ i, Rel (fun j => n ⟨i,j⟩) (l i) (y i) (y' i))
    (h) : Rel n m (x.flatten r F y h) (x'.flatten r F' y' h) :=
  w.over.flatten r (fun z => (n z).over) (fun i => (v i).over) h

end XP

namespace XP₂
variable {R S : LexChart} {p : AG.Hom T.X R.X} {q : AG.Hom T.X S.X}
variable {F : BLex R C} {G : BLex S C} {H : BLex T C}
variable {F' : BLex R D} {G' : BLex S D} {H' : BLex T D}
variable {x : XP₂ p q F G H} {x' : XP₂ p q F' G' H'}
variable {l : Link P F F'} {k : Link P G G'} {m : Link P H H'}

theorem Rel.swap (w : Rel l k m x x') : Rel k l m x.swap x'.swap := w.over.swap

theorem rel_swap : Rel k l m x.swap x'.swap ↔ Rel l k m x x' :=
  ⟨fun h => by simpa only [swap_swap] using h.swap, .swap⟩

variable {κ : Type} [Finite κ] {L : ι ⊕ κ → LexChart}
variable {u : ∀ i, AG.Hom R.X (L (.inl i)).X} {v : ∀ j, AG.Hom S.X (L (.inr j)).X}
variable {M : ∀ z, BLex (L z) C}
variable {M' : ∀ z, BLex (L z) D}
variable {y : XP u (fun i => M (.inl i)) F} {z : XP v (fun j => M (.inr j)) G}
variable {y' : XP u (fun i => M' (.inl i)) F'} {z' : XP v (fun j => M' (.inr j)) G'}

theorem Rel.combine (w : Rel l k m x x') (r) (n : ∀ t, Link P (M t) (M' t))
    (wl : XP.Rel (fun i => n (.inl i)) l y y')
    (wr : XP.Rel (fun j => n (.inr j)) k z z')
    (hu hv) : XP.Rel n m (x.combine r M y z hu hv) (x'.combine r M' y' z' hu hv) :=
  w.over.combine r (fun t => (n t).over) wl.over wr.over hu hv

end XP₂
end OAI.NumberTheory.BSD.BLex
