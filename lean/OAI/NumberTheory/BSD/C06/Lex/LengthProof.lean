module

public import OAI.NumberTheory.BSD.C06.Lex.Length
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Curve.Defs
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.C06.Lex.Site
import OAI.NumberTheory.BSD.C06.Lex.WidthSite
import OAI.NumberTheory.BSD.C06.LexCut.Width
import OAI.NumberTheory.BSD.C06.Lex.SquareChain
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.Cat.VolLe
import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.C13.Light.Ladder

/-!
# Length properties from the width pencil calculus

For the BSD proof.
-/

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj HeckeWeil.AR AG
open scoped ComplexOrder

namespace LexLengthProof

section Algebra

variable {C : Stage} {X Y Z : C.Obj}

lemma short [C.Strict] {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.LExact g)
    (he : Y.vol = X.vol + Z.vol) : f.Short g := by
  refine ⟨h.injective, h.exact, Hom.rk_eq_tgt.mp ?_⟩
  rw [g.rk_eq_sub, ← h.exact.range, ← f.rk_eq, Hom.rk_of_injective h.injective, he,
    add_sub_cancel_left]

lemma pull {f g : X ⟶ₒ Y} {h k : Y ⟶ₒ Z}
    {U : X.Cut} {V : Y.Cut} {W : Z.Cut}
    (ex : (f.prod g).LExact (h.desc k))
    {hf : f.map U ≤ V} {hg : g.map U ≤ V}
    {hh : h.map V ≤ W} {hk : k.map V ≤ W}
    (ex' : ((f.subMap U V hf).prod (g.subMap U V hg)).LExact
      ((h.subMap V W hh).desc (k.subMap V W hk)))
    {x : X} (hx : f x ∈ V) (hy : g x ∈ V) : x ∈ U := by
  let p : V.sub ×ₒ V.sub := (⟨f x, hx⟩, ⟨g x, hy⟩)
  obtain ⟨u, hu⟩ := ex'.exact.exists_eq (y := p) (by
    apply W.incl_injective
    exact ex.exact.apply_eq_zero x)
  have : U.incl u = x := ex.injective
    (congrArg (fun q : V.sub ×ₒ V.sub => (V.incl q.1, V.incl q.2)) hu)
  exact this ▸ U.incl_mem u

end Algebra

variable [EncodeAPI] [stage.GradeAPI]
variable {E : Geo} {J : Scope} {C : Stage}
variable {F : LexMod (widthChart E J) C} {x y p : Width}

lemma mem (X : F.Cut) {u : F.eval x} {s t : MarkVal}
    (hp : GoodWidthIn J p)
    (hs : s ∈ marks E p) (ht : t ∈ marks E p) (nb : NoBase s t)
    (h : F.act x (x+p) s u ∈ X.eval (x+p)) (h' : F.act x (x+p) t u ∈ X.eval (x+p)) :
    u ∈ X.eval x := by
  have ex := X.sub.lExact_pencil x hp hp hs ht nb
  exact pull (hf := X.act_map_le ..) (hg := X.act_map_le ..)
    (hh := X.act_map_le ..) (hk := X.act_map_le ..)
    (F.lExact_pencil x hp hp hs ht nb) ex h h'

lemma gap_le (X : F.Cut) {s t : MarkVal}
    (hp : GoodWidthIn J p)
    (hs : s ∈ marks E p) (ht : t ∈ marks E p) (nb : NoBase s t)
    {U : (F.eval x).Cut} {V : (F.eval (x+p)).Cut}
    (h : (F.act x (x+p) s).map U ≤ V) (h' : (F.act x (x+p) t).map U ≤ V) :
    gap U (X.eval x) ≤ gap V (X.eval (x+p)) := by
  refine C13.ladder_gap_le (M := F.eval) (f := (· + p))
    (fun i => F.act i (i+p) s) (fun i => F.act i (i+p) t) ?_ X.eval ?_ x U V ?_
  · intro i u
    rw [← F.act_mul_add_apply i hp hp ht hs, ← F.act_mul_add_apply i hp hp hs ht, mul_comm]
  · exact fun i u => ⟨fun hu => ⟨X.act_mem _ _ _ hu, X.act_mem _ _ _ hu⟩,
      fun hu => mem X hp hs ht nb hu.1 hu.2⟩
  · exact fun u hu => ⟨Hom.map_le.mp h hu, Hom.map_le.mp h' hu⟩

variable [MarkAPI]

lemma mem_psd (X : F.Cut) {u : F.eval x}
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (hxy : x ≤ y)
    (hu : ∀ s ∈ marks E (y - x), F.act x y s u ∈ X.eval y) :
    u ∈ X.eval x := by
  rw [← tagMarks_eq E hx hy] at hu
  refine SquareStep.chain (fun a b => ∀ v : F.eval a,
    (∀ s ∈ tagMarks E J a b, F.act a b s v ∈ X.eval b) → v ∈ X.eval a)
    hx hy hxy ?_ ?_ u hu
  · intro a b c h h' v hv
    refine h v fun s hs => h' _ fun t ht => ?_
    rw [← Obj.Hom.comp_apply, ← F.act_mul_tag ht hs]
    exact hv _ (mul_mem_tagMarks ht hs)
  · intro a p _ hp v hv
    obtain ⟨s, hs, t, ht, nb⟩ := hp.pencil E
    exact mem X hp.good hs ht nb (hv s (hp.good.mem_tagMarks_add a hs))
      (hv t (hp.good.mem_tagMarks_add a ht))

lemma gap_mono (Y X : F.Cut) (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y) :
    gap (Y.eval x) (X.eval x) ≤ gap (Y.eval y) (X.eval y) := by
  refine SquareStep.chain (fun a b => gap (Y.eval a) (X.eval a) ≤ gap (Y.eval b) (X.eval b))
    hx hy h (fun _ _ _ => le_trans) ?_
  intro a p _ hp
  obtain ⟨s, hs, t, ht, nb⟩ := hp.pencil E
  exact gap_le X hp.good hs ht nb (Y.act_map_le ..) (Y.act_map_le ..)

end LexLengthProof

open LexLengthProof

public theorem lexLength [EncodeAPI] [stage.GradeAPI] [MarkAPI]
    [Curve.CoordAPI] [Curve.ThetaAPI] [stage.SetupAPI] [LexSiteAPI] : LexLength where
  vol_convex {E J C} F {x p} _ hp := by
    obtain ⟨s, hs, t, ht, nb⟩ := hp.pencil E
    simpa only [vol_prod, two_mul] using (F.lExact_pencil x hp.good hp.good hs ht nb).vol_le
  vol_affine_of_acyclic {E J C} F {x p} _ hx hp := by
    obtain ⟨s, hs, t, ht, nb⟩ := hp.pencil E
    simpa only [vol_prod, two_mul] using (F.short_pencil hx hp.good hp.good hs ht nb).vol
  good_of_diagAffine {E J C} F _ {x} hx ha := by
    refine F.good_of_step hx fun d hd i hi => short (F.lExact_step _ hi) ?_
    simpa only [vol_prod, two_mul] using ha hd i hi
  mem_of_pencil_obj {E J C F} X {x y p u s t} hx hy h := by
    subst y
    have hp := hy.sub hx
    rw [add_sub_cancel_left] at hp
    exact mem X hp
  mem_of_psd_obj X := mem_psd X
  gap_le_of_pencil_obj {E J C F} X {x y p U V s t} hx hy h hs ht nb := by
    subst y
    have hp := hy.sub hx
    rw [add_sub_cancel_left] at hp
    exact gap_le X hp hs ht nb
  gap_mono_obj Y X := gap_mono Y X

end OAI.NumberTheory.BSD
