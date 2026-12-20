module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Roots
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Mold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

namespace Assign
variable {F : Frame} {a b : Shape F.g}

private theorem pair_output (v : V F)
    (x : Amp (port F a)) (y : Amp (port F b)) (i) :
    printOut F (a := a.prod b) v
      (wire F (b := a.prod b) (.inl ..) x + wire F (b := a.prod b) (.inr ..) y) i =
      (printOut F v x i, printOut F v y i) := by
  cases v
  · change (x.1 i,0) + (0,y.1 i) = (x.1 i,y.1 i); simp
  · change (x.2 i,0) + (0,y.2 i) = (x.2 i,y.2 i); simp

variable {X Y : Material F} (v : V F)
    (i j : (letters F).Socket) (p : Assign X) (q : Assign Y)

theorem mold_pair (h : Set.range i ⊆ (Set.range j)ᶜ) (g d)
    (x : (letters F).Expr (port F a))
    (y : (letters F).Expr (port F b)) :
    let I := Alphabet.post i 0
    let J := Alphabet.post j 0
    let r := join (Set.range i) (p.outer i 0) (q.outer j 0)
    (r.mold (a:=a.prod b) v (I.load g ∪ J.load d)
      (Alphabet.Expr.map (route F (b:=a.prod b) (.inl ..)) (I _ x)
       + Alphabet.Expr.map (route F (b:=a.prod b) (.inr ..)) (J _ y))).Same
    ((p.mold v g x).pair (q.mold v d y)) := by
  intro I J r
  have e : r.inner i 0 = p.pre (.fst _ _) := by
    funext k; unfold r inner join
    have l : (k.rename i 0).store ∈ Set.range i := ⟨_,rfl⟩
    simp only [ite_eq_left l,outer_rename]; rfl
  have w : r.inner j 0 = q.pre (.snd _ _) := by
    funext k; unfold r inner join
    have l : (k.rename j 0).store ∉ Set.range i := fun m => h m ⟨_,rfl⟩
    simp only [ite_eq_right l,outer_rename]; rfl
  refine ⟨.refl _, fun _ => rfl, ?_, fun t => funext fun k => ?_⟩
  · have u := ((r.panel_union v (I.load g) (J.load d)).trans
      ((r.panel_post v g i 0).add (r.panel_post v d j 0))).pull (X.prod Y).code
    rw [e,w,panel_pre,panel_pre,Test.add_pull,Test.pull_pull,Test.pull_pull] at u
    simp only [mold,Mold.pair,Block.prod,Ctx.Reindex.refl,Equiv.coe_refl,Test.pull_id,
      Test.pull_pull]
    exact u
  · simp only [mold,Mold.pair,Ctx.Reindex.refl,Equiv.refl_apply,Function.comp_apply,
      map_add,render_map,I,J,render_post,e,w,render_pre,
      AddMonoidHom.add_apply, AddMonoidHom.coe_comp]
    exact pair_output ..
