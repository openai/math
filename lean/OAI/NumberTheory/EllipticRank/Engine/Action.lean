module
public import OAI.NumberTheory.EllipticRank.Engine.EntailLinear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

/-- Add u-of-private to private tests. -/
@[internal] def tilt (f : Socket s) (u : Op s) : Op s := 1 + u * peek f

theorem tilt_plug (f : Socket s) (u : Op s) : tilt f u * plug f = plug f + u :=
  Op.ext _ _ fun _ _ => by simp [tilt]

theorem Stable.tilt {u : Op s} (su : Stable B u) (f) : Stable B (tilt f u) :=
  .add .one (.mul su (.peek f))

theorem Stable.neg {u : Op s} (su : Stable B u) : Stable B (-u) := by
  simpa using Stable.zero.sub su

theorem Expr.On.tilt {f : Socket s} {x : Expr a} (hx : x.On f.rangeᶜ) (u) :
    tilt f u ⋆ₑ x = x := by simp [Engine.tilt,hx.peek_zero]

theorem Guard.On.tilt {f : Socket s} (hg : g.On f.rangeᶜ) (u) :
    tilt f u ▷ g = g :=
  (hg.congr (v := 1) (fun _ _ hx => by rw [hx.tilt,Op.one_act])).trans (Op.one_load g)

private theorem tilt_add {f : Socket s} (u v : Op s)
    (l : ∀ ⦃a : Target s⦄ (x : Expr a), (v ⋆ₑ x).On f.rangeᶜ) :
    tilt f (u+v) = tilt f u * tilt f v := by
  refine Op.ext _ _ fun _ x => ?_
  simp [tilt,(l (peek f ⋆ₑ x)).peek_zero]
  abel

theorem tilt_zero (f : Socket s) : tilt f (0 : Op s) = 1 :=
  Op.ext _ _ fun _ x => by simp [tilt]

namespace Market

/-- An admissible input assignment supported in U. -/
structure Action (M : Market B) (U : Region s) (u : Op s) : Prop where
  stable : Stable B u
  inside {a : Target s} (x : Expr a) : (u ⋆ₑ x).On U
  iso {f : Socket s} (l : U ⊆ f.rangeᶜ) {g} (hg : B.Ok g) :
    M.cost (tilt f u ▷ g) = M.cost g

variable {U V : Region s} {u v : Op s}

namespace Action

theorem on_load (p : M.Action U u) (g : Guard s) : (u ▷ g).On U := by
  intro _ i
  obtain ⟨c,_,rfl⟩ := u.mem_load.mp i
  obtain ⟨_,_,_,_,rfl⟩ := Claim.form c
  rw [Op.run_see,Guard.expr_see_on]
  exact p.inside _

theorem mono (p : M.Action U u) (l : U ⊆ V) : M.Action V u :=
  ⟨p.stable,fun _ => (p.inside _).mono l,
    fun m _ hg => p.iso (fun _ a => m (l a)) hg⟩

theorem zero : M.Action U 0 :=
  ⟨.zero,fun _ => by simp,by intros; rw [tilt_zero,Op.one_load]⟩

theorem add (p : M.Action U u) (q : M.Action U v) : M.Action U (u+v) := by
  refine ⟨p.stable.add q.stable,fun x => ?_,?_⟩
  · rw [Op.add_act]; exact (p.inside x).add (q.inside x)
  · intro f l z ok
    rw [tilt_add _ _ (fun _ x => (q.inside x).mono l),Op.mul_load,
      p.iso l ((q.stable.tilt f).load ok),q.iso l ok]

theorem neg (p : M.Action U u) : M.Action U (-u) := by
  have r {b : Target s} (x : Expr b) : ((-u) ⋆ₑ x).On U := by rw [Op.neg_act]; exact (p.inside x).neg
  refine ⟨p.stable.neg,r,?_⟩
  intro f l z ok
  rw [← p.iso l ((p.stable.neg.tilt f).load ok),← Op.mul_load,
    ← tilt_add _ _ (fun _ x => (r x).mono l),add_neg_cancel,tilt_zero,Op.one_load]

theorem sub (p : M.Action U u) (q : M.Action U v) : M.Action U (u-v) := by
  rw [sub_eq_add_neg]; exact p.add q.neg

theorem posted (i : Socket s) {d} (md : G.Mod d) (hd : 0 ≤ d) :
    M.Action i.range (post i d) := by
  refine ⟨.post i md,fun x => x.on_post i d,?_⟩
  intro f l z ok
  have a : f.Apart i := flip_compl l
  refine le_antisymm (M.shear ok a md hd).1 ?_
  have e := (M.shear ((((Stable.post i md).tilt f).load ok)) a md hd).2
  have t : 1 - post i d * peek f = tilt f (-post i d) :=
    Op.ext _ _ fun _ _ => by simp [tilt,sub_eq_add_neg]
  rw [t,← Op.mul_load,← tilt_add _ _ (fun _ x => (x.on_post i d).mono l),
    neg_add_cancel,tilt_zero,Op.one_load] at e
  exact e

theorem plug (f : Socket s) : M.Action f.range (plug f) :=
  posted _ (by trop) le_rfl

end Action
namespace Knows

/-- A private side guard gives no extra information. -/
theorem cancel (p : M.Knows o (g ⊔ h) k)
    (a : g.On U) (b : h.On Uᶜ) (c : k.On U) : M.Knows o g k := by
  have hg := p.left.down le_sup_left
  have hh := p.left.down le_sup_right
  refine ⟨hg,p.right,?_⟩
  have z := p.approx
  rw [sup_right_comm,M.separate (hg.sup p.right) hh (Guard.on_sup.mpr ⟨a,c⟩) b,
    M.separate hg hh a b,add_sub_add_right_eq_sub] at z
  exact z

theorem tilted (p : M.Knows o g h) {f : Socket s}
    (a : M.Action f.rangeᶜ u) :
    M.Knows o (tilt f u ▷ g) (tilt f u ▷ h) := by
  have l : f.rangeᶜ ⊆ f.rangeᶜ := fun _ => id
  refine ⟨(a.stable.tilt f).load p.left, (a.stable.tilt f).load p.right,?_⟩
  unfold delta
  rw [← Op.load_sup,a.iso l (p.left.sup p.right),a.iso l p.left]
  exact p.approx

/-- Substitution preserves entailment (given action hypothesis and room for a socket).
Indeed, given also `g` in fresh socket `f`, get `h` at both `f` and `f + u`. -/
theorem act (p : M.Knows o g h) {f : Socket s}
    (a : M.Action f.rangeᶜ u) : M.Knows o (u ▷ g) (u ▷ h) := by
  have ok := (a.stable.load p.left).sup (p.left.inPlug f)
  have priv := p.inPlug f
  have mix := priv.tilted a
  rw [← Op.mul_load,← Op.mul_load,tilt_plug] at mix
  have z := ((of_le ok le_sup_right).load_add (of_le ok le_sup_left)
    p.left (.plug f) a.stable).trans mix
  have d := z.load_sub (priv.up ok le_sup_right) p.right (.add (.plug f) a.stable) (.plug f)
  rw [add_sub_cancel_left] at d
  exact d.cancel (a.on_load _) (by rw [compl_compl_region]; exact g.onPlug _) (a.on_load _)
