module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Spark

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

namespace Kiln
variable {F : Frame} {a : Shape F.g} (x : Bundle F.C.tokens a)

@[implicit_reducible] def glass (v : V F) (t : Test (F.K.ports v) a.Label) :
    Mold F v a :=
  ⟨⟨x.ctx,0,t⟩,id⟩

variable (r : Voice a)

@[implicit_reducible] def slot : (letters F).Key :=
  let h : (letters F).Fund := .inl 0
  ⟨⟨_,x,r⟩,0,⟨⟨0,0,0,h⟩,h⟩⟩

def rod : (letters F).Expr (port F a) :=
  DFinsupp.single (slot x r) (.id, r.cast)

def cord : (letters F).Expr ⟨a,r⟩ :=
  DFinsupp.single (slot x r) (.id, .id _)

def line (t : F.Cmd r) (d : ℝ) : (letters F).Guard :=
  {⟨⟨a,r⟩,t,d,cord x r⟩}

variable (v : V F)

@[simp] theorem render_rod (u) :
    printOut F v ((spark v (slot x r)).render (rod x r) (r.code u)) = u := by
  rw [rod,Assign.render_single,spark_self,AddMonoidHom.comp_id,amp_apply]
  change printOut F (a:=a) v (liftHom LinearMap.id (r.cast _), r.cast _) = _
  rw [Voice.cast_code]
  cases v <;> rfl

def hear (g : (letters F).Guard) : Test (F.K.ports v) a.Label :=
  ((spark v (slot x r)).panel v g).pull r.code

@[simp] theorem hear_empty : hear x r v ∅ = 0 := by simp [hear]

theorem hear_union (g h) :
    Ties (hear x r v (g ∪ h)) (hear x r v g + hear x r v h) := by
  unfold hear; rw [← Test.add_pull]
  exact (Assign.panel_union _ _ _ _).pull _

@[simp] theorem hear_eye (d) :
    hear x r v {⟨_,eye F a,d,rod x r⟩} =
      Test.exact (hurdle F v + δ v d) id := by
  have e := ping_shift (eye F a) v 0 d
  rw [zero_add,ping_eye,Test.exact_shift] at e
  simp [hear,Assign.probe,e,Function.comp_def]; rfl

def melted (t : F.Cmd r) (u : F.K.V) (d : ℝ) : Test (F.K.hot u) a.Label :=
  ((t u).shift (F.depth + d)).pull r.code

@[simp] theorem hear_line (t : F.Cmd r) (u : F.K.V) (d : ℝ) :
    hear x r (some u) (line x r t d) = melted r t u d := by
  simp [hear,line,Assign.probe,cord,melted,Function.comp_def]; rfl

theorem hear_mold (g t) (e : Ties (hear x r v g) t) :
    ((spark v (slot x r)).mold v g (rod x r)).Same (glass x v t) := by
  refine ⟨.refl _, fun _ => map_zero (δ v),?_, fun u => render_rod ..⟩
  simpa only [Assign.mold,glass,Ctx.Reindex.refl,Equiv.coe_refl,Test.pull_id] using! e

end Kiln

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

@[internal] def batches (a : z.Reg) : Obj.{1} :=
  ★[F := z.f, a := a.val](Bundle F.C.tokens a)

/-- Internal bundle of tokens on wire. -/
abbrev Batch (a : z.Reg) : Type 1 := batches a

namespace Batch
variable (x : Batch a) (r : z.Voices a)

@[internal] def scene (v : Mode z) : Scene v a := ★(Kiln.glass x v 0)
@[internal] def slot : Key (abc z) := ★(Kiln.slot x r)
@[internal] def rod : Expr (socket a) := ★(Kiln.rod x r)

theorem footprint : (x.rod r).support ≤ {x.slot r} :=
  single_support (by standardize; exact ⟨_,rfl⟩)

/-- Batch with voice admissible for Engine variable. -/
def Sings := (stock z).OpenKey (x.slot r)

/-- Batch plan. No claims; output label projected from variable. -/
def rawPlan (h : x.Sings r) : Plan a :=
  ⟨⊥,x.rod r,(stock z).ok_bot,good_single h (x.footprint r)⟩

@[legal] theorem legal_rawPlan : Legal (@rawPlan z) := by unfold rawPlan; legal

variable {r}

def glazed (h : x.Sings r) {g : Guard (abc z)} (hg : (stock z).Ok g) : Plan a :=
  (x.rawPlan r h).plus hg

@[legal] theorem legal_glazed : Legal (@glazed z) := by unfold glazed; legal

theorem glazed_g (h : x.Sings r) {g : Guard (abc z)} (hg : (stock z).Ok g) :
    (x.glazed h hg).g = g := bot_sup_eq _

variable {x}

theorem depicts_single (ω : Oracle.Eye) {v : Mode z} {m : Scene v a} (h : x.Sings r)
    (E : Plan a) (g) (eg : E.g = g) (ex : E.x = x.rod r) (s : root g ≤ {x.slot r})
    (t : ★(∃ u, Ties (Kiln.hear x r v g) u ∧ m = Kiln.glass x v u)) :
    Depicts ω m E := by
  refine ⟨_,_,(free_coal ω v h).down ?_,?_⟩
  · rw [Plan.foot,ex,eg]; exact sup_le s (x.footprint r)
  · rw [Plan.shoot,ex,eg]
    standardize with t
    obtain ⟨_,t,rfl⟩ := t; exact Kiln.hear_mold _ _ _ _ _ t

/-- Batch plan depiction: empty test, output batch label itself. -/
theorem depicts_raw (ω : Oracle.Eye) (v : Mode z) (h : x.Sings r) :
    Depicts ω (x.scene v) (x.rawPlan r h) := by
  refine depicts_single ω h _ ⊥ rfl rfl ?_ ?_
  · standardize; simp [roots]
  · standardize; exact ⟨_,by rw [Kiln.hear_empty],rfl⟩

@[internal] def after (x : Batch a) (v : Mode z) (d : ℝˢ) : Scene v a :=
  ★[F := z.f](Kiln.glass x v (.exact (hurdle F v - δ v d) id))

/-- Zone killed by roll depicted using earlier tap (hot). -/
theorem depicts_lost (ω : Oracle.Eye) (v : Mode z) (h : x.Sings r) (d : Tick z.G) :
    Depicts ω (x.after v d.val) ((x.rawPlan r h).lost d) := by
  refine depicts_single ω h _ {see (seeAll a) (-d.val) (x.rod r)} (bot_sup_eq _) rfl
    (by simpa only [root_see] using x.footprint r) ?_
  standardize
  refine ⟨_,?_,rfl⟩
  rw [Kiln.hear_eye,map_neg,sub_eq_add_neg]
