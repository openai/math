module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Panel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ DeskTheory

namespace Production
variable (z : Production)

/-- Bundle made of plain keys (no size condition here). -/
def Cue {S : z.Shape} (x : z.Ore S) :=
  ∀ i, z.script.plain z.shard (.key (x.l.slot i))

theorem cue_prod {S T : z.Shape} {x : z.Ore S} {y : z.Ore T} (h : z.Cue x) (g : z.Cue y) :
    z.Cue (x.prod y) := by
  rintro (i|j)
  · exact h i
  · exact g j

theorem cue_pi {I : Type} [Fintype I] {S : I → z.Shape} {x : ∀ i, z.Ore (S i)}
    (h : ∀ i, z.Cue (x i)) : z.Cue (Bundle.pi x) := fun _ => h _ _

/-- The actual mask demo. -/
abbrev sample (k : z.U) : z.Demo z.shard :=
  z.cast.x.packet (.key (.mark (.mask (some k))))

abbrev masked (k : z.U) : z.Ore z.Satchel :=
  Bundle.single z.frame.C (.mark (.mask (some k)))

lemma cue_masked (k : z.U) : z.Cue (z.masked k) := by
  intro _; trivial

/-- Repeating the mask primitive (one copy per strand). -/
def Panel.lot {z} {S} (p : Panel z S) (k : z.U) : z.Ore p.Sock :=
  letI := Fintype.ofFinite p.T
  (SlotList.ofFamily (fun _ : p.T => Script.Key.mark (t := z.script) (.mask (some k)))).wrap z.frame.C

lemma cue_lot {S} (p : Panel z S) (k) : z.Cue (p.lot k) := fun _ => z.cue_masked k ()

variable {S T : z.Shape}

/-- Physical context. -/
abbrev floor (x : z.Ore S) := z.cast.x.cues x.ctx
abbrev call (x : z.Ore S) : (z.floor x).Ω → S.Label := z.cast.x.messages x.ctx
abbrev hear (x : z.Ore S) (f : S.Hom T) (a : (z.floor x).Ω) : T.Label :=
  fun i => f (z.call x a i)

lemma call_injective (x : z.Ore S) : Function.Injective (z.call x) := by
  intro a b e
  have h := congrArg x.ctx.symbols e
  simp only [call,Cast.messages,Equiv.apply_symm_apply] at h
  exact funext fun i => (z.cast.x.packet _).inj (congrFun h i)

private lemma heard (x : z.Ore S) (j : x.l.I) (k : z.frame.C.Key)
    (e : x.l.slot j = k) (a : (z.floor x).Ω) (i) :
    _root_.cast (congrArg (fun k => (z.frame.C.shape k).Sig) e) (x.coords (z.call x a i) j) =
      (z.cast.x.packet (.key k)).signal
        (_root_.cast (congrArg z.theater.P.flow.Sym (congrArg (fun k => (z.cast.x.packet (.key k)).desk) e))
          ((z.floor x).sym j a)) i := by
  subst k
  have h := x.ctx.symbols.apply_symm_apply
    (fun j => (z.cast.x.packet (x.ctx.slot j)).signal (a j))
  exact congrFun (congrFun h j) i

/-- Reads a tuned demo directly in the physical context. -/
lemma tuner {x : z.Ore S} {k : z.U} {f : S.Hom z.Satchel}
    (m : Projects x (z.masked k) f) :
    ∃ (slot : (z.floor x).I) (g : z.theater.P.flow.Sym ((z.floor x).desk slot) → z.Satchel.Label)
      (h : Function.Injective g),
      z.theater.Tuned z.shard (z.item k) ⟨_,g,h⟩ ∧
      z.hear x f = fun a => g ((z.floor x).sym slot a) := by
  obtain ⟨j,e,r⟩ := m
  refine ⟨j (), ?_⟩
  have d : ((z.floor x).desk (j ())) = (z.sample k).desk :=
    congrArg (fun k => (z.cast.x.packet (.key k)).desk) (e ())
  have match_sig (a) : z.hear x f a = (z.sample k).signal
      (_root_.cast (congrArg z.theater.P.flow.Sym d) ((z.floor x).sym (j ()) a)) := by
    funext i
    exact (r _ ()).symm.trans (z.heard _ _ _ (e ()) a i)
  have tuned : z.theater.Tuned z.shard (z.item k) (z.sample k) := z.cast.quality.mask k
  generalize z.sample k = p at *
  cases p; cases d
  exact ⟨_,_,tuned,funext match_sig⟩

lemma Panel.projects_pocket {z : Production} {S} (p : z.Panel S) (k j) :
    Projects (p.lot k) (z.masked k) (p.pocket j) :=
  ⟨⟨fun _ => j, fun _ _ _ => rfl⟩,fun _ => rfl,fun _ _ => rfl⟩

end Production
end OAI.NumberTheory.EllipticRank.Casting

namespace OAI.NumberTheory.EllipticRank.FQ
open Gems

variable {g : Grid} {C : Catalog g} {a b c : Shape g}
variable (x : Bundle C a) (y : Bundle C b)

lemma Projects.refl : Projects x x LinearMap.id :=
  ⟨.refl _,fun _ => rfl,fun _ _ => rfl⟩

lemma Projects.fst : Projects (x.prod y) x (LinearMap.fst ..) :=
  ⟨.inl,fun _ => rfl,fun _ _ => rfl⟩

lemma Projects.snd : Projects (x.prod y) y (LinearMap.snd ..) :=
  ⟨.inr,fun _ => rfl,fun _ _ => rfl⟩

lemma Projects.trans {x : Bundle C a} {y : Bundle C b} {z : Bundle C c}
    {f : a.Hom b} {h : b.Hom c}
    (u : Projects x y f) (v : Projects y z h) : Projects x z (h.comp f) := by
  obtain ⟨i,e,r⟩ := u
  obtain ⟨j,d,s⟩ := v
  refine ⟨j.trans i, fun l => (e _).trans (d _),fun a l => ?_⟩
  have eq := s (f a) l
  rwa [←r,cast_cast] at eq

end OAI.NumberTheory.EllipticRank.FQ
