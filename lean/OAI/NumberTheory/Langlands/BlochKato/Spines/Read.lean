module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Transfer
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Root
public import OAI.NumberTheory.Langlands.RankPP.Window.ExactOn.WindowExact
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Reading out tangents
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet
open ArithmeticIntersections Arith

variable {R : Arith} {W : Wires R} {M : Mega W} {v : M.S.Place}
    {s : Specialization v} {e : v.Eval}

/-- Length of any join that reads linearly near zero over e. -/
def Reads (s : Specialization v) (e : v.Eval) {T : Space} (c : Glint M.space T) : Prop :=
  ∀ {a} {ι : Type} (t : Finset ι) (x : ι → M.space.pred a) {d δ : ℝ}, 0 < δ →
  (∀ h, 0 ≤ h → h ≤ δ →
      e.len (t.sup fun i => s.sp (-h) 0 (M.hub.array a) (M.rep (x i))).obj = h * d) →
    T.len (t.sup fun i => c.sp (x i)) = d

section

variable [M.Quality] [s.Good] [EvalRank]

omit [EvalRank] in
private lemma hom_sup {S T : RawPP Mat} (f : S.Hom T) {ι : Type} (t : Finset ι)
    {a} (x : ι → S.pred a) :
    f (t.sup x) = t.sup (fun i => f (x i)) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert i t _ ih => rw [Finset.sup_insert, f.app_sup, ih, Finset.sup_insert]

lemma Fibre.exists_glint [RawSpace.HaveComplete] [Space.ULExists] [SatTheory] [PlugRect]
    (P : Fibre s e) :
    ∃ (T : Space) (c : Glint M.space T), Sat T ∧ Reads s e c := by
  obtain ⟨T,hT,⟨f⟩⟩ := P.root.grow P.split
  let Q := P.root.obs
  let c : Glint M.space T := {
    toSpMap := f.toHom.toSpMap.comp Q.toSpMap
    scale := 1
    nonneg := zero_le_one
    len := fun x => (f.len_app _).trans (Q.len x)
    one := rfl
    smul := fun g _ x =>
      (congrArg _ (P.root.obs_smul g x)).trans (f.app_smul ..)
  }
  refine ⟨T,c,hT,?_⟩
  intro a ι t x d δ hδ lin
  change T.len (t.sup (fun i => f (Q.sp (x i)))) = d
  rw [← hom_sup, f.len_app, ← P.root.len_forget, hom_sup]
  exact P.len_focuses t _ (fun i => M.rep (x i)) hδ lin

end

variable {T : Space} {c : Glint M.space T} (r : Reads s e c)
variable {a : Mat} {d δ : ℝ}
include r

lemma Reads.binary (x y : M.space.pred a) (hδ : 0 < δ)
    (lin : ∀ h, 0 ≤ h → h ≤ δ →
      e.len ((s.sp (-h) 0 (M.hub.array a) (M.rep x)) ⊔
        (s.sp (-h) 0 (M.hub.array a) (M.rep y))).obj = h * d) :
    T.len (c.sp x ⊔ c.sp y) = d := by
  simpa using r ({true,false} : Finset Bool) (fun b => if b then x else y) hδ (by simpa)

variable [M.Quality] [s.Good] [EvalRank]

lemma Reads.sup (x y : M.space.pred a) (hδ : 0 < δ)
    (ex : ∀ h, 0 ≤ h → h ≤ δ →
      s.sp (-h) 0 (M.hub.array a) (M.rep (x ⊔ y)) =
        (s.sp (-h) 0 (M.hub.array a) (M.rep x)) ⊔
        (s.sp (-h) 0 (M.hub.array a) (M.rep y))) :
    c.sp (x ⊔ y) = c.sp x ⊔ c.sp y := by
  by_contra hn
  have h := T.strict (lt_of_le_of_ne (c.le_sp_sup ..) (Ne.symm hn))
  apply h.ne
  rw [c.length]
  refine r.binary x y hδ fun h hh hh' => ?_
  erw [← ex h hh hh', e.len_sp, ← M.quality.len_rep]
  rw [show width (-h) 0 = h by simp [width,hh]]
  rfl

lemma Reads.embeds {U : Space} (f : U.NomEmb M.space)
    (ex : ∀ {a} (x y : U.pred a) h, 0 ≤ h →
      s.sp (-h) 0 (M.hub.array a) (M.rep (f x ⊔ f y)) =
        (s.sp (-h) 0 (M.hub.array a) (M.rep (f x))) ⊔
        (s.sp (-h) 0 (M.hub.array a) (M.rep (f y)))) :
    ∃ i : U.NomEmb T, ∀ {a} (x : U.pred a), c.sp (f x) = i x := by
  let w : M.space.Window := {dst := T, toObs := c.toObs}
  have hw : w.ExactOn f.toHom :=
    fun x y => (w.bonus_zero_iff_sup ..).mpr
      (r.sup _ _ zero_lt_one (fun _ hh _ => ex x y _ hh))
  exact ⟨{
    toHom := hw.hom
    len_app := fun x => (c.length _).trans (f.len_app x)
    app_smul := fun g _ x =>
      (congrArg c.sp (f.app_smul g x)).trans (c.smul g _)
  }, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.Spines
