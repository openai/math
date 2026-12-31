module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Typed.Stash

/-!
# Local actions on stash
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Typed
open Filter
open scoped Classical

variable {O I K : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
namespace Stash

variable {S : s → Site O} {D : Panel K S} (R : Stash D)
variable {X Y : Fmt S} {i : s} {a : (S i).R}

lemma slide (h : X.Holds i a) (e : X ≤ Y) (x) :
    R.ink (D.map (.slot h) x) =
    R.ink (D.map (.slot (h.mono e)) (D.map (.incl e) x)) := by
  have eq : (Mor.slot (h.mono e)).comp (.incl e) = (Mor.incl e).comp (.slot h) := by
    ext j
    by_cases hj : j = i
    · subst j; simp [h.1,h.2]
    · simp [hj,(e j).1]
  rw [← D.map_comp, eq, D.map_comp,R.bump]

lemma move_exists (i a) (v : R.V) :
    ∃ w, ∀ X (h : X.Holds i a) (x : D.T X), R.ink x = v → w = R.ink (D.map (.slot h) x) := by
  obtain ⟨X,h,x,rfl⟩ := ((Fmt.eventually_holds i a).and (R.late v)).exists
  refine ⟨R.ink (D.map (.slot h) x), ?_⟩
  intro Y g y he
  obtain ⟨Z,e,f⟩ := exists_ge_ge X Y
  have eq : D.map (.incl f) y = D.map (.incl e) x := R.inj (by rw [R.bump,R.bump,he])
  rw [R.slide h e, R.slide g f, eq]

def move (i) (a : (S i).R) (v : R.V) : R.V := (R.move_exists i a v).choose

lemma move_ink (h : X.Holds i a) (x) :
    R.move i a (R.ink x) = R.ink (D.map (.slot h) x) :=
  (R.move_exists i a _).choose_spec X h x rfl

def endo (i) (a : (S i).R) : Module.End K R.V where
  toFun := R.move i a
  map_add' u v := by
    obtain ⟨X,h,⟨x,rfl⟩,y,rfl⟩ :=
      ((Fmt.eventually_holds i a).and ((R.late u).and (R.late v))).exists
    rw [← map_add, R.move_ink h,R.move_ink h,R.move_ink h,map_add,map_add]
  map_smul' c v := by
    obtain ⟨X,h,x,rfl⟩ := ((Fmt.eventually_holds i a).and (R.late v)).exists
    rw [← map_smul, R.move_ink h,R.move_ink h,map_smul,map_smul]; rfl

lemma endo_ink (h : X.Holds i a) (x) :
    R.endo i a (R.ink x) = R.ink (D.map (.slot h) x) :=
  R.move_ink h x

def act (i) : (S i).R →ₛₗ[algebraMap O K] Module.End K R.V where
  toFun := R.endo i
  map_add' a b := by
    ext v
    obtain ⟨X,ha,hb,x,rfl⟩ := ((Fmt.eventually_holds i a).and
      ((Fmt.eventually_holds i b).and (R.late v))).exists
    have h : X.Holds i (a+b) :=
      ⟨by rw [mul_add,ha.1,hb.1], by rw [add_mul,ha.2,hb.2]⟩
    rw [LinearMap.add_apply,R.endo_ink h,R.endo_ink ha,R.endo_ink hb,
      D.map_add i (.slot ha) (.slot hb) _ (by intro j ne; simp [ne]) (by simp), map_add]
  map_smul' c a := by
    ext v
    obtain ⟨X,ha,h,x,rfl⟩ := ((Fmt.eventually_holds i a).and
      ((Fmt.eventually_holds i (c • a)).and (R.late v))).exists
    rw [LinearMap.smul_apply,R.endo_ink h,R.endo_ink ha,
      D.map_smul i (.slot ha) _ c (by intro j ne; simp [ne]) (by simp), map_smul]

lemma act_ink (h : X.Holds i a) (x) :
    R.act i a (R.ink x) = R.ink (D.map (.slot h) x) :=
  R.move_ink h x

def base : Base O K s where
  S := S
  V := R.V
  act := R.act
  law i a b := by
    ext v
    obtain ⟨X,ha,hb,x,rfl⟩ := ((Fmt.eventually_holds i a).and
      ((Fmt.eventually_holds i b).and (R.late v))).exists
    have e : (Mor.slot ha).comp (.slot hb) = .slot (ha.mul hb) := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    rw [Module.End.mul_apply, R.act_ink (ha.mul hb), R.act_ink hb,R.act_ink ha,
      ← D.map_comp, e]
  commute {i j} ij a b := by
    unfold Commute SemiconjBy
    ext v
    obtain ⟨X,ha,hb,x,rfl⟩ := ((Fmt.eventually_holds i a).and
      ((Fmt.eventually_holds j b).and (R.late v))).exists
    have e : (Mor.slot ha).comp (.slot hb) = (Mor.slot hb).comp (.slot ha) := by
      ext t
      by_cases hi : t = i
      · subst t; simp [ij,ha.1,ha.2]
      by_cases hj : t = j
      · subst t; simp [ij.symm,hb.1,hb.2]
      simp [hi,hj]
    rw [Module.End.mul_apply,Module.End.mul_apply,R.act_ink hb,R.act_ink ha,
      R.act_ink ha,R.act_ink hb,← D.map_comp,← D.map_comp,e]
  u := R.ink D.u
  t := R.tensor

end Stash

end Typed
end OAI.NumberTheory.Langlands.BlochKato.Price
