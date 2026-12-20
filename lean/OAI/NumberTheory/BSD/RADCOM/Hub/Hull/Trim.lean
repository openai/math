module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Signature
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Signature
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer

/-!
# Weak trims

Take all bundles as anchors and retain the closure of regular cuts
(the visible cuts). This forms a hull. Its comparison gives a trim,
apart from alias lifting (see the Alias theory).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Arr Log

variable {W V : Coh} [W.Core] [V.Core] {I : Type 1}

private def vis (A : V.Anchors I) (x : Expr I) :
    Set V.G.Cut := {u | V.Visible (A.bun x) u}

private theorem hull (A : V.Anchors I)
    (covers : ∀ a, V.Bundle a → ∃ x, A.bun x = a) :
    A.Hull (vis A) where
  le h := Visible.toHost h |>.le
  top x := (A.bundle x).visible_full
  bot x := (A.bundle x).visible_bot
  sup := Visible.sup
  inf := Visible.inf
  map f h := (A.integral f).visible_map h
  right {x} {u} h y := by
    change V.Visible _ _
    rw [A.bun_mul]
    exact Visible.mul h ((A.bundle y).visible_full)
  closed x := isClosed_visible V _
  dense x := by
    have e : vis A x = closure {u | V.Reg (A.bun x) u} := (V.closure_reg _).symm
    conv_lhs => rw [e]
    exact closure_mono (fun _ h ↦ ⟨Reg.visible h, h⟩)
  framed := by
    constructor
    · intro x u _ h
      obtain ⟨y,e⟩ := covers _ h.bundle_pre
      obtain ⟨g,d⟩ := Display.pre h
      rw [← e] at d
      refine ⟨y,g,?_,d⟩
      change V.Visible _ _
      rw [A.bun_plus]
      exact d.reg.visible
    · intro x u _ h
      obtain ⟨y,e⟩ := covers _ h.bundle_post
      obtain ⟨g,d⟩ := Display.post h
      rw [← e] at d
      refine ⟨y,g,?_,d⟩
      change V.Visible _ _
      rw [A.bun_plus]
      exact d.reg.visible
  opt x _ p t hp _ := by
    have o := (A.bundle x).good.closedLaw.PHi_opt hp t
    exact ⟨_, Reg.visible o.1, o⟩

private theorem weak {A : V.Anchors I} {B : W.Anchors I}
    (cover : ∀ a, V.Bundle a → ∃ x, A.bun x = a)
    (cov : B.Covers)
    {p : Comparison B A} (onto : p.Onto (vis A))
    {F : W.Strong V} (v : p.Via F.toMap) : F.WeakTrim where
  ess h := by
    obtain ⟨x,rfl⟩ := cover _ h
    exact ⟨B.bun x, _, B.bundle x, v.on x, v.isIso x⟩
  liftCut {Z X} z h := by
    obtain ⟨x,f,hf,i⟩ := cov z
    have a := V.integral_eta (F.bundle (B.bundle x)) (A.bundle x) (v.on x)
    have b := V.integral_eta (F.bundle (B.bundle x)) (F.bundle z) (F.c.arr_on hf)
    have m : _ ∈ vis A x := a.visible_map (b.visible_comap h)
    obtain ⟨Y,y,e⟩ := onto.surj m
    have := v.on x
    have := h.le
    have ey : F.g.cut Y = (V.η.arr (F.c.arr f)).comap X := by
      have le : F.g.cut Y ≤ (V.η.ob (F.c.ob (B.bun x))).full := by
        rw [F.eta_ob, ← F.g.cut_fullT]
        exact F.g.cut_mono y
      rwₒ [← (V.η.iso_arrT (v.isIso x)).mono.map_inj, v.cut y]
      exact e
    refine ⟨(W.η.arr f).map Y, by wt, ?_⟩
    rwₒ [F.g.cut_mapT, ey, ← F.eta_arr, (V.η.iso_arrT (F.c.iso_arrT i)).epi.map_comap]

public theorem provide_weakTrim [HullTheory] [ComparisonTheory] :
    WeakTrimTheory where
  trim V _ := by
    let A : V.Anchors {B // V.Bundle B} := ⟨Subtype.val, Subtype.property⟩
    have covers : ∀ a, V.Bundle a → ∃ x, A.bun x = a :=
      fun a h ↦ ⟨Expr.atom ⟨a,h⟩, rfl⟩
    obtain ⟨W,s,d,t,B,p,cov,onto,deep⟩ := HullTheory.hull (hull A covers)
    obtain ⟨F,⟨v⟩⟩ := ComparisonTheory.strong p cov deep
    exact ⟨W,s,d,t,F,weak covers cov onto v⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
