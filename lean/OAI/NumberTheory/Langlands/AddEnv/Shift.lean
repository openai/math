module

public import OAI.NumberTheory.Langlands.AddEnv.Atlas.Cut
import OAI.NumberTheory.Langlands.AF.Resolves.Extend
import OAI.NumberTheory.Langlands.AF.Resolves.Lift
import OAI.NumberTheory.Langlands.AF.Resolves.Naturals
import OAI.NumberTheory.Langlands.AFExact

/-! # Lift shifts to the world -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

variable {I : Type} {n : I → ℝ} {G : Ac.{0}} [Abel G] [Measured G]
variable {P : ProtoAdd G} {W : World G} (S : Atlas P W) (A : Stamp n P)

/-- One framed shift acting through charts by the given stamp. -/
structure Shift (a : I →₀ ℝ) where
  F : AF W.C W.C
  exact : F.Exact
  frame : AI (F.seq W.η) W.η
  chart {X : W.C} {B : G} {e : IsoA (W.η X) B} {x} :
    S.Charts e x → S.Charts ((frame.app X).trans e) (A.t x a)

namespace Shift

/-! ## Existence by resolution -/

@[implicit_reducible]
private def inner (a : I →₀ ℝ) : AF P.B P.B where
  obj x := P.obj (A.t (P.sym x) a)
  map f := ⟨P.gen.map f, (A.intg_iff _).mpr (P.intg f)⟩
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

private lemma strict {X Y : G} {x : P.Sym X} {y : P.Sym Y} {f : Mor X Y}
    (h : P.Strict x y f) (a) : P.Strict (A.t x a) (A.t y a) f := by
  refine ⟨(A.intg_iff _).mpr h.intg, ?_⟩
  have k : rk (⊤ : Sb X) = rk f.range + rk f.ker := by
    rw [Sb.rk_eq, Length.sb_top, add_comm]
    exact ((len G).ker_add_rk f).symm
  rw [A.d, A.d, A.d, k, mul_add, EReal.coe_add, h.total, add_add_add_comm]

private lemma rel (a : I →₀ ℝ) : S.i.RelExact ((inner A a).seq S.i) where
  mono _ _ _ h := by
    have t := S.res.monic.mp h
    exact S.res.monic.mpr t
  rightExact := by
    intro _ _ _ f g h
    have t := S.res.ses.mp h
    have r : P.SES ((inner A a).map f) ((inner A a).map g) :=
      ⟨⟨t.sm.monic, strict A t.sm.strict a⟩, ⟨t.se.epic, strict A t.se.strict a⟩, t.exact⟩
    have u := S.res.ses.mpr r
    exact ⟨u.exact, u.epic⟩

lemma exists_shift (a : I →₀ ℝ) : Nonempty (Shift S A a) := by
  obtain ⟨F,h,⟨t⟩⟩ := S.res.resolves.lift_exact (rel S A a)
  let i : AI (S.i.seq (F.seq W.η)) (S.i.seq W.η) :=
    (t.post W.η).trans ((S.comp.pre (inner A a)).trans S.comp.symm)
  obtain ⟨b,eq⟩ := (S.res.resolves.naturals G).lift_iso
    (h.seq S.exact).rightExact S.exact.rightExact i
  refine ⟨⟨F,h,b,?_⟩⟩
  rintro X B e x ⟨u,c⟩
  refine ⟨(F.iso u).trans (t.app (P.obj x)), ?_⟩
  have square (z : P.B) : W.η.map (t.app z).hom ≫ₐ (S.genIso ((inner A a) z)).hom =
      (b.app (S.i z)).hom ≫ₐ (S.genIso z).hom := by
    rw [eq]
    simp [i, Atlas.genIso]
  change W.η.map (F.map u.hom ≫ₐ (t.app (P.obj x)).hom) ≫ₐ
    (S.genIso ((inner A a) (P.obj x))).hom = _
  rw [W.η.map_seq, Mor.seq_assoc, square]
  change (F.seq W.η).map u.hom ≫ₐ _ = _
  rw [b.natural_seq, c.comm]
  simp

def base : Shift S A 0 where
  F := .id _
  exact := by intro _ _ _ _ _ h; exact h
  frame := .refl _
  chart {X B e x} c := by
    rw [A.zero]
    simpa using c

variable {S A} {a b : I →₀ ℝ} (L : Shift S A a) (M : Shift S A b)

def seq : Shift S A (a + b) where
  F := L.F.seq M.F
  exact := L.exact.seq M.exact
  frame := (M.frame.pre L.F).trans L.frame
  chart {X B e x} c := by
    have t := M.chart (L.chart c)
    rw [A.add] at t
    change S.Charts (((M.frame.app _).trans (L.frame.app X)).trans e) _
    rw [IsoA.trans_assoc]
    exact t

lemma bundle {X : W.C} (h : W.Bundle X) : W.Bundle (L.F X) :=
  let ⟨_,c⟩ := S.charts h (.refl _)
  (L.chart c).bundle

lemma bundle_degree {X : W.C} (h : W.Bundle X) :
    W.degree (L.F X) = W.degree X + weight n a * len G (W.η X) := by
  obtain ⟨x,c⟩ := S.charts h (.refl _)
  rw [(L.chart c).degree, c.degree, ← EReal.coe_eq_coe_iff, EReal.coe_add,
    P.coe_deg, P.coe_deg, A.d, Sb.rk_eq, Length.sb_top]

lemma degree (X : W.C) :
    W.degree (L.F X) = W.degree X + weight n a * len G (W.η X) := by
  obtain ⟨y,p,h⟩ := S.res.resolves.cover X
  obtain ⟨x,f,k⟩ := S.res.resolves.present h
  have u := L.bundle_degree (S.bundle_i y)
  rw [S.add (L.exact k), S.add k, L.bundle_degree (S.bundle_i x),
    (len G).add (S.exact k), mul_add, add_add_add_comm (W.degree (S.i x)) (W.degree X)] at u
  exact add_left_cancel u

lemma separate (s t : AT L.F M.F)
    (h : ∀ X, W.η.map (s.app X) = W.η.map (t.app X)) : s = t :=
  S.res.resolves.ext_AT L.exact.rightExact _ _ fun x =>
    S.basic.faithful_into (M.bundle (S.bundle_i x)) (h _)

lemma natural {X Y : W.C} (f : Mor X Y) :
    W.η.map (L.F.map f) ≫ₐ (L.frame.app Y).hom =
    (L.frame.app X).hom ≫ₐ W.η.map f :=
  L.frame.natural f

lemma exists_rise (h : a ≤ b) :
    ∃ s : AT L.F M.F, ∀ X, W.η.map (s.app X) ≫ₐ (M.frame.app X).hom =
      (L.frame.app X).hom := by
  have (x : P.B) : ∃ f, W.η.map f ≫ₐ (M.frame.app (S.i x)).hom =
      (L.frame.app (S.i x)).hom := by
    obtain ⟨y,c⟩ := S.charts (S.bundle_i x) (.refl _)
    obtain ⟨f,k⟩ := (L.chart c).lift (M.chart c) (A.grows y h)
    exact ⟨f, by simpa using k.comm⟩
  choose f k using this
  let t : AT (S.i.seq L.F) (S.i.seq M.F) := ⟨f, by
    intro x y g
    change L.F.map (S.i.map g) ≫ₐ f y = f x ≫ₐ M.F.map (S.i.map g)
    apply S.basic.faithful_into (M.bundle (S.bundle_i _))
    apply (M.frame.app (S.i y)).hom_monic.cancel.mp
    rw [W.η.map_seq, W.η.map_seq, Mor.seq_assoc, k, L.natural, Mor.seq_assoc, M.natural,
      ← Mor.seq_assoc (W.η.map (f x)), k]⟩
  obtain ⟨s,hs⟩ := S.res.resolves.lift_AT L.exact.rightExact t
  refine ⟨s, (S.res.resolves.naturals G).eq (L.exact.seq S.exact).rightExact S.exact.rightExact
    ((s.post W.η).seq M.frame.hom) L.frame.hom ?_⟩
  intro x
  change W.η.map (s.app (S.i x)) ≫ₐ _ = _
  rw [hs]
  exact k x

def rise (h : a ≤ b) : AT L.F M.F := (L.exists_rise M h).choose

lemma frame_rise (h : a ≤ b) (X) :
    W.η.map ((L.rise M h).app X) ≫ₐ (M.frame.app X).hom = (L.frame.app X).hom :=
  (L.exists_rise M h).choose_spec X

lemma monic (h : a ≤ b) (X) (k : W.Bundle X) : ((L.rise M h).app X).Monic :=
  S.basic.monic (L.bundle k) ((show (W.η.map ((L.rise M h).app X) ≫ₐ
    (M.frame.app X).hom).Monic from by rw [frame_rise]; exact IsoA.hom_monic _).of_seq)

lemma back (h : a = b) (X) :
    (L.rise M h.le).app X ≫ₐ (M.rise L h.ge).app X = aid _ := by
  refine congrArg (fun t : AT L.F L.F => t.app X) (L.separate L
    ((L.rise M h.le).seq (M.rise L h.ge)) (.id _) (fun Y => ?_))
  change W.η.map (_ ≫ₐ _) = W.η.map (aid _)
  apply (L.frame.app Y).hom_monic.cancel.mp
  rw [W.η.map_seq, Mor.seq_assoc, frame_rise, frame_rise, W.η.map_aid, Mor.aid_seq]

def compare (h : a = b) : AI L.F M.F where
  app X := ⟨(L.rise M h.le).app X, (M.rise L h.ge).app X, L.back M h X, M.back L h.symm X⟩
  natural f := (L.rise M h.le).natural f

end Shift
end OAI.NumberTheory.Langlands.AddEnv
