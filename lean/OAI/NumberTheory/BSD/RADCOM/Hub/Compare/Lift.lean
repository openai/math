module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.GenericSpec
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Transport
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Anchors
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.PressureIso

/-!
# Lifting comparisons

Given a generic solution, apply the transport theorem.
-/
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Comparison
open Sheet OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {W V : Coh} [W.Strict] [V.Strict]
    {A : W.Anchors I} {B : V.Anchors I}

public theorem GenericVia.lift [Envelope.Transports]
    {P : Comparison A B}
    {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
    (v : P.GenericVia g)
    (cover : A.Covers)
    (rk : ∀ X, (g.ob X).rk = X.rk) :
    ∃ F : W.Map V, Nonempty (P.Via F) := by
  let R (X Y) := ∃ x, X = A.bun x ∧ V.Isom Y (B.bun x) (v.iso x)
  have lift (x) : ∃ Y, V.Isom Y (B.bun x) (v.iso x) := by
    have h := (V.transport_isom (B.bundle x) (f := (v.iso x).inv)
      (by rw [Arr.src_inv]; exact (v.on x).tgt) (v.isIso x).inv).inv
    rw [(v.isIso x).inv_inv] at h
    exact ⟨_, h⟩
  have log : Envelope.Logbook W V g R := by
    constructor
    · rintro _ _ ⟨x,rfl,_⟩; exact A.bundle x
    · rintro _ _ ⟨_,_,h⟩; exact h.left
    · rintro _ _ ⟨x,rfl,h⟩; exact h.on.src.symm.trans (v.on x).src
    · refine ⟨1,rfl,?_⟩
      have h := V.isom_id V.bundle_one
      rwₒ [V.η.ob_one, Ob.id_one] at h
      rw [v.one]
      exact h
    · rintro _ _ _ _ ⟨x,rfl,h⟩ ⟨y,rfl,k⟩
      exact ⟨x*y,(A.bun_mul x y).symm,by rw [B.bun_mul,v.mul]; exact h.mul k⟩
    · rintro _ _ _ _ ⟨x,rfl,h⟩ ⟨y,rfl,k⟩
      exact ⟨x⊞y,(A.bun_plus x y).symm,by rw [B.bun_plus,v.plus]; exact h.plus k⟩
    · intro X hX
      obtain ⟨x,f,on,i⟩ := cover hX
      obtain ⟨Y,h⟩ := lift x
      exact ⟨_,_,⟨x,rfl,h⟩, f.inv, by wt, i.inv⟩
  refine (Envelope.Transports.extend log rk ?_).elim ?_
  · rintro X Y U ⟨x,rfl,h⟩ hu
    have le : g.cut U ≤ (v.iso x).src.full := by
      rw [(v.on x).src]
      exact g.cut_le_full (by wt) hu.le
    have e : g.cut U = (v.iso x).inv.map (P.cut x U) := by
      rw [← v.cut hu.le, ← Arr.map_comp, (v.isIso x).inv_comp, Ob.map_id,
        inf_eq_left.mpr le]
    rw [e]
    exact ⟨h.inv.reg_map (P.reg hu), (h.inv.deg_map (P.reg hu)).trans (P.deg hu)⟩
  · rintro F ⟨over,logF⟩
    have h (x) : V.Isom (F.c.ob (A.bun x)) (B.bun x) (v.iso x) := by
      obtain ⟨Y,hY⟩ := lift x
      rw [logF (show R (A.bun x) Y from ⟨x,rfl,hY⟩)]
      exact hY
    refine ⟨F, ⟨{
      iso x := V.lift (F.c.ob (A.bun x)) (B.bun x) (v.iso x)
      on x := V.lift_on ..
      isIso x := (h x).iso_lift
      one := ?_
      plus := ?_
      mul := ?_
      cut := ?_
    }⟩⟩
    · rw [v.one, A.bun_one, B.bun_one, F.c.ob_one]
      have k := V.lift_id V.bundle_one
      rw [V.η.ob_one, Ob.id_one, Ob.id_one] at k
      exact k
    · intro x y
      rwₒ [v.plus, A.bun_plus, B.bun_plus, F.c.ob_plus]
      exact (h x).lift_plus (h y).toIntegral
    · intro x y
      rwₒ [v.mul, A.bun_mul, B.bun_mul, F.c.ob_mul]
      exact (h x).lift_mul (h y).toIntegral
    · intro x U hu
      rw [(h x).eta_lift, over.cut, v.cut hu]

theorem Via.uniform {P : Comparison A B} {F : W.Map V}
    (v : P.Via F) (cover : A.Covers) (deep : P.Deep)
    {X} (hX : W.Bundle X) : F.Uniform X := by
  obtain ⟨x,f,hf,i⟩ := cover hX
  apply F.uniform_of_iso hX (show f.inv :ₒ X ⟶ A.bun x by wt) i.inv
  intro n p t hp le
  have eq :
      (p.map F.g.cut).map (V.η.arr (v.iso x)).map = p.map (P.cut x) :=
    Pens.ext rfl (funext fun j => v.cut (le j))
  rw [← (F.bundle (A.bundle x)).P_iso (v.on x) (v.isIso x), eq, deep x _ _ hp le]

public theorem theory [GenericViaTheory] [Envelope.Transports] :
    ComparisonTheory where
  extend P cover := by
    obtain ⟨g,t,p,s,l,rk,⟨v⟩⟩ := GenericViaTheory.generic P cover
    exact v.lift cover rk
  strong P cover deep := by
    obtain ⟨g,t,p,s,l,rk,⟨v⟩⟩ := GenericViaTheory.generic P cover
    obtain ⟨F,⟨w⟩⟩ := v.lift cover rk
    exact ⟨⟨F, fun h => w.uniform cover deep h⟩, ⟨w⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Comparison
