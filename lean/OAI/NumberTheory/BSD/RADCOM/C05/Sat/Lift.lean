module
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Thin
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Arrows

/-!
# Lifting through the modification

Given a hom between grids, get a hom between any chosen thin
modifications. This must be done coherently with all the charts
(essentially forced at each vertex). Isos lift to isos.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Sat

open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}

variable {d : Dial k} {s : Finset ℕ} {v : QRow ℕ} {n : ℕ}
    {F : Face} {A : HMat ℕ}
    {W V W' V' : Grid T C} {a b : Face → HMat ℕ → C.Arr}

theorem comm_u (h : W.Hom (dom k s) W' a) (r : (k.coord s).Ray v)
    (hf : (k.coord s).Node F) (ha : (k.coord s).Valid true A) (n : ℕ) :
    a F (fee v n + fee v n + A) ⊚ u W v n F A =
      u W' v n F A ⊚ a F (fee v n + A) := by
  rw [add_right_comm]
  exact h.d hf ((fee_valid r n).add ha) (step_q r n)

theorem comm_z (h : W.Hom (dom k s) W' a) (r : (k.coord s).Ray v)
    (hf : (k.coord s).Node F) (ha : (k.coord s).Valid true A) (n : ℕ) :
    a F (fee v n + fee v n + A) ⊚ z W v n F A =
      z W' v n F A ⊚ a F (fee v n + A) := by
  rw [add_right_comm]
  exact h.d hf ((fee_valid r n).add ha) (step_p r n)

namespace Thin

variable (t : Thin d s n W V) (t' : Thin d s n W' V')

theorem on_f (r : (k.coord s).Ray v) (hf : Here d s v F)
    (ha : (k.coord s).Valid true A) :
    t.f v F A :ₒ V.X F A ⟶ W.X F (fee v n + A) :=
  (t.hom_f r).on hf ha

theorem on_g (r : (k.coord s).Ray v) (hf : Here d s v F)
    (ha : (k.coord s).Valid true A) :
    t.g v F A :ₒ V.X F A ⟶ W.X F (fee v n + A) :=
  (t.hom_g r).on hf ha

/-- Family b lifts a (at vertices; if a is a morphism of grids then
we will see b must be as well). -/
structure Lifts (a b : Face → HMat ℕ → C.Arr) : Prop where
  on {F : Face} {A : HMat ℕ} : (k.coord s).Node F → (k.coord s).Valid true A →
    (b F A :ₒ V.X F A ⟶ V'.X F A)
  point {F : Face} {A : HMat ℕ} : (k.coord s).Point F → b F A = a F A
  comm_f {v : QRow ℕ} {F : Face} {A : HMat ℕ} :
    (k.coord s).Ray v → Here d s v F → (k.coord s).Valid true A →
    a F (fee v n + A) ⊚ t.f v F A = t'.f v F A ⊚ b F A
  comm_g {v : QRow ℕ} {F : Face} {A : HMat ℕ} :
    (k.coord s).Ray v → Here d s v F → (k.coord s).Valid true A →
    a F (fee v n + A) ⊚ t.g v F A = t'.g v F A ⊚ b F A

private theorem exists_lift_aux (h : W.Hom (dom k s) W' a)
    (F : Face) (A : HMat ℕ) :
    ∃ b, ((k.coord s).Node F → (k.coord s).Valid true A →
        (b :ₒ V.X F A ⟶ V'.X F A)) ∧
      ((k.coord s).Point F → b = a F A) ∧
      ∀ ⦃v⦄, (k.coord s).Ray v → Here d s v F → (k.coord s).Valid true A →
        a F (fee v n + A) ⊚ t.f v F A = t'.f v F A ⊚ b ∧
        a F (fee v n + A) ⊚ t.g v F A = t'.g v F A ⊚ b := by
  by_cases hp : (k.coord s).Point F
  · refine ⟨a F A, ?_, fun _ => rfl, ?_⟩
    · rw [t.point_X hp, t'.point_X hp]
      exact h.on
    intro v r _ ha
    rw [t.point_f hp, t'.point_f hp, t.point_g hp, t'.point_g hp, add_comm]
    exact ⟨h.d hp.node ha (step_p r n), h.d hp.node ha (step_q r n)⟩
  by_cases hfa : (k.coord s).Node F ∧ (k.coord s).Valid true A
  swap
  · exact ⟨a F A, fun hf ha => (hfa ⟨hf, ha⟩).elim, fun _ => rfl,
      fun _ _ hf ha => (hfa ⟨hf.node, ha⟩).elim⟩
  obtain ⟨hf, ha⟩ := hfa
  have hc := hf.cases.resolve_left hp
  have r := d.ray hc
  have m : Here d s (d.v s F) F := .inr ⟨hc, rfl⟩
  have tf := t.on_f r m ha
  have tg := t.on_g r m ha
  have tf' := t'.on_f r m ha
  have tg' := t'.on_g r m ha
  have ta := h.on hf ((fee_valid r n).add ha)
  obtain ⟨b, tb, ef, eg⟩ := (t.sq r m ha).lift_square (t'.sq r m ha)
    (by wt) (by wt) (comm_u h r hf ha n) (comm_z h r hf ha n)
  refine ⟨b, fun _ _ => by wt, fun hp' => (hp hp').elim, ?_⟩
  intro v _ m' _
  obtain ⟨_, rfl⟩ := m'.resolve_left hp
  exact ⟨ef, eg⟩

theorem exists_lift (h : W.Hom (dom k s) W' a) :
    ∃ b, t.Lifts t' a b := by
  choose b tb bp bc using t.exists_lift_aux t' h
  exact ⟨b, tb _ _, bp _ _, fun r m ha => (bc _ _ r m ha).1, fun r m ha => (bc _ _ r m ha).2⟩

open Arr

variable {t t'}

theorem Lifts.hom (hb : t.Lifts t' a b) (h : W.Hom (dom k s) W' a) :
    V.Hom (dom k s) V' b where
  on := hb.on
  comm {e} he := by
    rcases Shape.Node.cases he.srcF with hp | hc
    · rw [hb.point hp, hb.point (point_tgt he hp), t.point_arrow hp, t'.point_arrow hp]
      exact h.comm he
    have r := d.ray hc
    have ms : Here d s (d.v s e.srcF) e.srcF := .inr ⟨hc, rfl⟩
    have em := ms.active he
    have mt : Here d s (d.v s e.srcF) e.tgtF := em.tgtF
    have ha := he.tgtA ((k.coord s).dom_closed true)
    have tv := t'.typedV he
    have tb := hb.on he.tgtF ha
    have tf := t'.on_f r mt ha
    have chi : (first W _ n).Hom (dom k s) (first W' _ n)
        (fun F A => a F (fee _ n + A)) := h.shift (fee_valid r n).dom_shift
    apply (t'.sq r mt ha).cancel (by wt) (by wt)
    · rw [← comp_assoc, ← hb.comm_f r mt ha, comp_assoc, (t.hom_f r).comm em,
        ← comp_assoc, chi.comm he, comp_assoc, hb.comm_f r ms he.srcA, ← comp_assoc,
        ← (t'.hom_f r).comm em, comp_assoc]
    · rw [← comp_assoc, ← hb.comm_g r mt ha, comp_assoc, (t.hom_g r).comm em,
        ← comp_assoc, chi.comm he, comp_assoc, hb.comm_g r ms he.srcA, ← comp_assoc,
        ← (t'.hom_g r).comm em, comp_assoc]

theorem Lifts.iso (hb : t.Lifts t' a b) (h : W.Iso (dom k s) W' a) :
    V.Iso (dom k s) V' b where
  toHom := hb.hom h.toHom
  iso {F A} hf ha := by
    rcases Shape.Node.cases hf with hp | hc
    · rw [hb.point hp]; exact h.iso hf ha
    have r := d.ray hc
    have m : Here d s (d.v s F) F := .inr ⟨hc, rfl⟩
    have tf := t.on_f r m ha
    have tg := t.on_g r m ha
    have tf' := t'.on_f r m ha
    have tg' := t'.on_g r m ha
    have tb := hb.on hf ha
    have ha1 := (fee_valid r n).add ha
    have ha2 := ((fee_valid r n).add (fee_valid r n)).add ha
    have ta := h.on hf ha1
    exact (t.sq r m ha).iso_lift (t'.sq r m ha)
      (h.iso hf ha1) (h.iso hf ha1) (h.iso hf ha2)
      (by wt) (by wt) (by wt)
      (by rw [(u_on t.typedW r hf ha n).tgt, (u_on t'.typedW r hf ha n).tgt]
          exact h.on hf ha2)
      (hb.comm_f r m ha) (hb.comm_g r m ha)
      (comm_u h.toHom r hf ha n) (comm_z h.toHom r hf ha n)

theorem exists_iso (t : Thin d s n W V) (t' : Thin d s n W' V')
    (h : W.Iso (dom k s) W' a) :
    ∃ b, V.Iso (dom k s) V' b ∧
      ∀ ⦃F A⦄, (k.coord s).Point F → b F A = a F A := by
  obtain ⟨b, hb⟩ := t.exists_lift t' h.toHom
  exact ⟨b, hb.iso h, fun _ _ => hb.point⟩

variable [C.Linear KB]

def regular (h : W.Regular (dom k s)) (d : Dial k) (n : ℕ) :
    Thin d s n W W :=
  .self h.toLaws (fun _ _ _ => h.lex) d n

theorem exists_iso_of_regular (t : Thin d s n W V) (h : W.Regular (dom k s)) :
    ∃ b, W.Iso (dom k s) V b := by
  obtain ⟨b, hb, _⟩ := (regular h d n).exists_iso t (.refl t.typedW)
  exact ⟨b, hb⟩

end Thin
end OAI.NumberTheory.BSD.RADCOM.C05.Sat
