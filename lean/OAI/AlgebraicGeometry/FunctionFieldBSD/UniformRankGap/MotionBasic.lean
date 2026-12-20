module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Motion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.TiltPush

/-! # Basic laws of motion -/

public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Surf Scheme Scheme.TC

variable {k : Type} [Field k] {d q : ℕ} {B : Board k d q}
    {J : Type} [Fintype J] {G : Warp J q}
    {f : B.X ⟶ B.X} {A D : B.X.TC}

lemma Sync.balance (h : B.Sync f) (G : Warp J q) (g : J → B.X.Gerb) :
    B.balance G (fun j => f.gerbMap (g j)) = f.gerbMap (B.balance G g) := by
  simp only [Board.balance, map_prod, ← Hom.gerbMap_comp, h.swing]

lemma charge_residual {g : J → B.X.Gerb} {E : J → B.X.TC} (G : Warp J q)
    (h : ∀ j, (E j).Charge (g j)) :
    (B.residual G E).Charge (B.balance G g) :=
  charge_prod (fun j _ => (h j).pull _)

lemma Motion.pre (m : B.Motion G f A D) (h : B.Sync f) : A.Neutral := by
  obtain ⟨g,E,H,he,hh,rfl,_⟩ := m
  simpa only [Neutral,h.balance,inv_mul_cancel] using hh.mul (charge_residual G he)

lemma rank_residual (B : Board k d q) (G : Warp J q) (E : J → B.X.TC) :
    (B.residual G E).rank = ∏ j ∈ G.rest, (E j).rank := by
  simp [residual]

lemma Motion.id [EtIntegralBC.{1}] (m : B.Motion G (𝟙 _) A D) : A = D := by
  obtain ⟨g,E,H,_,_,rfl,rfl⟩ := m
  simp only [id_tcPush]

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]

lemma Motion.post (m : B.Motion G f A D) (hf : f.TCFinite) : D.Neutral := by
  obtain ⟨g,E,H,he,hh,_,rfl⟩ := m
  rw [← map_inv] at hh
  rw [mul_comm]
  exact (charge_residual G fun j => (he j).push hf).pair (hh.push hf)

lemma Motion.rank {r : ℕ} {T : B.Tilt r} (m : B.Motion G T.hom A D) :
    D.rank = (r^2)^Fintype.card J * A.rank := by
  obtain ⟨g,E,H,_,_,rfl,rfl⟩ := m
  simp only [map_mul, rank_residual, T.rank_tcPush, Finset.prod_mul_distrib,
    Finset.prod_const, ← G.card_rest_add_one, pow_succ (r^2) G.rest.card]
  ac_rfl

lemma neutral_bonus (hf : f.TCFinite) (G : Warp J q) :
    (B.bonus G f).Neutral :=
  (neutral_prod (fun _ _ => (neutral_one.push hf).pull _)).pull _

lemma motion_anchored (hf : f.TCFinite) (G : Warp J q) (ha : A.Neutral) :
    B.Motion G f A (B.anchored G f A) :=
  ⟨fun _ => 1,fun _ => 1,A,fun _ => by rw [map_one]; exact neutral_one,
    by simpa [balance] using ha,
    by simp [residual],hf.proj ..⟩

lemma Motion.terminal (m : B.Motion G f A D) (hf : f.TCFinite)
    {R : B.X.TC} (hr : R.Neutral) :
    B.Motion G f (A * f.tcMap R) (D * R) := by
  obtain ⟨g,E,H,he,hh,rfl,rfl⟩ := m
  exact ⟨g,E,H * f.tcMap R,he,hh.mul_neutral (hr.pull f),mul_right_comm ..,
    by rw [hf.proj, mul_right_comm]⟩

lemma Motion.tag {r : ℕ} {T : B.Tilt r} (m : B.Motion G T.hom A D) (t : ℤ) :
    B.Motion G T.hom (A * tag B.F.H (r*t)) (D * tag B.F.H t) := by
  rw [← tcMap_tag_pow T.line_H]
  exact m.terminal T.tcFinite (neutral_tag ..)

lemma Motion.split {t : B.X ⟶ B.X} (m : B.Motion G (f ≫ t) A D)
    (hf : f.TCFinite) (ht : t.TCFinite) (h : B.Sync t) :
    ∃ C, B.Motion G f A C ∧ B.Motion G t C D := by
  obtain ⟨g,E,H,he,hh,rfl,rfl⟩ := m
  simp_rw [Hom.gerbMap_comp] at he hh
  refine ⟨_, ⟨_,E,H,he,by rwa [h.balance],rfl,rfl⟩,
    ⟨g,_,_,fun j => (he j).push hf, ?_,rfl,?_⟩⟩
  · exact Charge.push (by rwa [map_inv]) hf
  · simp only [hf.comp ht]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
