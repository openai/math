module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Canopy.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Vista.Vista

/-!
# Galois on a net

A canopy P gives varieties of tuples (`flags`) with Galois transport on
Betti cohomology. On degree zero this is computed by turns. Consequently
there is a locally constant (per cochain) action on the net itself, whose degree pieces are
just degree zero of the tuple varieties at corresponding lengths (for
GalTag coefficients). We set this up allowing arbitrary coefficient rings:
the action just permutes path components, tested by `ZMod 2`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Spray

open Plate

namespace Canopy

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]
open Filter

variable (P)

lemma joined_turn {I : Type} [Finite I] (t : B.Turn)
    {x y : Arrayed P.map I} (h : Joined x y) : Joined (P.turn t x) (P.turn t y) := by
  let e := P.homeo I
  have h' : Joined (e.symm x) (e.symm y) := h.map e.symm.continuous
  have h'' : Joined (e (t.on _ (e.symm x))) (e (t.on _ (e.symm y))) :=
    (t.joined h').map e.continuous
  simpa only [e, homeo_turn, Homeomorph.apply_symm_apply] using h''

/-- Galois action on net cochains (untwisted). -/
def act (A : Type) [CommRing A] (g : GalAbs k) : (P.net A).Hom (P.net A) :=
  Net.transform (fun _ => {
    toFun f := f ∘ P.turn (B.turn g)⁻¹
    map_zero' := rfl
    map_add' _ _ := rfl
  }) (fun _ _ hf _ _ h => hf (P.joined_turn _ h)) (fun _ _ => rfl)

lemma val_act (g) (a : P.net A) (n x) :
    Net.val (P.act A g a) n x = Net.val a n (P.turn (B.turn g)⁻¹ x) := by
  rw [act, Net.val_transform]; rfl

private lemma via {g : GalAbs k} (a : P.net A) (n : ℕ) (x)
    (t : B.Turn)
    (h : B.act (P.flags (Fin (n+1))) (ZMod 2) g =
         B.act (P.flags (Fin (n+1))) (ZMod 2) t.res) :
    Net.val (P.act A g a) n x = Net.val a n (P.turn t⁻¹ x) := by
  rw [val_act]
  apply Net.steady a n (x := P.turn (B.turn g)⁻¹ x)
  obtain ⟨x, rfl⟩ := (P.homeo _).surjective x
  rw [← homeo_turn, ← homeo_turn]
  exact (Vista.joined_inv_on_of_act_eq (by rw [B.res_turn, h]) x).map
    (P.homeo _).continuous

lemma val_act_res (t : B.Turn) (a : P.net A) (n x) :
    Net.val (P.act A t.res a) n x = Net.val a n (P.turn t⁻¹ x) :=
  P.via a n x t rfl

lemma val_act_turn (t : B.Turn) (a : P.net A) (n x) :
    Net.val (P.act A t.res a) n (P.turn t x) = Net.val a n x := by
  rw [val_act_res, turn_inv_turn]

lemma lc_act (a : P.net A) : IsLocallyConstant (fun g => P.act A g a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  induction a using Net.induction with
  | add a b ha hb =>
    filter_upwards [ha, hb] with _ ha hb
    rw [map_add, map_add, ha, hb]
  | deg n a ha =>
    filter_upwards [(B.lc_act (P.flags (Fin (n+1))) (ZMod 2)).eventually_eq g] with g' h
    exact Net.ext_deg n ((P.act A g').graded ha) ((P.act A g).graded ha)
      (fun x => (P.via a n x (B.turn g) (by rw [h, B.res_turn])).trans (P.val_act ..).symm)

lemma act_linear (A : Type) [CommRing A] (g) : (P.act A g).Linear A :=
  fun _ _ => Net.ext (by simp [val_act])

lemma act_smul (g) (r : A) (a : P.net A) : P.act A g (r • a) = r • P.act A g a :=
  P.act_linear A g r a

lemma act_one (a : P.net A) : P.act A 1 a = a := by
  ext
  rw [← Vista.Turn.one_res (B := B), val_act_res, inv_one, turn_one]

lemma act_mul (g h) (a : P.net A) :
    P.act A (g * h) a = P.act A g (P.act A h a) := by
  obtain ⟨s, rfl⟩ := Vista.Turn.surjective_res (B := B) g
  obtain ⟨t, rfl⟩ := Vista.Turn.surjective_res (B := B) h
  ext
  rw [← Vista.Turn.mul_res, val_act_res, val_act_res, val_act_res, mul_inv_rev, turn_mul]

lemma act_bc (s : C.Step k) (P : Canopy s.src X) (g : GalAbs l) (a : P.net A) :
    (P.bc s).act A g a = P.act A (s.res g) a := by
  obtain ⟨t, rfl⟩ := Vista.Turn.surjective_res (B := C) g
  refine Net.ext fun n x => ?_
  rw [val_act_res]
  rw [← s.unturn_res]
  exact (P.val_act_res (s.unturn t) a n x).symm

lemma act_cup (g) (a b : P.net A) :
    P.act A g (P.cup A a b) = P.cup A (P.act A g a) (P.act A g b) := by
  ext
  simp only [val_act, cup, Net.val_cup_sum, turn_sub]

lemma act_coeff {A' : Type} [CommRing A'] (φ : A →+* A') (g) (a : P.net A) :
    P.act A' g (Net.coeff P.map φ a) = Net.coeff P.map φ (P.act A g a) := by
  ext
  simp only [val_act, Net.val_coeff]

variable {P}

lemma Lift.act_pull (u : P.Lift Q f) (g) (a : Q.net A) :
    P.act A g (u.pull A a) = u.pull A (Q.act A g a) := by
  ext
  simp only [val_act, pull, Net.val_pull, turn_map]

lemma Lift.Cartesian.act_trace {u : P.Lift Q f} (h : u.Cartesian)
    (hf : f.IsEtCover) (g) (a : P.net A) :
    Q.act A g (h.trace hf A a) = h.trace hf A (P.act A g a) := by
  obtain ⟨t, rfl⟩ := Vista.Turn.surjective_res (B := B) g
  ext n w
  rw [val_act_res]
  simpa using h.turn_trace hf t⁻¹ 1 n (a := P.act A t.res a) (b := a)
    (fun _ => by rw [one_mul, val_act_res]) w

lemma act_trace (Q : Canopy B X') (hf : f.IsEtCover) (g) (a : (Q.base f).net A) :
    Q.act A g (Q.trace hf A a) = Q.trace hf A ((Q.base f).act A g a) :=
  (Q.cartesian_up f).act_trace hf g a

variable {τ : GalAbs k →* A} {a : P.net A}

lemma respects_iff : P.Respects τ a ↔ ∀ g, τ g • P.act A g a = a := by
  constructor
  · intro h g
    obtain ⟨t, rfl⟩ := Vista.Turn.surjective_res (B := B) g
    ext n x
    rw [Net.val_smul, smul_eq_mul, val_act_res, ← h, turn_turn_inv]
  · intro h t n x
    have v := congrArg (Net.val · n (P.turn t x)) (h t.res)
    rwa [Net.val_smul, val_act_turn, smul_eq_mul, eq_comm] at v

lemma Respects.fixed (ha : P.Respects τ a) (g) :
    τ g • P.act A g a = a :=
  respects_iff.mp ha g

variable [GalTag A] (P)

open Sing

/-- Compatibility with Galois on H⁰ of the tuple variety. -/
lemma flags_act (n : ℕ) (a : P.net A)
    (z : (P.flags (Fin (n+1))).B B.emb A)
    (hz : ∀ x : B.pt (P.flags (Fin (n+1))), bAtPt x z = Net.val a n (P.homeo _ x))
    (g) (x : B.pt (P.flags (Fin (n+1)))) :
    bAtPt x (B.act _ A g z) = Net.val (P.act A g a) n (P.homeo _ x) := by
  obtain ⟨t, rfl⟩ := Vista.Turn.surjective_res (B := B) g
  rewrite [Vista.bAtPt_act_turn_inv t x z, hz, val_act_res, homeo_turn]
  rfl

end Canopy
end BSD.P6.Spray

namespace BSD.Plate

variable {R k : Type} [CommRing R] [Field k]

lemma Dia.connect_galAt [IsAlgClosed k] (r : R →+* k) (σ τ : k →+* ℂ)
    {a b} (ha : σ.comp r = a) (hb : τ.comp r = b)
    (A : Type) [CommRing A] [Finite A] :
    Theory.Connect ((Sing A).pre (QP.ptFunctor a)) ((Sing A).pre (QP.ptFunctor b))
      (fun D => D.galAt A r σ τ ha hb) := by
  subst a b; exact Dia.connect_gal r σ τ A

lemma Vista.connect_ga (B : Vista k) (A : Type) [CommRing A] [Finite A] (g : GalAbs k) :
    Theory.Connect ((Sing A).pre (QP.ptFunctor B.emb)) ((Sing A).pre (QP.ptFunctor B.emb))
      (fun D => B.ga D A g) :=
  Dia.connect_galAt ..

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
