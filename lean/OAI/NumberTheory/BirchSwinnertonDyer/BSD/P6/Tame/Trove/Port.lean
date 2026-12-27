module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Inlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TroveWick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CabinSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTwist

/-!
# Port: the deck projector for a pair of units

If the units are already centered (product over the marking is
one), then the slanted K cup reduces to the symbol.
This also lets us read the prescribed integral edge of that
symbol on the slant cone. Compare the signed calculation on
the same cone for higher t.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove
open CategoryTheory Common Plate Esis Spray Garden Sing PathMark Waterline
open scoped Analytic
open Comb (G)

variable {X : QP ℚ} {D : ℕ} {p : Nat.Primes}

abbrev hereval (a : X ⟶ G) (x : X.pt here) :=
  gmVal here (a.pt here x)


lemma key_product {ι : Type*} (s : Finset ι) (a : ι → (X ⟶ G)) :
    ∃ c : X ⟶ G, (∀ x, hereval c x = ∏ i ∈ s, hereval (a i) x) ∧
      key c = ∑ i ∈ s, key (a i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    exact ⟨X.toTrivial ≫ QP.gmOne ℚ, fun _ => rfl,key_one _ (fun _ => rfl)⟩
  | @insert i s hi ih =>
    obtain ⟨b,e,k⟩ := ih
    simp only [Finset.prod_insert hi,Finset.sum_insert hi,← e,← k]
    exact ⟨ProdCat.fork (a i) b ≫ QP.gmMul ℚ,fun _ => rfl,key_mul _ _ _ (fun _ => rfl)⟩

section
variable {S : Scene (X.pt here)} {b : Book D 0 S} (d : Book.Deck X b)
variable [NeZero D]

def Center (a : X ⟶ G) : Prop :=
  ∀ x, ∏ g, hereval a ((d.deck g).pt here x) = 1

variable {d} {a : X ⟶ G}

lemma Center.projected (h : Center d a) :
    ∑ i, d.lantern.weight i • VB.K.pull (d.lantern.spot i) (key a) =
      d.lantern.mass • key a := by
  obtain ⟨v,e,k⟩ := key_product Finset.univ (fun g => d.deck g ≫ a)
  simp [Book.Deck.lantern,Fintype.sum_option,pull_key,← k, key_one v (fun x => (e x).trans (h x))]

end

variable [Tall D]

private def note (l : Lantern (vine D 0)) (a : LiftK D 0) : LiftK D 0 :=
  ∑ i, l.weight i • VB.K.pull (l.spot i) a

private lemma cup_eq (l : Lantern (vine D 0)) (a b : LiftK D 0) :
    Waterline.cup l a b = ((l.mass : ℚ)^2)⁻¹ • VB.K.mul (by decide) (note l a) (note l b) := by
  rw [Waterline.cup,Fintype.sum_prod_type,note,map_sum,LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [note,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cross,Lantern.amount,Lantern.fork,map_smul,VB.K.pull_mul,
    VB.K.pull_pull,VB.K.pull_pull, ProdCat.fork_fst,ProdCat.fork_snd,
    smul_comm _ ((l.mass : ℚ)^2)⁻¹,mul_smul,
    map_zsmul (VB.K.mul _)]
  rw [← map_zsmul]
  rfl


variable {d : Book.Deck (vine D 0) (book D 0 here)} {a b : vine D 0 ⟶ G}

private lemma Center.scaled_note (h : Center d a) (q : ℚ) :
    note d.lantern (q • key a) = ((d.lantern.mass:ℚ)*q) • key a := by
  rw [mul_comm,mul_smul, Nat.cast_smul_eq_nsmul,← h.projected, Finset.smul_sum,note]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact smul_comm ..

theorem centered_cup (ha : Center d a) (hb : Center d b) (q r : ℚ) :
    Waterline.cup d.lantern (q • key a) (r • key b) =
      (q*r) • symbol a b := by
  rw [cup_eq,ha.scaled_note,hb.scaled_note,map_smul (VB.K.mul _),LinearMap.smul_apply,map_smul,
    ← mul_smul,← mul_smul]
  have n : (d.lantern.mass:ℚ) ≠ 0 := by exact_mod_cast d.lantern.pos.ne'
  rw [show ((d.lantern.mass:ℚ)^2)⁻¹ * (d.lantern.mass*q) * (d.lantern.mass*r) = q*r by
    field_simp]
  rfl

lemma centered_cup' (ha : Center d a) (hb : Center d b) :
    Waterline.cup d.lantern (key a) (key b) = symbol a b := by
  simpa using centered_cup ha hb 1 1

private lemma deg_unit (a : vine D 0 ⟶ G) :
    ((vine D 0).B here ℚ).Deg 1 (antiwind a ℚ) :=
  ((a.B here ℚ).deg₀ (QP.gmMark here).deg_winding).neg

private lemma val (l : Lantern (vine D 0)) (a b : vine D 0 ⟶ G) :
    value (cross l (key a) (key b)) = l.spark (antiwind a ℚ) (antiwind b ℚ) :=
  (value_cross ..).trans (congrArg₂ l.spark (value_key _) (value_key _))

private lemma pinned (l : Lantern (vine D 0)) (a b : vine D 0 ⟶ G) :
    (Cord.unit meshQ).HomQ (Hull _ 2) (LinearMap.toSpanSingleton ℚ _
      (l.spark (antiwind a ℚ) (antiwind b ℚ))) := by
  have e : (part 2 (cross l (key a) (key b))).eval = l.spark (antiwind a ℚ) (antiwind b ℚ) := by
    rw [eval_part,val]
    exact (l.deg_spark (deg_unit a) (deg_unit b)).eq
  rw [← e]
  exact (pure_part ..).eval_fixed.hom

private lemma pulled (ha : Center d a) (hb : Center d b) (hd : d.lantern.Dark) :
    rail 2 (symbol a b) = (pinned d.lantern a b).pull (hd.slantSeq 2).cls := by
  have hz : d.lantern.slant.BQ = 0 := by ext; exact hd _
  have h := Waterline.slant (w := 2) (d := 2) _ hz _ _ d.lantern.slant_eq_sum _ _
    (d.lantern.deg_spark (m := 1) (n := 1) (deg_unit a) (deg_unit b)) (pinned d.lantern a b) (Cord.hom_id _) (val ..)
  rw [out_eq,Cord.Hom.push_id,Cord.Hom.push_id] at h
  rw [← centered_cup' ha hb]
  exact h


theorem centered_lit {E : EC ℚ} {f : vine D 0 ⟶ E.qp}
    (hf : Feed 0 f) (ha : Center d a) (hb : Center d b) (hd : d.lantern.Dark) {z}
    (hz : Flits p a b z) :
    d.lantern.Lit hf p (antiwind a ℚ) (antiwind b ℚ) (fun g => rat (p:=p) (X:=E.qp) (hf.pour _ (z g))) := by
  obtain ⟨v,hv,e⟩ := hz.linked (vine_low ..)
  rw [pulled ha hb hd] at hv
  let D := d.lantern.slant.cone
  obtain ⟨u,hu,g⟩ := (hd.slantSeq 2).lift_realizes _ (D.cordQ_honest.twist _) hv
  refine ⟨(D.pt here).inflate _ u,?_,fun σ => ⟨rat (z σ),?_,hf.pour_bCoeff _ (z σ)⟩⟩
  · refine (Dia.inflate_B _ (d.lantern.slant.ι.pt here) u).symm.trans ?_
    erw [hu,Dia.inflate_emb,LinearMap.toSpanSingleton_apply,one_smul]; rfl
  · refine Eq.trans ?_ (congrArg _ (e σ))
    have i := congrArg ((D.pt here).inflate ℚ_[p]) (g σ)
    rw [map_sub,inflate_gal] at i
    exact i.trans (Dia.inflate_B _ (d.lantern.slant.π.pt here) (v σ))

lemma vine_flits (p : Nat.Primes) (a b : vine D 0 ⟶ G) :
    ∃ z, Flits p a b z :=
  exists_flits p (fun _ _ => (book D 0 here).betti_zero_finite (by decide)) _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove
