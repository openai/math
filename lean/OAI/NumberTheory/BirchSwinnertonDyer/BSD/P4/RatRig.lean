module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsTwin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpsPatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Faithful

/-!
# Rational sandwich for lifts

Suppose we want to lift a sensed h, and h followed by some
lifted f has a lift g. On representatives.

Use two rational left inverses of f, pointwise coprime
denominators. Take a Bézout combination of the two candidates
(g followed by the left inverse) multiplied by denominators.
This realizes h on sensors, so following it by f gives g by one
prime detection. Thus it equals both candidates. It's good:
both expressions are rational VP, we have integrality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Log P2

variable {α I : Type} {R : Realization} [R.World] {b : Budget α}
variable {B : α → AxBlock ℝ I}
variable {x y z : House R b B} {X Y Z : Obj (House R b B)}
variable {S T : α → Set Nat.Primes}

local notation "ℱ" => House.rat R b B

namespace RawSandwich

variable {A D E : Raw R.A} {f : D ⟶ E}

local notation "F" => R.extend
abbrev q (R : Realization) (p : Nat.Primes) (n : ℕ) := Raw.baseChange (R.reduce (p.val ^ n))

omit [R.World]

private lemma detect {g g' : A ⟶ E} (h : ∀ p n, (q R p n).map g = (q R p n).map g') :
    g = g' :=
  Proj.Hom.ext_matrix (Matrix.ext fun i j => R.reduce_jointly ⟨2,Nat.prime_two⟩
    fun n => by exact congrArg (·.matrix i j) (h ⟨2,Nat.prime_two⟩ n))

variable (g : A ⟶ E) (h : ∀ p n, (q R p n).obj A ⟶ (q R p n).obj D)
variable (eqn : ∀ p n, h p n ≫ (q R p n).map f = (q R p n).map g)

open Preadditive

include eqn

private lemma scaled {j : (F).obj E ⟶ (F).obj D}
    (hj : (F).map f ≫ j = 𝟙 _) {d : ℕ} {m : E ⟶ D} (e : (F).map m = d • j)
    (p : Nat.Primes) (n : ℕ) :
    (q R p n).map (g ≫ m) = d • h p n := by
  have := Raw.faithful_baseChange _ R.W.aAQ_injective
  have k : f ≫ m = d • 𝟙 _ :=
    (F).map_injective (by rw [Functor.map_comp, e, comp_nsmul, hj, Functor.map_nsmul,
      CategoryTheory.Functor.map_id])
  rw [Functor.map_comp, ← eqn, Category.assoc, ← Functor.map_comp, k,
    Functor.map_nsmul, comp_nsmul, CategoryTheory.Functor.map_id, Category.comp_id]

private lemma lift_pair {S T : Set Nat.Primes} {j k : (F).obj E ⟶ (F).obj D}
    (hj : (F).map f ≫ j = 𝟙 _) (hk : (F).map f ≫ k = 𝟙 _)
    (sj : R.Den S j) (tk : R.Den T k) (st : Disjoint S T) :
    ∃ r, (F).map r = (F).map g ≫ j ∧ ∀ p n, (q R p n).map r = h p n := by
  obtain ⟨a,ha,m,em⟩ := sj
  obtain ⟨c,hc,v,ev⟩ := tk
  have cop : a.Coprime c := Nat.coprime_of_dvd' fun p hp pa pc =>
    (Set.disjoint_left.mp st (ha.2 ⟨p,hp⟩ pa) (hc.2 ⟨p,hp⟩ pc)).elim
  obtain ⟨u,w,bz⟩ := cop.isCoprime
  let r := u • (g ≫ m) + w • (g ≫ v)
  have hr (p n) : (q R p n).map r = h p n := by
    have h' := congrArg (· • h p n) bz
    rw [add_zsmul, mul_smul, mul_smul] at h'
    simpa [r, scaled g h eqn hj em, scaled g h eqn hk ev] using h'
  have eq : r ≫ f = g := detect fun p n => by rw [Functor.map_comp, hr, eqn]
  exact ⟨r, by rw [← eq, Functor.map_comp, Category.assoc, hj, Category.comp_id], hr⟩

end RawSandwich

open RawSandwich

private lemma patch_vp {f : y ⟶ z} (sj : SVP S f) (tk : SVP T f)
    (st : ∀ i, Disjoint (S i) (T i))
    (g : x ⟶ z) (h : ∀ s : Sonde R b B, s.change.obj x ⟶ s.change.obj y)
    (eqn : ∀ s, h s ≫ s.change.map f = s.change.map g) :
    ∃ a, ∀ s : Sonde R b B, s.change.map a = h s := by
  obtain ⟨j,ej,sj⟩ := sj
  obtain ⟨k,ek,tk⟩ := tk
  let v := (ℱ).map g ≫ j
  have aux (i) : ∃ r : x.raw i ⟶ y.raw i, R.extend.map r = v.raw i ∧
      ∀ p n, (q R p n).map r = (h (.mk i p n)).raw :=
    lift_pair (f := f.raw i) (g.raw i) _
      (fun p n => congrArg (·.raw) (eqn (.mk i p n)))
      (congrArg (·.raw i) ej) (congrArg (·.raw i) ek) (sj i) (tk i) (st i)
  choose r er hr using aux
  refine ⟨⟨r, ?_, ?_⟩, fun s => ?_⟩
  · intro i
    have over := v.over i
    erw [← er] at over
    exact over
  · intro p q hp hq
    exact R.W.plotAQ_good_aAQ_iff.mp <| Sep.good_after _ _ v er hp hq
  · exact (RawOver.forget _).map_injective (hr s.i s.p s.n)

private lemma patch_obj (hx : (reps _).essImage X)
    (hy : (reps _).essImage Y) (hz : (reps _).essImage Z)
    {f : Y ⟶ Z} (hf : TwinLeft f)
    (g : X ⟶ Z)
    (h : ∀ s : Sonde R b B, (Obj.change s.change).obj X ⟶ (Obj.change s.change).obj Y)
    (eqn : ∀ s, h s ≫ (Obj.change s.change).map f = (Obj.change s.change).map g) :
    ∃ a, ∀ s : Sonde R b B, (Obj.change s.change).map a = h s := by
  obtain ⟨_,⟨x⟩⟩ := RepBy.exists_repBy hx
  obtain ⟨_,⟨y⟩⟩ := RepBy.exists_repBy hy
  obtain ⟨_,⟨z⟩⟩ := RepBy.exists_repBy hz
  obtain ⟨_,_,sj,tk,st⟩ := hf
  obtain ⟨a,ha⟩ := patch_vp (sj y z) (tk y z) st (x.send z g)
    (fun s => (x.change _).send (y.change _) (h s))
    (fun s => by rw [← RepBy.change_send, ← RepBy.change_send, ← RepBy.send_comp, eqn])
  exact ⟨x.back y a, fun s => by rw [← RepBy.change_back, ha, RepBy.back_send]⟩

lemma Rig.Lift.rational_sandwich {X Y Z : Seen R b B}
    {x : Rig (saw R b B) X} {y : Rig (saw R b B) Y} {z : Rig (saw R b B) Z}
    (hx : x.Represented) (hy : y.Represented) (hz : z.Represented)
    (f : y.rep ⟶ z.rep) (hf : TwinLeft f)
    {a : X ⟶ Y} (h : x.Lift z (a ≫ y.ap z f)) :
    x.Lift y a := by
  obtain ⟨g,hg⟩ := h
  let k := x.iso.hom ≫ a ≫ y.iso.inv
  have sq : k ≫ (saw R b B).map f = (saw R b B).map g := by
    rw [← cancel_mono z.iso.hom, (x.ap_eq_iff ..).mp hg]
    simp only [k, Category.assoc, Rig.ap]
  obtain ⟨e,he⟩ := patch_obj hx hy hz hf g k (fun s => congrFun sq s)
  have hk : (saw R b B).map e = k := funext he
  exact ⟨e, by simp [Rig.ap,hk,k]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
