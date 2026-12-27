module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Teich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Char
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Lens

/-!
# Flag criterion mod p

If a unary grid has, at level one, an upper triangular basis, then on tests
annihilated by p it yields a filtration of the spliced slice by translates.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose]
public section
noncomputable section

namespace BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

open _root_.MeasureTheory MeasureTheory Common.Hodge Filter Space


local notation "A" => Period.A (phasePeriod p 1)
local notation "L" => Period.L (phasePeriod p 1)
local notation "incl" => Period.incl (phasePeriod p 1)
local notation "Z" => Period.z (phasePeriod p 1)

def vane (x : L) : Duration p :=
  Duration.valuation (x.map (WLoc.red p 1))

def vaneCut (x : A) : Cut (Duration p) :=
  Duration.valuationCut (x.map (WInt.red p 1))

lemma vane_incl (x : A) : vane (incl x) = (vaneCut x).val :=
  Duration.valuation_eq_of_ae_eq (Eventually.of_forall (fun _ => WLoc.red_ι ..))

lemma vane_z : vane (incl Z) = Duration.exponent p 1 := by
  rw [vane_incl,vaneCut]
  change (Duration.valuationCut (SimpleFunc.const _ (WInt.red p 1 (WInt.z p 1)))).val = _
  simp


lemma nz_vane {x : L} (hx : IsUnit x) (q : Phase p) :
    x.map (WLoc.red p 1) q ≠ 0 :=
  (WLoc.isUnit_iff _).mp ((SimpleFunc.isUnit_iff _).mp hx q)

lemma vane_mul {x y : L} (hx : IsUnit x) (hy : IsUnit y) :
    vane (x*y) = vane x + vane y := by
  let φ := SimpleFunc.mapRingHom (X := Phase p) (WLoc.red p 1)
  change Duration.valuation (φ (x*y)) = _
  rw [map_mul]
  exact Duration.valuation_mul (Eventually.of_forall (nz_vane hx))
    (Eventually.of_forall (nz_vane hy))

lemma vane_one : vane (1 : L) = 0 :=
  add_right_injective (vane (1 : L)) (by beta_reduce; rw [← vane_mul isUnit_one isUnit_one,mul_one,add_zero])

lemma vane_pow {x : L} (hx : IsUnit x) (n : ℕ) :
    vane (x^n) = n • vane x := by
  induction n with
  | zero => rw [zero_nsmul,pow_zero,vane_one]
  | succ n ih => rw [pow_succ,vane_mul (hx.pow _) hx,ih,succ_nsmul]

lemma vane_inv (x : Lˣ) : vane (x⁻¹).val = - vane x.val := by
  rw [eq_neg_iff_add_eq_zero,← vane_mul (x⁻¹).isUnit x.isUnit,Units.inv_mul,vane_one]


def vanePole (x : L) : RefinedPole p :=
  RefinedPole.ofDuration (vane x)

omit [Finite I] [LinearOrder I] [R.World] in
lemma vane_eq (i : I) {x : L} (hx : IsUnit x) {a : A} {n : ℕ}
    (ha : incl a = incl Z ^ n * x) :
    Twist.unary i (-vanePole x) + (durationPin i (vaneCut a)).val =
      (n • S.unet.c i).val := by
  let f : Duration p →+o SBase p I := (Twist.unaryHom i).comp RefinedPole.ofDuration
  rw [vanePole, ← map_neg]
  change f (-vane x) + f (vaneCut a).val = n • f (Duration.exponent p 1)
  have hu := (phasePeriod p 1).unit
  rw [← map_add,← vane_incl,ha,vane_mul (hu.pow _) hx,vane_pow hu,vane_z,
    add_comm,add_neg_cancel_right,map_nsmul]

def teichOne (x : A) : S.per.A :=
  (x.map (WInt.red p 1)).map (WInt.teich p S.n)

omit [Finite I] [LinearOrder I] [R.World] in
theorem reduce_teichOne (hn : 1 ≤ S.n) (x : A) :
    S.reduceA hn (S.teichOne x) = x := by
  ext q
  apply (WInt.redEquiv p).injective
  change WInt.red p 1 (WInt.reduce hn (WInt.teich p S.n _)) = _
  rw [WInt.reduce_teich,WInt.red_teich]
  rfl


omit [Finite I] [LinearOrder I] [R.World] in
theorem desc_p (hn : 1 ≤ S.n) {M : Type*} [Ring M] (hp : (p.val : M) = 0)
    (f : S.per.A →+* M) :
    ∃ ρ : A →+* M, ρ.comp (S.reduceA hn) = f := by
  suffices RingHom.ker (S.reduceA hn) ≤ RingHom.ker f from
    ⟨_, RingHom.liftOfSurjective_comp _ (fun x => ⟨_,S.reduce_teichOne hn x⟩) ⟨f,this⟩⟩
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  have : (p.val : S.per.A) ∣ x := by
    refine (SimpleFunc.dvd_iff ..).mpr fun q => ?_
    have hq : WInt.reduce hn (x q) = 0 := congrArg (· q) hx
    simpa using (WInt.reduce_eq_zero hn _).mp hq
  obtain ⟨y,rfl⟩ := this
  rw [map_mul,map_natCast,hp,zero_mul]


theorem eval_one (x : Wrd I) (l : I → Leg) (i : I) (hn : 1 ≤ S.n)
    {r : TestAb S.P} (hr : p.val • 𝟙 r = 0) :
    ∃ ρ, RingHom.comp ρ (S.reduceA hn) = (((S.sliceSky x l).eval r).desk i).act ∧
      ∀ y : A, IsUnit (incl y) → (ρ y).HasDuration (durationPin i (vaneCut y)) := by
  obtain ⟨ρ,hρ⟩ := S.desc_p hn (test_comp_char _ hr _) (((S.sliceSky x l).eval r).desk i).act
  refine ⟨ρ,hρ,fun y hy => ?_⟩
  have he : ρ y = (((S.sliceSky x l).eval r).desk i).act (S.teichOne y) := by
    rw [← hρ,RingHom.comp_apply, reduce_teichOne]
  rw [he]
  refine ((S.sliceSky x l).duration_iff_eval i _ (S.durationPin_bounded ..)).mp ?_ r
  refine LevelDuration.pull (LegTwist.slice l) (a := S.unet.c i) (S.teich_levelDuration x i
    (y.map (WInt.red p 1)) (fun q => ?_))
  have : WLoc.red p 1 (WLoc.ι (y q)) ≠ 0 := nz_vane hy q
  rw [WLoc.red_ι] at this
  exact fun h => this (congrArg Subtype.val h)


variable {s : Type} [Fintype s]

omit [Finite I] [LinearOrder I] [R.World] in
theorem red_change {M : Matrix s s S.per.L} {k : ℕ} (h : S.per.Clears M k)
    (hn : 1 ≤ S.n) (b : Matrix s s A) :
    (h.integral.map (S.reduceA hn) * b).map incl =
      (incl Z ^ k) • (M.map (S.reduceL hn) * b.map incl) := by
  rw [Matrix.map_mul, ← smul_mul_assoc]
  refine congrArg (· * _) ?_
  ext t j : 1
  have e := congrArg (· t j) h.map_integral
  change S.per.incl _ = S.per.incl S.per.z ^ k * M t j at e
  change (S.withN 1).per.incl (S.reduceA hn _) = _
  rw [← S.reduce_incl,e,map_mul,map_pow,S.reduce_incl,S.reduce_z]
  rfl


omit [Finite I] [LinearOrder I] [R.World] [Fintype s] in
private theorem upper [LinearOrder s] {C : Type} [Preorder C] (i : I)
    {X : Space C (SBase p I)}
    {M : Matrix s s A} {B : Matrix s s L} {k : ℕ}
    (hm : M.map incl = (incl Z ^ k) • B)
    (ht : ∀ t j, t < j → B j t = 0) (hu : ∀ t, IsUnit (B t t))
    {ρ : A →+* Map X X}
    (hd : ∀ y : A, IsUnit (incl y) → (ρ y).HasDuration (durationPin i (vaneCut y))) :
    Upper (S.unet.c i) (fun t => Twist.unary i (-vanePole (B t t)))
      (k • S.unet.c i : Cut (SBase p I)).val (M.map ρ) := by
  have he t j : incl (M t j) = incl Z ^ k * B t j := congrArg (· t j) hm
  constructor
  · intro t j htj
    have em : M j t = 0 := phasePeriod_injective (by
      rw [he,ht t j htj,mul_zero,map_zero])
    rw [Matrix.map_apply, em,map_zero]
  · intro t
    exact ⟨_, S.vane_eq i (hu t) (he t t), S.durationPin_bounded ..,
      hd _ (by rw [he]; exact ((phasePeriod p 1).unit.pow k).mul (hu t))⟩


/-- The mod-p flag criterion. -/
theorem layers [LinearOrder s] [DecidableEq s] {E : Lens S.P} (he : p.val • 𝟙 E = 0)
    {i : I} {x y : Wrd I} {l m : I → Leg} {M : Grid I S.per s}
    (η : Splice (S.sliceSky x l) (S.sliceSky y m) M) (hi : M.Unary i)
    {B : Matrix s s L} (b : (Matrix s s A)ˣ)
    (hb : ∀ hn : 1 ≤ S.n, (M i).val.map (S.reduceL hn) * b.val.map incl = B)
    (ht : ∀ t j, t < j → B j t = 0) (hu : ∀ t, IsUnit (B t t)) :
    Layers (fun t => Sat.translate (Twist.unary i (-vanePole (B t t))) ⋙ E.view (S.slice x l))
      (E.view (S.slice y m)) := by
  by_cases h0 : S.n = 0
  · have h := S.charBoundObj.of_dvd (n := 1) (by simp [h0])
    exact LayersOn.of_char_one ((h.functor _).functor _)
  have hn : 1 ≤ S.n := Nat.one_le_iff_ne_zero.mpr h0
  obtain ⟨k,hk⟩ := hi.clear
  refine η.layers E hk (fun r => ?_)
  obtain ⟨ρ,hρ,hd⟩ := S.eval_one x l i hn (Lens.char_eval he r)
  refine (η.patch _ hk _).rows hi (fun j h => by simp [h]) hρ b ?_
  conv => arg 3; rw [Net.cost_single]
  have hm := S.red_change (hk i) hn b.val
  rw [hb hn] at hm
  conv at hm => rhs; rw [Pi.single_eq_same]
  exact S.upper i hm ht hu hd

end BSD.P4.Sense

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
