module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Ocean
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Array
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Bound

/-!
# Probe of overconvergent arrays

Indexing by an arbitrary type I lets us solve lifting problems
simultaneously at all depths; growth constants are independent
of depth by weak completion.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail

open OAI.NumberTheory.Transcendence La Depth Crystal
open OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable (p : ℕ) [Fact p.Prime] (I : Type)

abbrev Fleet := DaggerRing p (K (I → W p))

namespace Fleet

lemma redBase :
    Reduction p (Lmap (blast (I := I) (rW p))) := by
  apply reduction_Lmap
  have h := reduction_rW p
  constructor
  · intro x
    choose y e using fun i => h.surjective (x i)
    exact ⟨y,funext e⟩
  · intro x
    refine ⟨fun e => ?_,?_⟩
    · choose y he using fun i => h.eq_zero.mp (show rW p (x i) = 0 from congrFun e i)
      exact ⟨y,by ext; simp [he]⟩
    · rintro ⟨y,rfl⟩
      rw [map_mul,map_natCast]
      ext; simp

abbrev of : K (I → W p) →+* Fleet p I := inWeak p ⊥

lemma dense : Dense p (of p I) := dense_weak p ⊥

def reduction : Fleet p I →+* K (I → k p) :=
  weakReduce p ⊥ 1 (Lmap (blast (rW p))) (by rw [pow_one, (redBase p I).kill])

lemma reduction_ok : Reduction p (reduction p I) :=
  reduction_weak_one _ (redBase p I)

lemma reduction_of (x) : reduction p I (of p I x) = Lmap (blast (rW p)) x :=
  weakReduce_inWeak ..

variable {I}

def out (i : I) : Fleet p I →+* Lf p := Weak.map p (Lmap (ev i)) bot_le

lemma out_of (i : I) (x) : out p i (of p I x) = CP.of p (Lmap (ev i) x) :=
  Weak.map_inWeak p _ bot_le _

lemma reduction_out (i : I) :
    ∀ x, Lmap (ev i) (reduction p I x) = rLf p (out p i x) := by
  have := haus_zero (reduction_rLf p).kill
  refine (dense p I).ext (by simp) (by simp) ?_
  intro x; rw [reduction_of,out_of,rLf_of,L_ev_blast]

variable (I)

lemma joint : Joint (out (I := I) p) := by
  have h (n : ℕ) (x : Fleet p I) (hx : ∀ i, out p i x = 0) : (p:Fleet p I)^n ∣ x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have hv : reduction p I x = 0 :=
        jointK _ _ (by intro i; rw [reduction_out,hx,map_zero,map_zero])
      obtain ⟨x,rfl⟩ := (reduction_ok p I).eq_zero.mp hv
      rw [pow_succ']
      apply mul_dvd_mul_left
      apply ih
      intro i
      apply (regular_Lf p).left
      simpa using hx i
  intro x y e
  exact ModPower.ext p (fun n => (ModPower.mk_eq_mk ..).mpr
    (h n _ (by simp [e])))

lemma good : GoodTest p (Fleet p I) :=
  ⟨(Weak.weaklyComplete p ⊥).mono bot_le, by
    rw [← isLeftRegular_iff_isRegular]
    intro x y e
    apply joint
    intro i
    apply (regular_Lf p).left
    simpa using congrArg (out p i) e⟩

def base (v : Bool) : GW p →+* Fleet p I :=
  Weak.map p ((ι v).comp (Gmap (Int.castRingHom _))) bot_le

def sig : Fleet p I →+* Fleet p I :=
  Weak.map p (Lσ p (blast (aW p))) bot_le

lemma stable {A : Type} [CommRing A] (d : Derivation ℤ A A)
    (x : A) (hx : x ∈ (⊥ : Subring A)) : d x ∈ (⊥ : Subring A) := by
  obtain ⟨z,rfl⟩ := Subring.mem_bot.mp hx
  rw [Derivation.map_intCast]
  exact zero_mem _

def derive (v : Bool) : Derivation ℤ (Fleet p I) (Fleet p I) :=
  weakD p (Lδ v) (stable _)

variable {I}

lemma out_base (i : I) (v : Bool) : ∀ x, out p i (base p I v x) = (sea p v).s x := by
  change ∀ x, _ = ιf p v (cGW p x)
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x
  have : base p I v (GW.of p x) = of p I (ι v (Gmap (Int.castRingHom _) x)) :=
    Weak.map_inWeak p _ bot_le _
  rw [this,cGW_of,ιf_of,out_of,Lmap_ι]
  congr 2
  ext; simp [coeff_Gmap]

lemma out_sig (i : I) : ∀ x, out p i (sig p I x) = σLf p (out p i x) := by
  refine (dense p I).ext (by simp) (by simp) ?_
  intro x
  have : sig p I (of p I x) = of p I (Lσ p (blast (aW p)) x) :=
    Weak.map_inWeak p _ bot_le _
  rw [this,out_of,out_of,σLf_of]
  congr 1
  exact Lmap_σ p (fun _ => rfl) _

lemma out_derive (i : I) (v : Bool) :
    ∀ x, out p i (derive p I v x) = δLf p v (out p i x) := by
  refine (dense p I).ext (by simp) (by simp) ?_
  intro x
  have : derive p I v (of p I x) = of p I (Lδ v x) :=
    weakD_in ..
  rw [this,out_of,out_of,δLf_of,Lmap_δ]

end Fleet

open Fleet

abbrev fleet (v : Bool) (I : Type) : Probe p (rGW p) where
  T := Fleet p I
  S := K (I → k p)
  s := base p I v
  r := (hall p v I).r
  ρ := reduction p I
  σ := sig p I
  δ := derive p I v
  good := good p I
  reduction := reduction_ok p I
  comm := RingHom.ext fun x => jointK _ _ (by
    intro i
    rw [RingHom.comp_apply,reduction_out,out_base]
    exact (DFunLike.congr_fun (sea p v).comm x).trans
      (DFunLike.congr_fun (maps_hall p v i).r (rGW p x)).symm)
  frob := by
    intro x
    rw [← (reduction_ok p I).eq_iff]
    apply jointK
    intro i
    rw [reduction_out,reduction_out,out_sig,map_pow,(reduction_rLf p).eq_iff]
    exact frob_σLf ..
  rel x := joint _ _ _ _ fun i => by
    rw [out_derive,map_mul,map_natCast,out_sig,out_sig,out_derive,δLf_σ]

variable (v : Bool) {I}

abbrev peak (i : I) : (fleet p v I).Map (sea p v) where
  φ := out p i
  ψ := Lmap (ev i)
  s := RingHom.ext (out_base p i v)
  r := (maps_hall p v i).r
  ρ := RingHom.ext (reduction_out p i)
  σ := RingHom.ext (out_sig p i)
  δ := out_derive p i v

open LaurentSeries

lemma order_Lmap {A B : Type} [CommRing A] [CommRing B] {x : K A} {m : ℤ}
    (f : A →+* B) (hx : HasOrder x m) : HasOrder (Lmap f x) m := by
  rw [Lmap_eq]; exact hx.mapHom _

lemma bound (x : Fleet p I) :
    ∃ C : ℕ, ∀ (n : ℕ) (i : I), HasOrder (rLfn p n (out p i x)) (-((C*n:ℕ):ℤ)) := by
  obtain ⟨C,h⟩ := order_bound x (.id _) (by
    intro a ha
    obtain ⟨z,rfl⟩ := Subring.mem_bot.mp ha
    rw [map_intCast, ← map_intCast (HahnSeries.C : _ →+* K (I → W p))]
    exact hasOrder_C _)
  refine ⟨C,fun n i => ?_⟩
  obtain ⟨a,e,ha⟩ := h n
  have h₀ : (p : Fleet p I)^n ∣ x-of p I a := by
    rw [← Weak.reduce_eq_zero,map_sub,e,Fleet.of,Weak.reduce_inWeak,sub_self]
  have : rLfn p n (out p i x) = rLfn p n (out p i (of p I a)) := by
    rw [(reduction_rLfn p n).eq_iff,Nat.cast_pow]
    simpa using map_dvd (out p i) h₀
  rw [this,out_of,rLfn_of,Nat.cast_mul]
  exact order_Lmap _ (order_Lmap _ ha)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
