module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Fleet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Tube

/-!
# Reindexing and number arrays
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail

open OAI.NumberTheory.Transcendence La Depth Crystal

lemma probe_lift {p : ℕ} {R k' I : Type} [CommRing R] [CommRing k'] {π : R →+* k'}
    {X Y P : Probe p π} (g : I → X.Map P) (h : I → Y.Map P)
    (joint : Joint (fun i => (h i).φ))
    (f : X.T →+* Y.T) (e : ∀ i x, (h i).φ (f x) = (g i).φ x)
    (base : Reduction p π) :
    ∃ d : X.Map Y, ∀ i, (h i).comp d = g i := by
  have s : f.comp X.s = Y.s := RingHom.ext fun x => joint _ _ fun i =>
    (e i _).trans ((DFunLike.congr_fun (g i).s x).trans (DFunLike.congr_fun (h i).s x).symm)
  refine ⟨⟨f,X.reduction.lift (Y.ρ.comp f) Y.kill,s,?_,X.reduction.lift_comp ..,?_,?_⟩,
    fun i => Probe.Map.ext (RingHom.ext (e i))⟩
  · apply base.ext
    rw [RingHom.comp_assoc, ← X.comm, ← RingHom.comp_assoc,X.reduction.lift_comp,
      RingHom.comp_assoc,s,Y.comm]
  · exact RingHom.ext fun x => joint _ _ fun i => by
      rw [RingHom.comp_apply,e,RingHom.comp_apply]
      exact (DFunLike.congr_fun (g i).σ x).trans ((congrArg P.σ (e i x)).symm.trans
        (DFunLike.congr_fun (h i).σ (f x)).symm)
  · exact fun x => joint _ _ fun i => by rw [e,(g i).δ,(h i).δ,e]

variable (p : ℕ) [Fact p.Prime] (v : Bool) {I J : Type}

def tw (b : Bool) : W p →+* W p := Bool.rec (.id _) (φW p) b

lemma twist_of (b : Bool) (x : K (W p)) :
    (twist p v b).φ (CP.of p x) = CP.of p (Lmap (tw p b) x) := by
  cases b
  · exact congrArg (CP.of p) (by ext; simp [coeff_Lmap,tw])
  · exact (semiconj_symm _ (fun x => (aLf_of p x).symm) x).symm

open OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer Fleet

lemma reindex (f : J → I) (b : J → Bool) :
    ∃ g : (fleet p v I).Map (fleet p v J),
      ∀ j, (peak p v j).comp g = (twist p v (b j)).comp (peak p v (f j)) := by
  let d : (I → W p) →+* (J → W p) := RingHom.pi (fun j => (tw p (b j)).comp (ev (f j)))
  let h : Fleet p I →+* Fleet p J := Weak.map p (Lmap d) bot_le
  refine probe_lift _ _ (joint p J) h (fun j => ?_) (reduction_rGW p)
  change ∀ x, out p j (h x) = (twist p v _).φ (out p (f j) x)
  refine (dense p I).ext (by simp) (by simp) ?_
  intro a
  have : h (of p I a) = of p J (Lmap d a) := Weak.map_inWeak p _ bot_le a
  rw [this,out_of,out_of,twist_of]
  congr 1


open HahnSeries

lemma eval_knob {A : Type} [CommRing A] (d : I → ℕ) (i : I) :
    Lmap (ev i) (invU _ (knob A d)) = single (d i : ℤ) 1 := by
  rw [Lmap_invU_apply,map_knob]
  exact ofPowerSeries_X_pow _

lemma unit_single (A : Type) [CommRing A] (i : ℤ) :
    IsUnit (single i (1:A)) :=
  LaurentSeries.isUnit_single_one _

def mon (j : ℤ) : Lf p := CP.of p (single j 1)

lemma rLfn_mon (n : ℕ) (j : ℤ) :
    rLfn p n (mon p j) = single j 1 := by rw [mon,rLfn_of,Lmap_single,map_one]

lemma twist_mon (b : Bool) (j : ℤ) : (twist p v b).φ (mon p j) = mon p j := by
  rw [mon,twist_of,Lmap_single,map_one]

def weight (d : I → ℕ) : Fleet p I :=
  of p I (single (0:ℤ) (fun i => ↑(sgn v*(d i:ℤ))))

def big (d : I → ℕ) : Fleet p I := of p I (invU _ (knob (W p) d))

lemma out_big (d : I → ℕ) (i : I) : out p i (big p d) = mon p (d i) := by
  rw [big,out_of,eval_knob,mon]

abbrev spring (d : I → ℕ) : Tube (fleet p v I) where
  w := big p d
  v := invU _ (knob (k p) d)
  red := by
    change reduction p I _ = _
    apply jointK
    intro i
    rw [reduction_out,out_big,mon,rLf_of,Lmap_single,map_one,eval_knob]
  reg := by
    intro x y e
    apply joint
    intro i
    apply ((unit_single _ (d i)).map (CP.of p)).isRegular.left
    simpa [out_big,mon] using congrArg (out p i) e
  rreg := by
    intro x y e
    apply jointK
    intro i
    apply (unit_single _ (d i)).isRegular.left
    simpa only [map_mul,eval_knob] using congrArg (Lmap (ev i)) e
  sig := by
    change sig _ _ _ = _
    apply joint
    intro i
    rw [out_sig,map_pow,out_big,mon,σLf_of,Lσ_single,map_one,← map_pow,single_pow]
    simp
  weight := weight p v d
  der := by
    change derive _ _ _ _ = _
    apply joint
    intro i
    rw [out_derive,map_mul,out_big,mon,δLf_of,weight,out_of,Lmap_single,
      ← map_mul,single_mul_single,add_zero,one_mul]
    congr 1
    ext j
    rw [coeff_Lδ,coeff_single,coeff_single]
    split
    · rw [mul_one]; subst j; rfl
    · rw [mul_zero]

lemma spring_reindex (f : J → I) (b : J → Bool) (d : I → ℕ) (e : J → ℕ)
    (le : ∀ j, e j ≤ d (f j)) :
    ∃ g : (fleet p v I).Map (fleet p v J),
      (spring p v e).w ∣ g.φ (spring p v d).w ∧
      ∀ j, (peak p v j).comp g = (twist p v (b j)).comp (peak p v (f j)) := by
  obtain ⟨g,h⟩ := reindex p v f b
  refine ⟨g, ⟨big p (fun j => d (f j)-e j), ?_⟩, h⟩
  change g.φ (big p d) = big p e * _
  apply joint
  intro j
  have h' : out p j (g.φ (big p d)) =
      (twist p v (b j)).φ (out p (f j) (big p d)) :=
    DFunLike.congr_fun (congrArg Probe.Map.φ (h j)) _
  rw [h',map_mul,out_big,out_big,out_big,twist_mon]
  unfold mon
  rw [← map_mul,single_mul_single,one_mul,← Nat.cast_add,Nat.add_sub_of_le (le j)]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
