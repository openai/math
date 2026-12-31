module

public import OAI.NumberTheory.Langlands.CFT.Global.Upper
public import OAI.NumberTheory.Langlands.CFT.Global.Cyclo
import OAI.NumberTheory.Langlands.CFT.Hilbert90
import OAI.NumberTheory.Langlands.CFT.Local.Frob
import OAI.NumberTheory.Langlands.CFT.DecompGal
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.LocalGalois
import Mathlib.FieldTheory.Normal.Closure
import OAI.NumberTheory.Langlands.AdeleModulus
import OAI.NumberTheory.Langlands.TraceNormProperties
import OAI.NumberTheory.Langlands.RingHom.ExplicitTower

/-! Kummer extensions. -/

open OAI.NumberTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function _root_.Filter

variable {ℓ : Nat.Primes} {ι : Type}
  {K L : Type} [Field K] [Field L]

abbrev um (f : K →+* L) : Kˣ →* Lˣ := Units.map f.toMonoidHom

theorem um_injective (f : K →+* L) : Injective (um f) :=
  fun _ _ e => Units.ext (f.injective (congrArg Units.val e))

theorem Roots.fixed (h : Roots K ℓ) (f : K →+* L) {x : Lˣ} (hx : x ^ ℓ.val = 1) :
    x ∈ (um f).range := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨i,_,he⟩ := (hy.map_of_injective f.injective).eq_pow_of_pow_eq_one
    (show x.val ^ ℓ.val = 1 from congrArg Units.val hx)
  exact ⟨Units.mk0 _ (hy.ne_zero ℓ.property.ne_zero) ^ i, by
    rw [map_pow]; exact Units.ext he⟩

structure Radical (ℓ : Nat.Primes) (a : ι → Kˣ) (f : K →+* L) (b : ι → Lˣ) : Prop where
  roots : Roots K ℓ
  gal : f.IsGalois
  eq (i) : b i ^ ℓ.val = um f (a i)
  ext {g j : f.Gal} : (∀ i, unitAct f g (b i) = unitAct f j (b i)) → g = j

variable {f : K →+* L} {a : ι → Kˣ} {b : ι → Lˣ}

namespace Radical

variable (h : Radical ℓ a f b)

include h

theorem ratio (i) (g : f.Gal) :
    (unitAct f g (b i) / b i) ^ ℓ.val = 1 := by
  rw [div_pow, ← map_pow, h.eq, div_eq_one]
  exact Units.ext (g.fix _)

def weight (i : ι) : f.Gal →* Lˣ :=
  MonoidHom.mk' (fun g => unitAct f g (b i) / b i) (by
    intro g j
    obtain ⟨u,hu⟩ := h.roots.fixed f (h.ratio i j)
    have e : unitAct f j (b i) = b i * um f u := by rw [hu,mul_div_cancel]
    have eu : unitAct f g (um f u) = um f u := Units.ext (g.fix _)
    rw [← hu, act_mul, e, map_mul, eu]
    simp only [div_eq_mul_inv]; ac_rfl)

theorem faithful {g j} (e : ∀ i, h.weight i g = h.weight i j) : g = j :=
  h.ext (fun i => div_left_inj.mp (e i))

theorem comm (g j : f.Gal) : g * j = j * g :=
  h.faithful (fun i => by rw [map_mul, map_mul, mul_comm])

theorem pow (g : f.Gal) : g ^ ℓ.val = 1 :=
  h.faithful (fun i => by rw [map_pow, map_one]; exact h.ratio i g)

theorem lower [Finite ι] (fin : f.Finite)
    (ha : ∀ i j (x : Kˣ), x ^ ℓ.val = a i / a j → i = j) :
    Nat.card ι ≤ Nat.card f.Gal := by
  have := fin.gal
  let W i := (Units.coeHom L).comp (h.weight i)
  have hi : Injective W := by
    intro i j e
    have fix (g : f.Gal) : unitAct f g (b i / b j) = b i / b j := by
      rw [map_div, ← div_eq_one, div_div_div_comm, div_eq_one]
      exact Units.ext (DFunLike.congr_fun e g)
    obtain ⟨x,hx⟩ := (unit_invariants h.gal fin _).mpr fix
    apply ha i j x
    apply um_injective f
    change um f x = _ at hx
    rw [map_pow, hx, div_pow, h.eq, h.eq, map_div]
  have lin := (linearIndependent_monoidHom f.Gal L).comp W hi
  let := Fintype.ofFinite f.Gal
  let := Fintype.ofFinite ι
  simpa [Nat.card_eq_fintype_card] using lin.fintype_card_le_finrank

end Radical

open IntermediateField

theorem radical_exists [NumberField K] (hr : Roots K ℓ) [Finite ι] (a : ι → Kˣ) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : K →+* L) (b : ι → Lˣ),
      Radical ℓ a f b := by
  let M := AlgebraicClosure K
  let j := algebraMap K M
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (j (a i)) ℓ.property.pos
  let E := adjoin K (Set.range x)
  have mem (i) : x i ∈ E := subset_adjoin _ _ ⟨i,rfl⟩
  have : FiniteDimensional K E := finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have nz i : x i ≠ 0 := by
    intro h
    apply j.injective.ne (a i).ne_zero
    rw [← hx,h,zero_pow ℓ.property.ne_zero,map_zero]
  have : Normal K E := by
    rw [normal_iff_forall_map_le]
    intro σ
    unfold E
    rw [IntermediateField.map_le_iff_le_comap, adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    change σ (x i) ∈ E
    obtain ⟨z,hz⟩ := hr
    have hw : (σ (x i) / x i) ^ ℓ.val = 1 := by
      rw [div_pow, ← map_pow, hx, σ.commutes, div_self]
      exact (map_ne_zero j).mpr (a i).ne_zero
    obtain ⟨r,_,he⟩ := (hz.map_of_injective j.injective).eq_pow_of_pow_eq_one hw
    rw [← (eq_div_iff (nz i)).mp he]
    exact mul_mem (pow_mem (E.algebraMap_mem _) _) (mem i)
  let y (i) : E := ⟨_, mem i⟩
  let b i := Units.mk0 (y i) (fun e => nz i (congrArg Subtype.val e))
  refine ⟨E,_,NumberField.of_module_finite K E, algebraMap K E, b, hr,
    (RingHom.isGalois_algebraMap K E).mpr ⟨⟩,
    fun i => Units.ext (Subtype.ext (hx i)), ?_⟩
  let m (g : (algebraMap K E).Gal) : E →ₐ[K] E := { g.toRingHom with commutes' := g.fix }
  intro g j h
  have e : m g = m j := adjoin_algHom_ext K (by
    rintro _ ⟨i,rfl⟩
    exact congrArg Units.val (h i))
  exact RingHom.Gal.ext (show ∀ t, m g t = m j t from DFunLike.congr_fun e)

variable [NumberField K] [NumberField L]

abbrev diagV (v : Place K) := um (algebraMap K v.Comp)

namespace Radical

variable (h : Radical ℓ a f b)

include h

private theorem beq {v : Place K} {w : Place L} (hw : w.restrict f = v) (i) :
    diagV w (b i) ^ ℓ.val = um (Place.map f hw) (diagV v (a i)) := by
  rw [← map_pow, h.eq]
  exact Units.ext (DFunLike.congr_fun (placeSquare hw) _)

private theorem did {v : Place K} {w : Place L} (hw : w.restrict f = v)
    (d : (Place.map f hw).Gal)
    (e : ∀ i, unitAct _ d (diagV w (b i)) = diagV w (b i)) :
    d = 1 := by
  apply decompGal_injective h.gal hw
  rw [map_one]
  refine h.ext fun i => ?_
  rw [act_one]
  apply um_injective (algebraMap L w.Comp)
  exact (Units.ext (decompGal_apply h.gal hw d (b i))).trans (e i)

theorem split {v : Place K} {w : Place L} (hw : w.restrict f = v)
    (ha : ∀ i, ∃ x, x ^ ℓ.val = diagV v (a i)) :
    (Place.map f hw).degree = 1 := by
  have g := Place.isGalois_map h.gal hw
  rw [← g.card_gal (RingHom.finite_of_continuous_local _ (Place.continuous_map ..))]
  have e (d) : d = (1 : (Place.map f hw).Gal) := by
    refine h.did hw d (fun i => ?_)
    obtain ⟨x,hx⟩ := ha i
    have roots := h.roots.map (algebraMap K v.Comp)
    obtain ⟨y,hy⟩ := roots.fixed (Place.map f hw)
      (x := diagV w (b i) / um (Place.map f hw) x) (by
        rw [div_pow, h.beq hw, ← map_pow, hx, div_eq_one])
    have he : um (Place.map f hw) (y*x) = diagV w (b i) := by
      rw [map_mul, hy, div_mul_cancel]
    rw [← he]
    exact Units.ext (d.fix _)
  let : Unique (Place.map f hw).Gal := ⟨⟨1⟩,e⟩
  simp

open IsLocalRing

omit h in
private theorem near (w : FinPlace L) (hr : Roots L ℓ) (hp : w.p ≠ ℓ)
    (x y : w.Compˣ) (hx : ‖x.val‖ = 1)
    (he : (y / x) ^ ℓ.val = 1) (hn : ‖y.val - x.val‖ < 1) :
    y = x := by
  obtain ⟨z,hz⟩ := hr.map (algebraMap L w.Comp)
  obtain ⟨k,_,hk⟩ := hz.eq_pow_of_pow_eq_one
    (show (y / x).val ^ ℓ.val = 1 from congrArg Units.val he)
  have e : z ^ k = z ^ 0 := by
    rw [primitive_pow hz]
    apply close_pow w hp hz
    rw [hk,pow_zero,Units.val_div_eq_div_val, div_sub_one x.ne_zero,
      norm_div, hx, div_one]
    exact hn
  rw [← div_eq_one]
  exact Units.ext (hk.symm.trans (e.trans (pow_zero _)))

theorem mild (v : FinPlace K) (hp : v.p ≠ ℓ)
    (ha : ∀ i, diagV v.toPlace (a i) ∈ v.toPlace.ringUnits) : Mild f v.toPlace := by
  rintro (w | w) hw
  · refine ⟨_,_,rfl,rfl,(Local.ramIndex_one_iff (Place.continuous_map f hw)
      (Place.isGalois_map h.gal hw)).mpr (fun d hd => h.did hw d fun i => ?_)⟩
    let x := diagV w.toPlace (b i)
    have hu : x ^ ℓ.val ∈ w.toPlace.ringUnits := by
      rw [h.beq hw]
      exact ⟨(Place.map_mem_ring f hw _).mpr (ha i).1,
        (Place.map_mem_ring f hw _).mpr (ha i).2⟩
    rw [w.mem_ringUnits, Units.val_pow_eq_pow_val, norm_pow] at hu
    have hx : ‖x.val‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) ℓ.property.ne_zero).mp hu
    have hw' : w.p ≠ ℓ := by rw [← w.p_restrict f, Place.finite.inj hw]; exact hp
    refine near w (h.roots.map f) hw' x _ hx ?_ ?_
    · rw [div_pow, ← map_pow, h.beq hw, div_eq_one]
      exact Units.ext (d.fix _)
    · change ‖d x.val - x.val‖ < 1
      simpa only [pow_zero, pow_one] using hd x hx.le
  · cases hw

end Radical
end OAI.NumberTheory.Langlands.CFT.Global

end
end

/-!
Primary existence in the presence of roots of unity.

Generate a Kummer extension by the S-units at a sufficiently enlarged stage.
Its degree is bounded below via independence, and its norm group contains
the tail units and power subgroup. Compare the two indices using the S-unit
rate. A smaller Kummer argument first rules out a possible power defect for
the S-units inside the local product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function _root_.Filter

variable {ℓ : Nat.Primes} {ι : Type}
  {K L : Type} [Field K] [Field L]

open _root_.NumberField GroupTheory.Langlands.Fredholm Subgroup

variable [NumberField K] [NumberField L] {f : K →+* L} {s : Finset (Place K)}

structure Ready (ℓ : Nat.Primes) (s : Finset (Place K)) : Prop extends Good ℓ.val s where
  over (v : FinPlace K) : v.p = ℓ → v.toPlace ∈ s

theorem eventually_ready (ℓ : Nat.Primes) :
    ∀ᶠ s : Finset (Place K) in atTop, Ready ℓ s := by
  filter_upwards [eventually_good K ℓ.property.ne_zero, eventually_finset_atTop_subset
    ((FinPlace.finite_over K ℓ).image FinPlace.toPlace).toFinset] with s hs h
  exact ⟨hs, fun v hv => h (Set.Finite.mem_toFinset _ |>.mpr ⟨v,hv,rfl⟩)⟩

theorem Radical.index (recip : NormRec) {a : ι → Kˣ} {b : ι → Lˣ}
    (h : Radical ℓ a f b) :
    (normGroup f).index = Nat.card f.Gal :=
  Nat.card_congr (recip f h.gal h.comm).some.toEquiv

theorem Radical.powers (recip : NormRec) {a : ι → Kˣ} {b : ι → Lˣ}
    (h : Radical ℓ a f b) (x : IdeleClass K) : x ^ ℓ.val ∈ normGroup f := by
  obtain ⟨e⟩ := recip f h.gal h.comm
  rw [← QuotientGroup.eq_one_iff]
  apply e.injective
  rw [QuotientGroup.mk_pow, map_pow, h.pow, map_one]

abbrev E (s : Finset (Place K)) : Subgroup Kˣ := sUnits (s : Set (Place K))

theorem Radical.tails [LocalFormation] {a : ι → Kˣ} {b : ι → Lˣ}
    (h : Radical ℓ a f b) (hs : Ready ℓ s) (ha : ∀ i, a i ∈ E s) :
    Tail s ≤ normGroup f := by
  apply tail_norm_of_mild h.gal
  rintro (v | v) hv
  · exact h.mild v (mt (hs.over v) hv) (fun i => ha i _ hv)
  · exact (hv (hs.arch v)).elim

theorem all_norm (hs : IdeleClass.level (s : Set (Place K)) = ⊤) (ht : Tail s ≤ normGroup f)
    (he : ∀ v ∈ s, ∀ x, IdeleClass.single v x ∈ normGroup f) :
    normGroup f = ⊤ := by
  refine top_unique fun z hz => ?_
  obtain ⟨x,hx,rfl⟩ := IdeleClass.mem_level.mp (hs.ge hz)
  refine mem_of_closed_single (normGroup_closed _) fun v => ?_
  by_cases hv : v ∈ s
  · exact he v hv _
  exact ht ⟨_, ⟨(Idele.single_mem_level _).mpr (fun _ => hx v hv),
    fun w hw => Idele.single_of_ne (ne_of_mem_of_not_mem hw hv) _⟩, rfl⟩

theorem saturated {x : Kˣ} (hx : x ^ ℓ.val ∈ E s) : x ∈ E s := by
  rintro (v|v) hv
  · have h : diagV v.toPlace (x ^ ℓ.val) ∈ v.toPlace.ringUnits := hx _ hv
    rw [map_pow, v.mem_ringUnits, Units.val_pow_eq_pow_val, norm_pow] at h
    exact (v.mem_ringUnits _).mpr
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) ℓ.property.ne_zero).mp h)
  · exact ⟨trivial,trivial⟩

abbrev powers (ℓ : Nat.Primes) (G : Type*) [CommGroup G] :=
  (powMonoidHom ℓ.val : G →* G).range

theorem power_in_E (a : E s) (x : Kˣ) (h : x ^ ℓ.val = a.val) : a ∈ powers ℓ (E s) :=
  ⟨⟨x,saturated (ℓ := ℓ) (by rw [h]; exact a.2)⟩, Subtype.ext h⟩

theorem comap_power [LocalFormation] (recip : NormRec) (hr : Roots K ℓ) (hs : Ready ℓ s) :
    (powers ℓ (Head s)).comap (diag s) = powers ℓ (E s) := by
  refine le_antisymm ?_ (by rintro _ ⟨x,rfl⟩; exact ⟨_, (map_pow _ _ _).symm⟩)
  rintro a ⟨y,hy⟩
  obtain ⟨M,_,_,r,b,h⟩ := radical_exists hr (fun _ : Unit => a.val)
  have top : normGroup r = ⊤ := by
    refine all_norm hs.level (h.tails hs (fun _ => a.2)) (fun v hv x => ?_)
    obtain ⟨w,hw⟩ := Place.restrict_surjective r v
    have d := h.split hw (fun _ => ⟨y ⟨v,hv⟩, congrFun hy ⟨v,hv⟩⟩)
    exact normGroup_single hw ⟨_, (normUnits_map _ x).trans (by rw [d,pow_one])⟩
  have card : Nat.card r.Gal = 1 := by rw [← h.index recip, top, index_top]
  have := (Nat.card_eq_one_iff_unique.mp card).1
  obtain ⟨x,hx⟩ := (unit_invariants h.gal r.finite_of_numberField (b ())).mpr
    (fun g => by rw [show g = 1 from Subsingleton.elim .., act_one])
  exact power_in_E a x (um_injective r (by
    change um r x = _ at hx
    rw [map_pow, hx, h.eq]))

abbrev tors (ℓ : Nat.Primes) (G : Type*) [CommGroup G] :=
  (powMonoidHom ℓ.val : G →* G).ker

private theorem tors_card {G F : Type*} [CommGroup G] [Field F] (j : G →* F) (hj : Injective j)
    (y : G) (hy : IsPrimitiveRoot (j y) ℓ.val) :
    Nat.card (tors ℓ G) = ℓ.val := by
  have e : tors ℓ G = zpowers y := by
    refine le_antisymm ?_ (zpowers_le.mpr ?_)
    · intro x hx
      change x ^ ℓ.val = 1 at hx
      obtain ⟨k,_,hk⟩ := hy.eq_pow_of_pow_eq_one (show j x ^ ℓ.val = 1 by
        rw [← map_pow, hx, map_one])
      exact ⟨k, by dsimp only; rw [zpow_natCast]; exact hj ((map_pow ..).trans hk)⟩
    · exact hj (show j (y ^ ℓ.val) = _ by rw [map_pow, hy.pow_eq_one,map_one])
  rw [e, Nat.card_zpowers, hy.eq_orderOf, orderOf_injective _ hj]

private theorem power_index {G : Type} [CommGroup G] {a b : ℕ}
    (hq : powQ ℓ.val G = a) (hc : Nat.card (tors ℓ G) = b) (hb : b ≠ 0) :
    (powers ℓ G).index = a * b := by
  change (_ : ℝ) / (Nat.card (tors ℓ G) : ℝ) = _ at hq
  rw [hc, div_eq_iff (Nat.cast_ne_zero.mpr hb)] at hq
  exact_mod_cast hq

theorem index_E (hr : Roots K ℓ) (hs : Ready ℓ s) :
    (powers ℓ (E s)).index = ℓ.val ^ s.card := by
  obtain ⟨x,hx⟩ := hr
  let y := Units.mk0 _ (hx.ne_zero ℓ.property.ne_zero)
  have hy : y ∈ E s := saturated (ℓ := ℓ)
    (by rw [show y ^ ℓ.val = 1 from Units.ext hx.pow_eq_one]; exact one_mem _)
  have hc := tors_card ((Units.coeHom K).comp (E s).subtype)
    (fun _ _ e => Subtype.ext (Units.ext e)) ⟨y,hy⟩ hx
  have hq : powQ ℓ.val (E s) = ((ℓ.val ^ (s.card-1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow]; exact hs.toGood.powQ_units ℓ.property.ne_zero
  rw [power_index hq hc ℓ.property.ne_zero, ← pow_succ,
    Nat.sub_add_cancel hs.toGood.nonempty.card_pos]

theorem index_head (hpw : Local.PowerLaw) (hr : Roots K ℓ) (hs : Ready ℓ s) :
    (powers ℓ (Head s)).index = ℓ.val ^ s.card * ℓ.val ^ s.card := by
  let e : tors ℓ (Head s) ≃ (∀ v : s, tors ℓ v.1.Compˣ) := {
    toFun := fun x v => ⟨_,congrFun (show x.1 ^ ℓ.val = 1 from x.2) v⟩
    invFun := fun y => ⟨fun v => (y v).1, show (fun v => (y v).1) ^ ℓ.val = 1
      from funext fun v => (y v).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine power_index ?_ ?_ (pow_ne_zero _ ℓ.property.ne_zero)
  · rw [Nat.cast_pow]; exact hs.toGood.powQ_head hpw ℓ.property
  have hc (v : s) : Nat.card (tors ℓ v.1.Compˣ) = ℓ.val := by
    obtain ⟨x,hx⟩ := hr.map (algebraMap K v.1.Comp)
    exact tors_card (Units.coeHom _) Units.val_injective (Units.mk0 _ (hx.ne_zero
      ℓ.property.ne_zero)) hx
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [hc]; simp

theorem index_stage [LocalFormation] (recip : NormRec) (hpw : Local.PowerLaw)
    (hr : Roots K ℓ) (hs : Ready ℓ s) :
    (powers ℓ (Stage s)).index = (powers ℓ (E s)).index := by
  have eq : (powers ℓ (Head s)).map (onto s) = powers ℓ (Stage s) := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨_,(map_pow ..).symm⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := onto_surjective hs.level x
      exact ⟨_, ⟨x,rfl⟩, map_pow ..⟩
  have h := sup_index (powers ℓ (Head s)) (diag s).range
  rw [index_head hpw hr hs, ← index_comap, comap_power recip hr hs, index_E hr hs] at h
  rw [← eq, index_map, MonoidHom.range_eq_top.mpr (onto_surjective hs.level),
    index_top, mul_one, ← diag_range, index_E hr hs]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos ℓ.property.pos _) h.symm

theorem exact_stage [LocalFormation] (recip : NormRec) (hpw : Local.PowerLaw)
    (hr : Roots K ℓ) (hs : Ready ℓ s) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : K →+* L),
      normGroup f ≤ (powers ℓ (Stage s)).comap (proj s) := by
  let q := QuotientGroup.mk' (powers ℓ (E s))
  choose a ha using QuotientGroup.mk'_surjective (powers ℓ (E s))
  have hn : (powers ℓ (E s)).index ≠ 0 := by
    rw [index_E hr hs]; exact pow_ne_zero _ ℓ.property.ne_zero
  have := index_ne_zero_iff_finite.mp hn
  obtain ⟨L,_,_,f,b,h⟩ := radical_exists hr (fun i => (a i).val)
  refine ⟨L,_,inferInstance,f,?_⟩
  have lower : (powers ℓ (E s)).index ≤ Nat.card f.Gal := by
    refine h.lower f.finite_of_numberField (fun i j x hx => ?_)
    have mem := power_in_E (a i / a j) x hx
    have he : q (a i / a j) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
    rw [map_div, div_eq_one] at he
    exact (ha i).symm.trans (he.trans (ha j))
  have le : powers ℓ (Stage s) ≤ (normGroup f).map (proj s) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := proj_surjective s x
    exact ⟨_, h.powers recip x, map_pow ..⟩
  have := index_stage recip hpw hr hs
  have fi : (powers ℓ (Stage s)).FiniteIndex := ⟨this.symm ▸ hn⟩
  rw [← Subgroup.map_le_iff_le_comap]
  by_contra ne
  have lt := index_strictAnti (lt_of_le_not_ge le ne)
  rw [this, proj_index (h.tails hs (fun i => (a i).2)), h.index recip] at lt
  exact lt.not_ge lower

end OAI.NumberTheory.Langlands.CFT.Global
