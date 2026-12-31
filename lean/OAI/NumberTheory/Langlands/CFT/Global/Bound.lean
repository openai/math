module

public import OAI.NumberTheory.Langlands.CFT.Global.Upper
public import OAI.NumberTheory.Langlands.CFT.ShortExact.Exact
public import OAI.NumberTheory.Langlands.CFT.World.System.Bound
public import OAI.NumberTheory.Langlands.CFT.IndexCyclic
import OAI.NumberTheory.Langlands.CFT.Global.Detection
import OAI.NumberTheory.Langlands.CFT.Hilbert90
import OAI.NumberTheory.Langlands.CFT.Local.Frob
import OAI.NumberTheory.Langlands.FinitePlace
import OAI.NumberTheory.Langlands.RingHom.ExplicitNorm
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.TraceNormProperties

/-! Hilbert 90 for the tail submodule. -/

open OAI.NumberTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function _root_.Filter

variable {K : Type} [Field K] [NumberField K]

variable {L : Type} [Field L] [NumberField L] {f : K →+* L}
  {s : Finset (Place K)} {t : Finset (Place L)}

def Above (f : K →+* L) (s : Finset (Place K)) (t : Finset (Place L)) : Prop :=
  ∀ w, w ∈ t ↔ w.restrict f ∈ s

theorem exists_above (f : K →+* L) (s : Finset (Place K)) :
    ∃ t, Above f s t := by
  have h := (Place.tendsto_restrict f).eventually
    (show ∀ᶠ v in cofinite, v ∉ s by simp [eventually_cofinite])
  have fin : {w : Place L | w.restrict f ∈ s}.Finite := by simpa [eventually_cofinite] using h
  exact ⟨_, fun w => fin.mem_toFinset⟩

theorem exists_above_pair (f : K →+* L)
    {P : Finset (Place K) → Prop} {Q : Finset (Place L) → Prop}
    (hp : ∀ᶠ s in atTop, P s) (hq : ∀ᶠ t in atTop, Q t) :
    ∃ s t, Above f s t ∧ P s ∧ Q t := by
  classical
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 hq
  obtain ⟨s,hs,hle⟩ := (hp.and (eventually_finset_atTop_subset
    (t₀.image (fun w => w.restrict f)))).exists
  obtain ⟨t,ht⟩ := exists_above f s
  exact ⟨_, _, ht, hs, h₀ t (fun w hw => (ht w).mpr (hle
    (Finset.mem_image.mpr ⟨w,hw,rfl⟩)))⟩

namespace Above

theorem gal (ab : Above f s t) (g : f.Gal) : Above g.toRingHom t t := by
  intro w
  rw [ab, ab (w.restrict _), restrict_twice]

theorem map_tail (ab : Above f s t) (x : Idele K) :
    Idele.map f x ∈ tail t ↔ x ∈ tail s := by
  rw [mem_tail', mem_tail']
  constructor
  · intro h v
    obtain ⟨w,rfl⟩ := Place.restrict_surjective f v
    specialize h w
    rw [Idele.map_apply f rfl, unit_map, ab] at h
    exact ⟨h.1, fun hv => Units.ext ((Place.map f (w := w) rfl).injective (by
      rw [Units.val_one, map_one]
      exact congrArg Units.val (h.2 hv)))⟩
  · intro h w
    rw [Idele.map_apply f rfl, unit_map, ab]
    exact ⟨(h _).1, fun hw => by rw [(h _).2 hw, map_one]⟩

def tailAct (ab : Above f s t) : Act f.Gal (tail t) where
  toFun g := ((ideleAct f g).comp (tail t).subtype).codRestrict _ (fun x =>
    ((ab.gal g).map_tail x.1).mpr x.2)
  map_one' := MonoidHom.ext fun x => Subtype.ext (act_one (ideleAct f) x.1)
  map_mul' g j := MonoidHom.ext fun x => Subtype.ext (act_mul (ideleAct f) g j x.1)

theorem tailAct_val (ab : Above f s t) (g : f.Gal) (x : tail t) :
    (ab.tailAct g x).val = ideleAct f g x.val := rfl

private theorem adjust {v : Place K} {w : Place L}
    (h : w.restrict f = v) (hm : MildAt v w) (b : w.Compˣ) :
    ∃ c ∈ w.ringUnits, ∀ d,
      unitAct (Place.map f h) d b / b = unitAct (Place.map f h) d c / c := by
  obtain ⟨v,w,rfl,rfl,hr⟩ := hm
  let z := uniformizer v.Comp ^ (-ordInt b.val)
  let y := Units.map (Place.map f h).toMonoidHom z
  have ho : ordInt y.val = -ordInt b.val := by
    change ordInt (Place.map f h z.val) = _
    rw [Local.ord_map (Place.continuous_map f h), hr]
    unfold z
    rw [Units.val_zpow_eq_zpow_val, ordInt_zpow, ordInt_uniformizer]; simp
  refine ⟨b*y, (w.mem_ringUnits_iff_ordInt _).mpr ?_, fun d => ?_⟩
  · rw [Units.val_mul, ordInt_mul b.ne_zero y.ne_zero, ho, add_neg_cancel]
  · rw [map_mul, show unitAct (Place.map f h) d y = y from Units.ext (d.fix _),
      mul_div_mul_right_eq_div]

variable (ab : Above f s t) (hf : f.IsGalois) (hm : ∀ v ∉ s, Mild f v)

include ab hf hm

private theorem local_lift (x : f.Gal → Idele L) (hx : IsCrossed (ideleAct f) x)
    (ht : ∀ g, x g ∈ tail t)
    {v : Place K} {w : Place L} (h : w.restrict f = v) :
    ∃ b : w.Compˣ, b ∈ w.ringUnits ∧ (w ∈ t → b = 1) ∧
      ∀ d, loc w (x (decompGal hf h d)) = unitAct (Place.map f h) d b / b := by
  by_cases hw : w ∈ t
  · refine ⟨1, one_mem _, fun _ => rfl, fun d => ?_⟩
    rw [map_one, div_one]
    exact (ht _).2 w hw
  have hc : IsCrossed (unitAct (Place.map f h)) (fun d => loc w (x (decompGal hf h d))) := by
    intro d e
    dsimp only
    rw [map_mul, hx, map_mul, loc_decomp]
  obtain ⟨a,ha⟩ := hilbert90 ((Place.map f h).finite_of_continuous_local
    (Place.continuous_map f h)) _ hc
  have hv : v ∉ s := by simpa only [ab w, h] using hw
  obtain ⟨c,hc,he⟩ := adjust h (hm v hv w h) a
  exact ⟨c,hc,fun hw' => (hw hw').elim, fun d => (ha d).trans (he d)⟩

private theorem solve (x : f.Gal → Idele L) (hx : IsCrossed (ideleAct f) x)
    (ht : ∀ g, x g ∈ tail t) :
    ∃ a ∈ tail t, ∀ j, x j = ideleAct f j a / a := by
  choose w h using Place.restrict_surjective f
  dsimp only at h
  choose b hu ht' hb using fun v => local_lift ab hf hm x hx ht (h v)
  let y v g := loc (w v) (x g) * b v
  have hy v d g :
      y v (decompGal hf (h v) d*g) = unitAct (Place.map f (h v)) d (y v g) := by
    unfold y
    rw [hx, map_mul, hb, loc_decomp, map_mul]
    rw [mul_right_comm, div_mul_cancel, mul_comm]
  have unit v g : y v g ∈ (w v).ringUnits :=
    mul_mem ((mem_tail'.mp (ht g)) _).1 (hu v)
  obtain ⟨a,ha⟩ := realize hf w h y hy (Eventually.of_forall unit)
  refine ⟨a, mem_tail'.mpr ?_, fun j => coord_ext hf w h _ _ (fun v g => ?_)⟩
  · intro u
    let v := u.restrict f
    obtain ⟨g,hg⟩ := Place.gal_transitive hf (h v) (w' := u)
    refine ⟨(coord_unit g hg a).mp (by rw [ha]; exact unit _ _), fun h' => ?_⟩
    have hw : w v ∈ t := by rw [ab, h]; exact (ab _).mp h'
    change loc u a = 1
    rw [← map_one (loc u), ← coord_eq g hg, map_one, ha]
    unfold y
    rw [ht' v hw, mul_one]; exact (ht g).2 _ hw
  · rw [map_div, coord_act, ha, ha]
    unfold y
    rw [hx, map_mul]
    change loc _ (ideleAct _ _ _) = _
    rw [mul_div_mul_right_eq_div, mul_comm, mul_div_cancel_right]

theorem van_tail : VanH1 ab.tailAct := by
  intro x hx
  have hc : IsCrossed (ideleAct f) (fun g => (x g).1) :=
    fun g j => congrArg Subtype.val (hx g j)
  obtain ⟨a,ha,he⟩ := solve ab hf hm _ hc (fun g => (x g).2)
  exact ⟨⟨a,ha⟩, fun g => Subtype.ext (he g)⟩

end Above
end OAI.NumberTheory.Langlands.CFT.Global

end
end

/-!
# The two inequalities

Hilbert 90 on the tail ensures the Galois invariants of a class stage are
the corresponding class stage downstairs. Hence we can compute the cyclic
prime Herbrand quotient there using the power-map ratios on both class
stages. The head and tail results assemble to give the desired bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function

variable {K : Type} [Field K] [NumberField K]

variable {L : Type} [Field L] [NumberField L] {f : K →+* L}
  {s : Finset (Place K)} {t : Finset (Place L)}

open Langlands.IdeleClass

theorem map_norm (hf : f.IsGalois) [Fintype f.Gal] (x : IdeleClass L) :
    map f (IdeleClass.norm f x) = ∏ g : f.Gal, classAct f g x :=
  map_norm_of_prod f f (fun g : f.Gal => g.toRingHom)
    (RingHom.algebraNorm_gal hf f.finite_of_numberField) x

theorem normPair (hf : f.IsGalois) [Fintype f.Gal] :
    NormPair (classAct f) (map f).toMonoidHom (IdeleClass.norm f).toMonoidHom where
  injective := map_injective _
  fixed g x := by exact classAct_map _ g x
  descent := descent hf
  norm := map_norm hf

namespace Above

variable (ab : Above f s t)

include ab

theorem map_mem {x} (hx : x ∈ Tail s) : map f x ∈ Tail t := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨_, (ab.map_tail y).mpr hy, (map_mk f y).symm⟩

theorem reflect (hf : f.IsGalois) (ht : t.Nonempty) {x}
    (hx : map f x ∈ Tail t) : x ∈ Tail s := by
  obtain ⟨y, hy, he⟩ := hx
  change mk L y = _ at he
  have fixed (g : f.Gal) : Idele.map g.toRingHom y = y := by
    have e : ab.tailAct g ⟨y,hy⟩ = ⟨y,hy⟩ := tailMk_injective ht (by
      change mk L (Idele.map g.toRingHom y) = mk L y
      rw [← map_mk, he]
      exact classAct_map ..)
    exact congrArg Subtype.val e
  obtain ⟨z,rfl⟩ := Idele.descent hf y fixed
  exact ⟨z, (ab.map_tail z).mp hy, map_injective f ((map_mk f z).trans he)⟩

def incl : Stage s →* Stage t :=
  QuotientGroup.map _ _ (map f).toMonoidHom (fun _ => ab.map_mem)

theorem incl_proj (x) : ab.incl (proj s x) = proj t (map f x) := rfl

def stageAct : Act f.Gal (Stage t) where
  toFun g := (ab.gal g).incl
  map_one' := MonoidHom.ext fun x => by
    obtain ⟨x,rfl⟩ := proj_surjective _ x
    exact congrArg (proj t) (act_one (classAct f) x)
  map_mul' g j := MonoidHom.ext fun x => by
    obtain ⟨x,rfl⟩ := proj_surjective _ x
    exact congrArg (proj t) (act_mul (classAct f) g j x)

theorem stageAct_proj (g : f.Gal) (x) :
    ab.stageAct g (proj t x) = proj t (classAct f g x) := rfl

theorem stageExact (ht : t.Nonempty) :
    ShortExact ab.tailAct (classAct f) ab.stageAct (tailMk t) (proj t) where
  equivariant_i g x := class_equivariant f g x.1
  equivariant_p _ _ := rfl
  injective := tailMk_injective ht
  surjective := proj_surjective _
  exact _ := (proj_one _).trans ⟨fun ⟨y,h,e⟩ => ⟨⟨y,h⟩, e⟩,
    fun ⟨y,e⟩ => ⟨y.1,y.2,e⟩⟩

variable (hf : f.IsGalois) (ht : t.Nonempty)

include hf ht

theorem norm_mem {x} (hx : x ∈ Tail t) : IdeleClass.norm f x ∈ Tail s := by
  have := f.finite_of_numberField.gal
  let := Fintype.ofFinite f.Gal
  apply ab.reflect hf ht
  rw [map_norm hf]
  exact Subgroup.prod_mem _ (fun g _ => (ab.gal g).map_mem hx)

def stageNorm : Stage t →* Stage s :=
  QuotientGroup.map _ _ (IdeleClass.norm f).toMonoidHom (fun _ => ab.norm_mem hf ht)

theorem norm_proj (x) : ab.stageNorm hf ht (proj t x) = proj s (IdeleClass.norm f x) := rfl

theorem norm_range : (ab.stageNorm hf ht).range = (normGroup f).map (proj s) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := proj_surjective _ x
    exact ⟨_, ⟨x,rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨x,rfl⟩, rfl⟩
    exact ⟨proj t x,rfl⟩

theorem pair [Fintype f.Gal] (hm : ∀ v ∉ s, Mild f v) :
    NormPair ab.stageAct ab.incl (ab.stageNorm hf ht) where
  injective := by
    refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
    obtain ⟨x,rfl⟩ := proj_surjective _ x
    rw [incl_proj, proj_one] at hx
    exact (proj_one _).mpr (ab.reflect hf ht hx)
  fixed g x := by
    obtain ⟨x,rfl⟩ := proj_surjective _ x
    rw [incl_proj, stageAct_proj, classAct_map]
  descent x hx := by
    obtain ⟨y,rfl,hy⟩ := (ab.stageExact ht).lift_invariant (ab.van_tail hf hm) x hx
    obtain ⟨z,rfl⟩ := IdeleClass.descent hf y hy
    exact ⟨_, ab.incl_proj z⟩
  norm x := by
    obtain ⟨x,rfl⟩ := proj_surjective _ x
    rw [norm_proj, incl_proj, map_norm hf, map_prod]
    rfl

end Above

variable [LocalFormation] [PNT.IndexBound]

theorem prime (hpw : Local.PowerLaw) (hf : f.IsGalois) (hp : f.degree.Prime) :
    VanH1 (classAct f) ∧ (normGroup f).index = f.degree := by
  classical
  have fin := f.finite_of_numberField
  have := fin.gal
  let := Fintype.ofFinite f.Gal
  have := norm_open hpw
  obtain ⟨s,t,ab,⟨hs,hm⟩,ht⟩ := exists_above_pair f
    ((eventually_good K hp.ne_zero).and (eventually_outside (eventually_mild f)))
    (eventually_good L hp.ne_zero)
  have eq : (ab.stageNorm hf ht.nonempty).range.index = (normGroup f).index := by
    rw [ab.norm_range, proj_index (tail_norm_of_mild hf hm)]
  have h := (ab.pair hf ht.nonempty hm).prime_index hp (hf.card_gal fin)
    (by rw [hs.rate hpw hp]; exact Nat.cast_ne_zero.mpr hp.ne_zero)
    (by rw [hs.rate hpw hp, ht.rate hpw hp, ← pow_succ', Nat.sub_add_cancel hp.pos])
    (.inr (eq.le.trans (upper f)))
  exact ⟨(ab.stageExact ht.nonempty).vanH1 (ab.van_tail hf hm) h.1, eq.symm.trans h.2⟩

theorem prime_bound (hpw : Local.PowerLaw) (hf : f.IsGalois) (hp : f.degree.Prime) :
    BoundedH (classAct f) := by
  have fin := f.finite_of_numberField
  have := fin.gal
  let := Fintype.ofFinite f.Gal
  have hc := hf.card_gal fin
  have : Fact f.degree.Prime := ⟨hp⟩
  have := isCyclic_of_prime_card hc
  obtain ⟨h,e⟩ := prime hpw hf hp
  exact ⟨h, ((normPair hf).card.trans (e.trans hc.symm)).dvd⟩

theorem bound (hpw : Local.PowerLaw) : system.Bound :=
  system.bound_of_prime (fun {_ _} _ => prime_bound hpw)

end OAI.NumberTheory.Langlands.CFT.Global
