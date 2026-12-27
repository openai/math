module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Landing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recovery


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}

open SharedCat Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Room

namespace Trial

variable (T : Trial C) {U V' : Actual C} {M : T.Rep}

abbrev firstArrow := Room.first (T.spread M) (T.hear M)

abbrev rawAir := air (T.spread M) (T.hear M)

/-- Normalized representative. This normalization doesn't try
to make the local Galois cochain unique. -/
structure Passenger (c : K.obj U ⟶ T.V M)
    (z : K.obj U ⟶ (T.Mer M).X 1) (x : T.Tuple M U) : Prop where
  near (w : T.Region) : T.Near M w (x w)
  rep :
    ∃ (b : K.obj U ⟶ (T.Total M).X 1), ∃ hb,
      (T.Total M).clsHom 1 b hb = c ∧ b ≫ T.firstArrow.f 1 = z ∧
      T.Records M (b ≫ T.rawAir) x

lemma normalize_class (b : K.obj U ⟶ (T.Total M).X 1)
    (hb : b ≫ (T.Total M).d 1 (1+1) = 0) :
    ∃ z x, T.Passenger ((T.Total M).clsHom 1 b hb) z x := by
  obtain ⟨y,x,records,near⟩ := T.trim M (b ≫ T.rawAir)
  obtain ⟨b',h',eq,sd⟩ := Room.shift b hb y
  exact ⟨_,x,near, b',h',eq,rfl, by rw [rawAir,sd]; exact records⟩

namespace Passenger

variable {T} {c : K.obj U ⟶ T.V M} {z : K.obj U ⟶ (T.Mer M).X 1} {x : T.Tuple M U}
    (h : T.Passenger c z x)

include h

lemma pre (p : V' ⟶ U) :
    T.Passenger (K.map p ≫ c) (K.map p ≫ z) (fun w i => p ≫ x w i) := by
  refine ⟨fun w i => (h.near w i).pre _, ?_⟩
  obtain ⟨b,hb,rfl,rfl,r⟩ := h.rep
  rw [comp_clsHom]
  refine ⟨_,_,rfl,Category.assoc .., fun w => ?_⟩
  rw [Category.assoc,Category.assoc,← Category.assoc b,r,draw_pre]

lemma travel :
    ∃ (a : K.obj U ⟶ (T.Calls M).X 1), a ≫ (T.Calls M).d 1 (1+1) = 0 ∧
      ∀ w : T.Region,
        z ≫ (T.jump M w).f 1 + a ≫ (T.hear M ≫ (T.tiles M).π w).f 1 =
          T.draw M w (x w) ≫ (T.Row M w).d 0 1 := by
  obtain ⟨b,hb,_,rfl,r⟩ := h.rep
  refine ⟨_,cycleHom_map _ 1 (leave ..) b hb, fun w => ?_⟩
  rw [← T.spread_tile_f,← Category.assoc,comp_f,← Category.assoc (_ ≫ (leave ..).f _),
    ← Preadditive.add_comp,firstArrow,Room.equation b hb,Category.assoc,
    ← ((T.tiles M).π w).comm, ← Category.assoc]
  exact congrArg (· ≫ _) (r w)

lemma high :
    z ≫ (T.jump M arch).f 1 = T.draw M arch (x T.high) ≫ (T.Row M arch).d 0 1 := by
  obtain ⟨_,_,f⟩ := h.travel
  have t := f T.high
  rw [← view,hear_high,zero_f,comp_zero,add_zero] at t
  exact t

lemma whistles (e : T.E) :
    ∃ j, j ≫ T.loc M e.a arch = T.diff M arch (x T.high) e ∧ ∀ v, T.Whistle v e j := by
  obtain ⟨j,hj⟩ := K.map_surjective (z ≫ T.edgeG M e)
  refine ⟨j, K.map_injective ?_, fun v => ?_⟩
  · rw [K.map_comp,hj,Category.assoc,← T.jump_edge,← Category.assoc,h.high,
      Category.assoc,T.draw_edge]
  · obtain ⟨a,ha,t⟩ := h.travel
    refine ⟨_,_,h.near (T.low v),cycleHom_map _ _ ((T.phones M).π v) a ha,?_⟩
    rw [K.map_comp,hj,Category.assoc,← T.jump_edge,← Category.assoc,eq_sub_iff_add_eq,
      ← Category.assoc (a ≫ _),Category.assoc a, ← comp_f, ← T.hear_low]
    rw [← Preadditive.add_comp,t,Category.assoc,T.draw_edge]

lemma free (s : T.Standing) (q : x T.high = 0) : c = 0 := by
  have := T.mono_jump M arch
  have u : z = 0 := by
    rw [← cancel_mono ((T.jump M arch).f 1),h.high,q,draw_zero,zero_comp,zero_comp]
  obtain ⟨b,hb,rfl,rfl,r⟩ := h.rep
  refine Room.invisible (T.jump M arch) (T.view M) (T.spread_tile M T.high)
    (T.hear_high M) _ hb (T.mono_listen M s) u ?_
  exact (r T.high).trans (by rw [q,draw_zero])

lemma null (s : T.Standing) (q : c = 0) : x T.high = 0 := by
  obtain ⟨b,hb,rfl,_,r⟩ := h.rep
  obtain ⟨u,rfl⟩ := Room.bord _ (T.mono_d M s) b hb q
  obtain ⟨y,hy⟩ := T.drawG_surjective M (u ≫ T.firstArrow.f 0)
  let a := u ≫ (leave (T.spread M) (T.hear M)).f 0
  have d (w : T.Region) :
      T.draw M w (T.writeN M w y) + a ≫ (T.hear M ≫ (T.tiles M).π w).f 0 =
        T.draw M w (x w) := by
    rw [← r, Category.assoc u,Category.assoc u,rawAir,d_air _ _ (T.array_neg M),
      Preadditive.comp_add,Preadditive.add_comp]
    rw [← T.drawG_jump,hy,← T.spread_tile_f,comp_f]
    simp only [Category.assoc,firstArrow]
  have arch_eq : T.writeN M arch y = x T.high := by
    apply (T.draw_bijective M arch).1
    have t := d T.high
    rw [← view,hear_high,zero_f,comp_zero,add_zero] at t
    exact t
  have sn (w : T.Region) : T.Near M w (T.writeN M w y) := by
    rcases T.split_places w with ⟨v,rfl⟩ | rfl
    · have t : T.Near M (T.low v) (x (T.low v) - T.writeN M (T.low v) y) := by
        refine T.landing M v (a ≫ ((T.phones M).π v).f 0) _ ?_
        rw [Category.assoc, ← comp_f, ← T.hear_low,draw_sub,← d,add_sub_cancel_left]
      have nn := fun i => (h.near (T.low v) i).sub (t i)
      simpa only [Near,Pi.sub_apply,sub_sub_cancel] using nn
    · exact arch_eq.symm ▸ h.near T.high
  rw [← arch_eq,T.unique M y (fun v hv => sn ⟨v,hv⟩)]
  funext i
  exact zero_comp

variable {m : T.Measure}

omit h in
lemma voyage (s : T.Standing) {c : K.obj U ⟶ T.V m.M} {z : K.obj U ⟶ (T.Mer m.M).X 1}
    {x : T.Tuple m.M U} (h' : T.Passenger c z x)
    {n} (eff : m.stamp.Effaces n) (R : T.Round) :
    m.Voyage R (fun i => (n • 𝟙 U) ≫ x T.high i) := by
  refine ⟨fun i => (h'.near T.high i).pre _, fun e he => ?_⟩
  obtain ⟨j,jx,hj⟩ := h'.whistles e
  have good := R.good e he
  refine ⟨_,m.cost_member e s eff good j ?_ hj,?_⟩
  · rw [jx]
    exact m.regular e good _ (h'.near T.high)
  · rw [Category.assoc,jx,T.diff_pre]

end Passenger

/-- The archimedean coordinate of the normalized representative,
descended to the class. It detects; and after multiplication it
passes all tests of the given list. -/
lemma embark (m : T.Measure) (s : T.Standing) (hp : Stable.PrimaryAt m.p m.M)
    (e : K.obj U ≅ T.V m.M) {n} (eff : m.stamp.Effaces n) (R : T.Round) :
    ∃ x : m.Canvas U, T.Detects m.M arch x ∧ m.Voyage R (fun i => (n • 𝟙 U) ≫ x i) := by
  obtain ⟨B,⟨i⟩⟩ := T.admits_cycles m.M s hp
  let L := T.Total m.M
  obtain ⟨p,eq⟩ := K.map_surjective (i.hom ≫ L.homologyπ 1 ≫ e.inv)
  have : Epi p := K.epi_of_epi_map (by rw [eq]; infer_instance)
  obtain ⟨z,x,h⟩ : ∃ z x, T.Passenger (K.map p ≫ e.hom) z x := by
    rw [eq,Category.assoc,Category.assoc,e.inv_hom_id,Category.comp_id, ← clsHom_iCycles,
      comp_clsHom]
    exact T.normalize_class ..
  have nu := (h.pre (kernel.ι p)).null s (by
    rw [← Category.assoc,← K.map_comp,kernel.condition,K.map_zero,zero_comp])
  let y : m.Canvas U := fun k => Abelian.epiDesc p (x T.high k) (congrFun nu k)
  have r (k) : p ≫ y k = x T.high k := Abelian.comp_epiDesc ..
  refine ⟨y,?_,Measure.Voyage.desc (p := p) ?_⟩
  · intro Z f g q
    rw [← sub_eq_zero,← cancel_epi (pullback.fst (f-g) p),comp_zero,pullback.condition]
    apply K.map_injective
    rw [K.map_zero,← cancel_mono e.hom,zero_comp,K.map_comp,Category.assoc]
    refine (h.pre _).free s ?_
    funext k
    change _ ≫ _ = 0
    rw [← r,← Category.assoc,← pullback.condition,Category.assoc,Preadditive.sub_comp,
      q,sub_self,comp_zero]
  · simpa only [Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,r]
      using h.voyage s eff R

open Common

private abbrev inc {n d : ℕ} (h : SupportedOn T.S n) (l : d ∣ n) :
    mu (h.of_dvd l) ⟶ mu h := ⟨muS.inclusion ℚ n h l⟩

private lemma v_inc (s : T.Standing) {n d : ℕ} (h : SupportedOn T.S n) (l : d ∣ n) :
    Mono (T.vMap (T.inc h l)) := by
  obtain ⟨k,rfl⟩ := l
  exact T.v_mono s (P := mu (h.of_dvd (dvd_mul_left _ _))) (g := ⟨muS.power ℚ h⟩)
    (FRep.ses_iff_strict.mpr (muS.strictSES_power ℚ h))

private lemma v_kernel (s : T.Standing) {n d : ℕ} (h : SupportedOn T.S n) (l : d ∣ n) :
    ExactPair (T.vMap (T.inc h l)) (d • 𝟙 _) := by
  obtain ⟨k,rfl⟩ := l
  let r : k ∣ d*k := dvd_mul_left _ _
  let g : mu h ⟶ mu (h.of_dvd r) := ⟨muS.power ℚ h⟩
  have := T.v_inc s h r
  have e : g ≫ T.inc h r = d • 𝟙 _ := by
    apply ObjectProperty.hom_ext
    apply CRep.hom_ext
    intro x
    change _ = d • x
    exact muRep.ext (muRep.val_nsmul x d).symm
  rw [← T.v_scale e]
  exact (exactPair_comp_mono_iff _).mpr
    (T.v_exact (FRep.ses_iff_strict.mpr (muS.strictSES_power ℚ h)))

open scoped ENNReal

lemma ticket (m : T.Measure) (s : T.Standing) (hp : Stable.PrimaryAt m.p m.M)
    {n} (eff : m.stamp.Effaces n) (R : T.Round)
    {X : Book C} (u : X ⟶ T.V m.M) [Mono u]
    (e : ExactPair u (n • 𝟙 _)) :
    T.coins m.M ≤ m.size R + plen X := by
  obtain ⟨U,⟨i⟩⟩ := (T.finite_V _ s hp).admitsLen
  obtain ⟨x,d,q⟩ := T.embark m s hp i eff R
  let w := n • 𝟙 U
  let j := image.ι w
  let p := factorThruImage w
  let y : m.Canvas (image w) := fun k => j ≫ x k
  have voyage : m.Voyage R y :=
    Measure.Voyage.desc (p := p) (by simpa only [y,j,p,image.fac_assoc] using q)
  have det : T.Detects m.M arch y := by
    intro _ f g eq
    rw [← cancel_mono j]
    exact d _ _ (fun k => by rw [Category.assoc,Category.assoc]; exact eq k)
  let b := i.inv ≫ K.map p
  have q' : IsSES u b := by
    refine ⟨(exactPair_comp_mono_iff (K.map j ≫ i.hom)).mp ?_,inferInstance,inferInstance⟩
    rw [show b ≫ K.map j ≫ i.hom = n • 𝟙 _ from ?_]
    · exact e
    rw [show b = i.inv ≫ K.map p from rfl, Category.assoc, ← Category.assoc (K.map p),
      ← K.map_comp,show p ≫ j = n • 𝟙 _ from image.fac _,K.map_nsmul,K.map_id]
    simp
  rw [← T.coins_V _ s hp, add_comm]
  exact (plen_le_shortExact q'.shortExact).trans
    (add_le_add le_rfl ((plen_const _).trans_le (voyage.le_size det)))

theorem success (s : T.Standing) : T.Success where
  arch :=
    letI := T.iso_listen s
    (plen_iso (asIso (homologyMap (T.listen _) 1)).symm).trans
      (T.coins_V _ s (primary_mu₁ T.two T.two))
  lower p hp n u large t eff R := by
    let m : T.Measure := ⟨_,_,_,t⟩
    have l : p.val ^ u ∣ p.val ^ n := pow_dvd_pow _ large
    have h : SupportedOn T.S (p.val ^ n) := (SupportedOn.prime hp).pow n
    have := T.v_inc s h l
    rw [← T.coins_V _ s (primary_muPower hp T.two u)]
    exact T.ticket m s (primary_muPower hp T.two _) eff R _ (T.v_kernel s h l)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial
