module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Reactor


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]


namespace Stack
variable (R : Stack C)

lemma base_lane {i} (hi : i ≠ 0) : IsZero ((R.slot R.base).lane i) :=
  (lt_or_gt_of_ne hi).elim (R.neg _) (R.low le_rfl)

@[instance_reducible]
def head : Head C where
  val := (R.slot R.base).term
  sparse i h k := (R.slot R.base).term_zero i (R.base_lane (by omega)) (R.base_lane h)

open P3.Paired

def plant (s : ℝ) : R.J ⟶ (R.slot s).term 1 :=
  (R.lie s).hom ≫ echo (R.slot s).sum 0

@[reassoc] lemma plant_slide (s t : ℝ) :
    R.plant s ≫ R.slide s t 1 = R.plant t := by
  unfold slide plant
  erw [assoc, Slots.echo_dia (i := 0), R.lie_move_assoc]

@[reassoc] lemma plant_lieπ (s : ℝ) :
    R.plant s ≫ R.lieπ s = 𝟙 _ := by
  erw [plant,lieπ, assoc,echo_πecho_assoc,Iso.hom_inv_id]

def root : R.J ≅ R.head.val 1 where
  hom := R.plant _
  inv := R.lieπ _
  hom_inv_id := R.plant_lieπ _
  inv_hom_id := by
    have e := echo_total (R.slot R.base).sum 0
    erw [(R.base_lane (i := 1) (by decide)).eq_of_tgt ((R.slot R.base).sum 1).snd 0,
        zero_comp,add_zero] at e
    erw [lieπ,plant,assoc,Iso.inv_hom_id_assoc]
    exact e

@[reassoc] lemma base_plant (s : ℝ) :
    R.lieπ s ≫ R.plant R.base = R.slide s R.base 1 := by
  rw [← R.slide_lieπ s R.base,assoc]
  exact (R.slide s R.base 1 ≫= R.root.inv_hom_id).trans (comp_id _)

lemma map_plant {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive] (s : ℝ) :
    F.map (R.plant s) = (R.image F).plant s := by
  erw [plant,F.map_comp,image_echo]
  rfl

@[reassoc]
lemma move_base (s t : ℝ) (i) :
    R.move R.base s i ≫ R.move s t i = R.move R.base t i := by
  by_cases h : i=0
  · subst i; rw [← cancel_epi (R.lie _).hom]; simp
  exact (R.base_lane h).eq_of_src ..

@[reassoc]
lemma move_to_base (s t : ℝ) (i) :
    R.move s t i ≫ R.move t R.base i = R.move s R.base i := by
  by_cases h : i=0
  · subst i; rw [← cancel_epi (R.lie _).hom]; simp
  exact (R.base_lane h).eq_of_tgt ..

@[reassoc]
lemma slide_base (s t : ℝ) (i) :
    R.slide R.base s i ≫ R.slide s t i = R.slide R.base t i := by
  simp [slide,Slots.dia_dia, R.move_base]

@[reassoc]
lemma slide_to_base (s t : ℝ) (i) :
    R.slide s t i ≫ R.slide t R.base i = R.slide s R.base i := by
  simp [slide,Slots.dia_dia, R.move_to_base]

end Stack


namespace Deck

variable {r : Radii} {X K : CochainComplex C ℤ} (D : Deck r X K)

/-- Stage compatibility with the high slab matrices. -/
structure Knife (R : Stack C) where
  floor : R.base = r.ν
  gain : r.a ≤ R.base + R.gain
  flow (s i) : (R.slot s).term i ⟶ D.A i
  view (s i) : D.A i ⟶ (R.slot s).term i
  rt (s t i) : flow s i ≫ view t i =
    R.slide s t i - R.slide s R.base i ≫ R.slide R.base t i
  see (s i) : view s i ≫ flow s i = (D.s i).band r.ν (max r.ν s)
  flow_zero (s i) : R.slide R.base s i ≫ flow s i = 0
  view_zero (s i) : view s i ≫ R.slide s R.base i = 0
  bare : D.Bare
  dia s i : (R.slot s).d0 i ≫ flow s (i+1) = flow s i ≫ bare i
  gap : D.Gap bare

namespace Knife
variable {D} {R : Stack C} (T : D.Knife R)

attribute [reassoc] rt see dia flow_zero view_zero

@[reassoc] lemma supported (s i) :
    T.flow s i ≫ (D.s _).band r.ν (max r.ν s) = T.flow s i := by
  rw [← T.see, T.rt_assoc]
  simp [T.flow_zero]

lemma from_flow (s i) : (D.s _).From r.ν (T.flow s i) := by
  rw [← T.supported]
  exact ((D.s _).band_from (le_max_left ..)).pre _

lemma below_flow {s} (hs : r.ν ≤ s) (i) : (D.s _).Below s (T.flow s i) := by
  rw [← T.supported,max_eq_right hs]
  exact ((D.s _).band_below hs).pre _

@[reassoc] lemma band_view (s i) :
    (D.s i).band r.ν (max r.ν s) ≫ T.view s i = T.view s i := by
  rw [← T.see, assoc, T.rt]
  simp [T.view_zero_assoc]

@[reassoc] lemma view_high {i W} (x : W ⟶ D.A i) {s}
    (hx : (D.s i).From (max r.ν s) x) :
    x ≫ T.view s i = 0 := by
  rw [← T.band_view,hx.band_assoc (le_max_left ..),zero_comp]

@[reassoc] lemma flow_slide {s t} (h : s ≤ t) (i) :
    R.slide s t i ≫ T.flow t i = T.flow s i := by
  have e := T.flow s i ≫= T.see t i
  rw [T.rt_assoc,sub_comp,assoc,T.flow_zero,comp_zero,sub_zero] at e
  rw [e,Trim.band,comp_sub,(T.from_flow ..).tail]
  have b : (D.s i).Below (max r.ν s) (T.flow s i) := by
    rw [← T.supported]; exact ((D.s _).band_below (le_max_left ..)).pre _
  rw [(b.mono (by gcongr)).tail,sub_zero]

@[reassoc] lemma view_slide {s t} (h : s ≤ t) (i) :
    T.view t i ≫ R.slide t s i = T.view s i := by
  have e := T.see t i =≫ T.view s i
  rw [assoc,T.rt,comp_sub,T.view_zero_assoc,zero_comp,sub_zero] at e
  rw [e,← T.band_view s i,(D.s _).band_band_assoc le_rfl (le_max_left ..) (by gcongr)]

lemma flow_base (i) : T.flow R.base i = 0 := by simpa using T.flow_zero R.base i
lemma view_base (i) : T.view R.base i = 0 := by simpa using T.view_zero R.base i

lemma flow_pad (s) : T.flow s 0 = 0 := by
  have e : R.slide s R.base 0 ≫ R.slide R.base s 0 = 𝟙 _ := by
    unfold Stack.slide
    apply ((R.slot s).sum 0).hom_ext
    · exact (R.neg _ (by decide)).eq_of_tgt ..
    · simp
      rw [show R.move s R.base 0 ≫ R.move R.base s 0 = 𝟙 _ by
        rw [← cancel_epi (R.lie s).hom]; simp,comp_id]
  rw [← id_comp (T.flow s 0), ← e, assoc,T.flow_zero,comp_zero]

end Knife

namespace Optic.Repair
variable {D} {R : Stack C} {Cpt L : CochainComplex C ℤ} {P : D.Optic Cpt}
    (S : P.Repair L R.head) (T : D.Knife R)

lemma toA_from (i) : (D.s i).From r.ν (S.toA i) :=
  (D.ι_from i).pre _

@[reassoc]
lemma diff_toA (i) :
    S.diff i ≫ S.toA (i+1) =
    (S.sum i).fst ≫ S.cross i ≫ (D.high _).ι + S.toA i ≫ D.m i := by
  simp [diff,toA,BinSum.desc,Y_d,D.d_ι]

/-- Stage inclusion and projection. -/
def into (s i) : (R.slot s).term i ⟶ S.cx.X i :=
  (S.sum i).lift (R.slide s R.base i) (T.flow s i ≫ (D.high i).π)

def out (s i) : S.cx.X i ⟶ (R.slot s).term i :=
  (S.sum i).fst ≫ R.slide R.base s i + S.toA i ≫ T.view s i

@[reassoc] lemma into_fst (s i) :
    S.into T s i ≫ (S.sum i).fst = R.slide s R.base i :=
  BinSum.lift_fst ..

@[reassoc] lemma into_toA (s i) :
    S.into T s i ≫ S.toA i = T.flow s i := by
  rw [into,toA,BinSum.lift_snd_assoc,assoc,SharedCat.IdemSplit.π_ι,(T.from_flow ..).tail]

@[reassoc] lemma into_out (s t i) :
    S.into T s i ≫ S.out T t i = R.slide s t i := by
  rw [out,comp_add,into_fst_assoc,into_toA_assoc,T.rt,add_sub_cancel]

@[reassoc] lemma retract (s i) :
    S.into T s i ≫ S.out T s i = 𝟙 _ := by rw [into_out,Stack.slide_id]

instance (s i) : Mono (S.into T s i) := mono_of_mono_fac (S.retract ..)
instance (s i) : Epi (S.out T s i) := epi_of_epi_fac (S.retract ..)

@[reassoc] lemma slide_into {s t} (h : s ≤ t) (i) :
    R.slide s t i ≫ S.into T t i = S.into T s i :=
  S.hom_ext _ _ (by simp [into_fst,R.slide_to_base]) (by simp [into_toA,T.flow_slide h])

@[reassoc] lemma out_slide {s t} (h : s ≤ t) (i) :
    S.out T t i ≫ R.slide t s i = S.out T s i := by
  simp [out,R.slide_base,T.view_slide h]

@[reassoc] lemma out_base (s i) :
    S.out T s i ≫ R.slide s R.base i = (S.sum i).fst := by
  simp [out,R.slide_base,T.view_zero]
  exact comp_id _

@[reassoc] lemma out_flow (s i) :
    S.out T s i ≫ T.flow s i = S.toA i ≫ (D.s i).band r.ν (max r.ν s) := by
  simp [out,T.flow_zero,T.see]

section
variable {W : C} {i s}

lemma out_zero (x : W ⟶ S.cx.X i) :
    x ≫ S.out T s i = 0 ↔
    x ≫ (S.sum i).fst = 0 ∧ (D.s _).From s (x ≫ S.toA i) := by
  have h₀ := (S.toA_from _).pre x
  constructor
  · intro h
    refine ⟨by rw [← out_base S T s, ← assoc,h,zero_comp],?_⟩
    have e := h =≫ T.flow s i
    rw [assoc,out_flow, ← assoc, Trim.band,comp_sub,h₀.tail,zero_comp,sub_eq_zero] at e
    exact Trim.From.mono e.symm (le_max_right ..)
  · rintro ⟨h,h'⟩
    rw [out,comp_add, reassoc_of% h, zero_comp,zero_add, ← assoc,T.view_high]
    rcases max_choice r.ν s with e|e <;> rwa [e]

lemma factor (hs : r.ν ≤ s) (x : W ⟶ S.cx.X i) :
    x ≫ S.out T s i ≫ S.into T s i = x ↔ (D.s _).Below s (x ≫ S.toA i) := by
  constructor
  · intro h
    rw [← h,assoc, assoc,into_toA]
    exact ((T.below_flow hs _).pre _).pre _
  · intro h
    apply S.hom_ext
    · simp [into_fst,out_base]
    · rw [assoc, assoc,into_toA,out_flow,max_eq_right hs, ← assoc, Trim.band, comp_sub,
          ((S.toA_from i).pre x).tail,h.tail,sub_zero]

lemma diff_low {t} (x : W ⟶ S.cx.X i)
    (low : (D.s _).Below s (x ≫ S.toA i))
    (h : s + 7*r.T ≤ t) (ha : r.a ≤ t) :
    (D.s _).Below t (x ≫ S.diff i ≫ S.toA _) := by
  rw [diff_toA, comp_add, ← assoc x (S.toA i)]
  refine Trim.Below.add (?_) (((D.flight i).low low).mono h)
  refine Trim.Below.mono ?_ ha
  simp [Trim.Below,cross,S.crack.bounded]

lemma diff_zero (x : W ⟶ S.cx.X i) (hx : x ≫ S.out T s i = 0) :
    x ≫ S.diff i ≫ S.out T s (i+1) = 0 := by
  obtain ⟨z,high⟩ := (S.out_zero ..).mp hx
  rw [← assoc,out_zero]
  refine ⟨by simp [diff_fst], ?_⟩
  rw [assoc,diff_toA, comp_add,reassoc_of% z,zero_comp,zero_add, ← assoc]
  exact ((D.flight _).high high).mono (by simp)

end


def cut (s i) : (R.slot s).term i ⟶ (R.slot s).term (i+1) :=
  S.into T s i ≫ S.diff i ≫ S.out T s (i+1)

@[reassoc]
lemma out_cut (s i) :
    S.out T s i ≫ S.cut T s i = S.diff i ≫ S.out T s (i+1) := by
  have h := S.diff_zero T (S.out T s i ≫ S.into T s i - 𝟙 _) (s := s) (by simp [retract])
  rwa [sub_comp,assoc,id_comp,sub_eq_zero] at h

lemma cut_sq (s i) :
    S.cut T s i ≫ S.cut T s (i+1) = 0 := by
  rw [← cancel_epi (S.out T s i),out_cut_assoc,out_cut,diff_sq_assoc,zero_comp,comp_zero]

@[reassoc]
lemma cut_formula (s i) :
    S.cut T s i =
      R.slide s R.base i ≫ S.cross i ≫ (D.high _).ι ≫ T.view s _
      + T.flow s i ≫ D.m i ≫ T.view s _ := by
  rw [cut,out,comp_add,diff_fst_assoc,zero_comp,zero_add,diff_toA_assoc]
  simp [into_toA_assoc,into_fst_assoc]

lemma cut_pad (s) : S.cut T s 0 = 0 := by
  rw [cut_formula,T.flow_pad,S.cross_zero (by decide),zero_comp,comp_zero,zero_comp]
  exact zero_add _

lemma cut_trunc {s t} (h : s ≤ t) (i) :
    S.cut T t i ≫ R.slide t s _ = R.slide t s i ≫ S.cut T s i := by
  rw [← cancel_epi (S.out T t i),out_cut_assoc,out_slide _ _ h,
    out_slide_assoc _ _ h,out_cut]

@[reassoc] lemma into_diff {s t} (hs : R.base ≤ s) (h : s + R.gain ≤ t) (i) :
    S.into T s i ≫ S.diff i =
    R.slide s t i ≫ S.cut T t i ≫ S.into T t (i+1) := by
  have lo : r.ν ≤ s := T.floor ▸ hs
  have hi : r.a ≤ t := T.gain.trans ((add_le_add hs le_rfl).trans h)
  have k : (D.s _).Below t ((S.into T s i ≫ S.diff i) ≫ S.toA _) := by
    rw [assoc]
    refine S.diff_low (s := s) _ ?_ ?_ hi
    · rw [into_toA]; exact T.below_flow lo _
    · have g := T.gain; rw [T.floor] at g; radii r
  rw [← (S.factor T (by radii r) _).mpr k, assoc, ← out_cut_assoc, into_out_assoc]

lemma reach {s t u} (hs : R.base ≤ s) (h : s + R.gain ≤ t) (i) :
    R.slide s u i ≫ S.cut T u i =
    R.slide s t i ≫ S.cut T t i ≫ R.slide t u (i+1) := by
  rw [← S.into_out T s u, assoc,out_cut,S.into_diff_assoc T hs h,into_out]

lemma small_step {s t i} {W} (x : W ⟶ (R.slot t).term i)
    (h : x ≫ R.slide t s i = 0) (near : t ≤ s + 8) :
    x ≫ (S.cut T t i - (R.slot t).d0 i) = 0 := by
  obtain ⟨z,m⟩ := (S.out_zero T (s := s) (x ≫ S.into T t i)).mp
    (by rwa [assoc, into_out])
  rw [assoc,into_fst] at z
  rw [assoc,into_toA] at m
  have hm : (D.s i).From (max r.ν s) (x ≫ T.flow t i) := by
    rcases max_choice r.ν s with e|e
    · rw [e]; exact (T.from_flow ..).pre _
    · rwa [e]
  have hz := T.view_high (s := t) _
    ((T.gap _ _ (le_max_left ..) _ _ hm).mono (by
      rcases max_choice r.ν t with e|e <;> rw [e] <;>
        linarith [le_max_left r.ν s,le_max_right r.ν s]))
  rw [comp_sub,sub_comp,assoc,assoc,assoc,assoc, ← T.dia_assoc,T.rt,
      Stack.slide_id,comp_sub,comp_id, comp_sub,
      ← R.slide_d0_assoc,reassoc_of% z,zero_comp,sub_zero] at hz
  rwa [comp_sub,cut_formula,comp_add,reassoc_of% z,zero_comp,zero_add]

lemma gap {s t} (h : s ≤ t) (near : t ≤ s + 8) (i) :
    (𝟙 _ - R.slide t s i ≫ R.slide s t i) ≫ (S.cut T t i - (R.slot t).d0 i) = 0 :=
  S.small_step T _ (by simp [R.slide_ret h]) near

@[reassoc] lemma put_germ_out (s i) :
    (D.includeK ≫ S.put).f i ≫ S.out T s i = 0 := by
  rw [S.out_zero]
  change (D.ins _ ≫ (S.sum i).inr) ≫ _ = _ ∧ (D.s _).From s ((D.ins _ ≫ (S.sum i).inr) ≫ _)
  constructor
  · simp
  · rw [toA,assoc,reassoc_of% (S.sum i).inr_snd,D.ins_ι]
    exact (D.s _).germ.high s

/-- Activation data at a stage. -/
structure Spark (s : ℝ) (u : R.J ⟶ (R.slot s).term 1) : Prop where
  root : u ≫ R.lieπ s = 𝟙 _
  cycle : u ≫ S.cut T s 1 = 0

/-- Verify an activation on a lifted Lie cocycle:
take a meromorphic or compact representative after epic base change,
with differential vanishing after omitting the germ kernel. -/
lemma spark {s W} (e : W ⟶ R.J) [Epi e] (x : W ⟶ Cpt.X 1)
    (χ : R.J ⟶ (R.slot s).term 1)
    (head : x ≫ S.low.f 1 ≫ S.col.v.f 1 = e ≫ R.root.hom)
    (row : x ≫ P.ray r.ν 1 ≫ T.view s 1 = e ≫ χ)
    (dy : x ≫ Cpt.d 1 2 ≫ S.patch.f 2 ≫ S.out T s 2 = 0) :
    S.Spark T s (R.plant s + χ) := by
  have comp : e ≫ (R.plant s + χ) = x ≫ S.patch.f 1 ≫ S.out T s 1 := by
    rw [out,comp_add,comp_add,comp_add,patch_fst_assoc,reassoc_of% head,
        toA,assoc,reassoc_of% S.patch_one,P.aim_ι_assoc,row]
    erw [show _ = _ from R.plant_slide R.base s]
  constructor
  · rw [← cancel_epi e,reassoc_of% comp, ← R.slide_lieπ s R.base, out_base_assoc,
        patch_fst_assoc,reassoc_of% head]
    exact e ≫= R.root.hom_inv_id
  · rw [← cancel_epi e,reassoc_of% comp,out_cut, ← cx_d,S.patch.comm_assoc]
    exact dy.trans (comp_zero ..).symm

@[instance_reducible]
def reactor (u : ∀ s, R.J ⟶ (R.slot s).term 1)
    (h : ∀ s, S.Spark T s (u s)) : Reactor R where
  d := S.cut T
  sq := S.cut_sq T
  pad := S.cut_pad T
  trunc := S.cut_trunc T
  reach hs h' _ := S.reach T hs h'
  gap := S.gap T
  zeta := u
  zeta_lieπ s := (h s).root
  zeta_d s := (h s).cycle

end Optic.Repair
end Deck

/-- Finite-stage recipe, to be carried out in the arithmetic
category. We check it by faithful realization into the category
where we do the repair.
-/
structure Fuel (R : Stack C) where
  /-- Slab activation (`[ν,s)` only). -/
  phase (s) : R.J ⟶ (R.slot s).term 1
  /-- Slab matrix on `[ν,s)`, ignoring the Lie part. -/
  coil (s i) : (R.slot s).term i ⟶ (R.slot s).term (i+1)

namespace Fuel

variable {R : Stack C} (N : Fuel R)

def zeta (s) : R.J ⟶ (R.slot s).term 1 := R.plant s + N.phase s

def feedback (s i) : (R.slot s).term i ⟶ (R.slot s).term i :=
  if h : i = 1 then h.symm.rec (R.lieπ s ≫ N.zeta s) else 0

lemma feedback_one (s) : N.feedback s 1 = R.lieπ s ≫ N.zeta s := rfl

def d (s i) : (R.slot s).term i ⟶ (R.slot s).term (i+1) :=
  (𝟙 _ - N.feedback s i) ≫ N.coil s i

lemma d_coil (s) {i} (h : i ≠ 1) : N.d s i = N.coil s i := by
  simp [d,feedback,h]

def Valid : Prop := ∃ r : Reactor R, N.d = r.d ∧ N.zeta = r.zeta

variable {N}

@[instance_reducible]
def Valid.make (h : N.Valid) : Reactor R where
  d := N.d
  zeta := N.zeta
  sq := by obtain ⟨r,e,_⟩ := h; rw [e]; exact r.sq
  pad := by obtain ⟨r,e,_⟩ := h; rw [e]; exact r.pad
  trunc := by obtain ⟨r,e,_⟩ := h; rw [e]; exact r.trunc
  reach := by obtain ⟨r,e,_⟩ := h; rw [e]; exact r.reach
  gap := by obtain ⟨r,e,_⟩ := h; rw [e]; exact r.gap
  zeta_lieπ := by obtain ⟨r,_,e⟩ := h; rw [e]; exact r.zeta_lieπ
  zeta_d := by obtain ⟨r,e,f⟩ := h; rw [e,f]; exact r.zeta_d

variable (N) {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]

@[instance_reducible]
def image : Fuel (R.image F) where
  phase s := F.map (N.phase s)
  coil s i := F.map (N.coil s i)

lemma map_zeta (s) : F.map (N.zeta s) = (N.image F).zeta s := by
  rw [zeta,F.map_add, Stack.map_plant]
  rfl

lemma map_feedback (s i) :
    F.map (N.feedback s i) = (N.image F).feedback s i := by
  by_cases h : i = 1
  · subst i; rw [feedback_one,F.map_comp,R.map_lieπ, map_zeta]; rfl
  · simp [feedback,h]

lemma map_d (s i) :
    F.map (N.d s i) = (N.image F).d s i := by
  rw [d,F.map_comp,F.map_sub,F.map_id,map_feedback]
  rfl

variable {N F}

lemma reflect [F.Faithful] (h : (N.image F).Valid) : N.Valid :=
  ⟨{
    d := N.d
    zeta := N.zeta
    sq s i := F.map_injective (by
      rw [F.map_zero,F.map_comp,N.map_d,N.map_d]; exact h.make.sq _ _)
    pad s := F.map_injective (by rw [F.map_zero,N.map_d]; exact h.make.pad _)
    trunc u i := F.map_injective (by
      simp only [F.map_comp,N.map_d,R.map_slide]
      exact h.make.trunc u i)
    reach u v w i := F.map_injective (by
      simp only [F.map_comp,N.map_d,R.map_slide]
      exact h.make.reach u v w i)
    gap u v i := F.map_injective (by
      simp only [F.map_zero,F.map_comp,F.map_sub,F.map_id,N.map_d,R.map_slide,Slots.map_d0]
      exact h.make.gap u v i)
    zeta_lieπ s := F.map_injective (by
      rw [F.map_id,F.map_comp,N.map_zeta,R.map_lieπ]; exact h.make.zeta_lieπ s)
    zeta_d s := F.map_injective (by
      rw [F.map_zero,F.map_comp,N.map_d,N.map_zeta]; exact h.make.zeta_d s)
  }, rfl, rfl⟩

end Fuel

namespace Deck.Knife
variable {r : Radii} {X K : CochainComplex C ℤ} {D : Deck r X K}
    {R : Stack C} (T : D.Knife R)

def run (s i) := T.flow s i ≫ D.m i ≫ T.view s _

/-- Compute the slab matrix via a finite input lift. -/
lemma run_lift (s i) (f : (R.slot s).term i ⟶ X.X i)

    (row : f ≫ (D.s i).p ≫ (D.s i).band r.o (max r.ν s) = T.flow s i) :
    f ≫ X.d i (i+1) ≫ (D.s _).p ≫ T.view s _ = T.run s i := by
  rw [run,← row,assoc,assoc, ← T.band_view s (i+1),
      (D.flight i).band_assoc (by radii r) (le_max_left ..) (by simp),
      D.p_m_assoc, (D.s _).tail_band_assoc (by radii r) (le_max_left ..)]

end Deck.Knife

namespace Deck.Optic.Repair
variable {r : Radii} {X K : CochainComplex C ℤ} {D : Deck r X K}
    {R : Stack C} {Cpt L : CochainComplex C ℤ} {P : D.Optic Cpt}
    (S : P.Repair L R.head) (T : D.Knife R)

/-- Verification criteria for the finite recipe. -/
structure Heat (N : Fuel R) : Prop where
  run s i : N.coil s i = T.run s i
  spark s : S.Spark T s (N.zeta s)

namespace Heat
variable {S T} {N : Fuel R} (h : S.Heat T N)
include h

lemma match_d (s i) : N.d s i = S.cut T s i := by
  by_cases hi : i = 1
  · subst i
    let x := 𝟙 _ - R.lieπ s ≫ N.zeta s
    have hx : x ≫ R.slide s R.base 1 = 0 := by
      rw [← R.base_plant]
      simp [x,reassoc_of% (h.spark s).root]
    have e : x ≫ S.cut T s 1 = S.cut T s 1 := by
      unfold x
      rw [sub_comp,id_comp,assoc,(h.spark s).cycle,comp_zero,sub_zero]
    rw [← e,cut_formula,comp_add,reassoc_of% hx,zero_comp]
    refine Eq.trans ?_ (zero_add _).symm
    rw [Fuel.d,h.run]
    rfl
  · rw [N.d_coil _ hi,h.run,cut_formula,S.cross_zero hi,zero_comp,comp_zero,zero_add]
    rfl

lemma valid : N.Valid :=
  ⟨S.reactor T _ h.spark,funext fun s => funext (h.match_d s),rfl⟩

end Heat
end Deck.Optic.Repair

namespace Gear
open P3.Paired

variable {r : Radii} {X K : Pair C ℤ} {x : Sums X.R} {k : Sums K.R}
  (G : Gear r X K x k)

/-- Knife input lane by lane. -/
structure Blade (R : Stack C) where
  floor : R.base = r.ν
  gain : r.a ≤ R.base + R.gain
  flow (s i) : (R.slot s).lane i ⟶ G.slot.lane i
  view (s i) : G.slot.lane i ⟶ (R.slot s).lane i
  flow_lie s : flow s 0 = 0
  view_lie s : view s 0 = 0
  rt {i} : i ≠ 0 → ∀ s t, flow s i ≫ view t i = R.move s t i
  see (s i) : view s i ≫ flow s i = (G.lane i).band r.ν (max r.ν s)

variable {G} {R : Stack C}

@[instance_reducible]
def Blade.knife (b : G.Blade R) : G.deck.Knife R where
  floor := b.floor
  gain := b.gain
  flow s := (R.slot s).dia G.slot (b.flow s)
  view s := G.slot.dia (R.slot s) (b.view s)
  bare := G.slot.d0
  dia s i := ((R.slot s).d0_dia _ _ _).symm
  gap := G.gap
  rt s t i := by
    rw [Slots.dia_dia, Stack.slide, Stack.slide, Stack.slide, Slots.dia_dia, ← Slots.dia_sub]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst j; rw [← cancel_epi (R.lie s).hom]; simp [b.flow_lie]
    rw [b.rt hj, (R.base_lane hj).eq_of_src (R.move R.base t j) 0, comp_zero, sub_zero]
  see s i := by
    simp only [Slots.dia_dia,b.see]
    exact (Scan.duo_band ..).symm
  flow_zero s i := by
    rw [Stack.slide, Slots.dia_dia, ← (R.slot R.base).dia_zero G.slot]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst j; rw [b.flow_lie,comp_zero]
    · exact (R.base_lane hj).eq_of_src ..
  view_zero s i := by
    rw [Stack.slide, Slots.dia_dia, ← G.slot.dia_zero (R.slot R.base)]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst j; rw [b.view_lie,zero_comp]
    · exact (R.base_lane hj).eq_of_tgt ..

end Gear

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
