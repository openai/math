module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Controlled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Climate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Kit

/-!
# Archimedean presentation

From archimedean comparison to the setting of the arithmetic
torsion comparison. Also control of the residue pivot: unipotence
away from the Lie lane, and period columns on that lane.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Graph

open P3 Vol Paired Depth Rec Fold Compare

open P2 Shore Log

variable {R : Realization}

/-! ## Rays -/

section

variable {A B : Fog R}

lemma ray_id (p : Sunny A) : rayMap p (𝟙 _) = 𝟙 _ :=
  congrArg (unmix _) ((veil R).map_id _)

lemma ray_zero (p : Sunny A) : rayMap p (0 : A ⟶ B) = 0 :=
  congrArg (unmix _) ((veil R).map_zero ..)

lemma ray_sub (p : Sunny A) (f g : A ⟶ B) :
    rayMap p (f - g) = rayMap p f - rayMap p g :=
  congrArg (unmix _) ((veil R).map_sub)

lemma ray_obj_zero (p : Sunny A) (h : IsZero A) : IsZero (rayObj A) := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  rw [← ray_id p,h,ray_zero]

def rayIso (p : Sunny A) (q : Sunny B) (e : A ≅ B) : rayObj A ≅ rayObj B where
  hom := rayMap p e.hom
  inv := rayMap q e.inv
  hom_inv_id := by rw [← rayMap_comp,e.hom_inv_id,ray_id]
  inv_hom_id := by rw [← rayMap_comp,e.inv_hom_id,ray_id]

lemma ray_pow (p : Sunny A) (f : End A) (n : ℕ) :
    rayMap p (f^n).asHom = ((show End _ from rayMap p f)^n).asHom := by
  induction n with
  | zero => simpa using ray_id p
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (rayMap_comp p p _ _).trans (congrArg (_ ≫ ·) ih)

variable {X Y Z : Slots (Fog R)} (x : SunnySlots X) (y : SunnySlots Y)
  (z : SunnySlots Z) (f : Layers X Y Z)

abbrev rayLayers : Layers (raySlots x) (raySlots y) (raySlots z) :=
  ⟨fun i => rayFrame (x.lane i) (y.lane i) (z.lane i) (f.lane i)⟩

lemma ray_seat (i) :
    rayFrame (x.term i) (y.term i) (z.term i) (f.seat i) =
      (rayLayers x y z f).seat i := by
  rw [rayFrame,Layers.image_seat]
  rfl

end

namespace Roc

section
variable {P : Probe.{0}} [P.Saturated]
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} [T.Law] [T.RankComplete] [T.integral.RankComplete]
  {F : C ⥤ Lat P} [F.Additive] {S : Stack (RCat T .H)} {q : Reactor S} {L : Loft q}
  {ι : Type} [Fintype ι] {W : SCat T .H}
  (a : Roc ι W L) (p : IEmbed T (Lat.tameSys P) F)

lemma glider_porch : (a.glider p).Porch where
  door := ⟨a.cost.sunnyP.lane,a.cost.sunnyP.term⟩
  bead := ⟨(a.cost.reactor.sunny _).lane,(a.cost.reactor.sunny _).term⟩
  yard := ⟨a.cost.sunny.lane,a.cost.sunny.term⟩
  left i := clean_of ((p).rowFrame (a.cost.P.row.sum i))
  right := (p).easySlots (a.cost.reactor.slot _)
  whole i := clean_of ((p).rowFrame (a.cost.slot.row.sum i))
  dev := (a.glider_dev p).congr (fun i => by rw [Functor.map_sub,Slots.map_d0])

end

variable {S : Stack (Fog R)} {q : Reactor S} {L : Loft q}
  {ι : Type} [Fintype ι] {W : SCat R.W.tameΛ .H} (a : Roc ι W L)
  {Y : Pair (ArchSea R) ℤ} (K : ArchKit a.cost Y)

local notation "ball" => index R.W_isControlled

abbrev launch := a.glider ball

lemma porch : a.launch.Porch := a.glider_porch ball

abbrev rayDoor := raySlots a.cost.sunnyP
abbrev rayBead := raySlots (a.cost.reactor.sunny L.start)
abbrev rayYard := raySlots a.cost.sunny

abbrev sunroom := rayLayers a.cost.sunnyP (a.cost.reactor.sunny _) a.cost.sunny L.legs

abbrev rise : Rising a.rayYard :=
  fun i => rayMap (a.cost.sunny.term i) (L.vert.d i)


/-! ### Augmentation in local coordinates -/

local notation "π" => SCat.forget R.W.tameΛ Regime.H

/-- Local coordinates in propagation spaces. -/
structure Horizon (_ : Roc ι W L) where
  sj : Sunny S.J
  sw : Sunny ((π).obj W)
  pillar : Fixture ι (rayObj ((π).obj W)) (rayObj S.J)

/-- The Lie basis goes into degree zero via the right leg. -/
def balcony : a.stack.J ≅ a.X.term 0 :=
  letI := (a.base.seat 0).isIso_inr a.zeroD
  a.stack.foot L.start ≪≫ asIso (a.base.seat 0).inr

variable (H : a.Horizon)

abbrev elevation : rayObj S.J ≅ a.rayYard.term 0 :=
  rayIso H.sj (a.cost.sunny.term 0) ((π).mapIso a.balcony)

abbrev scaffold := H.pillar.post (a.elevation H)
abbrev beam (i : ι) := rayMap H.sw (a.mark i)

/-- The local augmented column realizes the marks on the Lie basis. -/
def risen : Rising a.rayYard :=
  Function.update a.rise 0 ((a.scaffold H).desc (a.beam H))

lemma risen_ne (i) (e : i ≠ 0) : a.risen H i = a.rise i :=
  Function.update_of_ne e ..

lemma col_risen (i) :
    H.pillar.col i ≫ (a.elevation H).hom ≫ a.risen H 0 = a.beam H i := by
  rw [risen, Function.update_self, ← Category.assoc]
  exact (a.scaffold H).col_desc ..

lemma risen_sq : Square (a.risen H) := by
  intro i
  rcases lt_trichotomy i 0 with e|rfl|e
  · exact (ray_obj_zero (a.cost.sunny.term _) ((π).map_isZero (a.negX e))).eq_of_src ..
  · rw [a.risen_ne H (0+1) (by decide), risen, Function.update_self]
    apply (a.scaffold H).col_ext
    intro i
    erw [Fixture.col_desc_assoc, comp_zero, beam, rise, ← rayMap_comp, a.cycle, ray_zero]
  · rw [a.risen_ne H i e.ne', a.risen_ne H _ (by omega),
      rise, rise, ← rayMap_comp, L.vert.sq, ray_zero]

abbrev dawn : a.launch.Dawn where
  sky := a.porch.yard
  d := a.risen H
  sq := a.risen_sq H
  unchanged i e := by
    rw [a.risen_ne H i e]
    rfl

/-! ### Archimedean shear with augmented column -/

lemma ray_zeroD : IsZero (a.rayDoor.term 0) :=
  ray_obj_zero (a.cost.sunnyP.term 0) ((SCat.forget ..).map_isZero a.zeroD)

lemma steered (i) : K.frame i = steer (a.sunroom.seat i) (K.shear i) :=
  congrArg (steer · (K.shear i)) (ray_seat ..)

@[instance_reducible]
def openWindow : Skew a.sunroom a.rise where
  m := K.shear
  d := K.d
  r i := rayMap ((a.cost.reactor.sunny _).term i) (q.d L.start i)
  kernel i := by rw [← steered,← steered]; exact K.kernel_chain i
  proj i := by rw [← steered,← steered]; exact K.π_chain i

abbrev window : Skew a.sunroom (a.risen H) :=
  (a.openWindow K).change (a.risen_ne H) a.ray_zeroD

abbrev stance : a.porch.Stance (a.dawn H) := a.window K H

lemma kernel :
    (a.stance K H).port (a.dawn H).sq = K.kernel := rfl

lemma fast :
    FastSlots a.porch.door.bright.term a.porch.bead.bright.term (a.stance K H).m :=
  K.shear_fast

lemma window_seat (i) : K.frame i = (a.window K H).seat i := a.steered K i

lemma window_r (i) (e : i ≠ 0) :
    (a.window K H).r i = rayMap ((a.cost.reactor.sunny _).term i) (q.d L.start i) :=
  (a.openWindow K).change_r _ _ e

abbrev glass (i : ℤ) : a.rayBead.lane i ⟶ a.rayBead.lane i :=
  (a.rayBead.sum i).inr ≫ (a.window K H).r i ≫ πecho a.rayBead.sum i

lemma glass_ne (i) (e : i ≠ 0) :
    a.glass K H i = rayMap ((a.cost.reactor.sunny _).lane i) ((q.pair L.start).blocks.p i) := by
  rw [glass,window_r _ _ _ _ e]
  change _ = rayMap _ (((S.slot L.start).sum i).inr ≫ _ ≫ πecho _ i)
  rw [rayMap_comp _ ((a.cost.reactor.sunny _).term i),
    rayMap_comp _ ((a.cost.reactor.sunny _).term _),ray_πecho]
  rfl

lemma glass_unipotent : ∃ m : ℕ, 0 < m ∧ ∀ i, i ≠ 0 →
    (show End _ from a.glass K H i - 𝟙 _)^m = 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (L.start - S.base)
  refine ⟨k+1, k.succ_pos, fun i hi => ?_⟩
  rcases hi.lt_or_gt with h|h
  · exact (ray_obj_zero ((a.cost.reactor.sunny _).lane i)
      (S.neg _ h)).eq_of_src _ _
  let b := (a.cost.reactor.sunny L.start).lane i
  have e := q.turn_pow L.start h (k+1)
    (by push_cast; linarith)
  have e' : (-q.turn L.start i)^(k+1) = 0 := by
    rw [show -q.turn L.start i = -1 * q.turn L.start i by simp,
      ((Commute.one_left _).neg_left).mul_pow,e,mul_zero]
  erw [a.glass_ne K H i hi, ← ray_id b, ← ray_sub,
    show (q.pair L.start).blocks.p i - 𝟙 _ = (-q.turn L.start i).asHom by
      exact (neg_sub ..).symm]
  exact ((ray_pow b _ _).symm.trans (congrArg (rayMap b) e')).trans (ray_zero _)

variable (sj : Sunny S.J)

abbrev rayLie : rayObj S.J ≅ a.rayBead.lane 0 :=
  rayIso sj ((a.cost.reactor.sunny _).lane _) (S.lie _)

abbrev glassLie := (a.rayLie sj).hom ≫ a.glass K H 0 ≫ (a.rayLie sj).inv

lemma ray_foot :
    rayMap sj (S.foot L.start).hom = (a.rayLie sj).hom ≫ (a.rayBead.sum 0).inr :=
  rayMap_comp sj ((a.cost.reactor.sunny _).lane _) _ _

lemma ray_lieπ :
    rayMap ((a.cost.reactor.sunny _).term 1) (S.lieπ L.start) =
      πecho a.rayBead.sum 0 ≫ (a.rayLie sj).inv := by
  erw [Stack.lieπ, rayMap_comp _ ((a.cost.reactor.sunny _).lane _), ray_πecho]; rfl


lemma balcony_eq :
    (π).map a.balcony.hom = (S.foot L.start).hom ≫ (L.legs.seat 0).inr := by
  change (π).map ((a.stack.foot L.start).hom ≫ _) = _
  have e : (π).map (a.stack.foot L.start).hom = (S.foot L.start).hom :=
    congrArg Iso.hom (a.stack.map_foot π L.start)
  rw [Functor.map_comp, e, ← a.forget_seat]
  rfl

lemma elevation_eq :
    (a.elevation H).hom =
      (a.rayLie H.sj).hom ≫ (a.rayBead.sum 0).inr ≫ ((a.window K H).seat 0).inr := by
  have e : rayMap ((a.cost.reactor.sunny _).term 0) (L.legs.seat 0).inr =
      ((a.window K H).seat 0).inr :=
    congrArg SumFrame.inr (ray_seat a.cost.sunnyP (a.cost.reactor.sunny _) a.cost.sunny L.legs 0)
  change rayMap H.sj ((π).map a.balcony.hom) = _
  rw [balcony_eq, rayMap_comp _ ((a.cost.reactor.sunny _).term 0), e,
    a.ray_foot H.sj, Category.assoc]

lemma period (i) :
    H.pillar.col i ≫ a.glassLie K H H.sj = K.letter H.sw (a.mark i) := by
  rw [glassLie,glass,← (a.window K H).r_exp, ArchKit.letter,
    a.ray_lieπ H.sj,a.window_seat K H]
  have e := a.col_risen H i
  rw [a.elevation_eq K H] at e
  simp only [Category.assoc] at *
  exact (reassoc_of% e) _

end Roc

/-! ## The spotlight at the Lie pivot -/

namespace Dot

variable {P : Probe} [P.Saturated] {x y : Ban ℝ P}

def cx (f : dot x ⟶ dot y) : x.complex ⟶ y.complex :=
  (val f).complex

lemma cx_comp {z : Ban ℝ P} (f : dot x ⟶ dot y) (g : dot y ⟶ dot z) :
    cx (f ≫ g) = cx f ≫ cx g := by
  rw [cx, Dot.comp]
  exact (Ban.complexify P).map_comp ..

lemma cx_id : cx (𝟙 (dot x)) = 𝟙 _ := by
  rw [cx, Dot.id]
  exact (Ban.complexify P).map_id _

instance (f : dot x ⟶ dot y) [IsIso f] : IsIso (cx f) :=
  ⟨cx (inv f), by rw [← cx_comp,IsIso.hom_inv_id,cx_id],
    by rw [← cx_comp,IsIso.inv_hom_id,cx_id]⟩

lemma cx_sub (f g : dot x ⟶ dot y) : cx (f-g) = cx f - cx g :=
  ((Ban.complexify P).map_sub (f := val f) (g := val g))

lemma cx_pow (f : End (dot x)) (n : ℕ) :
    cx (f^n).asHom = ((show End _ from cx f)^n).asHom := by
  induction n with
  | zero => simpa using (cx_id (x := x))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (cx_comp ..).trans (congrArg (_ ≫ ·) ih)

lemma cx_zero : cx (0 : dot x ⟶ dot y) = 0 :=
  (Ban.complexify P).map_zero x y

lemma cx_unipotent (f : dot x ⟶ dot x) {n : ℕ}
    (e : (show End _ from f - 𝟙 _)^n = 0) :
    (show End _ from cx f - 𝟙 _)^n = 0 := by
  erw [← cx_id, ← cx_sub]
  exact ((cx_pow _ _).symm.trans (congrArg cx e)).trans cx_zero

def Glow (f : dot x ⟶ dot x) (r : ℝ) :=
  IsIso f ∧ Dyad.L (cx f) = 2 * r

lemma Glow.next (e : dot x ≅ dot y) {g : dot y ⟶ dot y} {r : ℝ}
    (h : Glow (e.hom ≫ g ≫ e.inv) r) : Glow g r := by
  obtain ⟨hi,m⟩ := h
  have t : e.hom ≫ g = (e.hom ≫ g ≫ e.inv) ≫ e.hom := by simp
  refine ⟨?_,(Dyad.L_iso (cx e.hom) (by rw [← cx_comp, ← cx_comp,t])).symm.trans m⟩
  simpa using (inferInstance : IsIso (e.inv ≫ (e.hom ≫ g ≫ e.inv) ≫ e.hom))

lemma highlight_of
    (X : ℤ → Ban ℝ P) (z : Blocks (Dot.row X))
    (finite : (X 0).Finite) {r : ℝ} (h : Glow (z.p 0) r)
    (unipotent : ∃ m : ℕ, 0 < m ∧ ∀ i, i ≠ 0 → (show End _ from z.p i - 𝟙 _)^m = 0) :
    Highlight (X := fun i => (X i).complex) (z.map (PropCat.complexify P)) (2*r) := by
  obtain ⟨hi,m⟩ := h
  obtain ⟨n,hn,u⟩ := unipotent
  exact ⟨finite.complex, inferInstanceAs (IsIso (Dot.cx (z.p 0))), m,
    n,hn,fun i e => Dot.cx_unipotent (z.p i) (u i e)⟩

end Dot

namespace Roc

variable {S : Stack (Raw R.W.Λ)} {q : Reactor (S.image (RCat.core R.W.tameΛ .H))} {L : Loft q}
  {ι : Type} [Fintype ι] {W : SCat R.W.tameΛ .H} (a : Roc ι W L)
  {Y : Pair (ArchSea R) ℤ} (K : ArchKit a.cost Y)
  (H : a.Horizon)

abbrev atDot (x : Raw R.W.Λ) := (R.W.eval.obj x).arch
abbrev granule (x : Raw R.W.Λ) := dot (atDot x)
abbrev grains (_ : Roc ι W L) (i : ℤ) := atDot ((S.slot L.start).lane i)

abbrev spark : granule S.J ⟶ granule S.J :=
  a.glassLie K H (fun _ => le_refl _)

abbrev glint (i) : dot (a.grains i) ⟶ dot (a.grains i) :=
  a.glass K H i

abbrev gloss : granule S.J ≅ dot (a.grains 0) :=
  a.rayLie (fun _ => le_refl _)

lemma spark_eq :
    a.spark K H = a.gloss.hom ≫ a.glint K H 0 ≫ a.gloss.inv := rfl

lemma glow {r : ℝ} (h : Dot.Glow (a.spark K H) r) : Dot.Glow (a.glint K H 0) r :=
  Dot.Glow.next (x := atDot S.J) a.gloss ((a.spark_eq K H) ▸ h)


lemma spot {r : ℝ} (h : Dot.Glow (a.spark K H) r) (w : Speed) :
    Measure w (a.porch.right_up (a.stance K H)).blocks (-(2*r)) := by
  rw [← a.porch.right_map]
  exact (Dot.highlight_of a.grains ((a.window K H).resi (a.risen_sq H)).blocks
    (Lat.finite _) (a.glow K H h) (a.glass_unipotent K H)).measure w

variable {r : ℝ} (h : Dot.Glow (a.spark K H) r)
  {sl : Sleeve (a.seeds (index R.W_isControlled))}
  {b : a.Pack (index R.W_isControlled) sl} {tx : Telex (Lat.archFunctor R.sat)}
  (mt : b.Meridian (a.dawn H) tx)
include h mt

theorem overhead (ha : tx.tune.Returned) (t : Speed) :
    ∃ d : Winding (K.kernel.map (PropCat.complexify _)) t,
      Volume d.pair (2 * (tx.tune.shift + r)) := by
  rw [← a.kernel K H, a.porch.left_map, mul_add, ← sub_neg_eq_add]
  exact Pre.Porch.left_volume t (M := a.seeds (index R.W_isControlled)) (a := a.launch) a.porch
    (a.stance K H) (a.fast K H) mt ha (a.spot K H h t)

end Roc
end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
