module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadObj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Reduction step of the Honda criterion

Comparing coordinate arithmetic on a model with the Frobenius equation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Honda

open Common Sch PowerSeries CategoryTheory AlgebraicGeometry

section

variable {A B : Type} [CommRing A] [CommRing B] {ι : Type}

/-- Ring generators. -/
def Generates (a : A →+* B) (w : ι → B) : Prop :=
  ∀ (P : B → Prop),
    (∀ i, P (w i)) → (∀ x, P (a x)) →
    (∀ x y, P x → P y → P (x+y)) →
    (∀ x y, P x → P y → P (x*y)) →
    ∀ x, P x

lemma exists_generates (a : A →+* B) (ha : a.FiniteType) :
    ∃ (n : ℕ) (w : Fin n → B), Generates a w := by
  classical
  let := a.toAlgebra
  have : Algebra.FiniteType A B := ha
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  let e := (Fintype.equivFin (s : Type)).symm
  refine ⟨_,fun i => (e i).val,fun P hw ha hadd hmul x => ?_⟩
  have hx : x ∈ Algebra.adjoin A (s : Set B) := by rw [hs]; trivial
  refine Algebra.adjoin_induction (p := fun x _ => P x) ?_ ha (fun _ _ _ _ => hadd _ _)
    (fun _ _ _ _ => hmul _ _) hx
  intro y hy
  simpa using hw (e.symm ⟨y,hy⟩)

variable {a : A →+* B} {w : ι → B}

lemma Generates.shift (h : Generates a w) (b : ι → A) :
    Generates a (fun i => w i - a (b i)) := by
  intro P hw ha hadd hmul
  exact h P (fun i => by simpa using hadd _ _ (hw i) (ha (b i))) ha hadd hmul

lemma Generates.closed (h : Generates a w)
    {T : Type} [CommRing T] (f : B →+* T) (S : Subring T)
    (hw : ∀ i, f (w i) ∈ S) (ha : ∀ x, f (a x) ∈ S) :
    ∀ x, f x ∈ S :=
  h _ hw ha (by intro _ _ hx hy; rw [map_add]; exact add_mem hx hy)
    (by intro _ _ hx hy; rw [map_mul]; exact mul_mem hx hy)

lemma Generates.pushout (h : Generates a w)
    {A' B' : Type} [CommRing A'] [CommRing B'] {a' : A' →+* B'}
    {b : A →+* A'} {d : B →+* B'}
    (s : IsPushout (CommRingCat.ofHom b) (CommRingCat.ofHom a)
      (CommRingCat.ofHom a') (CommRingCat.ofHom d)) :
    Generates a' (fun i => d (w i)) := by
  intro P hw ha hadd hmul
  have sq : a'.comp b = d.comp a := congrArg (·.hom) s.w
  let S : Subring B' := {
    carrier := {x | P x}
    add_mem' := hadd _ _
    mul_mem' := hmul _ _
    zero_mem' := by simpa using ha 0
    one_mem' := by simpa using ha 1
    neg_mem' := by intro x hx; simpa using hmul _ _ (ha (-1)) hx }
  let l := CommRingCat.ofHom (a'.codRestrict S ha)
  let r := CommRingCat.ofHom (d.codRestrict S (h.closed d S hw (fun x =>
    RingHom.congr_fun sq x ▸ ha (b x))))
  obtain ⟨f,hf,hg⟩ := s.exists_desc l r (by ext x; exact RingHom.congr_fun sq x)
  have : f ≫ CommRingCat.ofHom S.subtype = 𝟙 _ :=
    s.hom_ext (by rw [← Category.assoc,hf]; rfl)
      (by rw [← Category.assoc,hg]; rfl)
  intro x
  exact show x ∈ S by
    have e : S.subtype (f.hom x) = x :=
      RingHom.congr_fun (congrArg (·.hom) this) x
    rw [← e]
    exact (f.hom x).prop

end

variable {R A : Type} [CommRing R] [CommRing A]
variable {M : GS R} {r : R →+* ℚ} {G : GS ℚ}

/-- Chart, generators and generic chart. -/
structure Plate (e : M.bc r ≅ G) where
  c : M.space.AffChart
  origin : c.contains (0 : M.pt r)
  n : ℕ
  w : Fin n → c.S
  gen : Generates c.a w
  d : G.space.AffChart
  f : c.S →+* d.S
  push : IsPushout (CommRingCat.ofHom r) (CommRingCat.ofHom c.a)
    (CommRingCat.ofHom d.a) (CommRingCat.ofHom f)
  image : d.hom = (specBcPushout push).hom ≫ c.hom.bc r ≫ e.hom.space

theorem exists_plate (e : M.bc r ≅ G) [M.LocallyFiniteType] : Nonempty (Plate e) := by
  obtain ⟨c,hc⟩ := M.space.exists_affChart_contains (0 : M.pt r)
  obtain ⟨n,w,hw⟩ := exists_generates _ c.finiteType
  let := c.a.toAlgebra
  let := r.toAlgebra
  have s := CommRingCat.isPushout_tensorProduct R ℚ c.S
  let u := (specBcPushout s).hom ≫ c.hom.bc r ≫ e.hom.space
  refine ⟨c,hc,n,w,hw,⟨_,_,u.app _ (specId _),?_⟩,_,s,ofPt_specId u⟩
  rw [prop_probe_iff (@IsOpenImmersion),ofPt_specId]
  unfold u
  rw [scheme_comp,scheme_comp, Over.comp_left,Over.comp_left]
  have : IsOpenImmersion (c.hom.bc r).scheme.left :=
    prop_bc (@IsOpenImmersion) c.hom inferInstance r
  have : IsIso e.hom.space.scheme.left := (GS.isIso_scheme_iff e.hom).mpr inferInstance
  have : IsIso (specBcPushout s).hom.scheme.left :=
    (isIso_scheme_iff _).mpr inferInstance
  infer_instance

def showPt (e : M.bc r ≅ G) (a : ℚ →+* A) : M.pt (a.comp r) ≃+ G.pt a :=
  GS.isoPt e a

namespace Plate

variable {e : M.bc r ≅ G} (P : Plate e) {a : ℚ →+* A}

lemma image_app (e' : (spec P.d.a).pt a) :
    P.d.hom.app a e' =
      showPt e a (P.c.hom.app _ (isoPt (specBcPushout P.push) a e')) := by
  rw [P.image]; rfl

lemma contains (x : M.pt (a.comp r)) :
    P.d.contains (showPt e a x) ↔ P.c.contains x := by
  rw [P.d.contains_iff_range,P.c.contains_iff_range]
  constructor
  · rintro ⟨y,h⟩
    exact ⟨_, (showPt e a).injective ((P.image_app y).symm.trans h)⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (isoPt (specBcPushout P.push) a).surjective y
    exact ⟨z,(P.image_app z).trans (congrArg (showPt e a) hy)⟩

lemma lift {x : M.pt (a.comp r)} (h : P.c.contains x) :
    (P.d.lift ((P.contains x).mpr h)).comp P.f = P.c.lift h := by
  let y : (spec P.d.a).pt a := ⟨_,P.d.lift_a ((P.contains x).mpr h)⟩
  let z := isoPt (specBcPushout P.push) a y
  change z.val = _
  refine P.c.map_inj (hi := z.prop) (hj := P.c.lift_a h) ?_
  rw [P.c.map_lift]
  exact (showPt e a).injective ((P.image_app y).symm.trans (P.d.map_lift ((P.contains x).mpr h)))

def off (i : Fin P.n) := P.c.lift P.origin (P.w i)
def wd (i) := P.f (P.w i) - P.d.a (P.off i)

lemma coord {x : M.pt (a.comp r)} (h : P.c.contains x) (i) :
    P.d.coord (P.wd i) (showPt e a x) = P.c.lift h (P.w i) - a (P.off i) := by
  rw [P.d.coord_of_contains ((P.contains x).mpr h),wd,map_sub]
  exact congrArg₂ (· - ·) (RingHom.congr_fun (P.lift h) _) (RingHom.congr_fun (P.d.lift_a _) _)

def palette : Palette G where
  c := P.d
  origin := by rw [← map_zero (showPt e _),P.contains]; exact P.origin
  n := P.n
  w := P.wd
  centered i := by rw [← map_zero (showPt e _),P.coord (a := .id ℚ) (x := 0) P.origin]; exact sub_self _
  gen := (P.gen.pushout P.push).shift P.off

end Plate

variable {B : Type} [CommRing B]

lemma lift_pt {X : Sch R} (c : X.AffChart)
    {a : R →+* A} {b : R →+* B} (i : A →+* B)
    (hi : Function.Injective i) (hi' : i.comp a = b)
    {x : X.pt b} (hx : c.contains x)
    {κ : Type} {w : κ → c.S} (h : Generates c.a w)
    (hw : ∀ k, c.lift hx (w k) ∈ i.range) :
    ∃ y : X.pt a, c.contains y ∧ X.map i hi' y = x := by
  let e := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  have hb (z) : c.lift hx (c.a z) = i (a z) := RingHom.congr_fun ((c.lift_a hx).trans hi'.symm) z
  let f := (c.lift hx).codRestrict i.range (h.closed _ _ hw fun z => ⟨_,(hb z).symm⟩)
  let g := e.symm.toRingHom.comp f
  have eg : i.comp g = c.lift hx :=
    RingHom.ext fun z => congrArg Subtype.val (e.apply_symm_apply (f z))
  have hg : g.comp c.a = a :=
    RingHom.ext fun z => hi ((RingHom.congr_fun eg _).trans (hb z))
  exact ⟨_,c.contains_map_pt g hg,(X.map_map_eq eg _).trans (c.map_lift hx)⟩

lemma arc_base {a : R →+* A} {b : R →+* B} {i : A →+* B}
    (hi : i.comp a = b) :
    (PowerSeries.map i).comp (C.comp a) = C.comp b :=
  RingHom.ext fun z => (map_C ..).trans (congrArg _ (RingHom.congr_fun hi z))

lemma check_map {a : R →+* A} {b : R →+* B} (i : A →+* B)
    (hi : (PowerSeries.map i).comp (C.comp a) = C.comp b) (x)
    (p : Nat.Primes) (t : ℤ) :
    M.map _ hi (checkOp M a p t x) = checkOp M b p t (M.map _ hi x) := by
  have h (x) : M.map _ hi (shift M a p x) = shift M b p (M.map _ hi x) := by
    unfold shift
    symm
    rw [M.map_map]
    exact (M.map_map_eq (RingHom.ext fun _ => map_expand ..) x).symm
  simp [checkOp,h]

lemma check_natural {N : GS R} (f : M ⟶ N) (a : R →+* A)
    (p : Nat.Primes) (t : ℤ) (x) :
    f.app _ (checkOp M a p t x) = checkOp N a p t (f.app _ x) := by
  simp [checkOp,shift,f.naturality]

variable (p : Nat.Primes)

instance : IsLocalHom (residue p) where
  map_nonunit x hx := by
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (den p) x
    have hb : ((b:ℤ):ZMod p) ≠ 0 := b.prop
    have ha : a ∈ den p := by
      change (a:ZMod p) ≠ 0
      simpa using ((congrArg (residue p) he.symm).trans (map_mul ..)).trans_ne
        (mul_ne_zero hx.ne_zero (by simpa))
    exact isUnit_of_mul_isUnit_left (he.symm ▸
      IsLocalization.map_units _ (M := den p) ⟨_,ha⟩)

instance : IsLocalRing (loc p) := by
  refine .of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases h : residue p x = 0
  · exact .inr (.of_map (residue p) _ (by simp [h]))
  · exact .inl (.of_map (residue p) _ (isUnit_iff_ne_zero.mpr h))

local notation "iℂ" => algebraMap ℚ ℂ
local notation "cℂ" => C.comp iℂ

variable {e : M.bc r ≅ G}

namespace Plate

variable (P : Plate e)

section

variable {s : R →+* A} {u : A →+* B} {b : ℚ →+* B}
  (hs : u.comp s = b.comp r)

lemma rise (hu : Function.Injective u) (ho : ∀ i, b (P.off i) ∈ u.range)
    {x : G.pt b} (hx : P.d.contains x)
    (hw : ∀ i, P.d.coord (P.wd i) x ∈ u.range) :
    ∃ y : M.pt s, P.c.contains y ∧
      showPt e b (M.map _ hs y) = x := by
  obtain ⟨x,rfl⟩ := (showPt e b).surjective x
  have hx' := (P.contains x).mp hx
  obtain ⟨y,hy,ey⟩ := lift_pt P.c _ hu
    hs hx' P.gen (fun i => by
      specialize hw i
      rw [P.coord hx'] at hw
      rw [← sub_add_cancel (P.c.lift hx' (P.w i)) (b (P.off i))]
      exact add_mem hw (ho i))
  exact ⟨y,hy,congrArg (showPt e b) ey⟩

include hs in
lemma origin_loc [M.Separated] (hu : Function.Injective u) (ho : ∀ i, b (P.off i) ∈ u.range) :
    P.c.contains (0 : M.pt s) := by
  obtain ⟨y,hy,ey⟩ := P.rise hs hu ho (P.palette.origin' _) (fun i => by
    exact (P.palette.centered' i b).symm ▸ zero_mem _)
  have : y = 0 := M.map_injective_sep hu
    hs ((showPt e b).injective (by simp [ey]))
  rwa [← this]

lemma coord_rise {y : M.pt s} (hy : P.c.contains y)
    (hz : P.c.contains (0 : M.pt s)) (i) :
    P.d.coord (P.wd i) (showPt e b (M.map _ hs y)) =
      u
        (P.c.coord (P.w i) y - P.c.coord (P.w i) (0 : M.pt s)) := by
  have aux (z : M.pt s) (h : P.c.contains z) :
      P.d.coord (P.wd i) (showPt e b (M.map _ hs z)) =
        u (P.c.coord (P.w i) z) - b (P.off i) := by
    have hh : P.c.contains (M.map _ hs z) :=
      P.c.contains_map h _ _
    rw [P.coord (a := b) hh]
    congr 1
    exact (P.c.coord_of_contains hh _).symm.trans (P.c.coord_map h _ hs _)
  have h := aux 0 hz
  have cen : P.d.coord (P.wd i) (0 : G.pt b) = 0 := P.palette.centered' i b
  rw [map_zero,map_zero,cen] at h
  rw [aux y hy,map_sub,sub_eq_zero.mp h.symm]

include hs in
lemma reduce [M.Separated] [IsLocalRing A]
    {D : Type} [CommRing D] [IsLocalRing D] {d : R →+* D} {l : A →+* D}
    (hl : l.comp s = d) [IsLocalHom l]
    (hu : Function.Injective u) (ho : ∀ i, b (P.off i) ∈ u.range)
    (F : G.pt b → G.pt b) (f : M.pt s → M.pt s)
    (nat : ∀ y, F (showPt e b (M.map u hs y)) = showPt e b (M.map u hs (f y)))
    (zero : ∀ y, M.map l hl (f y) = 0)
    {x} (hx : P.d.contains x)
    (hw : ∀ i, P.d.coord (P.wd i) x ∈ u.range) (i) :
    ∃ z, P.d.coord (P.wd i) (F x) = u z ∧ l z = 0 := by
  obtain ⟨y,-,rfl⟩ := P.rise hs hu ho hx hw
  have hz := P.origin_loc hs hu ho
  have e : M.space.map _ hl (f y) = M.space.map _ hl (0 : M.pt s) :=
    (zero y).trans (map_zero _).symm
  have hy := (P.c.contains_map_local_iff (f y) _ hl).mp
    (e.symm ▸ P.c.contains_map hz _ hl)
  rw [nat]
  refine ⟨_,P.coord_rise hs hy hz i,?_⟩
  rw [map_sub, ← P.c.coord_map hy _ hl, ← P.c.coord_map hz _ hl,e,sub_self]

end

variable {p} {s : R →+* loc p}
  (hs : (loc p).subtype.comp s = (algebraMap ℚ ℂ).comp r)
include hs

lemma good [M.Separated] (ho : ∀ i, iℂ (P.off i) ∈ loc p)
    (t : ℤ) (ht : ∀ x, checkOp M ((residue p).comp s) p t x = 0) :
    P.palette.Good p t := by
  intro x hx hw i n
  have hb : (PowerSeries.map (loc p).subtype).comp (C.comp s) = (cℂ).comp r :=
    arc_base hs
  have hl : (PowerSeries.map (residue p)).comp (C.comp s) =
      C.comp ((residue p).comp s) := arc_base rfl
  have := PowerSeries.map.isLocalHom (residue p)
  have eq (y) :
      checkOp G iℂ p t (showPt e cℂ (M.map _ (arc_base hs) y)) =
        showPt e cℂ (M.map _ (arc_base hs) (checkOp M s p t y)) := by
    rw [check_map]
    exact (check_natural e.hom iℂ p t (M.map _ (arc_base hs) y)).symm
  obtain ⟨z,hz,h⟩ := P.reduce hb hl (map_injective _ Subtype.val_injective)
    (fun i => C_swarm (ho i)) _ _ eq (fun y => by rw [check_map,ht]) hx hw i
  show coeff n (P.d.coord (P.wd i) _) ∈ small p
  rw [hz,coeff_map]
  apply small_of_residue_zero
  rw [← coeff_map,h,map_zero]

end Plate
end BSD.Modular.Honda

end OAI.NumberTheory.BirchSwinnertonDyer
