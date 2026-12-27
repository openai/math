module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawMap.SES.SES

/-!
# Roots and Bockstein

With p invertible, `rootMap` identifies the Tate twist of
ℚₚ/ℤₚ with the p-power torsion in the unit sheaf. The degree-one
Bockstein `bock` restricts along ℤ/pⁿ → ℚₚ/ℤₚ, 1 ↦ 1/pⁿ, to the
connecting map for multiplication by pⁿ on ℤ.
-/

/-!
## Tate twist and units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Box
open CategoryTheory Land Plate Modular.Auto

variable {X Y : Land}

section
variable {A B : Box X} {i : ℤ}

lemma RawSingle.raw_same (a : A.RawSingle i) (b : B.RawSingle i) :
    (A.raw B).Single 0 := by
  intro u
  refine raw.deg_iff.mpr fun x => DG.iHom.deg_zero_iff.mpr ?_
  intro j t dt
  by_cases h : j = i
  · rw [h]; exact b x _
  · rw [(a x).vanishes h dt,map_zero]; apply DG.deg_zero

lemma closed_single (a : A.RawSingle i) (b : B.RawSingle i) (u : A.raw B) : u.Closed 0 :=
  ⟨a.raw_same b u,(a.raw_same b).d u⟩

end

variable {p : Nat.Primes}

/-- Read a germ of a unit in the geometric field. -/
def gmValue (x : X.Pt) (a : (Gm X).stalk x) : Ω x.color :=
  specEquiv _ (gmUnit x.asArrow
    (((pull x.asArrow (Gm X)).ac_eval (center x.color)).2 a).choose)

lemma gmValue_of (x : X.Pt) (s : (pull x.asArrow (Gm X)).sec) :
    gmValue x (s (center x.color)) = specEquiv _ (gmUnit x.asArrow s) := by
  unfold gmValue
  have b := (pull x.asArrow (Gm X)).ac_eval (center x.color)
  rw [show (b.2 (s _)).choose = s from b.1 (b.2 _).choose_spec]

lemma gmValue_probe (f : Y ⟶ X) (s : (pull f (Gm X)).sec) (y : Y.Pt) :
    gmValue (f y) (s y) = y.eval (gmUnit f s) := by
  let t := (pull f (Gm X)).res y.asArrow s
  exact (gmValue_of (f y) t).trans
    (congrArg (fun a : (spec (Ω y.color)).Secˣ => specEquiv (Ω y.color) a) (gmUnit_res f s y.asArrow))

lemma gmValue_zero (x : X.Pt) : gmValue x 0 = 1 := by
  simpa using gmValue_of x 0

lemma gmValue_add (x : X.Pt) (a b) :
    gmValue x (a+b) = gmValue x a * gmValue x b := by
  have e := ((pull x.asArrow (Gm X)).ac_eval (center x.color)).2
  obtain ⟨s,rfl⟩ := e a
  obtain ⟨t,rfl⟩ := e b
  erw [← map_add ((pull x.asArrow (Gm X)).eval (center x.color)) s t]
  simp only [eval_apply, gmValue_of, gmUnit_add, Units.val_mul,map_mul]

lemma gmValue_map (f : Y ⟶ X) (y : Y.Pt) (a) :
    gmValue y (gmMap f y a) = gmValue (f y) a := by
  obtain ⟨s,rfl⟩ := ((pull (f y).asArrow (Gm X)).ac_eval (center y.color)).2 a
  let t := (gmMap f).send y.asArrow s
  change gmValue y (t (center y.color)) = gmValue (f y) (s (center (f y).color))
  rw [gmValue_of,gmValue_of]
  exact congrArg (fun a : (spec (Ω y.color)).Secˣ => specEquiv (Ω y.color) a) (gmUnit_map f y.asArrow s)

lemma gmValue_nsmul (x : X.Pt) (a) (n : ℕ) :
    gmValue x (n • a) = gmValue x a ^ n := by
  induction n with
  | zero => rw [zero_smul,pow_zero,gmValue_zero]
  | succ _ ih => rw [succ_nsmul,pow_succ,gmValue_add,ih]

lemma gmValue_kernel (v : X.Inv p) :
    ∀ (x : X.Pt) a, Tors p a → gmValue x a = 1 → a = 0 := by
  suffices key : ∀ {Y} (f : Y ⟶ X), Et f → ∀ (s : (pull f (Gm X)).sec) (n : ℕ),
      Killed p n s → ∀ y, gmValue (f y) (s y) = 1 → s y = 0 by
    refine (Gm X).realizeSec _ ?_
    rintro Y f hf s y ⟨n,h⟩
    refine (s.glPull.nsmul (p.val ^ n)).sep
      (fun y => gmValue (f y) (s y) = 1 → s y = 0) ?_ y h
    intro Z g hg e
    exact key _ (hg.comp hf) ((pull f (Gm X)).res g s) n (sec.ext e)
  intro Y f hf s n h y e
  rw [gmValue_probe] at e
  obtain ⟨Z,g,z,hg,rfl,k⟩ := eq_root (b := 1) (a := ↑(gmUnit f s))
    ((v.pull f).cast_pow_ne_zero y n)
    (by rw [one_pow,← Units.val_pow_eq_pow_val, ← gmUnit_nsmul,h.eq]; simp)
    (by rw [e]; exact one_ne_zero) (by rw [map_one,e])
  have u : (pull f (Gm X)).res g s = 0 :=
    (gmUnit_bij (hg.comp hf)).1 (by
      rw [gmUnit_res,gmUnit_zero]
      exact Units.ext (k.trans (map_one _)))
  exact DFunLike.congr_fun u z

lemma gmValue_inj (v : X.Inv p) (x : X.Pt) {a b} (ha : Tors p a) (hb : Tors p b)
    (e : gmValue x a = gmValue x b) : a = b :=
  sub_eq_zero.mp (gmValue_kernel v x _ (ha.sub hb) (by
    rw [sub_eq_add_neg,gmValue_add,e, ← gmValue_add,add_neg_cancel,gmValue_zero]))

private lemma root_batch (v : X.Inv p) {f : Y ⟶ X} (hf : Et f) (s : Y.Pt → PMod p)
    (hs : TGl p 1 s) (P : Y.Pt → Prop)
    (k : ∀ {Z} (g : Z ⟶ Y), Et g → ∀ t : (pull (g ≫ f) (Gm X)).sec,
      (∀ z, Tors p (t z) ∧ gmValue (f (g z)) (t z) = Ω.exp z.color (s (g z))) →
      ∀ z, P (g z)) : ∀ y, P y := by
  apply ((TGl.weight_one (v.pull f)).mp hs).here
  rintro Z g hg ⟨n,a,ha,e⟩
  have u : IsUnit a := (isUnit_pow_iff (pow_ne_zero n p.property.ne_zero)).mp (ha.symm ▸ isUnit_one)
  obtain ⟨t,r⟩ := (gmUnit_bij (hg.comp hf)).2 u.unit
  have b : p.val ^ n • t = 0 := (gmUnit_bij (hg.comp hf)).1 (by
    rw [gmUnit_nsmul,r,gmUnit_zero]
    exact Units.ext (by simpa))
  apply k g hg t
  intro z
  refine ⟨⟨n, DFunLike.congr_fun b z⟩, (gmValue_probe _ t z).trans ?_⟩
  rw [r]; exact e z

lemma exists_root_map (v : X.Inv p) :
    ∃ u : (Tate v 1).raw (Gm X),
      ∀ x (t : PMod p), gmValue x (u x t) = Ω.exp x.color t := by
  have h : ∀ x (t : (Tate v 1).stalk x), ∃ a, Tors p a ∧
      gmValue x a = Ω.exp x.color (t : PMod p) := by
    apply (Tate v 1).realizeSec
    intro Y f hf s
    apply root_batch v hf s s.glPull.tgl
    intro Z g hg r e z
    exact ⟨_,e z⟩
  choose u hu eq using h
  refine ⟨raw.ofDeg (A := Tate v 1) (B := Gm X) (i := 0) u ?_ ?_ ?_,eq⟩
  · intro x a b
    apply gmValue_inj v x (hu x _) ((hu x a).add (hu x b))
    rw [gmValue_add,eq,eq,eq]
    exact Ω.exp_add _ _ _
  · intro x j a d
    by_cases e : j = 0
    · rw [e]; exact single_Gm _ x _
    · have k : u x 0 = 0 := gmValue_kernel v x _ (hu x _) ((eq x _).trans (Ω.exp_zero _))
      rw [((rawSingle_Tate v 1) x).vanishes e d,k]; apply DG.deg_zero
  · refine Passes.of_et ?_
    intro Y f hf s hs
    apply gl_of_here
    intro P k
    apply root_batch v hf s hs.tgl
    intro Z g hg r e
    apply k g hg
    exact r.glPull.congr fun z =>
      gmValue_inj v _ (e z).1 (hu _ _) ((e z).2.trans (eq (f (g z)) (s (g z))).symm)

section
variable (v : X.Inv p)

/-- The Tate sheaf of weight one embeds into the units. -/
def rootMap : (Tate v 1).raw (Gm X) :=
  (exists_root_map v).choose

lemma closed_rootMap : (rootMap v).Closed 0 :=
  closed_single (rawSingle_Tate _ _) (single_Gm _) _

lemma gmValue_rootMap (x) (t : PMod p) :
    gmValue x (rootMap v x t) = Ω.exp x.color t :=
  (exists_root_map v).choose_spec x t

lemma rootMap_tors (x t) : Tors p (rootMap v x t) :=
  (rawPrimary_Tate v 1 x t).map _

lemma rootMap_monic : (rootMap v).Monic := by
  intro x a b e
  exact Ω.exp_injective (v x) ((gmValue_rootMap v _ a).symm.trans
    ((congrArg (gmValue x) e).trans (gmValue_rootMap v _ b)))

lemma rootMap_range (x a) : a ∈ Set.range (rootMap v x) ↔ Tors p a := by
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨t,rfl⟩; apply rootMap_tors
  obtain ⟨n,e⟩ := h
  have pwr : gmValue x a ^ (p.val ^ n) = 1 := by
    rw [← gmValue_nsmul,e.eq,gmValue_zero]
  obtain ⟨t,-,w⟩ := Ω.exists_exp (v x) pwr
  exact ⟨t, gmValue_inj v x (rootMap_tors v x t) ⟨n,e⟩ ((gmValue_rootMap v x t).trans w)⟩

lemma rootMap_nat (f : Y ⟶ X) :
    (gmMap f).comp (rp f (rootMap v)) = rootMap (v.pull f) := by
  refine raw.ext' fun y a => gmValue_inj (v.pull f) y
    ((rawPrimary_Tate v 1 (f y) a).map _) (rootMap_tors _ _ _) ?_
  exact (gmValue_map f y (rootMap v (f y) a)).trans
    ((gmValue_rootMap v (f y) a).trans (gmValue_rootMap _ y a).symm)

include v in
lemma gm_divisible (n : ℕ) :
    ∀ x (a : (Gm X).stalk x), ∃ b, p.val ^ n • b = a := by
  apply (Gm X).realizeSec
  intro Y f hf s y
  let u := gmUnit f s
  have nz : y.eval u ≠ 0 := (u.isUnit.map y.eval).ne_zero
  have pos : 0 < p.val ^ n := pow_pos p.property.pos n
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (y.eval u) pos
  have ne : z ≠ 0 := fun e => nz (by rw [← hz,e,zero_pow pos.ne'])
  obtain ⟨Z,g,w,b,hg,hw,hb,e,-⟩ := lift_root ne ((v.pull f).cast_pow_ne_zero y n) hz
  have pw : g (Pt.mk _ w) = y := congrArg (Pt.mk _) hw
  generalize Pt.mk _ w = t at pw
  subst y
  obtain ⟨a,ha⟩ := (gmUnit_bij (hg.comp hf)).2 hb.unit
  have q : p.val ^ n • a = (pull f (Gm X)).res g s :=
    (gmUnit_bij (hg.comp hf)).1 (by
      rw [gmUnit_res,gmUnit_nsmul,ha]
      exact Units.ext e)
  exact ⟨a t,DFunLike.congr_fun q t⟩
end

end Box
end BSD.Moon

/-!
## Bockstein maps
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land Plate Modular.Auto
variable {X Y : Land}

namespace Twist

abbrev ints : ℤ →+ ℚ := (Int.castRingHom ℚ).toAddMonoidHom
abbrev QZ := ℚ ⧸ ints.range
abbrev proj : ℚ →+ QZ := QuotientAddGroup.mk' _

lemma divisible : Divisible QZ :=
  Divisible.of_surjective (f := proj) (fun n hn (x : ℚ) => ⟨x / n, by
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    dsimp only; rw [nsmul_eq_mul]; field_simp⟩)
    (QuotientAddGroup.mk'_surjective _)

open Filter
lemma exists_spin (p : Nat.Primes) : ∃ u : PMod p →+ QZ,
    ∀ n : ℕ, u (PMod.gen n) = proj ((p.val^n : ℚ)⁻¹) := by
  have nz : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  choose f hf using fun n : ℕ =>
    PMod.send_gen (p := p) divisible (proj ((p.val^n : ℚ)⁻¹)) n (by
      rw [← map_nsmul,nsmul_eq_mul,Nat.cast_pow,mul_inv_cancel₀ (pow_ne_zero _ nz)]
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨1,Int.cast_one⟩)
  have ev (n : ℕ) : ∀ᶠ m in atTop, f m (PMod.gen n) = proj ((p.val^n : ℚ)⁻¹) := by
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [← gen_nsmul p n k,map_nsmul,hf,← map_nsmul,nsmul_eq_mul,Nat.cast_pow,pow_add]
    congr 1; field_simp
  have h (x) : ∃ a, ∀ᶠ m in atTop, f m x = a := by
    obtain ⟨n,hn⟩ := primary_pmod x
    obtain ⟨k,rfl⟩ := hn.multiple
    exact ⟨k • _, (ev n).mono (fun m hm => (map_nsmul (f m) _ _).trans (congrArg (k • ·) hm))⟩
  choose g hg using h
  have add (x y) : g (x+y) = g x + g y := by
    obtain ⟨m,h₁,h₂,h₃⟩ := ((hg (x+y)).and ((hg x).and (hg y))).exists
    rw [← h₁,← h₂,← h₃,map_add]
  refine ⟨.mk' g add,fun n => ?_⟩
  obtain ⟨_,a,b⟩ := ((hg (PMod.gen n)).and (ev n)).exists
  exact a.symm.trans b

def spin (p) := (exists_spin p).choose

lemma ses (X) : (constant.map X ints).SES (constant.map X proj) where
  left := constant.closed_map ..
  right := constant.closed_map ..
  monic _ := Int.cast_injective (α := ℚ)
  exact _ x := QuotientAddGroup.eq_zero_iff (x : ℚ)
  epic _ := QuotientAddGroup.mk'_surjective _

end Twist

variable (p : Nat.Primes) (n : ℕ) (X : Land)
open Twist

def bock : U p X ⟶ constant X ℤ :=
  dcl (constant.map X (spin p)) ≫ (ses X).δ

lemma deg_bock : Deg 1 (bock p X) :=
  (constant.closed_map ..).deg_dcl.comp (ses X).deg_δ

lemma pb_bock (f : Y ⟶ X) : pb f (bock p X) = bock p Y := by
  unfold bock
  erw [pb_comp, pb_dcl f (constant.closed_map X (spin p)).cyc, (ses X).pb_δ]
  rfl

/-- Constant coefficient box killed by pⁿ. -/
abbrev Cyc := constant X (ZMod (p.val ^ n))

def modn : (constant X ℤ).raw (Cyc p n X) :=
  constant.map X (Int.castRingHom _).toAddMonoidHom

section
variable {X}

lemma closed_mul (A : Box X) (d : ℕ) : (d • rid A).Closed 0 :=
  ⟨by rw [DG.Deg,map_nsmul,(closed_rid _).deg.eq],
    by rw [DG.Cycle,map_nsmul,(closed_rid _).cyc,smul_zero]⟩

lemma dcl_mul (A : Box X) (d : ℕ) : dcl (d • rid A) = d • 𝟙 A := by
  rw [dcl_nsmul (closed_rid _).cyc,dcl_rid]

lemma mul_apply (A : Box X) (d : ℕ) (x a) :
    (d • rid A) x a = d • a := by simp
end

lemma finite_ses : (p.val ^ n • rid (constant X ℤ)).SES (modn p n X) where
  left := closed_mul ..
  right := constant.closed_map ..
  monic x a b e := by
    rw [mul_apply,mul_apply] at e
    exact nsmul_right_injective (M := ℤ) (pow_ne_zero n p.property.ne_zero) e
  exact x a := by
    simp only [Set.mem_range,mul_apply]
    change ℤ at a
    change (a : ZMod (p.val ^ n)) = 0 ↔ ∃ z : ℤ, p.val ^ n • z = a
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [dvd_def,nsmul_eq_mul]
    exact exists_congr fun _ => eq_comm
  epic _ := ZMod.intCast_surjective

def embedC : ZMod (p.val ^ n) →+ PMod p :=
  ZMod.lift _ ⟨(AddMonoidHom.mk' (fun a => a • PMod.gen n) (fun _ _ => add_zsmul ..)), by
    change (_ : ℤ) • PMod.gen n = (0 : PMod p)
    rw [natCast_zsmul]; exact killed_gen⟩

lemma embedC_int (a : ℤ) : embedC p n a = a • PMod.gen n := by
  unfold embedC; rw [ZMod.lift_coe]; rfl

lemma embedC_injective : Function.Injective (embedC p n) := by
  rw [injective_iff_map_eq_zero]
  intro a
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective a
  rw [embedC_int,← addOrderOf_dvd_iff_zsmul_eq_zero,PMod.addOrderOf_gen,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact id

def tip : (Cyc p n X).raw (U p X) := constant.map X (embedC p n)

lemma tip_monic : (tip p n X).Monic := fun _ => embedC_injective ..

lemma closed_tip : (tip p n X).Closed 0 := constant.closed_map ..

def tooth : ℤ →+ ℚ :=
  .mk' (fun a => a • ((p.val^n : ℚ)⁻¹)) (fun _ _ => add_zsmul ..)

lemma tip_bock : dcl (tip p n X) ≫ bock p X = (finite_ses p n X).δ := by
  unfold bock
  rw [← (constant.closed_map ..).dcl_comp_assoc (closed_tip ..)]
  conv_rhs => rw [← Category.comp_id (finite_ses p n X).δ, ← dcl_rid]
  refine ((finite_ses p n X).δ_nat₀ (ses X) (closed_rid _) (constant.closed_map X (tooth p n))
    ((constant.closed_map ..).comp_left (closed_tip ..)) ?_ ?_).symm
  · refine raw.ext' (fun x (a : ℤ) => ?_)
    rw [raw.comp_apply,DG.iHom.comp_apply,mul_apply]
    change (p.val ^ n • a) • ((p.val^n : ℚ)⁻¹) = a
    have nz : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    rw [nsmul_eq_mul,zsmul_eq_mul]
    push_cast
    field_simp
  · refine raw.ext' (fun x (a : ℤ) => ?_)
    change spin p (embedC p n (Int.cast a)) = proj (a • ((p.val^n : ℚ)⁻¹))
    rw [embedC_int,map_zsmul,map_zsmul,spin,(exists_spin p).choose_spec]

lemma cyc_killed (x) (a : (Cyc p n X).stalk x) : Killed p n a := by
  change ZMod _ at a
  change Killed p n a
  rw [Killed, nsmul_eq_mul, ZMod.natCast_self,zero_mul]

lemma rawPrimary_Cyc : RawPrimary p (Cyc p n X) :=
  fun x a => (cyc_killed p n X x a).tors

lemma cyc_killed_id : p.val ^ n • 𝟙 (Cyc p n X) = 0 := by
  have e : p.val ^ n • rid (Cyc p n X) = 0 := raw.ext' fun x a => by
    rw [mul_apply,(cyc_killed p n X x a).eq]
    rfl
  rw [← dcl_mul,e,dcl_zero]

/-- A constant class of degree zero. -/
def pin (t : PMod p) : (constant X ℤ).raw (U p X) :=
  constant.map X (.mk' (fun a => a • t) (fun _ _ => add_zsmul ..))

lemma closed_pin (t : PMod p) : (pin p X t).Closed 0 := constant.closed_map ..

def dart : PMod p →+ (constant X ℤ ⟶ U p X) :=
  .mk' (fun t => dcl (pin p X t)) fun a b => by
    have e : pin p X (a+b) = pin p X a + pin p X b := raw.ext' fun x (m : ℤ) => smul_add m a b
    rw [e,dcl_add (closed_pin ..).cyc (closed_pin ..).cyc]

lemma pb_dart (f : Y ⟶ X) (t : PMod p) : pb f (dart p X t) = dart p Y t :=
  pb_dcl f (closed_pin ..).cyc

lemma deg_dart (t : PMod p) : Deg 0 (dart p X t) :=
  (closed_pin ..).deg_dcl

lemma dart_gen :
    dart p X (PMod.gen n) = dcl (modn p n X) ≫ dcl (tip p n X) := by
  rw [← (closed_tip ..).dcl_comp (finite_ses ..).right]
  exact congrArg dcl (raw.ext' fun _ a => (embedC_int p n a).symm)

end Box.Kummer
end BSD.Moon

/-!
## Finite Kummer frames
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land Plate Modular.Auto
variable {X Y Z : Land} {p : Nat.Primes} {v : X.Inv p} {n : ℕ}

lemma embedC_range (t : PMod p) :
    (∃ a, embedC p n a = t) ↔ Killed p n t := by
  constructor
  · rintro ⟨a,rfl⟩
    apply Killed.map
    rw [Killed,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  · intro h
    obtain ⟨m,rfl⟩ := h.multiple
    exact ⟨_,(embedC_int p n m).trans (natCast_zsmul ..)⟩

/-- A trivialization of Tate torsion at level n. -/
@[ext]
structure Fr (v : X.Inv p) (n : ℕ) where
  map : (Cyc p n X).raw (Tate v 1)
  monic : map.Monic
  range : ∀ x t, (∃ a, map x a = t) ↔ Killed p n t

namespace Fr

variable (s : Fr v n)

def pull (f : Y ⟶ X) : Fr (v.pull f) n where
  map := rp f s.map
  monic := s.monic.rp f
  range y := s.range (f y)

lemma closed : s.map.Closed 0 :=
  closed_single (constant_rawSingle _ _) (rawSingle_Tate _ _) _

lemma exact : s.map.SES (p.val ^ n • rid (Tate v 1)) where
  left := s.closed
  right := closed_mul ..
  monic := s.monic
  exact x t := by rw [mul_apply]; exact (s.range x t).symm
  epic x t := by
    obtain ⟨a,h⟩ := (isDivisible_Tate v 1 x).div p n t
    exact ⟨a,(mul_apply ..).trans h⟩

def unit : (Cyc p n X).raw (Gm X) :=
  (rootMap v).comp s.map

lemma ses : s.unit.SES (p.val ^ n • rid (Gm X)) where
  left := (closed_rootMap v).comp s.closed
  right := closed_mul ..
  monic x _ _ e := s.monic x (rootMap_monic v x e)
  exact x t := by
    rw [mul_apply]
    change Killed p n t ↔ _
    constructor
    · intro h
      obtain ⟨a,rfl⟩ := (rootMap_range v x t).mpr h.tors
      obtain ⟨b,rfl⟩ := (s.range x a).mpr ((killed_map_iff (rootMap_monic v x)).mp h)
      exact ⟨b,rfl⟩
    · rintro ⟨a,rfl⟩; exact (cyc_killed _ _ _ x a).map _
  epic x t := by
    obtain ⟨a,e⟩ := gm_divisible v n x t
    exact ⟨_,(mul_apply ..).trans e⟩

lemma pull_unit (f : Y ⟶ X) :
    (gmMap f).comp (rp f s.unit) = (s.pull f).unit := by
  change ((gmMap f).comp (rp f (rootMap v))).comp (rp f s.map) = _
  rw [rootMap_nat]; rfl

lemma pb_unit (f : Y ⟶ X) :
    pb f (dcl s.unit) ≫ dcl (gmMap f) = dcl (s.pull f).unit := by
  rw [pb_dcl f s.ses.left.cyc,
    ← (closed_gmMap f).dcl_comp (s.ses.left.rp f),pull_unit]

lemma exists_of_tframe {ρ} (h : TFrame (X := X) p n ρ) :
    Nonempty (Fr v n) := by
  let m (x) := AddMonoidHom.mk'
    (fun a => ρ x • embedC p n a)
    (fun a b => by rw [map_add,smul_add])
  have k {t : PMod p} (ht : Killed p n t) (u : ℤ_[p]ˣ) :
      Killed p n (u • t) := by
    rw [Killed,smul_comm,ht.eq,smul_zero]
  have g (a) : TGl p 1 (fun x => m x a) :=
    TGl.mk h ((embedC_range (n := n) _).mp ⟨a,rfl⟩) (fun x => by rw [zpow_one]; rfl)
  let i (x : X.Pt) : ((Cyc p n X).stalk x).Hom ((Tate v 1).stalk x) :=
    DG.singleMap 0 (m x)
  refine ⟨⟨raw.ofHom i (const.passes g), ?_, ?_⟩⟩
  · intro x a b e
    exact embedC_injective p n ((MulAction.injective (ρ x)) e)
  · intro x t
    change (∃ a, ρ x • embedC p n a = (t : PMod p)) ↔ Killed p n (t : PMod p)
    constructor
    · rintro ⟨a,rfl⟩; exact k ((embedC_range _).mp ⟨a,rfl⟩) _
    · intro ht
      obtain ⟨a,e⟩ := (embedC_range _).mpr (k ht (ρ x)⁻¹)
      exact ⟨a,by rw [e,smul_inv_smul]⟩

variable {K : Type} [Field K] [IsAlgClosed K] [Countable K]

omit [IsAlgClosed K] in
lemma point : Nonempty (spec K).Pt :=
  let ⟨x,_⟩ := (spec K).top_surjective (IsLocalRing.closedPoint K)
  ⟨x⟩

lemma exists_at (v : X.Inv p) (n) (a : spec K ⟶ X) :
    ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ (∃ b, b ≫ f = a) ∧ Nonempty (Fr (v.pull f) n) := by
  obtain ⟨x⟩ := point (K := K)
  obtain ⟨Y,f,y,hf,e,ρ,h⟩ := TFrame.exists_at v n (a x)
  obtain ⟨_,i,j,z,hj,w,-,-⟩ := hf.common a e
  obtain ⟨k,r,_⟩ := hj.ac_section z
  exact ⟨_,f,hf,⟨k ≫ i, by rw [Category.assoc,w,← Category.assoc,r,Category.id_comp]⟩,
    exists_of_tframe h⟩

lemma ac (v : (spec K).Inv p) (n) : Nonempty (Fr v n) := by
  obtain ⟨_,_,_,⟨b,-⟩,⟨t⟩⟩ := exists_at v n (𝟙 (spec K))
  exact ⟨t.pull b⟩

omit [IsAlgClosed K] in
lemma ac_unit (v : (spec K).Inv p) (n : ℕ) : IsUnit ((p.val ^ n : ℕ) : K) := by
  obtain ⟨x⟩ := point (K := K)
  rw [isUnit_iff_ne_zero]
  intro e
  exact v.cast_pow_ne_zero x n (by rw [← map_natCast x.ring,e,map_zero])

end Fr
end Box.Kummer
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
