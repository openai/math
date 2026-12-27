module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Solvable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Open
import Mathlib.GroupTheory.Nilpotent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Integral
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Tower of path truncation covers

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.TruncPath
open scoped Analytic
open BSD.P4.Interp

variable {K : Type} [Field K] [IsAlgClosed K]
  {X : Sch K} [X.IsAffineCurve] {d : ℕ}
  {a b c : X.pts K} {e f g : K →+* ℂ}


namespace Image
variable {Z : Type} [TopologicalSpace Z] {x y : Z} {m n : ℕ}

/-- Reduce path image. -/
def reduce (h : n ∣ m) : Image (ZMod m) d x y → Image (ZMod n) d x y :=
  letI := (ZMod.castHom h (ZMod n)).toAlgebra
  change _

@[simp]
lemma reduce_img (h : n ∣ m) (p : Arc x y) :
    reduce h (img _ d p) = img _ d p :=
  letI := (ZMod.castHom h (ZMod n)).toAlgebra
  change_img _ p

@[simp]
lemma reduce_one (h : n ∣ m) : reduce (d:=d) (x:=x) (y:=x) h 1 = 1 :=
  reduce_img _ (.refl x)

@[simp]
lemma reduce_trans (h : n ∣ m) {z : Z} (u : Image (ZMod m) d x y) (v : Image (ZMod m) d y z) :
    reduce h (u.trans v) = (reduce h u).trans (reduce h v) := by
  induction u; induction v; rw [← img_trans]; simp only [reduce_img]; simp

@[simp]
lemma reduce_self (u : Image (ZMod m) d x y) : reduce dvd_rfl u = u := by
  induction u; simp

def reduceHom (h : n ∣ m) : Image (ZMod m) d x x →* Image (ZMod n) d x x where
  toFun := reduce h
  map_one' := reduce_one _
  map_mul' := reduce_trans _



private lemma reduce_repr {ι : Type*} (B : Module.Basis ι ℤ (P ℤ d x x)) (i : ι)
    (u : Image (ZMod m) d x x) (h : n ∣ m) :
    ZMod.castHom h (ZMod n) ((coordsBasis B (ZMod m)).repr u.val i) =
      (coordsBasis B (ZMod n)).repr (reduceHom h u).val i := by
  let := (ZMod.castHom h (ZMod n)).toAlgebra
  exact (repr_extend B (ZMod n) u.val i).symm


private theorem cast_joint_inj {k : ℕ} (hm : m ∣ k) (hn : n ∣ k)
    (hk : k ∣ m.lcm n) {a b : ZMod k}
    (h : ZMod.castHom hm (ZMod m) a = ZMod.castHom hm (ZMod m) b)
    (h' : ZMod.castHom hn (ZMod n) a = ZMod.castHom hn (ZMod n) b) : a = b := by
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective (a-b)
  have hv : (z : ZMod m) = 0 := by
    simpa only [map_intCast, map_sub, sub_self, h] using congrArg (ZMod.castHom hm (ZMod m)) hz
  have hw : (z : ZMod n) = 0 := by
    simpa only [map_intCast, map_sub, sub_self, h'] using congrArg (ZMod.castHom hn (ZMod n)) hz
  rw [← sub_eq_zero, ← hz]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at *
  rw [Int.natCast_dvd] at *
  exact hk.trans (Nat.lcm_dvd hv hw)

variable [Module.Free ℤ (P ℤ d x x)]

lemma reduce_joint_inj {k : ℕ} (hm : m ∣ k) (hn : n ∣ k) (hk : k ∣ m.lcm n) :
    Function.Injective ((reduceHom (x:=x) (d:=d) hm).prod (reduceHom hn)) := by
  let c := Module.Free.chooseBasis ℤ (P ℤ d x x)
  intro a b h
  simp only [MonoidHom.prod_apply, Prod.mk.injEq] at h
  apply Image.ext
  apply (coordsBasis c (ZMod k)).repr.injective
  ext i
  apply cast_joint_inj hm hn hk
  · rw [reduce_repr, reduce_repr, h.1]
  · rw [reduce_repr, reduce_repr, h.2]

variable (d x) [Group.FG (Loop x)]

lemma solvable :
    ∃ D : ℕ, ∀ m : ℕ, m ≠ 0 →
      _root_.Group.IsSolvable (Image (ZMod m) d x x) ∧ Nat.card (Image (ZMod m) d x x) ∣ m ^ D := by
  obtain ⟨D,h⟩ := card_le d x x
  refine ⟨D, ?_⟩
  intro m
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    intro h0
    have : Fact p.Prime := ⟨hp⟩
    have t := isPGroup (a:=x) (ZMod (p ^ n)) d p n (by
      exact_mod_cast ZMod.natCast_self (p^n))
    have := t.isNilpotent
    obtain ⟨e,he⟩ := t.exists_card_eq
    refine ⟨inferInstance, ?_⟩
    have w := h (ZMod (p ^ n))
    rw [he] at w
    rw [he, ← pow_mul]
    apply pow_dvd_pow
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (by simpa [← pow_mul] using w)
  | coprime m n hm hn cop ih jh =>
    intro h0
    obtain ⟨_,u⟩ := ih (by omega)
    obtain ⟨_,v⟩ := jh (by omega)
    let f := (reduceHom (x:=x) (d:=d) (dvd_mul_right m n)).prod (reduceHom (dvd_mul_left n m))
    have hi : Function.Injective f := reduce_joint_inj _ _ (by rw [cop.lcm_eq_mul])
    refine ⟨_root_.Group.isSolvable_of_isSolvable_injective hi, (Subgroup.card_dvd_of_injective f hi).trans ?_⟩
    rw [mul_pow,Nat.card_prod]
    exact mul_dvd_mul u v

end Image

structure Detector (X : Sch K) [X.IsAffineCurve] (d : ℕ) (a : X.pts K) (m : ℕ) where
  D : Cover X
  y : D.fiber a
  conn : D.Conn
  detects (e : K →+* ℂ) : D.Detects d m e y


namespace Detector

lemma nonempty (X : Sch K) [X.IsAffineCurve] (d : ℕ) (a : X.pts K)
    (m : ℕ) [NeZero m] (e : K →+* ℂ) : Nonempty (Detector X d a m) := by
  obtain ⟨D,y,h,k⟩ := Cover.exists_detector X d m a e
  exact ⟨D,y,h,k.all⟩

open Image
variable {m n : ℕ} (T : Detector X d a m) (S : Detector X d a n)

lemma exists_pre (e : K →+* ℂ) (x : T.D.fiber b) :
    ∃ p : SectArc X a b e, T.D.walk p T.y = x := T.D.walk_surj T.conn e T.y x

/-- Path image label. -/
def code (e : K →+* ℂ) (x : T.D.fiber b) :
    Image (ZMod m) d (X.geometric e a) (X.geometric e b) :=
  img _ _ (T.exists_pre e x).choose

lemma code_can (p : SectArc X a b e) :
    T.code e (T.D.walk p T.y) = img _ _ p :=
  ((T.detects e).iff_img _ _).mp (T.exists_pre e _).choose_spec

@[simp]
lemma code_y (e : K →+* ℂ) : T.code e T.y = 1 := by
  simpa using T.code_can (.refl (X.geometric e a))

@[simp]
lemma code_walk (p : SectArc X b c e) (x : T.D.fiber b) :
    T.code e (T.D.walk p x) = (T.code e x).trans (img _ _ p) := by
  obtain ⟨q,rfl⟩ := T.exists_pre e x
  rw [← T.D.walk_trans,T.code_can,T.code_can,img_trans]


lemma code_inj (e : K →+* ℂ) : Function.Injective (T.code (b:=b) e) := by
  rintro x z h
  obtain ⟨p,rfl⟩ := T.exists_pre e x
  obtain ⟨q,rfl⟩ := T.exists_pre e z
  rw [T.code_can,T.code_can] at h
  exact ((T.detects e).iff_img _ _).mpr h

lemma code_surj (e : K →+* ℂ) : Function.Surjective (T.code (b:=b) e) := by
  intro z
  induction z with
  | img p => exact ⟨_,T.code_can p⟩

lemma exists_drop (h : n ∣ m) (e : K →+* ℂ) : ∃ u : T.D.Hom S.D, u.app T.y = S.y := by
  apply Cover.exists_hom (e:=e) T.conn
  intro p hp
  rw [T.detects e] at hp
  rw [S.detects e,← reduce_img h,hp,reduce_one]

def drop (h : n ∣ m) (e : K →+* ℂ) : T.D.Hom S.D := (T.exists_drop S h e).choose

@[simp]
lemma drop_y (h : n ∣ m) (e : K →+* ℂ) : (T.drop S h e).app T.y = S.y :=
  (T.exists_drop S h e).choose_spec

@[simp]
lemma code_drop (h : n ∣ m) (e f : K →+* ℂ) (x : T.D.fiber b) :
    S.code e ((T.drop S h f).app x) = reduce h (T.code e x) := by
  obtain ⟨p,rfl⟩ := T.exists_pre e x
  rw [Cover.Hom.app_walk,T.drop_y,S.code_can,T.code_can,reduce_img]


abbrev G (_T : Detector X d a m) (e : K →+* ℂ) :=
  Image (ZMod m) d (X.geometric e a) (X.geometric e a)

lemma exists_shift (g : T.G e) : ∃ u : T.D.Hom T.D, T.code e (u.app T.y) = g := by
  obtain ⟨x,rfl⟩ := T.code_surj e g
  obtain ⟨u,hu⟩ := Cover.exists_hom (e:=e) T.conn T.y x (fun p hp => T.code_inj e (by
    rw [T.code_walk, (T.detects e p).mp hp, trans_one]))
  exact ⟨u,by rw [hu]⟩

def shift (g : T.G e) : T.D.Hom T.D := (T.exists_shift g).choose

@[simp]
lemma code_shift (g : T.G e) (x : T.D.fiber b) :
    T.code e ((T.shift g).app x) = g.trans (T.code e x) := by
  have h : T.code e ((T.shift g).app T.y) = g := (T.exists_shift g).choose_spec
  obtain ⟨p,rfl⟩ := T.exists_pre e x
  rw [Cover.Hom.app_walk,T.code_walk,h,T.code_can]

lemma shift_one (e : K →+* ℂ) : T.shift (1:T.G e) = Cover.Hom.id _ :=
  Cover.Hom.unique _ _ T.conn e T.y (T.code_inj e (by simp))

lemma shift_mul (g k : T.G e) : T.shift (g*k) = (T.shift k).trans (T.shift g) :=
  Cover.Hom.unique _ _ T.conn e T.y (T.code_inj e (by simp; rfl))


lemma shift_transitive (e : K →+* ℂ) (x z : T.D.fiber b) :
    ∃! g : T.G e, (T.shift g).app x = z := by
  let v := (T.code e z).trans (T.code e x).symm
  have hv : v.trans (T.code e x) = T.code e z := by
    simp [v,trans_assoc]
  refine ⟨v, T.code_inj e ((T.code_shift _ _).trans hv), fun g hg => ?_⟩
  apply trans_inj_left (T.code e x)
  exact (T.code_shift _ _).symm.trans ((congrArg (T.code e) hg).trans hv.symm)

lemma kernel_iff (h : n ∣ m) (x z : T.D.fiber b) (g : T.G e)
    (hg : (T.shift g).app x = z) :
    (reduceHom (x:=X.geometric e a) h) g = 1 ↔
      (T.drop S h e).app z = (T.drop S h e).app x := by
  subst z
  rw [← (S.code_inj e).eq_iff, T.code_drop, T.code_drop, T.code_shift, reduce_trans]
  rw [← (trans_inj_left (reduce h (T.code e x))).eq_iff, one_trans]
  rfl

def deck (h : n ∣ m) (e : K →+* ℂ) :
    Deck (T.drop S h e).map (reduceHom (d:=d) (x:=X.geometric e a) h).ker where
  act g := (T.shift g.1).map
  one := congrArg Cover.Hom.map (T.shift_one e)
  mul g k := congrArg Cover.Hom.map (T.shift_mul g.1 k.1)
  over g := by
    let u := T.drop S h e
    have hf : (T.shift g.1).trans u = u :=
      Cover.Hom.unique _ _ T.conn e T.y ((T.kernel_iff S h T.y _ g.1 rfl).mp g.2)
    exact congrArg Cover.Hom.map hf
  transitive x z hx := by
    let u := T.drop S h e
    have hx' : T.D.f.app _ x = T.D.f.app _ z := by
      rw [← u.over,Sch.comp_app,Sch.comp_app]; exact congrArg _ hx
    obtain ⟨g,hg,v⟩ := T.shift_transitive e ⟨x,hx'⟩ ⟨z,rfl⟩
    have hk := (T.kernel_iff S h _ _ g hg).mpr (Subtype.ext hx.symm)
    exact ⟨⟨g,hk⟩,congrArg Subtype.val hg,fun k he => Subtype.ext (v k (Subtype.ext he))⟩

lemma drop_drop {s} (R : Detector X d a s) (h : n ∣ m) (k : s ∣ n) (e : K →+* ℂ) :
    (T.drop S h e).trans (S.drop R k e) = T.drop R (k.trans h) e :=
  Cover.Hom.unique _ _ T.conn e T.y (by simp)

instance (U : Detector X d a m) : U.D.Y.IsAffineCurve where
  affine := inferInstance
  smoothDim := by
    rw [← Over.w U.D.f.scheme]
    exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (_ ≫ _))
  connected := by
    have := U.conn
    apply GeomConn.of_section _ (U.D.Y.probe U.y.1)
    rw [U.D.Y.probe_over]; exact spMap_id

end Detector

variable {X : Sch Ω} [X.IsAffineCurve] {a : X.pts Ω} {s : ℕ}

/-- Levels m above a fixed low scale s. We use detectors at lcm(s,m). -/
structure Levels (U : Detector X d a s) where
  B : Curve Ω
  j : U.D.Y ⟶ B.toSch
  isOpen : IsOpenImmersion j.scheme.left
  high (m : ℕ+) : Detector X d a (s.lcm m)

namespace Levels

lemma nonempty [NeZero s] (U : Detector X d a s) : Nonempty (Levels U) := by
  obtain ⟨B,j,h⟩ := U.D.Y.exists_compactification
    inferInstance inferInstance inferInstance U.conn
  exact ⟨B,j,h,fun m =>
    have : NeZero (s.lcm m) := ⟨(Nat.lcm_pos (NeZero.pos s) m.pos).ne'⟩
    (Detector.nonempty X d a _ baseEmb).some⟩

variable {U : Detector X d a s} (L : Levels U)

abbrev site : Site where
  B := L.B
  U := U.D.Y
  j := L.j
  j_open := L.isOpen

def proj (m : ℕ+) : (L.high m).D.Hom U.D :=
  (L.high m).drop U (Nat.dvd_lcm_left ..) baseEmb

lemma lcm {m n} (h : m ∣ n) : s.lcm m ∣ s.lcm n :=
  Nat.lcm_dvd (Nat.dvd_lcm_left ..) (h.trans (Nat.dvd_lcm_right ..))

def system : System L.site where
  Y n := (L.high n).D.Y
  map n := (L.proj n).map
  finite _ := inferInstance
  etale _ := inferInstance
  connected n := (L.high n).conn
  down {m n} h := ((L.high n).drop (L.high m) (lcm h) baseEmb).map
  down_map {m n} _ :=
    congrArg Cover.Hom.map ((L.high n).drop_drop (L.high m) U _ _ baseEmb)

lemma solvable : ∃ D, L.system.IsSolvableCover D := by
  obtain ⟨D,h⟩ := Image.solvable d (X.geometric baseEmb a)
  refine ⟨D, fun m => ?_⟩
  let hs := Nat.dvd_lcm_left s (m:ℕ)
  let hm := Nat.dvd_lcm_right s (m:ℕ)
  let G := (Image.reduceHom (d:=d) (x:=X.geometric baseEmb a) hs).ker
  let f := (Image.reduceHom hm).comp G.subtype
  have hi : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (Image.reduce_joint_inj hs hm dvd_rfl
      (Prod.ext (x.property.trans y.property.symm) eq))
  obtain ⟨_,v⟩ := h m m.pos.ne'
  exact ⟨G,inferInstance,Finite.of_injective f hi,_root_.Group.isSolvable_of_isSolvable_injective hi,
    (Subgroup.card_dvd_of_injective f hi).trans v, ⟨(L.high m).deck U hs baseEmb⟩⟩

end Levels

end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
