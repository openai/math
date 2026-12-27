module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Ridge

/-!
# Fraction field of a chart and side embeddings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common ProbeField LaurentSeries

variable {q : Nat.Primes}

namespace Shape

variable (s : Shape q)

lemma const_injective : Function.Injective (algebraMap (ballCp q) s.R) := by
  cases s with
  | disk =>
    intro a b e
    exact Subtype.ext ((algebraMap (Cp q) (Disk q)).injective (by
      rw [← DiskPos.toDisk_algebraMap, ← DiskPos.toDisk_algebraMap]
      exact congrArg _ e))
  | ann t => exact AnnPos.const_injective t

structure Package where
  K : Type
  [field : Field K]
  [alg : Algebra s.R K]
  [frac : IsFractionRing s.R K]

lemma hasPackage : Nonempty (Package s) := ⟨{K := FractionRing s.R}⟩

/-- Fraction field of the chart. -/
def W := s.hasPackage.some.K

instance : Field s.W := s.hasPackage.some.field
instance : Algebra s.R s.W := s.hasPackage.some.alg
instance : IsFractionRing s.R s.W := s.hasPackage.some.frac

def j : s.R →+* s.W := algebraMap _ _

lemma j_injective : Function.Injective s.j := IsFractionRing.injective ..

instance : Algebra (Cp q) s.W :=
  (IsFractionRing.lift (K := Cp q)
    (g := s.j.comp (algebraMap (ballCp q) _))
    (s.j_injective.comp s.const_injective)).toAlgebra

lemma j_const (a : ballCp q) :
    s.j (algebraMap _ _ a) = algebraMap (Cp q) s.W a.val :=
  (IsFractionRing.lift_algebraMap (K := Cp q)
    (g := s.j.comp (algebraMap (ballCp q) _))
    (s.j_injective.comp s.const_injective) a).symm

instance : Algebra ℂ s.W := Algebra.compHom _ (algebraMap ℂ (Cp q))

instance : IsScalarTower ℂ (Cp q) s.W := IsScalarTower.of_algebraMap_eq' rfl

lemma div_surj (x : s.W) : ∃ a b, b ≠ 0 ∧ s.j a / s.j b = x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective s.R x
  exact ⟨a,b,nonZeroDivisors.ne_zero hb,e⟩

lemma j_ne {x : s.R} (h : x ≠ 0) : s.j x ≠ 0 :=
  (map_ne_zero_iff _ s.j_injective).mpr h

variable {K : Type} [Field K]

lemma hom_ext {f g : s.W →+* K} (he : ∀ a, f (s.j a) = g (s.j a)) : f = g :=
  IsFractionRing.ringHom_ext he

variable [Algebra (Cp q) K]

lemma alg_ext {f g : s.W →ₐ[Cp q] K} (he : ∀ a, f (s.j a) = g (s.j a)) : f = g :=
  AlgHom.coe_ringHom_injective (s.hom_ext he)

lemma commutes_ball {R : Type} [CommRing R] [Algebra (Cp q) R] (f : R →+* K)
    (hf : ∀ a : ballCp q, f (algebraMap (Cp q) R a.val) = algebraMap _ _ a.val)
    (x : Cp q) : f (algebraMap _ _ x) = algebraMap _ _ x :=
  DFunLike.congr_fun (IsFractionRing.ringHom_ext (A := ballCp q)
    (f1 := f.comp (algebraMap _ _)) (f2 := algebraMap _ _) hf) x

lemma extend (f : s.R →+* K) (hi : Function.Injective f)
    (hc : ∀ a : ballCp q, f (algebraMap _ _ a) = algebraMap (Cp q) _ a.val) :
    ∃ g : s.W →ₐ[Cp q] K, ∀ a, g (s.j a) = f a := by
  let g : s.W →+* K := IsFractionRing.lift hi
  have hg (a) : g (s.j a) = f a := IsFractionRing.lift_algebraMap hi _
  refine ⟨{ g with commutes' := commutes_ball g ?_ }, hg⟩
  intro a; rw [← s.j_const,hg,hc]

end Shape

lemma two_roots {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
    (z c : K) (hc : ‖c‖ < 1) :
    ∃ x y, x + y = z ∧ x * y = c ∧ ‖y‖ < 1 := by
  obtain ⟨d,e⟩ := IsAlgClosed.exists_pow_nat_eq (z^2 - 4*c) (show 0 < 2 from by decide)
  let x := (z+d)/2
  let y := (z-d)/2
  have a : x+y = z := by unfold x y; ring
  have m : x*y = c := by unfold x y; linear_combination (-1/4)*e
  by_cases h : ‖y‖ < 1
  · exact ⟨x,y,a,m,h⟩
  refine ⟨y,x,(add_comm ..).trans a,(mul_comm ..).trans m,lt_of_not_ge fun hx => ?_⟩
  rw [← m,norm_mul] at hc
  exact hc.not_ge (one_le_mul_of_one_le_of_one_le hx (not_lt.mp h))

lemma root_pair {K : Type} [Field K] {a b x y : K}
    (s : a+b = x+y) (p : a*b = x*y) :
    a = x ∨ a = y := by
  have h : (a-x)*(a-y) = 0 := by linear_combination a*s - p
  simpa [sub_eq_zero] using h

lemma ProbeField.tide_injective : Function.Injective (tide (q := q)) :=
  boundary.injective.comp (IsFractionRing.injective (DiskPos q) (DiskFrac q))

namespace Shape

/-- Internal disk structure (not from the chosen parameter). -/
def core : (s : Shape q) → DiskPos q →ₐ[ballCp q] s.R
| .disk => AlgHom.id _ _
| .ann _ => IsScalarTower.toAlgHom _ _ _

variable (s : Shape q)

open AnnPos

lemma root_mem (t : Thickness q) (x y : ProbeField q)
    (a : x+y = z q) (p : x*y = algebraMap _ _ t.c) (hy : ‖y‖ < 1) :
    x ∈ B q ∧ y ∈ B q := by
  have hz := FB (zF q)
  have hx : ‖x‖ = 1 := by
    have ez := (fresh_z q).norm
    apply Eq.trans _ ez
    exact NA.eq (by rwa [ez,norm_sub_rev,← a,add_sub_cancel_left])
  have hc (g) (h : Fixes (B q) g) : g x = x ∨ g x = y :=
    root_pair (b := g y) (by rw [← map_add,a,h _ hz])
      (by rw [← map_mul,p,h _ (FB (cpF _))])
  have hf : (conjugates (B q) x).Finite :=
    ((Set.finite_singleton y).insert x).subset (by rintro _ ⟨g,h,rfl⟩; exact hc _ h)
  have hx' : x ∈ B q := Ambient.fixed (rigidB q).modest fun g h =>
    (hc _ h).resolve_right fun e =>
      hy.ne (by rw [← e,h.steady.finite (rigidB q) hf,hx])
  exact ⟨hx',(show z q - x = y by rw [← a,add_sub_cancel_left]) ▸ sub_mem hz hx'⟩

private lemma preface (b : s.Side) :
    ∃ g : s.R →+* ProbeField q, (∀ a, g (s.core a) = tide a) ∧
      ∀ x, g x ∈ B q ∧ Red (g x) (wash (toLaurent _ (s.side b x))) := by
  cases s with
  | disk =>
    exact ⟨tide.toRingHom,fun _ => rfl,fun x => ⟨EB (tide_mem x),red_tide _⟩⟩
  | ann t =>
    obtain ⟨u,v,a,p,hv⟩ := two_roots (z q) (algebraMap _ _ t.c)
      (by rw [norm_algebraMap']; exact t.small)
    obtain ⟨um,vm⟩ := root_mem t _ _ a p hv
    obtain ⟨x,y,xa,xp,xm,xr⟩ : ∃ x y, x+y = z q ∧ x*y = algebraMap _ _ t.c ∧
        x ∈ B q ∧ Red x (wash (toLaurent _ (AnnPos.side t b (AnnPos.X t)))) := by
      cases b
      · refine ⟨u,v,a,p,um,?_⟩
        simpa only [side_X, Bool.false_eq_true, ↓reduceIte, DiskPos.side_X] using
          (red_tide (q := q) DiskPos.X).congr
            (by rwa [tide_X,← a,add_sub_cancel_left] : ‖_ - u‖ < 1)
      · exact ⟨v,u,(add_comm ..).trans a,(mul_comm ..).trans p,vm,
          by simp [Red.lt_iff,hv]⟩
    have he : x*x = tide DiskPos.X * x - tide t.scalar := by
      have ec : tide t.scalar = algebraMap _ _ t.c := tide.commutes _
      rw [tide_X,ec,← xp,← xa]; ring
    refine ⟨AnnPos.lift tide.toRingHom x he,fun a => lift_disk ..,?_⟩
    intro w
    obtain ⟨c,d,rfl⟩ := exists_pair w
    rw [lift_pair]
    refine ⟨add_mem (EB (tide_mem c)) (mul_mem (EB (tide_mem d)) xm),?_⟩
    simp only [side, pair,map_add,map_mul,side_disk]
    exact (red_tide c).add ((red_tide d).mul xr)

lemma core_injective (g : s.R →+* ProbeField q) (h : ∀ a, g (s.core a) = tide a) :
    Function.Injective g := by
  have i : Function.Injective (g.comp s.core.toRingHom) :=
    fun x y e => tide_injective (by rw [← h,← h]; exact e)
  cases s with
  | disk => exact i
  | ann t => exact injective_of_disk t _ i

lemma face_exists (b : s.Side) :
    ∃ f : s.W →ₐ[Cp q] ProbeField q, (∀ x, f x ∈ B q) ∧
      (∀ a, f (s.j (s.core a)) = tide a) ∧
      ∀ x, Red (f (s.j x)) (wash (toLaurent _ (s.side b x))) := by
  obtain ⟨g,h,u⟩ := s.preface b
  obtain ⟨f,e⟩ := s.extend g (s.core_injective g h) (fun a => by
    rw [← s.core.commutes,h,tide.commutes]; rfl)
  refine ⟨f,?_,fun a => (e _).trans (h a),fun x => (e x).symm ▸ (u x).2⟩
  intro x
  obtain ⟨c,d,_,rfl⟩ := s.div_surj x
  rw [map_div₀,e,e]
  exact div_mem (u c).1 (u d).1

def face (b : s.Side) := (s.face_exists b).choose

variable (b : s.Side)

lemma face_mem (x) : s.face b x ∈ B q := (s.face_exists b).choose_spec.1 x

lemma face_core (a) : s.face b (s.j (s.core a)) = tide a :=
  (s.face_exists b).choose_spec.2.1 a

lemma face_red (x) :
    Red (s.face b (s.j x)) (wash (toLaurent _ (s.side b x))) :=
  (s.face_exists b).choose_spec.2.2 x

lemma modest : Modest s.W :=
  let i : s.Side := Classical.ofNonempty
  (rigidB q).modest.of_injective ((s.face i).toRingHom.codRestrict (B q) (s.face_mem i)).injective

lemma face_one (x) : ‖s.face b (s.j x)‖ = 1 ↔ s.side b x ≠ 0 := by
  rw [← red_ne,(s.face_red b x).eq,map_ne_zero,map_ne_zero_iff]
  exact toLaurent_injective _

lemma face_fresh (x : s.R) (h : 0 < s.ord x b) :
    Fresh q (s.face b (s.j x)) := by
  rw [Fresh,(s.face_red b x).eq,trans_iff]
  intro a e
  rw [← wash.commutes] at e
  have e := wash.injective e
  apply_fun HahnSeries.order at e
  rw [LS.ps_order,LS.const_order] at e
  exact h.ne' (by exact_mod_cast e)

lemma separate :
    Function.Injective (fun b => ‖s.face b (s.j s.X)‖) := by
  cases s with
  | disk => exact fun _ _ _ => Subsingleton.elim ..
  | ann t =>
    intro a b e
    dsimp only at e
    have eo : (ann t).side a (ann t).X ≠ 0 ↔ (ann t).side b (ann t).X ≠ 0 := by
      rw [← face_one,← face_one,e]
    cases a <;> cases b <;> simp [side,X] at eo ⊢

lemma face_disk {t : Thickness q} (b) (a : DiskPos q) :
    (ann t).face b ((ann t).j (algebraMap _ (AnnPos t) a)) = tide a :=
  (ann t).face_core b a

lemma face_flip (t : Thickness q) (x) :
    (ann t).face false ((ann t).j (flip t x)) =
    (ann t).face true ((ann t).j x) := by
  let u (b) := (ann t).face b ((ann t).j (AnnPos.X t))
  let v (b) := (ann t).face b ((ann t).j (Y t))
  have sum (b) : u b + v b = z q := by
    rw [← map_add,← map_add,X_add_Y,face_disk,tide_X]
  have mul (b) : u b * v b = algebraMap _ _ t.c := by
    rw [← map_mul,← map_mul,X_mul_Y,j_const,AlgHom.commutes]; rfl
  have e : u true = v false := (root_pair ((sum true).trans (sum false).symm)
    ((mul true).trans (mul false).symm)).resolve_left fun e =>
      (show true ≠ false by decide) ((ann t).separate (congrArg norm e))
  obtain ⟨a,b,rfl⟩ := exists_pair x
  simp only [pair,map_add,map_mul,flip_disk,flip_X]
  unfold u v at e
  rw [e,face_disk,face_disk,face_disk,face_disk]

lemma face_quad (t : Thickness q) (x) :
    (ann t).face false ((ann t).j x) * (ann t).face true ((ann t).j x) =
    tide (quad t x) := by
  rw [← face_flip,← map_mul,← map_mul,← disk_quad,face_disk]

end Shape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
