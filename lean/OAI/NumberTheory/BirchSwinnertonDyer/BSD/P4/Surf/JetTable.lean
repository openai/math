module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf.Wave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.IsClear.TransportJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegBezout
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# A jet calculation on a tile ring

The discrepancy vanishes through both leg bands once we invert p:
inspect at local rings, where each band reduces to one leg power,
hence an instance of the disk simultaneous jet test.
Clear denominators. Since the x-clearing coefficient and x-leg band
are coprime after inverting p, we can put this result in a form that
transfers directly by the `Writes` calculus, at the **same clearance**
as the discrepancy.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]


namespace Surf
open Filter

variable {R : Type} [CommRing R]

private lemma clear_pair (p : R) (x y z : R)
    (h : ∀ (T : Type) [CommRing T] [IsLocalRing T] (f : R →+* T),
      IsUnit (f p) → f x = 0 → f y = 0 → f z = 0) :
    ∃ N : ℕ, ∃ a b, p^N * z = x*a + y*b := by
  let I := Ideal.span {x,y}
  let q := Ideal.Quotient.mk I
  let L := Localization.Away (q p)
  let f := (algebraMap _ L).comp q
  have ux : f x = 0 := by
    have qx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [show f x = algebraMap _ L (q x) from rfl,qx,map_zero]
  have uy : f y = 0 := by
    have qy : q y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [show f y = algebraMap _ L (q y) from rfl,qy,map_zero]
  have up : IsUnit (f p) :=
    IsLocalization.map_units L ⟨q p,Submonoid.mem_powers _⟩
  have uz : f z = 0 := by
    apply Module.eq_of_localization_maximal (R := L) (fun P _ => Localization.AtPrime P)
      (fun P _ => Algebra.linearMap _ _)
    intro P _
    let g := algebraMap L (Localization.AtPrime P)
    change g (f z) = g 0
    rw [map_zero]
    exact h _ (g.comp f) (up.map g) (by simp [ux]) (by simp [uy])
  obtain ⟨⟨_,N,rfl⟩,e⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (q p)) L (q z)).mp uz
  have mem : p^N * z ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul,map_pow]
    exact e
  obtain ⟨a,b,ea⟩ := Ideal.mem_span_pair.mp mem
  exact ⟨N,a,b,by rw [← ea,mul_comm a,mul_comm b]⟩

/-- Addressing the x-clearing factor. -/
@[expose] def Routed (p : Nat.Primes) (M : ℕ) (x y w d : R) : Prop :=
  ∃ a b c, (p ^ M : ℕ) • d = x * (a*d + w*b) + y * (w*c)

lemma Routed.map {M} {x y w d : R} (h : Routed p M x y w d)
    {T : Type} [CommRing T] (f : R →+* T) :
    Routed p M (f x) (f y) (f w) (f d) := by
  obtain ⟨a,b,c,e⟩ := h
  exact ⟨f a,f b,f c,by simpa only [map_nsmul,map_mul,map_add] using congrArg f e⟩

private lemma routed (x y w d : R)
    (h : ∀ (T : Type) [CommRing T] [IsLocalRing T] (f : R →+* T),
      IsUnit (p : T) → f x = 0 → f w ≠ 0 ∧ (f y = 0 → f d = 0)) :
    ∀ᶠ M in atTop, Routed p M x y w d := by
  obtain ⟨k,a,b,e⟩ := clear_pair (p : R) x w 1 (fun T _ _ f hp hx hw =>
    ((h T f (by rwa [map_natCast] at hp) hx).1 hw).elim)
  obtain ⟨l,u,v,g⟩ := clear_pair (p : R) x y d (fun T _ _ f hp hx =>
    (h T f (by rwa [map_natCast] at hp) hx).2)
  rw [mul_one] at e
  filter_upwards [eventually_ge_atTop (k+l)]
  intro M hM
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hM
  refine ⟨p^n * a * p^l,p^n * b * u,p^n * b * v, ?_⟩
  rw [nsmul_eq_mul,Nat.cast_pow,pow_add,pow_add,e]
  linear_combination w * b * p^n * g

lemma band_xi (q : Phase p) {a b} (le : a ≤ b) (k : ℕ) :
    Leg.xi p (k • Leg.band a b) q = (∏ i ∈ freqs p a b q, AInf.xi p i)^k := by
  rw [Leg.xi_nsmul _ (Leg.band_nonneg.mpr le), MeasureTheory.SimpleFunc.pow_apply,
    Leg.xi_band q le, freqs_apply]
  rfl

section
variable {T : Type} [CommRing T] [IsLocalRing T]
variable (f : AInf p →+* T)

private lemma leg_of_dead {a b} (le : a ≤ b) {k : ℕ} {q : Phase p}
    (hp : IsUnit (p : T)) (h : f (Leg.xi p (k • Leg.band a b) q) = 0) :
    ∃ i ∈ freqs p a b q, f (AInf.xi p i)^k = 0 := by
  rw [band_xi q le,map_pow,map_prod] at h
  let x i := f (AInf.xi p i)
  have units (s : Finset ℤ) (u : ∀ i ∈ s, IsUnit (x i)) : IsUnit (∏ i ∈ s, x i) :=
    Finset.prod_induction x IsUnit (fun _ _ => IsUnit.mul) isUnit_one u
  obtain ⟨i,mi,nu⟩ : ∃ i ∈ freqs p a b q, ¬ IsUnit (x i) := by
    by_contra! c
    exact ((units _ c).pow k).ne_zero h
  refine ⟨i,mi,?_⟩
  rw [← Finset.prod_erase_mul _ _ mi,mul_pow] at h
  refine ((units _ ?_).pow k).mul_right_eq_zero.mp h
  intro j mj
  obtain ⟨u,v,e⟩ := Leg.xi_bezout_pair p (Finset.mem_erase.mp mj).1
  replace e := congrArg f e
  rw [map_add,map_mul,map_mul,map_natCast] at e
  rw [← e] at hp
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hp).elim isUnit_of_mul_isUnit_right
    (fun k => (nu (isUnit_of_mul_isUnit_right k)).elim)

/-- Evaluation of the selected leg jet. -/
private lemma specializes {X : LocalRep p ι} {a b c} {k} {z} {u} (q : Phase p)
    (x : X.Sprays c a b k z u) {n} (qv : freq p c q = n)
    (hp : IsUnit (p : T)) (h : f (Leg.xi p (k • Leg.band a b) q) = 0) :
    ∃ (j : ℤ) (g : BDRPlus p →+* T), j < n ∧
      (∀ t, g (legPlus p j t) = f t) ∧ IsNilpotent (g (BDRPlus.t p)) ∧
      (∀ i, f (u i q) = g (X.jet j (X.frame n) z i)) := by
  subst n
  obtain ⟨j,m,hj⟩ := leg_of_dead f x.bounds hp h
  let g := jetEval j f hp ⟨k,hj⟩
  have e : ∀ t, g (legPlus p j t) = f t := fun _ => jetEval_legPlus ..
  have hd : g (BDRPlus.t p)^k = 0 := by
    apply zero_dvd_iff.mp
    rw [← hj, ← e]
    exact pow_dvd_pow_of_dvd (map_dvd g (legPlus_xi_assoc ..).dvd) _
  refine ⟨j,g,?_,e,⟨k,hd⟩,fun i => ?_⟩
  · rw [freqs_apply] at m
    exact (Finset.mem_Ico.mp m).2.trans_le (freq_mono q x.below)
  · have d := map_dvd g (x.represents q j m i)
    rwa [map_pow,hd,map_sub,e,zero_dvd_iff,sub_eq_zero] at d

private lemma z_ne {j : ℤ} {g : BDRPlus p →+* T} (e : ∀ t, g (legPlus p j t) = f t)
    (r : ℚ≥0) : f (AInf.zPow p r) ≠ 0 := by
  obtain ⟨n,gt⟩ := exists_nat_gt r
  have dvd : AInf.zPow p r ∣ AInf.z p ^ n :=
    ⟨AInf.zPow p (n-r), by rw [← AInf.zPow_one,← AInf.zPow_mul_natCast,one_mul,
      ← AInf.zPow_add,add_tsub_cancel_of_le gt.le]⟩
  refine (isUnit_of_dvd_unit (map_dvd f dvd) ?_).ne_zero
  rw [map_pow, ← e]
  exact ((legPlus_z_unit ..).map g).pow n

end

namespace Table

open scoped _root_.Matrix

variable {j : Job p ι} {E : Seam} {hc : E.Compact} {s : Set (PhasePair p)} {F : ℝ}
variable (g : Table j hc s F)

lemma map_drift (f : (E.roof hc s).R →+* R)
    (u v : ι → AInf p) {x y : ι → R}
    (hx : ∀ i, f ((E.roof hc s).x (u i)) = x i)
    (hy : ∀ i, f ((E.roof hc s).y (v i)) = y i)
    (i) :
    f (g.drift u v i) = (g.mat.map f *ᵥ j.o.src x y) i - f g.factor * (j.o.dest x y) i := by
  unfold drift
  dsimp only
  rw [map_sub,map_mul,f.map_mulVec]
  cases j.o
  · have e : f ∘ ((E.roof hc s).y ∘ v) = y := funext hy
    rw [Dir.src_toX,e]
    exact congrArg (fun a => _ - f g.factor * a) (hx i)
  · have e : f ∘ ((E.roof hc s).x ∘ u) = x := funext hx
    rw [Dir.src_toY,e]
    exact congrArg (fun a => _ - f g.factor * a) (hy i)

/-- The discrepancy rides through the two chosen legs after
uniform denominator clearance. -/
lemma routed_jet (h : j.Valid E) {a b c d} {k l} {z} {u v}
    (x : j.X.Sprays j.cx a b k z u) (y : j.X.Sprays j.cy c d l z v)
    {q} (m : q ∈ s) (i) :
    ∀ᶠ M in atTop, Routed p M
      ((E.roof hc s).x (Leg.xi p (k • Leg.band a b) q.1))
      ((E.roof hc s).y (Leg.xi p (l • Leg.band c d) q.2))
      g.factor (g.drift (fun k => u k q.1) (fun k => v k q.2) i) := by
  apply routed
  intro T _ _ f hp hx
  obtain ⟨ix,vx,lx,ex,nx,ax⟩ :=
    specializes (f.comp (E.roof hc s).x.toRingHom) _ x (g.x q m) hp hx
  refine ⟨z_ne _ ex _,fun hy => ?_⟩
  obtain ⟨iy,vy,ly,ey,ny,ay⟩ :=
    specializes (f.comp (E.roof hc s).y.toRingHom) _ y (g.y q m) hp hy
  have test : (E.roof hc s).LegTest ix iy f vx vy := ⟨ex,ey,nx,ny⟩
  obtain ⟨_,ww⟩ := h.effective
  have eq := g.clear.jet ww (ww.isDR.isFrame _) (ww.isDR.isFrame _) (g.covers h) test lx ly z
  let U := vx ∘ j.X.jet ix (j.X.frame g.ix) z
  let V := vy ∘ j.X.jet iy (j.X.frame g.iy) z
  rw [g.map_drift f _ _ (x := U) (y := V) ax ay]
  exact sub_eq_zero.mpr (congrFun eq i)

lemma routed_restrict {M} {x y : AInf p} {u v} {i}
    (h : Routed p M ((E.roof hc s).x x) ((E.roof hc s).y y)
      g.factor (g.drift u v i))
    {E' : Seam} (hc' : E'.Compact) (l : E' ≤ E) :
    Routed p M ((E'.roof hc' s).x x) ((E'.roof hc' s).y y)
      (g.restrict hc' l Set.Subset.rfl).factor ((g.restrict hc' l Set.Subset.rfl).drift u v i) := by
  let g' := g.restrict hc' l Set.Subset.rfl
  let f := ((E.roof hc s).res _ (E'.roof_mono hc' hc l Set.Subset.rfl)).toRingHom
  have fx x : f ((E.roof hc s).x x) = (E'.roof hc' s).x x := EdgeProfile.res_x ..
  have fy y : f ((E.roof hc s).y y) = (E'.roof hc' s).y y := EdgeProfile.res_y ..
  have fe : f g.factor = g'.factor := fx _
  have fd : f (g.drift u v i) = g'.drift u v i := by
    rw [g.map_drift f u v (x := (E'.roof hc' s).x ∘ u) (y := (E'.roof hc' s).y ∘ v)
      (fun _ => fx _) (fun _ => fy _),fe]
    rfl
  have k := h.map f
  rw [fx,fy,fe,fd] at k
  exact k

end Table
end Surf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
