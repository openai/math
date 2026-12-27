module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Meter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Rings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Dual

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

namespace Trio
open Function

variable {R S : Type} [CommRing R] [CommRing S]
    {A B C : Trio R} {A' B' C' : Trio S}
    {σ : R →+* S} {f : Hom A B} {g : Hom B C}
    {f' : Hom A' B'} {g' : Hom B' C'}

/-- In a short exact sequence, `x` is boundary from `-t` (and `t` closed). -/
def Muted (f : Hom A B) (g : Hom B C) (x : A.H1) (t : C.X0) : Prop :=
  ∃ v z, A.q1 v = x ∧ f.z v = B.d0' z ∧ g.f0 z = -t

lemma muted_value (h : Ses f g) (h0 : Subsingleton B.H0)
    (x : A.Z) (z t) (hz : B.d0' z = f.z x)
    (hx : Muted f g (A.q1 x) t) : g.f0 z = -t := by
  obtain ⟨v,b,hv,hb,e⟩ := hx
  obtain ⟨u,hu⟩ := A.q1_eq_zero'.mp (by rw [map_sub,hv,sub_self] : A.q1 (x-v) = 0)
  have he : z = f.f0 u + b := by
    have : Injective B.d0' := fun _ _ ht =>
      (h0_subsingleton_iff _).mp h0 (congrArg Subtype.val ht)
    apply this
    rw [hz,map_add,Map.comm0',hu,map_sub,hb,sub_add_cancel]
  rw [he,map_add,e,h.exact0.apply_apply_eq_zero,zero_add]

/-- Division rule in a short exact sequence. There are two rows over R, S.
The elements t,r encode a Bockstein pair: d t = w r. The class x at A maps
to w y at B; at specialization x is boundary from -t. Then y maps to r. -/
theorem division (a : Map σ A A') (b : Map σ B B') (c : Map σ C C')
    (h : Ses f g) (h' : Ses f' g')
    (af : b.comp f = f'.comp a) (bg : c.comp g = g'.comp b)
    (w : R) (hw : σ w = 0)
    (hi : Injective (fun v : C.X1 => w • v))
    (hk : ∀ v, c.f0 v = 0 → ∃ u, w • u = v)
    (h0 : Subsingleton B'.H0)
    (t : C.X0) (r : C.Z) (ht : C.d0' t = w • r)
    (x : A.H1) (y : B.H1) (hx : Muted f' g' (a.h1 x) (c.f0 t))
    (hy : f.h1 x = w • y) :
    g.h1 y = C.q1 r := by
  obtain ⟨x,rfl⟩ := A.q1_surjective x
  obtain ⟨y,rfl⟩ := B.q1_surjective y
  rw [Map.h1_q1, ← map_smul, ← sub_eq_zero, ← map_sub] at hy
  rw [Map.h1_q1] at hx
  obtain ⟨z,hz⟩ := B.q1_eq_zero'.mp hy
  have e : B'.d0' (b.f0 z) = f'.z (a.z x) := by
    rw [Map.comm0',hz,map_sub,b.z.map_smulₛₗ,hw,zero_smul,sub_zero]
    exact congrArg (fun m => m.z x) af
  have e' : c.f0 (g.f0 z) = - c.f0 t :=
    (congrArg (fun m => m.f0 z) bg).trans (muted_value h' h0 _ _ _ e hx)
  obtain ⟨u,hu⟩ := hk (g.f0 z + t) (by rw [map_add,e',neg_add_cancel])
  have hz' : C.d0' u = r - g.z y := by
    have eq : w • C.d0' u = w • (r - g.z y) := by
      rw [← map_smul,hu,map_add,ht,Map.comm0',hz,map_sub,map_smul,
        h.exact_z.apply_apply_eq_zero,smul_sub]
      rw [zero_sub,add_comm,← sub_eq_add_neg]
    exact Subtype.ext (hi (congrArg Subtype.val eq))
  rw [Map.h1_q1,eq_comm,← sub_eq_zero,← map_sub,← hz',q1_d0']

end Trio
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common Module Band
open scoped TensorProduct BSD.ModuleTop

namespace Box
open Function

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]
  {S : Type} [NormedCommRing S] [NormedAlgebra ℚ_[p] S]
  [IsUltrametricDist S] [CompleteSpace S] [IsDomain R]
    (σ : R →ₐ[ℚ_[p]] S)

omit [IsDomain R] in
private lemma peel_coeff (v : Surjective σ) (w : R) (e : ∀ x, σ x = 0 ↔ w ∣ x)
    (h : Continuous σ) :
    ∃ (u : R →L[ℚ_[p]] R) (s : S →L[ℚ_[p]] R), ∀ x, w * u x + s (σ x) = x := by
  obtain ⟨s,hs⟩ := split_surj
    (⟨σ.toLinearMap,h⟩ : R →L[ℚ_[p]] S) v
  change ∀ y, σ (s y) = y at hs
  let t : R × S →L[ℚ_[p]] R :=
    ContinuousLinearMap.coprod (ContinuousLinearMap.mul ℚ_[p] R w) s
  have ht : Surjective t := by
    intro x
    obtain ⟨y,hy⟩ := (e (x - s (σ x))).mp (by rw [map_sub,hs,sub_self])
    exact ⟨(y,σ x), (sub_eq_iff_eq_add.mp hy).symm⟩
  have : IsUltrametricDist (R × S) := ⟨fun _ _ _ => by
    rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,max_max_max_comm]
    exact max_le_max (IsUltrametricDist.dist_triangle_max ..)
      (IsUltrametricDist.dist_triangle_max ..)⟩
  obtain ⟨f,hf⟩ := split_surj t ht
  refine ⟨(ContinuousLinearMap.fst ..).comp f,s,fun x => ?_⟩
  have hx : w * (f x).1 + s (f x).2 = x := hf x
  have he := congrArg σ hx
  rw [map_add,hs,(e _).mpr (dvd_mul_right ..),zero_add] at he
  rw [← he]
  exact hx

lemma coeff_principal (h : Continuous σ)
    (v : Surjective σ) (w : R) (e : ∀ x, σ x = 0 ↔ w ∣ x) (hw : w ≠ 0)
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] :
    Injective (fun x : Box R X => w • x) ∧
    ∀ x : Box R X, coeff σ h x = 0 → ∃ y, w • y = x := by
  obtain ⟨u,s,a⟩ := peel_coeff σ v w e h
  have b (x) : u (w*x) = x := by
    have he := a (w*x)
    rw [(e _).mpr (dvd_mul_right ..),map_zero,add_zero] at he
    exact mul_left_cancel₀ hw he
  let i := ContinuousLinearMap.id ℚ_[p] X
  have hi : LeftInverse (map p u i) (fun x : Box R X => w • x) := by
    intro x
    dsimp only
    induction x using Box.induction with
    | tmul => rw [smul_t,map_tmul,smul_eq_mul,b]; rfl
    | add _ _ h g => rw [smul_add,map_add,h,g]
    | closed => exact isClosed_eq (by fun_prop) continuous_id
  refine ⟨hi.injective, ?_⟩
  have hz (x : Box R X) : w • map p u i x + map p s i (coeff σ h x) = x := by
    induction x using Box.induction with
    | tmul =>
      rw [coeff_tmul,map_tmul,map_tmul,smul_t,← add_tmul,smul_eq_mul,a]; rfl
    | add _ _ h g => rw [map_add,map_add,map_add,smul_add,add_add_add_comm,h,g]
    | closed => exact isClosed_eq (by fun_prop) continuous_id
  intro x hx
  exact ⟨map p u i x, by simpa only [hx,map_zero,add_zero] using hz x⟩

end Box

namespace Coord.Meter
open Trio Fringe

variable {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]
    {c : Coord V} {n : ℕ} (M : c.Meter n)
    {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]
  {S : Type} [NormedCommRing S] [NormedAlgebra ℚ_[p] S]
  [IsUltrametricDist S]

abbrev Rim (w : R) := finalEdge (M.pulse w)

variable (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {w : R} {w' : S}

lemma pulse_apply (w : R) (x) :
    M.pulse w x = (1+w) • Box.right p R M.beat x - x := rfl

def rimMap (hw : σ w = w') : Map σ.toRingHom (M.Rim w) (M.Rim w') where
  f0 := (Box.coeff σ hσ).toLinearMap
  f1 := (Box.coeff σ hσ).toLinearMap
  f2 := 0
  comm0 x := by
    change M.pulse w' (Box.coeff σ hσ x) = Box.coeff σ hσ (M.pulse w x)
    rw [pulse_apply,pulse_apply,map_sub,Box.coeff_smul,Box.coeff_right,map_add,map_one,hw]
  comm1 _ := rfl

lemma send_ses (w : R) : Ses (c.tone n w) (M.send w) := (M.fringe w).ses

lemma send_rimMap (hw : σ w = w') :
    (M.rimMap σ hσ hw).comp (M.send w) =
      (M.send w').comp (c.cubeMap σ hσ (map_one _) hw) :=
  Map.ext (LinearMap.ext fun x => Box.coeff_right p σ hσ M.due x)
    (LinearMap.ext fun x => Box.coeff_right p σ hσ M.due x.1)
    (LinearMap.ext fun _ => rfl)

/-- A jet as cycle. -/
def bar (w : R) (x : Periods p V) : (M.Rim w).Z :=
  ⟨Box.tmul 1 (M.chip x),rfl⟩

lemma rimMap_bar (hw : σ w = w') (x) :
    (M.rimMap σ hσ hw).z (M.bar w x) = M.bar w' x := by
  refine Subtype.ext ?_
  change Box.coeff σ hσ (Box.tmul ..) = Box.tmul ..
  rw [Box.coeff_tmul,map_one]

lemma bar_dr (w : R) (x : DR (base p) V) (hx : x.val ∈ Periods.fil p V 0) :
    (M.Rim w).d0' (M.bar w x.val).val = w • M.bar w x.val := by
  have h := M.clock hx (fun g _ => x.property.1 g)
  rw [x.property.1] at h
  refine Subtype.ext ?_
  change M.pulse w (Box.tmul 1 (M.chip x.val)) = w • Box.tmul 1 (M.chip x.val)
  rw [pulse_apply, Box.right_tmul,← h,add_smul,one_smul,add_sub_cancel_left]

def note (w : R) (x) := (M.Rim w).q1 (M.bar w x)

lemma send_down (hw : σ w = w') (y) (x)
    (hy : (M.send w).h1 y = M.note w x) :
    (M.send w').h1 ((c.cubeMap σ hσ (map_one _) hw).h1 y) = M.note w' x := by
  have e := congrArg (fun f => Map.h1 f y) (M.send_rimMap σ hσ hw).symm
  rw [Map.comp_h1, Map.comp_h1,hy,note,Map.h1_q1,rimMap_bar] at e
  exact e

variable [CompleteSpace R]

variable (R) in
lemma muted_exp (x : DR (base p) V) (hx : x.val ∈ Periods.fil p V 0) :
    Muted (c.tone n (0:R)) (M.send 0) ((c.twist n).exp _
      (1 ⊗ₜ DR.twist (base p) V n x)) (M.bar 0 x.val).val := by
  obtain ⟨v,y,hv,h,hy⟩ := c.tone_hush n (1:R) x hx
  refine ⟨v,_,hv,h,?_⟩
  have e := M.low hy
  rw [map_add, ← cut] at e
  change Box.right p R M.due (Box.tmul 1 y) = -Box.tmul 1 (M.chip x.val)
  rw [Box.right_tmul, ← add_eq_zero_iff_eq_neg, ← Box.tmul_add,e,Box.tmul_zero]

variable [CompleteSpace S]

lemma division_note [IsDomain R]
    (hw : σ w = 0) (h : w ≠ 0) (v : Function.Surjective σ) (k : ∀ z, σ z = 0 ↔ w ∣ z)
    (h0 : Subsingleton (c.cube (1:S) 0).H0)
    (d : DR (base p) V) (hd : d.val ∈ Periods.fil p V 0)
    (x : ((c.twist n).cube ((p.val:R)^n) w).H1) (y : (c.cube 1 w).H1)
    (hx : ((c.twist n).cubeMap σ hσ (by simp) hw).h1 x =
      (c.twist n).exp ((p.val:S)^n) (1 ⊗ₜ DR.twist (base p) V n d))
    (hy : (c.tone n w).h1 x = w • y) :
    (M.send 0).h1 ((c.cubeMap σ hσ (map_one _) hw).h1 y) = M.note 0 d.val := by
  obtain ⟨hi,hk⟩ := Box.coeff_principal σ hσ v w k h M.E
  refine M.send_down σ hσ hw y d.val ?_
  refine division _ _ _ (M.send_ses w) (M.send_ses 0)
    (c.cubeMap_tone n σ hσ hw) (M.send_rimMap σ hσ hw) w hw hi hk h0
    _ _ (M.bar_dr w d hd) x y ?_ hy
  have he : (M.rimMap σ hσ hw).f0 (M.bar w d.val).val = (M.bar 0 d.val).val :=
    congrArg Subtype.val (M.rimMap_bar σ hσ hw d.val)
  rw [he,hx]
  exact M.muted_exp S d hd

end Coord.Meter
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module Band
open scoped TensorProduct BSD.ModuleTop

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]
  (c : Coord V) (n : ℕ)


open CRep

abbrev atDual (z : V.H1) : Periods p V := (bkDual (base p) V z).val.val

namespace Meter

variable {c n} (M : c.Meter n)

/-- The vertical jet of an étale class reads the dual exponential. -/
lemma echo_due (hV : IsDR (base p) V)
    {z b x y} (h : c.Echo z b x y) :
    ∃ a, M.due x = gammaLog p • M.chip (atDual (H1.mk z)) + (M.beat a - a) := by
  obtain ⟨t,ht,hz⟩ := bkDual_period hV z
  let s := t + c.pView b
  have hs : s ∈ Periods.fil p V 0 :=
    Submodule.add_mem _ ht (c.pView_fil b)
  have e (g) : c.pView (c.noise z b g) =
      Wheel.log p g • atDual (H1.mk z) + (Periods.gal (base p) V g s - s) := by
    rw [pView_noise,hz,Wheel.eqLog,add_assoc]
    dsimp only [s,atDual]
    rw [map_add,sub_add_sub_comm]
  have hi (g) (hg : g ∈ H' p) : Periods.gal (base p) V g s = s := by
    have he := (e g).symm
    rw [h.2.1 _ hg,map_zero,Wheel.low _ _ hg,zero_smul,zero_add] at he
    exact sub_eq_zero.mp he
  have he := e (gamma p)
  rw [h.2.2,pView_full,Wheel.log_gamma] at he
  exact ⟨M.chip s, by rw [M.cut,he,map_add,map_smul,map_sub,M.clock hs hi]⟩

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]

lemma read_cycle (x : c.D (core p)) (r : ℚ_[p]) (d : Periods p V)
    (hx : ∃ a, M.due x = r • M.chip d + (M.beat a - a))
    (u : (c.cube (1:R) 0).Z) (hu : u.val.1 = Box.single p x) :
    (M.send 0).h1 ((c.cube (1:R) 0).q1 u) =
      algebraMap ℚ_[p] R r • M.note 0 d := by
  obtain ⟨a,ha⟩ := hx
  rw [Trio.Map.h1_q1,note,← map_smul,Trio.q1_eq]
  refine ⟨Box.tmul 1 a,?_⟩
  change M.pulse 0 _ = Box.right p R M.due u.val.1 -
    algebraMap ℚ_[p] R r • Box.tmul 1 (M.chip d)
  rw [pulse_apply,add_zero,one_smul,Box.right_tmul,hu,
    Box.single_apply,Box.right_tmul,ha,algebraMap_smul]
  change Box.single p (M.beat a) - Box.single p a =
    Box.single p _ - r • Box.single p (M.chip d)
  rw [map_add,map_smul,map_sub,add_sub_cancel_left]

variable [CompleteSpace R]

variable (R) in
lemma et_note (hV : IsDR (base p) V) (z : V.H1) :
    (M.send 0).h1 ((c.etEquiv 0 (by simp)).symm (c.etLift R z)) =
      algebraMap ℚ_[p] R (gammaLog p) • M.note 0 (atDual z) := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective z
  obtain ⟨u,b,x,y,hu,hx,h⟩ := c.echo_in R z
  rw [← hu,LinearEquiv.symm_apply_apply]
  exact M.read_cycle x _ _ (M.echo_due hV h) u hx

lemma done (hV : IsDR (base p) V) (z : V.H1)
    (y : (c.cube (1:R) 0).H1) (hy : (M.send 0).h1 y = M.note 0 (atDual z)) :
    y - algebraMap ℚ_[p] R (gammaLog p)⁻¹ •
        (c.etEquiv 0 (by simp)).symm (c.etLift R z) ∈
      LinearMap.range (c.tone n (0:R)).h1 := by
  refine ((M.send_ses 0).exact_h1 _).mp ?_
  rw [map_sub,map_smul,M.et_note R hV,smul_smul,← map_mul,
    inv_mul_cancel₀ (gammaLog_ne p),map_one,one_smul,hy,sub_self]

end Meter

lemma tone_div_impl {K : Base p} {b : K} (D : ColumnDisc K b)
    (hV : IsDR (base p) V)
    (h0 : Subsingleton (c.cube (1:K) 0).H0)
    (z : V.H1)
    (x : ((c.twist n).cube ((p.val:D.R)^n) D.w).H1)
    (y : (c.cube 1 D.w).H1)
    (hx : ((c.twist n).cubeMap D.bot.toAlgHom D.bot.continuous (by simp) D.bot_w).h1 x =
      (c.twist n).exp ((p.val:K)^n)
        (1 ⊗ₜ DR.twist (base p) V n (bkDual (base p) V z).val))
    (hy : (c.tone n D.w).h1 x = D.w • y) :
    (c.cubeMap D.bot.toAlgHom D.bot.continuous (map_one _) D.bot_w).h1 y -
      algebraMap ℚ_[p] K (gammaLog p)⁻¹ •
        (c.etEquiv 0 (by simp)).symm (c.etLift K z) ∈
      LinearMap.range (c.tone n (0:K)).h1 := by
  obtain ⟨M⟩ := c.exists_meter n hV
  apply M.done hV z
  exact M.division_note D.bot.toAlgHom D.bot.continuous D.bot_w D.w_ne_zero D.bot_surjective
    D.ker_bot h0 _ (bkDual (base p) V z).property x y hx hy

end Coord
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
