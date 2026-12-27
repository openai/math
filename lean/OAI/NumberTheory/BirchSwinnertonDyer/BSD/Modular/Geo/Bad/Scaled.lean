module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Pointed

/-!
# Scaled labels near a supersingular value

For the resulting tame inertia relations on full-level Kummer classes,
see [`Bad.singer_geoF`](../Results.lean).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open Polynomial hiding map_ne_zero
open DL Sheet
open scoped LocalIntAlgebra

namespace LineForm

variable {q : Nat.Primes} (o : LineForm q)

section

variable {R : Type} [CommRing R]

/-- Equation for the scaled label z/s when
s^(q²-1) = q*c and w*s^(q-1) = q*v. -/
def scaled (α : Sheet q →+* R) (s c v : R) : Polynomial R :=
  C c * X^(q.val^2) + C (v * α o.b) * X^q.val +
  ((o.A.map α).comp ((C s * X)^(q.val-1))) * X

lemma scaled_eval {α : Sheet q →+* R} {s c v : R}
    (hc : s ^ e q = q.val * c)
    (hv : α (w q) * s ^ (q.val-1) = q.val * v) (x : R) :
    q.val * (o.scaled α s c v).eval x = x * o.f.eval₂ α ((s*x)^(q.val-1)) := by
  simp [scaled,eval_comp,o.shape,eval₂_mul, ← eval₂_eq_eval_map]
  have ex : x ^ q.val = x ^ (q.val-1) * x := by rw [← pow_succ,Nat.sub_add_cancel q.2.one_lt.le]
  rw [← pow_mul, ← e_eq,mul_pow,mul_pow,hc,sq_eq, pow_succ x, ex]
  linear_combination - x * α o.b * x ^ (q.val-1) * hv

variable {B : Type} [CommRing B]

lemma scaled_map (α : Sheet q →+* R) (s c v : R) (i : R →+* B) :
    (o.scaled α s c v).map i = o.scaled (i.comp α) (i s) (i c) (i v) := by
  simp [scaled,map_comp,Polynomial.map_map]

lemma scaled_zero (α : Sheet q →+* R) (c v : R) :
    o.scaled α 0 c v =
      C c * X^(q.val^2) + C (v * α o.b) * X^q.val + C (α (o.A.coeff 0)) * X := by
  simp [scaled,(Nat.sub_pos_of_lt q.2.one_lt).ne',coeff_zero_eq_eval_zero]

lemma scaled_derivative [CharP R q] (α : Sheet q →+* R) (c v : R) :
    (o.scaled α 0 c v).derivative = C (α (o.A.coeff 0)) := by
  simp [scaled_zero,derivative_mul,derivative_X_pow,CharP.cast_eq_zero]

lemma scaled_simple {k : Type} [Field k] (ρ : R →+* k) (α : Sheet q →+* R) {s : R}
    (hs : ρ s = 0) (c v : R) (x : k) [CharP k q] :
    (derivative ((o.scaled α s c v).map ρ)).eval x ≠ 0 := by
  rw [scaled_map,hs,scaled_derivative,eval_C]
  exact (((Sheet.unit_iff _ _).mpr o.A_unit).map _).ne_zero

/-- Residue test polynomial, over the ground residue field. -/
@[expose] def fiber (c v : kq q) : Polynomial (kq q) := o.scaled (center q) 0 c v

lemma fiber_ne (c v) : o.fiber c v ≠ 0 := by
  intro h
  exact o.A_unit (by simpa [fiber,scaled_derivative] using congrArg derivative h)

end
end LineForm

variable {q : Nat.Primes} {K : Type} [NormedField K] [IsUltrametricDist K] [NormedAlgebra (Cp q) K]

/-- Point over the inner component, with specified normalized residue. -/
structure Inner (α : Sheet q →+* K) (v : Res K) : Prop extends Pointed α where
  at_v : Red (α (w q) / delta q K) v

namespace Inner

variable {α : Sheet q →+* K} {v : Res K} (h : Inner α v)
    (o : LineForm q)

include h

lemma bound : ‖α (w q)‖ ≤ ‖delta q K‖ := by
  have := h.at_v.le
  rwa [norm_div,div_le_one (norm_pos_iff.mpr (delta_ne q K))] at this

private def poly : Polynomial (LocalInt K) :=
  o.scaled h.toPointed.integral (theta q (LocalInt K)) 1 ⟨_, h.at_v.le⟩

private lemma residue : (poly h o).map (redHom K) =
    o.scaled ((algebraMap (kq q) (Res K)).comp (center q)) 0 1 v := by
  have hz : redHom K (theta q (LocalInt K)) = 0 := by
    rw [redHom_zero, ← LocalInt.norm_coe,theta_val]
    exact theta_lt q K
  rw [poly,LineForm.scaled_map,h.toPointed.red_integral,
      hz,map_one,(red_int ⟨_,h.at_v.le⟩).same h.at_v]

private lemma eval_root {z : K} {x : Res K}
    (hr : o.f.eval₂ α (z^(q.val-1)) = 0) (hx : Red (z / theta q K) x) :
    (poly h o).eval ⟨_,hx.le⟩ = 0 := by
  let i := algebraMap (LocalInt K) K
  apply (show Function.Injective i from Subtype.val_injective)
  rw [← eval_map_apply,map_zero,poly,LineForm.scaled_map,map_one]
  change (o.scaled α (theta q (LocalInt K)).val 1 (α (w q) / delta q K)).eval (z / theta q K) = 0
  have hv : α (w q) * theta q K ^ (q.val-1) =
      q.val * (α (w q) / delta q K) := by
    rw [← delta_mul]
    field_simp [delta_ne]
  apply mul_left_cancel₀ (q_ne q K)
  rw [theta_val,LineForm.scaled_eval o (by rw [mul_one,theta_pow]) hv,
      mul_div_cancel₀ _ (theta_ne _ _), hr, mul_zero,mul_zero]

lemma simple {z z' : K} {x : Res K}
    (hr : o.f.eval₂ α (z^(q.val-1)) = 0)
    (hr' : o.f.eval₂ α (z'^(q.val-1)) = 0)
    (hx : Red (z / theta q K) x) (hx' : Red (z' / theta q K) x) : z = z' := by
  have : CharP (Res K) q := Res.charP q K
  apply div_left_inj' (theta_ne q K) |>.mp
  refine congrArg Subtype.val (simple_unique (redHom K) (redHom_surjective K) _ ?_ ?_
    (h.eval_root o hr hx) (h.eval_root o hr' hx'))
  · rw [residue,LineForm.scaled_derivative,eval_C,RingHom.comp_apply]
    exact (map_ne_zero _).mpr o.A_unit
  · exact ((red_int ⟨_,hx.le⟩).same hx).trans ((red_int ⟨_,hx'.le⟩).same hx').symm

lemma scaled_root {z : K} {x : Res K}
    (hr : o.f.eval₂ α (z^(q.val-1)) = 0) (hx : Red (z / theta q K) x) :
    (o.scaled ((algebraMap (kq q) (Res K)).comp (center q)) 0 1 v).eval x = 0 := by
  rw [← h.residue o, ← (red_int ⟨_,hx.le⟩).same hx,eval_map_apply,h.eval_root o hr hx,map_zero]

/-- At an inner closed center, residue labels are defined over the
ground residue field. -/
lemma constant {z : K} {x : Res K} (b : kq q) (hb : algebraMap (kq q) (Res K) b = v)
    (hr : o.f.eval₂ α (z^(q.val-1)) = 0) (hx : Red (z / theta q K) x) :
    ∃ t : kq q, algebraMap (kq q) (Res K) t = x ∧ (o.fiber 1 b).eval t = 0 := by
  have he : ((o.fiber 1 b).map (algebraMap (kq q) (Res K))).IsRoot x := by
    rw [LineForm.fiber,LineForm.scaled_map,map_zero,map_one,hb]
    exact h.scaled_root o hr hx
  obtain ⟨t,rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot (o.fiber_ne _ _) he
  exact ⟨t,rfl,by simpa [IsRoot.def] using he⟩

end Inner

namespace Frame

variable {L : Type} [CommRing L] [Algebra ℂ L] {R : (L →+* L) → HQ q → Prop}
    {φ : L →+* K} {α : Sheet q →+* K} {v : Res K}
    (f : Frame R φ α) (h : Inner α v)

include h

lemma div_norm {r} (hr : r ≠ 0) : ‖f.z r / theta q K‖ = 1 := by
  rw [norm_div,(f.norm_theta_iff h.toPointed hr).mpr h.bound,
    div_self (norm_ne_zero_iff.mpr (theta_ne _ _))]

lemma div_le (r) : ‖f.z r / theta q K‖ ≤ 1 := by
  rcases eq_or_ne r 0 with rfl|hr
  · simp [f.zero]
  · exact (f.div_norm h hr).le

private def coordinates : Row q →+ Res K where
  toFun t := red (f.z t / theta q K)
  map_zero' := by simp [f.zero,Red.zero.eq]
  map_add' r s := by
    let i := algebraMap (LocalInt K) K
    have hl (t) : ∃ x, i x = f.z t := ⟨⟨_,(f.small h.toPointed t).le⟩,rfl⟩
    obtain ⟨b,hb⟩ := f.integral i Subtype.val_injective h.toPointed.integral rfl r s (hl r) (hl s)
    have he := (((red_self (f.div_le h r)).mul (Red.lt_iff.mpr (f.small h.toPointed s))).mul
      (show Red (i b) _ from red_int b))
    rw [mul_zero,zero_mul] at he
    rw [hb,add_div,add_div,mul_div_right_comm,mul_div_right_comm]
    simpa using (((red_self (f.div_le h r)).add (red_self (f.div_le h s))).add he).eq

def profile : Profile q (kq q) v where
  z := coordinates f h
  injective := (injective_iff_map_eq_zero _).mpr fun r hr => by
    by_contra hn
    exact red_ne.mpr (f.div_norm h hn) hr
  a := center q (f.d.A.coeff 0)
  b := center q f.d.b
  hb := f.d.b_unit
  equation t := by
    rcases eq_or_ne t 0 with rfl|ht
    · simp [q.2.ne_zero]
    have hz : Red (f.z t / theta q K) (coordinates f h t) := red_self (f.div_le h _)
    simpa [LineForm.scaled_zero] using h.scaled_root _ (f.root ht) hz

lemma profile_red (t) : Red (f.z t / theta q K) ((profile f h).z t) :=
  red_self (f.div_le h _)

variable {W : Type} [NormedField W] [IsUltrametricDist W] [NormedAlgebra (Cp q) W]
    {i : K →ₐ[Cp q] W} {τ : Gq q}

omit h [IsUltrametricDist K] [IsUltrametricDist W] [NormedAlgebra (Cp q) K]
    [NormedAlgebra (Cp q) W] in
private lemma root_map (j : K →+* W) {t} (ht : t ≠ 0) :
    f.d.f.eval₂ (j.comp α) (j (f.z t) ^ (q.val-1)) = 0 := by
  rw [← map_pow, ← hom_eval₂, f.root ht,map_zero]

/-- Matching embeddings: prescribe an image for w/δ. Any compatible
lift of the matched residue embedding is then given on L by the
specified operation. -/
lemma match_map [IsAlgClosed W] (hi : ∀ x, ‖i x‖ = ‖x‖) {ht : IsTameGen τ}
    {n : ℕ} {g : HQ q} {op : L →+* L} (ho : R op g)
    (r : Res K →ₐ[kq q] Res W)
    (hr : (profile f h).Match (tameRoot ht) n g (Res.mapAlg i hi) r) :
    ∃ u : W, Red u (r v) ∧ ∀ j : K →+* W, (hj : ∀ x, ‖j x‖ = ‖x‖) →
      (∀ a : Cp q, j (algebraMap _ _ a) = algebraMap _ _ (τ^n • a)) →
      (∀ x, Res.map j hj x = r x) →
      j (α (w q) / delta q K) = u →
      Agrees (i.toRingHom.comp (φ.comp op)) (j.comp φ) →
      i.toRingHom.comp (φ.comp op) = j.comp φ := by
  have hw := h.at_v.mapAlg i hi
  rw [map_div₀, ← delta_base,i.commutes,delta_base] at hw
  have he : Inner (i.toRingHom.comp α) (Res.mapAlg i hi v) :=
    ⟨h.toPointed.map_inertia _ hi ((Iq q).one_mem) (fun a => by rw [one_smul]; exact i.commutes a),hw⟩
  have hv := hw.mul ((red_delta ht n).map_alg W)
  rw [mul_comm (Res.mapAlg i hi v),map_div₀,delta_base,div_mul_div_cancel₀ (delta_ne q W),
    map_pow,map_pow,hr.coordinate] at hv
  refine ⟨_,hv,?_⟩
  intro j hj hjc hjr hjv hc
  rw [map_div₀, ← delta_base q K,hjc] at hjv
  have hn : algebraMap _ W (τ^n • delta q (Cp q)) ≠ 0 := by
    rw [← norm_ne_zero_iff,norm_algebraMap',norm_gq]
    exact norm_ne_zero_iff.mpr (delta_ne _ _)
  have hα := he.toPointed.ext
    (h.toPointed.map_inertia j hj ((Iq q).pow_mem ht.mem n) hjc)
    ((div_left_inj' hn).mp hjv.symm)
  refine (f.test _ j _ _ (.inl ho) hα hc).mpr (fun t => ?_)
  by_cases hz : t = 0
  · rw [hz,back_zero,f.zero,map_zero,map_zero]
  have hi' := (profile_red f h (back g t)).mapAlg i hi
  rw [map_div₀, ← theta_base,i.commutes,theta_base] at hi'
  have hj' := (profile_red f h t).map j hj
  rw [map_div₀, ← theta_base,hjc,hjr, ← hr] at hj'
  have ha := (red_theta ht n).map_alg W
  have hn' := (map_ne_zero (algebraMap _ W)).mpr (smul_theta_ne q (τ^n))
  rw [map_div₀,map_pow,theta_base] at ha
  have hnζ := pow_ne_zero n ((map_ne_zero (algebraMap _ (Res W))).mpr (tameRoot ht).ne)
  have hb := hj'.div ha hnζ
  rw [div_div_div_cancel_right₀ hn',mul_div_cancel_left₀ _ hnζ] at hb
  exact he.simple _ (root_map f i.toRingHom (back_ne_zero g hz))
    (by rw [hα]; exact root_map f j hz) hi' hb

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
