module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Iwahori
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Scaled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Pole

/-!
# Charts at full level

Over spots for the projection with added poles, we construct
disks and annuli. We also verify that every annulus has a side
toward the "outer" vertices (the Gauss valuations of the original
projection).

For the resulting tame inertia relations on full-level Kummer classes,
see [`Bad.singer_geoF`](../Results.lean).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open DL Pole Sheet IsLocalRing
open Polynomial hiding map_ne_zero
open scoped LocalIntAlgebra

variable {q : Nat.Primes} {s : Shape q} {P : s.Point} {W : maximalIdeal s.R}
variable {α : Sheet q →+* ProbeField q}

/-- Lift a nonzero scaled residue root to the chart ring, giving
an actual label upon readout. -/
private lemma scaled_lift (h : Pointed α) (hw : P.readout W = α (w q))
    (o : LineForm q) {z c v : s.R} (hz : s.center z = 0)
    (hc : z ^ e q = q.val * c) (hv : W.val * z ^ (q.val-1) = q.val * v)
    (t : kq q) (ht : t ≠ 0) (hr : (o.fiber (s.center c) (s.center v)).eval t = 0) :
    ∃ x, s.center x = t ∧ o.f.eval₂ α ((P.readout (z*x))^(q.val-1)) = 0 := by
  have hs := o.scaled_simple s.center (fill W) hz c v t
  obtain ⟨x,hx,he⟩ := Responsive.simple_lift q s.center s.center_surjective _ t (by
    rw [o.scaled_map,hz,show s.center.comp (fill W) = center q from
      RingHom.ext (center_fill s W)]
    exact hr) hs
  have hu : IsUnit x := s.center_ne.mp (hx.trans_ne ht)
  have ha : o.f.eval₂ (fill W) ((z*x)^(q.val-1)) = 0 := by
    apply hu.mul_right_inj.mp
    rw [← o.scaled_eval hc (by rw [fill_w]; exact hv),he,mul_zero,mul_zero]
  refine ⟨x,hx,?_⟩
  have := congrArg P.readout ha
  rw [hom_eval₂, map_pow, map_zero, show P.readout.comp (fill W) = α from
    RingHom.ext (h.read hw)] at this
  exact this

variable {L : Type} [CommRing L] [Algebra ℂ L] {R : (L →+* L) → HQ q → Prop}
variable {S : Finset (kq q)} {t : L} {x : kq q} {i : Spot q}
variable {φ : L →ₐ[ℂ] ProbeField q}

/-! ## Disk over an inner spot -/

private lemma inner_range (f : Frame R φ.toRingHom α)
    (h : Pointed α) (hw : P.readout W = α (w q))
    (v : s.R) (hv : W.val = v * delta q s.R)
    (r : Row q) : ∃ a, P.readout a = f.z r := by
  rcases eq_or_ne r 0 with rfl|hr
  · exact ⟨0,by rw [map_zero,f.zero]⟩
  have hu : Inner α (algebraMap _ _ (s.center v)) := ⟨h,by
    rw [← hw,hv,map_mul,read_delta,mul_div_cancel_right₀ _ (delta_ne _ _)]
    exact P.red v⟩
  have hz := red_self (f.div_le hu r)
  obtain ⟨b,hb,he⟩ := hu.constant _ _ rfl (f.root hr) hz
  rw [← hb] at hz
  have hb' : b ≠ 0 := (map_ne_zero _).mp (hz.norm_iff.mp (f.div_norm hu hr))
  have ht : s.center (theta q s.R) = 0 :=
    s.center_zero.mpr (theta_local q s.R)
  obtain ⟨a,ha,he'⟩ := scaled_lift h hw f.d (c := 1) (v := v) ht
    (by rw [theta_pow,mul_one])
    (by rw [hv,mul_assoc,delta_mul,mul_comm]) b hb' (by rw [map_one]; exact he)
  exact ⟨_, hu.simple _ he' (f.root hr)
    (by rw [map_mul, read_theta, mul_div_cancel_left₀ _ (theta_ne _ _), ← ha]; exact P.red a) hz⟩

private lemma inner_disk (f : Frame R φ.toRingHom α)
    (h : Pointed α) (hw : α (w q) = φ t - tl _ x)
    (ht : Projects t) (hx : x ∈ S)
    (hi : Near i (proj S (φ t))) {b} (hb : Near (some b) (zoom x (φ t))) :
    ∃ P : (Shape.disk (q := q)).Point, Fits P φ ∧ Param P (i.coord (proj S (φ t))) := by
  let s := Shape.disk (q := q)
  let P := Shape.Point.onDisk _ hb.small
  have he : P.x = zoom x (φ t) - tl _ b := by rw [tl_teich]; exact Shape.Point.onDisk_x ..
  let v := s.X + tl s.R b
  have hv : P.readout v = zoom x (φ t) := by
    rw [map_add,show P.readout s.X = _ from he,read_tl,sub_add_cancel]
  let W : maximalIdeal s.R := ⟨v * delta q s.R,Ideal.mul_mem_left _ v (delta_local _ _)⟩
  have hr : P.readout W = α (w q) := by
    rw [hw, show W.val = _ from rfl,map_mul,hv,read_delta,zoom,div_mul_cancel₀ _ (delta_ne _ _)]
  have hn : zoom x (φ t) ≠ 0 := by
    rw [zoom,← ac_tl,← φ.commutes,← map_sub]
    exact div_ne_zero ((ht.unit _).map φ).ne_zero (delta_ne _ _)
  refine ⟨P,pointed_fits (x := x) (t := t) h (by rw [hw,Spot.coord_some,tl_teich])
    hr ?_ ?_, param_inner hx hi hn ((moves (parameter_disk q)).add b) hv⟩
  · intro g hg _ hgφ
    have hc (c : Cp q) : g (algebraMap _ _ c) = algebraMap _ _ c := by
      obtain ⟨c,rfl⟩ := (atPlace q).surjective c
      rw [from_arch,← φ.commutes]
      exact DFunLike.congr_fun hgφ _
    rw [he,zoom,← hw,← delta_base,tl_teich,map_sub,map_div₀,hc,hc,
      show g (α (w q)) = α (w q) from DFunLike.congr_fun hg _]
  · intro g hg hc hp
    refine (f.fixes_iff g hg hc).mpr (fun r => ?_)
    obtain ⟨a,ha⟩ := inner_range f h hr v rfl r
    rw [← ha,hp]

/-! ## Edge -/

variable {η u : s.R}

/-- Lifting w through the edge chart by a large root. -/
private lemma edge_lift {o : LineForm q} (h : o.Near α ((P.x)^(q.val-1)))
    (he : s.X * η = theta q s.R) (hη : s.center η = 0) :
    ∃ (W : maximalIdeal s.R) (u : s.R), IsUnit u ∧ W.val = s.X ^ d q * u ∧
      P.readout W = α (w q) := by
  have hr := Ideal.pow_mem_of_mem _ s.X_mem _ (Nat.sub_pos_of_lt q.2.one_lt)
  have hz := Ideal.mul_mem_right (η ^ e q) _ (Ideal.pow_mem_of_mem _ s.X_mem _ (d_pos q))
  have hyr : P.readout (s.X ^ (q.val-1)) = P.x ^ (q.val-1) := map_pow ..
  have hyz : P.readout (s.X ^ d q * η ^ e q) = q.val / (P.x ^ (q.val-1)) := by
    rw [eq_div_iff h.ne, ← hyr,← map_mul,mul_right_comm, ← pow_add,d_add,← mul_pow,he,
      theta_pow,map_natCast]
  obtain ⟨W,a,b,hW,-,hb,heq⟩ := h.solve hr hz hyr hyz
  have hu : IsUnit (1 + η ^ e q * a) := s.center_ne.mp (by
    rw [map_add,map_mul,map_pow,hη]
    simp [(e_pos q).ne'])
  refine ⟨W,_,hu.neg.mul hb.ringInverse, ?_,hW⟩
  apply hb.mul_left_inj.mp
  rw [mul_assoc,mul_assoc,heq,Ring.inverse_mul_cancel _ hb,mul_one,
    ← pow_mul, ← d_eq]
  ring

private lemma fiber_edge (o : LineForm q) {b : kq q} (hb : b ≠ 0) :
    ∃ t, t ≠ 0 ∧ (o.fiber 0 b).eval t = 0 := by
  have hn := Nat.sub_pos_of_lt q.2.one_lt
  have hd := mul_ne_zero hb o.b_unit
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq
    (-center q (o.A.coeff 0) / (b * center q o.b)) hn
  have ht' : t ≠ 0 := by
    rintro rfl
    exact div_ne_zero (neg_ne_zero.mpr o.A_unit) hd (ht.symm.trans (zero_pow hn.ne'))
  have he : t^q.val = t^(q.val-1) * t := by
    rw [← pow_succ,Nat.sub_add_cancel q.2.one_lt.le]
  refine ⟨t,ht',?_⟩
  simp [LineForm.fiber,o.scaled_zero,he,← mul_assoc,ht,mul_div_cancel₀ _ hd]

/-- Along with the large root, the chart supplies some small root.
These suffice, via the addition law, to fix the whole frame. -/
private lemma edge_small (h : Pointed α) (o : LineForm q)
    (he : s.X * η = theta q s.R) (hη : s.center η = 0)
    (hu : IsUnit u) (hw : W.val = s.X ^ d q * u)
    (hr : P.readout W = α (w q)) :
    ∃ z, o.f.eval₂ α ((P.readout z) ^ (q.val-1)) = 0 ∧
      ‖P.readout z‖ ≤ ‖theta q (ProbeField q)‖ := by
  let z := theta q s.R * η ^ q.val
  let c := (η ^ q.val) ^ e q
  have hz : s.center z = 0 := by rw [map_mul,map_pow,hη,zero_pow q.2.ne_zero,mul_zero]
  have hc : s.center c = 0 := by
    rw [map_pow,map_pow,hη,zero_pow q.2.ne_zero,zero_pow (e_pos q).ne']
  have hc' : z ^ e q = q.val * c := by rw [mul_pow,theta_pow]
  have hv : W.val * z ^ (q.val-1) = q.val * u := by
    rw [hw,mul_right_comm,mul_pow,← pow_mul,mul_comm q.val,← d_eq,
      mul_comm _ (η ^ d q),← mul_assoc,← mul_pow,he,← pow_add,d_add,theta_pow]
  obtain ⟨t,ht,hf⟩ := fiber_edge o (s.center_ne.mpr hu)
  obtain ⟨a,-,ha⟩ := scaled_lift h hr o hz hc' hv t ht (hc.symm ▸ hf)
  refine ⟨_,ha,?_⟩
  rw [mul_assoc,map_mul,read_theta,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.red _).le

private lemma edge_fits (f : Frame R φ.toRingHom α) (h : Pointed α)
    (hw : α (w q) = φ t - tl _ x)
    (he : s.X * η = theta q s.R) (hη : s.center η = 0)
    {r} (hr : r ≠ 0) (hx : P.x = f.z r) (hl : ‖theta q (ProbeField q)‖ < ‖f.z r‖) :
    Fits P φ ∧ ∃ u, IsUnit u ∧ P.readout (s.X ^ d q * u) = φ t - tl _ x := by
  have hn : f.d.Near α ((P.x)^(q.val-1)) := hx.symm ▸ (f.near h hr)
  obtain ⟨W,u,hu,heq,hW⟩ := edge_lift hn he hη
  obtain ⟨z,hz,hsmall⟩ := edge_small h f.d he hη hu heq hW
  obtain ⟨r',hr',hy⟩ := f.root_row hz
  have hne : f.z r ^ (q.val-1) ≠ f.z r' ^ (q.val-1) := fun he =>
    (pow_lt_pow_left₀ (hsmall.trans_lt hl) (norm_nonneg _)
      (Nat.sub_pos_of_lt q.2.one_lt).ne').ne (by rw [← norm_pow,← norm_pow,he,hy])
  refine ⟨pointed_fits (x := x) (t := t) h (by rw [hw,Spot.coord_some,tl_teich]) hW ?_ ?_,
    u,hu,by rw [← heq,hW,hw]⟩
  · intro g hg hc hgφ
    rw [hx]
    exact (f.fixes_iff g hg hc).mp hgφ r
  · intro g hg hc hp
    exact (f.fixes_iff g hg hc).mpr
      (f.fixes_pair g hg hr hr' hne (by rw [← hx]; exact hp _) (by rw [hy,hp]))

private def TestChart (S : Finset (kq q)) (t : L) (φ : L →ₐ[ℂ] ProbeField q) : Prop :=
  ∃ D : SpotChart q, D.Accepts φ ∧ D.Guard (proj S t) (fun v => v.Gauss t) φ

private lemma edge_test (he : s.X * η = theta q s.R) (hη : s.center η = 0)
    (b₀ : s.Side) (hb₀ : s.side b₀ s.X ≠ 0)
    (hs : ∀ b, s.side b s.X ≠ 0 ∨ s.side b η ≠ 0)
    (hf : Fits P φ) (hu : IsUnit u) (heq : P.readout (s.X ^ d q * u) = φ t - tl _ x)
    (hx : x ∈ S) (hi : proj S (φ t) = i.seed) :
    TestChart S t φ := by
  let w := s.X ^ d q * u
  let r := η ^ d q * Ring.inverse u
  have hm : w * r = delta q s.R := by
    rw [mul_mul_mul_comm,Ring.mul_inverse_cancel _ hu,mul_one,← mul_pow,he,delta]
  have hw : s.center w = 0 := by
    rw [map_mul,map_pow,s.center_X,zero_pow (d_pos q).ne',zero_mul]
  have hr : s.center r = 0 := by
    rw [map_mul,map_pow,hη,zero_pow (d_pos q).ne',zero_mul]
  have hs' (b) (hb : s.side b s.X ≠ 0) : s.side b w ≠ 0 := by
    rw [map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ hb) (hu.map _).ne_zero
  have hp : Param P (i.coord (proj S (φ t))) := by
    refine param_edge hx (hi.symm ▸ Near.seed i) hm hw hr (fun b => (hs b).imp (hs' b) ?_) heq
    intro hb
    rw [map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ hb) (hu.ringInverse.map _).ne_zero
  rw [hi,Spot.coord_seed] at hp
  obtain ⟨a,ha,hpa⟩ := hp
  let D : SpotChart q := ⟨s,a,ha,P,hpa⟩
  refine ⟨D,Fits.accepts hf,D.guard_gauss _ t φ b₀ _ (teich_red x).le w ?_
    (s.ord_pos.mpr ⟨hw,hs' b₀ hb₀⟩)⟩
  rw [show D.point.readout w = _ from heq,tl_teich,add_sub_cancel]

private lemma edge (f : Frame R φ.toRingHom α)
    (h : Pointed α) (hw : α (w q) = φ t - tl _ x)
    (hx : x ∈ S) (hi : proj S (φ t) = i.seed)
    (he : ‖delta q (ProbeField q)‖ < ‖α (w q)‖) : TestChart S t φ := by
  obtain ⟨r,hr,hl⟩ := f.outer_root h he
  have hp := (norm_nonneg _).trans_lt hl
  let c : Thickness q := ⟨_,theta_ne q (Cp q),theta_lt _ _⟩
  let y := theta q (ProbeField q) / f.z r
  have hy : ‖y‖ < 1 := by rw [norm_div,div_lt_one hp]; exact hl
  have hm : f.z r * y = algebraMap _ _ c.c :=
    (mul_div_cancel₀ _ (norm_pos_iff.mp hp)).trans (theta_base _ _).symm
  let s := Shape.ann c
  let P : s.Point := Shape.Point.onAnn c _ _ (f.small h r) hy hm
  let η : s.R := AnnPos.Y c
  have hP : P.x = f.z r := Shape.Point.onAnn_x ..
  have hc : c.val = theta q (ballCp q) := Subtype.ext (theta_val q (Cp q)).symm
  have hθη : s.X * η = theta q s.R :=
    (AnnPos.X_mul_Y c).trans ((congrArg (algebraMap _ _) hc).trans (theta_alg q s.R))
  have hη := s.center_zero.mpr (AnnPos.Y_mem c)
  obtain ⟨hf,u,hu,heq⟩ := edge_fits f h hw hθη hη hr hP hl
  have hb : s.side false s.X ≠ 0 := (sideX false).trans_ne PowerSeries.X_ne_zero
  refine edge_test hθη hη false hb ?_ hf hu heq hx hi
  rintro (_|_)
  · exact .inl hb
  · exact .inr ((sideY true).trans_ne PowerSeries.X_ne_zero)

/-! ## Model -/

private lemma disk_test {P : (Shape.disk (q := q)).Point} (hi : proj S (φ t) = i.seed)
    (hf : Fits P φ) (hp : Param P (i.coord (proj S (φ t)))) : TestChart S t φ := by
  rw [hi,Spot.coord_seed] at hp
  obtain ⟨D,ha,hd⟩ := hasChart hf hp
  exact ⟨D,ha,fun h => (h hd).elim⟩

structure FullCover (t : L) (S : Finset (kq q)) (R : (L →+* L) → HQ q → Prop) : Prop where
  infinity : DiskAt (q := q) t none
  other : ∀ x ∉ S, DiskAt t (some x)
  full : ∀ x ∈ S, Full t x R

lemma FullCover.guarded (hc : FullCover t S R) (ht : Projects t) :
    Models.Guarded (proj S t) (fun v : Widget q L => v.Gauss t) := by
  intro i φ hi
  rw [proj_map S φ ht] at hi
  have hn : Near i (proj S (φ t)) := hi.symm ▸ Near.seed i
  rcases regions hn with ⟨hr,hnear,hd⟩ | ⟨x,hx,hnx,hregion⟩
  · have : DiskAt t i := by
      cases i with
      | none => exact hc.infinity
      | some x => exact hc.other x (fun hx => hd x hx rfl)
    obtain ⟨P,hf,hp⟩ := this φ hnear
    exact disk_test hi hf (hr.param hn hp)
  obtain ⟨α,h,hw⟩ := exists_sheet (q := q) _ hnx
  obtain ⟨f⟩ := hc.full x hx φ.toRingHom α (at_spot h (by rw [hw,tl_teich,Spot.coord_some]))
  rcases hregion with he | ⟨_,hb⟩
  · exact edge f h hw hx hi (by rw [hw]; exact he)
  · obtain ⟨_,hf,hp⟩ := inner_disk f h hw ht hx hn hb
    exact disk_test hi hf hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
