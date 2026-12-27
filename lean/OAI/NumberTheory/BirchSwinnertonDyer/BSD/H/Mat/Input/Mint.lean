module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Dyad

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

open Category BSD.SharedCat

variable {σ : Speed} {F : Level} {a b : ℕ → F} {r : Rate} {M N : Family F r}
  {A : Arith.{u}} {p q : Pole}

/-! Minting depth currencies for effective divisors. -/

namespace Input

open Subobject

section

variable {X : A.C} [Bundle X] (j : X ≅ 𝟙_ A.C)
  {d e v : Depth A} {f g : GenHom X X}

include j

private lemma read_one (hf : Carries d e f) (hg : Carries d v g) (w : f + g = 𝟙 _) :
    d.sub ≤ e.sub ⊔ v.sub := by
  suffices h : d.down X ≤ e.down X ⊔ v.down X by
    have := push_mono j.hom h
    rwa [push_sup,d.push_down_of_epi,e.push_down_of_epi,v.push_down_of_epi,
      Depth.down_unit,Depth.down_unit,Depth.down_unit] at this
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have eq : d.tr X = (a ≫ e.tr X) + (b ≫ v.tr X) := generic_map_injective (by
    rw [Functor.map_add,ha,hb, ← Preadditive.comp_add,w,comp_id])
  rw [Depth.down,← push_top,eq]
  refine (push_add_le ..).trans ?_
  rw [push_comp,push_comp]
  exact sup_le_sup (push_le_image ..) (push_le_image ..)

omit [Bundle X] in
/-- Transport of a depth through a generic unit. -/
private lemma transport [IsIso f] (hf : Carries d 0 f) :
    ∃ e, Carries d e f ∧ e.cost = d.cost := by
  obtain ⟨u,h⟩ := Carries.to_zero_iff.mp
    ((Carries.map j.inv (d := d)).comp (hf.comp (Carries.map j.hom)))
  have : IsIso (A.η.map u) := by rw [h]; infer_instance
  have : Mono u := (mono_generic_iff _).mp (by infer_instance)
  let e : Depth A := {
    sub := Subobject.mk u
    isEquivalence := Functor.isEquivalence_of_iso ((tensoringRight A.C).mapIso
      ((underlyingIso u ≪≫ λ_ _).symm))
    full := by rw [← underlyingIso_hom_comp_eq_mk,Functor.map_comp]; infer_instance
  }
  refine ⟨e, ?_, congrArg Neg.neg (deg_iso (underlyingIso u ≪≫ λ_ _))⟩
  have ht : Carries d e (A.η.map j.inv ≫ f ≫ A.η.map j.hom) := by
    have he : (λ_ _).inv ≫ e.tr (𝟙_ A.C) = e.ι := by
      rw [Depth.tr,show (ρ_ (𝟙_ A.C)).hom = (λ_ _).hom by monoidal,
        leftUnitor_naturality, Iso.inv_hom_id_assoc]
    refine ⟨(underlyingIso u).inv ≫ (λ_ _).inv, ?_⟩
    rw [assoc,he,← h]
    congr 1
    rw [Iso.inv_comp_eq]
    exact (underlyingIso_hom_comp_eq_mk u).symm
  have := (Carries.map j.hom).comp (ht.comp (Carries.map j.inv))
  rwa [assoc,← Functor.map_comp_assoc,j.hom_inv_id,A.η.map_id,id_comp,assoc,
    ← Functor.map_comp,j.hom_inv_id,A.η.map_id,comp_id] at this

omit [Bundle X] in
private lemma read_landing (hf : Lands f d) (hg : Carries e 0 g) (w : g ≫ f = 𝟙 _) :
    d ≤ e := by
  obtain ⟨x,h⟩ := Carries.to_zero_iff.mp hg
  have k : e.down X ≤ d.down X := hf x _ (by rw [h,assoc,w,comp_id])
  have k := push_mono j.hom k
  rwa [e.push_down_of_epi,d.push_down_of_epi,Depth.down_unit,Depth.down_unit] at k

end

variable (i : Input A F) {d e : Depth A}

structure Coin (p : Pole) (d : Depth A) : Prop where
  eff : Effective F p
  cost : d.cost = p.width
  issued : ∃ a b : ℕ → F,
    Balanced i.speed (p.width • dyad - p) a b ∧
    Carries (i.dyadCoin p.width) d (i.rent (times 1 a))

lemma coin_exists (h : Effective F p) : ∃ d, i.Coin p d := by
  obtain ⟨a,b,k,_⟩ := exists_balanced i.speed
    ((eff_dyad.valid.smul p.width).sub h.valid) (by simp)
  have hc := i.carries_dyad (Pole.width_nonneg h.nonneg)
    ((k.fore.mono (eff_dyad.valid.smul _) (sub_le_self _ h.nonneg)).times 1)
  have : IsIso (i.rent (times 1 a)) := ⟨_,(k.rent_cancel i 1).2,(k.rent_cancel i 1).1⟩
  obtain ⟨d,hd,c⟩ := transport i.unit hc
  exact ⟨d,h,c.trans (i.cost_dyadCoin (Pole.width_nonneg h.nonneg)),a,b,k,hd⟩

variable {i}

lemma Coin.unsigned (h : i.Coin p d) : 0 ≤ p.width :=
  Pole.width_nonneg h.eff.nonneg

lemma Coin.carries (h : i.Coin p d) (k : i.Coin q e)
    (b : MB i.speed (p-q) M) : Carries d e (i.rent M) := by
  obtain ⟨u,v,x,hx⟩ := h.issued
  obtain ⟨s,t,y,hy⟩ := k.issued
  have hx := i.rent_times_carries (x.fore.times 1).paid r hx
  have hy := i.rent_times_carries (y.fore.times 1).paid r hy
  have : IsIso (i.rent (times r u)) := ⟨_,(x.rent_cancel i r).2,(x.rent_cancel i r).1⟩
  have hx := carries_inv hx (by rw [h.cost, i.cost_dyadCoin h.unsigned])
  have b' : MB i.speed (p.width • dyad - q.width • dyad)
      (times r t * (M * times r u)) := by
    convert (y.back.times r).mul (b.mul (x.fore.times r)) using 1
    abel
  have := hx.comp ((i.carries_change k.unsigned b').comp hy)
  rwa [i.rent_mul (y.back.times r).paid (b.paid.mul (x.fore.times r).paid),
    i.rent_mul b.paid (x.fore.times r).paid,assoc,(y.rent_cancel i r).1,comp_id,
    IsIso.inv_hom_id_assoc] at this

lemma Coin.unique (h : i.Coin p d) (k : i.Coin p e) : d = e := by
  refine Depth.eq_of_cost ?_ (by rw [h.cost,k.cost])
  have id := k.carries h (M := (1 : Family F 1)) (by
    rw [sub_self]; exact ⟨.zero, by rw [widen_one]; exact .one⟩)
  rw [Depth.le_def]
  simpa using read_one i.unit id (Carries.zero (e := d)) (by rw [add_zero,i.rent_one])

lemma Coin.add (h : i.Coin p d) (k : i.Coin q e) :
    i.Coin (p+q) (d+e) := by
  obtain ⟨u,v,x,hx⟩ := h.issued
  obtain ⟨s,t,y,hy⟩ := k.issued
  refine ⟨h.eff.add k.eff,by simp [h.cost,k.cost],s*u,t*v,?_,?_⟩
  · rw [Pole.width_add,add_smul,show p.width • dyad + q.width • dyad - (p+q) =
      (q.width • dyad - q)+(p.width • dyad - p) by abel]
    exact ⟨y.fore.mul x.fore,by rw [neg_add]; exact y.back.mul x.back,
      by rw [mul_mul_mul_comm,y.cancel,x.cancel,mul_one]⟩
  · rw [Pole.width_add, Shift.map_add _ h.unsigned k.unsigned, map_mul,
      i.rent_mul (y.fore.times 1).paid (x.fore.times 1).paid]
    refine ((Carries.shift_iff _).mpr hx).comp ?_
    rw [add_comm d, add_comm d, Carries.shift_iff]
    exact hy

lemma Coin.finite (v : FPlace F) {s : ℝ} (hs : 0 ≤ s)
    (k : i.Coin (s • (Cell.place F (.finite v)).pole) e) :
    e = i.place v s := by
  let q := s • (Cell.place F (.finite v)).pole
  change i.Coin q e at k
  symm
  apply Depth.eq_of_cost
  case h' =>
    rw [k.cost,Shift.cost_apply _ hs,i.weight]
    simp [q,mul_comm]
  let t := q.width
  have ha : Effective F (t • Pole.H) := Effective.smul ⟨.H,Pole.H_nonneg⟩ k.unsigned
  obtain ⟨d,h⟩ := i.coin_exists ha
  obtain ⟨a,b,x,tag⟩ := exists_balanced i.speed (ha.valid.sub k.eff.valid)
    (by simp [t])
  have tag := tag t (sub_le_self _ k.eff.nonneg)
  refine read_landing i.unit ?_ ?_ (x.rent_cancel i 1).1
  · rw [i.rent_act tag]
    apply i.lands tag
    intro u hu
    apply x.fore.deep
    simp only [q,Pole.down_sub,Pole.down_smul,Pole.down_place,ite_true,Pole.H,Pole.down_atBase]
    rw [_root_.ite_eq_right (by exact nofun)]
    linarith
  · exact (k.carries h (by simpa using x.back.times 1)).weaken le_rfl d.nonneg

lemma Coin.coprm (h : i.Coin p d) (k : i.Coin q e) (disjoint : p ⊓ q = 0) :
    d.Coprm e := by
  have test (v : FPlace F) : ∃ s, (i.place v s).sub ≤ d.sub ⊔ e.sub := by
    let s := (p⊔q).width / F.mass (.finite v)
    have hs : 0 ≤ s := div_nonneg
      (Pole.width_nonneg (h.eff.nonneg.trans le_sup_left)) (F.mass_pos _).le
    let R := s • (Cell.place F (.finite v)).pole
    have hr : Effective F R := (Effective.place ..).smul hs
    obtain ⟨D,x⟩ := i.coin_exists hr
    refine ⟨s, ?_⟩
    rw [← Coin.finite v hs x]
    have le : 0 ≤ (R-p) ⊔ (R-q) := by
      rw [← sub_inf,disjoint,sub_zero]
      exact hr.nonneg
    have w : 0 ≤ ((R-p) ⊓ (R-q)).width := by
      rw [← sub_sup,Pole.width_sub]
      simp [R,s,(F.mass_pos _).ne']
    obtain ⟨a,b,u,v,r⟩ := split_one i.speed
      (hr.valid.sub h.eff.valid) (hr.valid.sub k.eff.valid) le w
    apply read_one i.unit (x.carries h (u.times 1)) (x.carries k (v.times 1))
    rw [← i.rent_add (u.times 1).paid (v.times 1).paid,← map_add,r,map_one,i.rent_one]
  obtain ⟨v,w,ne⟩ := exists_pair_ne (FPlace F)
  obtain ⟨s,a⟩ := test v
  obtain ⟨t,b⟩ := test w
  have := sup_le a b
  rw [i.separated ne s t] at this
  exact top_le_iff.mp this

/-- Creation of divisor depths and matrix actions on the component. -/
theorem mint (i : Input A F) : ∃ d, Fits i d := by
  choose! d spec using fun p (hp : Effective F p) => i.coin_exists hp
  exact ⟨d, {
    zero := by rw [← Depth.cost_eq_zero,(spec _ .zero).cost,Pole.width_zero]
    add hp hq := (spec _ (hp.add hq)).unique ((spec _ hp).add (spec _ hq))
    cost hp := (spec _ hp).cost
    coprm hp hq := (spec _ hp).coprm (spec _ hq)
    action := i.action_of_costLaw (fun hp hq => (spec _ hp).carries (spec _ hq))
  }, fun v _ hs => Coin.finite v hs (spec _ ((Effective.place ..).smul hs))⟩

end Input

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
