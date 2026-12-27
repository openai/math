module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Beacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Probability
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedLaws


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Conductor Polynomial _root_.Function Function Filter Set MeasureTheory
open scoped commutatorElement

namespace BSD.P8.Voyager
open Common Shoal Law

section window
variable (E : AV ℚ) (n : ℕ) [NeZero n]

omit [NeZero n] in
private theorem clear_conj (g f : GalAbs ℚ) :
    Clear E n (g * f * g⁻¹) ↔ Clear E n f := by
  let L := E.ρₙ n g
  rw [Clear, Clear, map_mul, map_mul, map_inv, L.surjective.forall]
  refine forall_congr' fun x => ?_
  change (L (E.ρₙ n f (L.symm (L x))) = L x → L x = 0) ↔ _
  rw [L.symm_apply_apply, L.injective.eq_iff, EmbeddingLike.map_eq_zero_iff]

private theorem window_conj : Invariant (window E n) := by
  intro g f
  simp only [window, mem_ofPred_eq, map_mul, map_inv, clear_conj]
  rw [mul_comm (cycMod _ _ g), mul_inv_cancel_right]

private theorem window_clopen : IsClopen (window E n) :=
  have h := cycMod_open_ker ℚ (2*n)
  have c : IsClopen ((cycMod ℚ (2*n)).ker : Set (GalAbs ℚ)) :=
    ⟨(cycMod ℚ (2*n)).ker.isClosed_of_isOpen h, h⟩
  c.inter
    (clopen_of_lc (E.lc_ρₙ n) (fun f => ∀ x, f x = x → x = 0))

private theorem comm (f : GalAbs ℚ) (a b : (E.ρₙ n).ker) :
    f * ⁅a.val, b.val⁆ ∈ window E n ↔ f ∈ window E n := by
  simp only [window,mem_ofPred_eq,Clear,map_mul,map_commutatorElement]
  rw [show E.ρₙ n a.val = 1 from a.prop,
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (cycMod _ _ a.val) _),
      commutatorElement_eq_one_iff_mul_comm.mpr (by rw [one_mul,mul_one]),mul_one,mul_one]

private theorem fixes {f : GalAbs ℚ} (hf : f ∈ window E n) :
    cycMod ℚ n f = 1 := by
  ext
  rw [cycMod_cast f (dvd_mul_left _ 2), hf.1, Units.val_one,map_one]
  rfl

private theorem rel {f : GalAbs ℚ} (hf : f ∈ window E n) (x) :
    x ∈ E.relators n f :=
  (E.test_easy n f hf.2).2.symm ▸ Submodule.mem_top

end window

open AddSubgroup

private theorem multiples {G : Type} [AddCommGroup G] [Finite G] [IsAddCyclic G]
    (x y : G) (h : addOrderOf x ∣ addOrderOf y) : x ∈ zmultiples y := by
  let H := ntors G (addOrderOf y)
  obtain ⟨z,hz⟩ := IsAddCyclic.exists_ofOrder_eq_natCard (α := H)
  have e : zmultiples y = H := by
    refine eq_of_le_of_card_ge (zmultiples_le.mpr (addOrderOf_nsmul_eq_zero y)) ?_
    rw [Nat.card_zmultiples,←hz]
    exact Nat.le_of_dvd (addOrderOf_pos y)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ntors.smul z))
  rw [e]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp h

namespace Beacon

variable {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ}
    {s : Nat.Primes → ℕ → Set Nat.Primes} {p q : Nat.Primes}
    {n : ℕ} [NeZero n]
    (h : Beacon P y s) (hp : PP p n) (hn : 2 < n)

private def cost (t : E.LiftProfile P n) (y : E.pts ℚ) (f : GalAbs ℚ) : ZMod n :=
  t.c f (Modn.mk n y) (Modn.mk n y)

include h hp hn

private theorem realizes :
    Represents (window E n) (s p n) :=
  ⟨window_clopen ..,window_conj E n,h.glass hp (by omega),h.via_frob hp (by omega)⟩

private theorem tone (z : ZMod n) : ∃ a b, P.eP n a b = z := by
  obtain ⟨k,rfl⟩ := hp
  cases k with
  | zero => simp at hn
  | succ k =>
    let m := p.val ^ k
    let n := p.val ^ (k+1)
    obtain ⟨a,b,hab⟩ : ∃ a b, m • P.eP n a b ≠ 0 := by
      by_contra! ht
      have ha (a : E.Short n) : m • a = 0 :=
        (Biext.Universal.eP_nondegenerate n (P:=P) h.dual.1).1 _ fun b => by
          rw [map_nsmul,LinearMap.smul_apply,ht]
      let f (a : E.Short n) : E.Short m :=
        ⟨a.val,congrArg Subtype.val (ha a)⟩
      have le := Nat.card_le_card_of_injective f
        (fun x y h => Subtype.ext (congrArg (fun z : E.Short m => z.val) h))
      rw [E.card_short,E.card_short,h.dim] at le
      refine le.not_gt (Nat.pow_lt_pow_left ?_ (by decide))
      exact pow_lt_pow_right₀ p.prop.one_lt (by omega)
    have full : addOrderOf (P.eP n a b) = Nat.card (ZMod n) := by
      rw [Nat.card_zmod]
      exact addOrderOf_eq_prime_pow hab <| addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (by simpa using addOrderOf_dvd_natCard (P.eP n a b))
    obtain ⟨i,hi⟩ := multiples z (P.eP n a b) (full.symm ▸ addOrderOf_dvd_natCard z)
    exact ⟨a,i • b, (map_zsmul ..).trans hi⟩

private theorem split (a : (E.ρₙ n).ker) : cycMod ℚ n a.val = 1 := by
  obtain ⟨u,v,e⟩ := h.tone hp hn 1
  have hg := P.eP_galois n a.val u v
  rw [show E.ρₙ n a.val = 1 from a.prop] at hg
  change (P.eP n u v) = _ at hg
  rw [e, mul_one] at hg
  exact Units.ext hg.symm

private theorem rotation (t : E.LiftProfile P n) (z : zmultiples (2 : ZMod n)) :
    ∃ g, (∀ f, f*g ∈ window E n ↔ f ∈ window E n) ∧
      (∀ f ∈ window E n, cost t y (f*g) = cost t y f + z.val) := by
  obtain ⟨i,hi⟩ := z.prop
  obtain ⟨u,v,e⟩ := h.tone hp hn (i : ZMod n)
  obtain ⟨a,ha⟩ := h.full hp u
  obtain ⟨b,hb⟩ := h.full hp v
  refine ⟨_,fun f => comm E n f a b, fun f hf => ?_⟩
  have hs := t.shift a b (fixes E n hf) (h.split hp hn a) (h.split hp hn b)
    (rel E n hf (Modn.mk n y)) (rel E n hf (Modn.mk n y))
  beta_reduce at ha hb hi
  rw [ha,hb,e] at hs
  rw [←hi,zsmul_eq_mul,mul_two]
  exact hs

omit h in
private theorem steps : addOrderOf (2 : ZMod n) = n / keel p := by
  rw [show (2 : ZMod n) = 2 • (1 : ZMod n) by simp,
    addOrderOf_nsmul, ZMod.addOrderOf_one, hp.gcd_eq (by omega)]

section
omit h hp hn

omit [NeZero n] in
private theorem order_unit (u : (ZMod n)ˣ) (x : ZMod n) :
    addOrderOf (u.val * x) = addOrderOf x :=
  addOrderOf_injective (AddMonoidHom.mk' (u.val * ·) (mul_add _)) u.mulLeft.injective x

private theorem order_conj (t : E.LiftProfile P n) (y : E.pts ℚ) (g f : GalAbs ℚ) :
    addOrderOf (cost t y (g*f*g⁻¹)) = addOrderOf (cost t y f) := by
  rw [cost,cost,t.conj,order_unit]

private theorem clopen_order (t : E.LiftProfile P n) (y : E.pts ℚ) (F : ℕ → Prop) :
    IsClopen {f | F (addOrderOf (cost t y f))} :=
  clopen_of_lc t.locallyConstant (fun g => F (addOrderOf (g (Modn.mk n y) (Modn.mk n y))))

private theorem subset_transfer {S T : Set (GalAbs ℚ)} {u : Set Nat.Primes}
    (hs : Represents S u) (tc : IsClopen T) (ti : Invariant T)
    (he : ∀ᶠ q in cofinite, q ∈ u → (ratPlace q).arithFrob ∈ T) :
    S ⊆ T := by
  intro f hf
  by_contra h
  have r : Represents (S ∩ Tᶜ) ∅ := by
    refine ⟨hs.clopen.inter tc.compl,fun g f =>
      and_congr (hs.conj g f) (not_congr (ti g f)), ⟨f,hf,h⟩, ?_⟩
    filter_upwards [he,hs.eventual] with q a b
    exact ⟨False.elim,fun k => k.2 (a (b.mpr k.1))⟩
  apply usingHaar
  intro _ _ μ _ _
  exact ((r.density μ).infinite (r.pos μ).ne') finite_empty

end

private def Linked (t : E.LiftProfile P n) (p : Nat.Primes) (y : E.pts ℚ)
    (u : Set Nat.Primes) : Prop :=
  ∀ᶠ q in cofinite, q ∈ u →
    addOrderOf (cost t y (ratPlace q).arithFrob) ∣ n / keel p ∧
    (Win E p q ↔ addOrderOf (cost t y (ratPlace q).arithFrob) = n / keel p)

private theorem linked :
    ∃ t : E.LiftProfile P n, Linked t p y (s p n) := by
  obtain ⟨t,ht⟩ := AV.exists_liftProfile P hp h.dual h.symm (h.noP p) (h.tame p)
  use t
  filter_upwards [(h.realizes hp hn).eventual] with q e hq
  obtain ⟨χ,Θ,c⟩ := h.charted hp (by omega) hq
  have kr := rel E n (e.mp hq) (Modn.mk n y)
  have ho : addOrderOf (χ.contact P y y) = addOrderOf (cost t y (ratPlace q).arithFrob) := by
    rw [(ht q (h.two hq) c.good).contact χ kr kr,
        addOrderOf_injective _ (QModZ.ofZMod_injective _),order_unit]
    rfl
  rw [←ho]
  exact ⟨c.cost_upper hn,c.win_cost hn⟩

private theorem support {t : E.LiftProfile P n} (ht : Linked t p y (s p n))
    {f} (hf : f ∈ window E n) :
    cost t y f ∈ zmultiples (2 : ZMod n) := by
  refine multiples _ _ ?_
  rw [steps hp hn]
  refine subset_transfer (h.realizes hp hn) (clopen_order t y (· ∣ n / keel p))
    ?_ ?_ hf
  · intro g f; simp only [mem_ofPred_eq,order_conj]
  · filter_upwards [ht] with q e hq
    exact (e hq).1

private theorem fair [MeasurableSpace (GalAbs ℚ)] [BorelSpace (GalAbs ℚ)]
    (μ : Measure (GalAbs ℚ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {t : E.LiftProfile P n} (ht : Linked t p y (s p n)) (T : Set (ZMod n)) :
    μ.real (window E n ∩ {f | cost t y f ∈ T}) =
      μ.real (window E n) *
        ((Nat.card {i : zmultiples (2 : ZMod n) // i.val ∈ T} : ℝ) /
          Nat.card (zmultiples (2 : ZMod n))) := by
  choose g stable fee using h.rotation hp hn t
  have ws := (window_clopen E n).isOpen.measurableSet
  have cl : IsClopen {f | cost t y f ∈ T} :=
    clopen_of_lc t.locallyConstant (fun c => c (Modn.mk n y) (Modn.mk n y) ∈ T)
  refine shift_eq μ (ws.inter cl.isOpen.measurableSet) (fun i f => g i * f)
    (fun i => measurePreserving_mul_left μ _) ?_ ws _ (fun f hf => ?_)
  · intro i f
    rw [←window_conj E n f (g i * f),←mul_assoc,mul_inv_cancel_right,stable]
  let j : zmultiples (2 : ZMod n) := ⟨_, h.support hp hn ht hf⟩
  congr 2
  refine Nat.card_congr ((Equiv.addLeft j).subtypeEquiv fun i => ?_)
  have he := t.conj f (g i * f) (Modn.mk n y) (Modn.mk n y)
  rw [←mul_assoc,mul_inv_cancel_right,fixes E n hf,Units.val_one,one_mul] at he
  have he' : cost t y (g i * f) = cost t y (f * g i) := he.symm
  rw [mem_ofPred_eq,he',fee i f hf]
  rfl

omit h in
private theorem rate :
    let H := zmultiples (2 : ZMod n)
    (Nat.card {i : H // addOrderOf i.val = n / keel p} : ℝ) / Nat.card H =
      1 - 1 / (p.val : ℝ) := by
  intro H
  classical
  have card : Nat.card H = n / keel p :=
    (Nat.card_zmultiples _).trans (steps hp hn)
  let := Fintype.ofFinite H
  have ct : Nat.card {i : H // addOrderOf i = n / keel p} = (n / keel p).totient := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    apply IsAddCyclic.card_addOrderOf_eq_totient
    rw [←Nat.card_eq_fintype_card,card]
  simp only [addOrderOf_coe]
  rw [ct,card]
  have big : 1 < n / keel p := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (keel p))
    rw [one_mul, Nat.div_mul_cancel (hp.keel_dvd (by omega))]
    exact hp.big.mp hn
  obtain ⟨k,hk⟩ := hp.of_dvd (Nat.div_dvd_of_dvd (hp.keel_dvd (by omega)))
  cases k with
  | zero => rw [hk,pow_zero] at big; omega
  | succ k =>
    rw [hk,Nat.totient_prime_pow p.prop (by omega), Nat.add_sub_cancel, pow_succ]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub p.prop.one_lt.le,Nat.cast_one]
    have : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    field_simp

omit [NeZero n] in
public theorem density :
    HasConditionalDensity (s p n) {q | Win E p q} (1 - 1 / (p.val : ℝ)) := by
  have : NeZero n := ⟨hp.pos.ne'⟩
  obtain ⟨t,ht⟩ := h.linked hp hn
  apply usingHaar
  intro _ _ μ _ _
  refine Represents.transfer μ (h.realizes hp hn) (clopen_order t y (· = n / keel p))
    ?_ ?_ ?_
  · intro g f; simp only [mem_ofPred_eq,order_conj]
  · filter_upwards [ht] with q e hq
    exact (e hq).2
  · rw [←rate hp hn]
    exact h.fair hp hn μ ht {z | addOrderOf z = n / keel p}

omit [NeZero n] in
public theorem infinite :
    {q ∈ s p n | Win E p q}.Infinite := by
  obtain ⟨_,hd,_,he⟩ := h.density hp hn
  exact he.infinite (mul_pos hd (sub_pos.mpr
    ((div_lt_one (by exact_mod_cast p.prop.pos : (0:ℝ) < p.val)).mpr (by exact_mod_cast p.prop.one_lt)))).ne'

end Beacon
end BSD.P8.Voyager

end OAI.NumberTheory.BirchSwinnertonDyer
