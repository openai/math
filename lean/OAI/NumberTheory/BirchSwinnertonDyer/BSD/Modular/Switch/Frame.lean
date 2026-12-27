module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Brief.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.BigAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Two.Localize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Classify
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic

/-!
# Residual frames and the exceptional list
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.Modular.Switch

abbrev Ω := AlgebraicClosure ℚ
abbrev third : Nat.Primes := ⟨3,by decide⟩
abbrev fifth : Nat.Primes := ⟨5,by decide⟩

namespace Brief

variable (E : Brief ℚ)

abbrev bar := E.cast Ω

abbrev deck (n : ℕ) := ntors E.bar.Pt n

lemma cast_map {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (i : K →+* L) : (E.cast K).map i = E.cast L := by
  rw [map_map]
  exact congrArg E.map (Subsingleton.elim ..)

def act (g : Gℚ) : E.bar.Pt →+ E.bar.Pt :=
  Pt.map g.toAlgHom.toRingHom (E.cast_map _)

lemma act_X (g : Gℚ) (P : E.bar.Pt) : (E.act g P).X = g P.X := Pt.map_X ..

lemma act_Y (g : Gℚ) (P : E.bar.Pt) : (E.act g P).Y = g P.Y := by
  unfold act Pt.map
  rw [Iso.hom_Y]
  change 1^3 * g P.Y = _
  simp

open scoped TorScope

def atBar : E.bar.Pt ≃+ E.ec.pts Ω := E.pts Ω

lemma atBar_act (g : Gℚ) (P : E.bar.Pt) :
    E.atBar (E.act g P) = g • E.atBar P :=
  (E.map_link _ g.toAlgHom.comp_algebraMap P).symm

def linkDeck (n : ℕ) : E.deck n ≃+ Tor E.ec n where
  __ := ntors.map n E.atBar.toAddMonoidHom
  invFun := ntors.map n E.atBar.symm.toAddMonoidHom
  left_inv _ := Subtype.ext (E.atBar.symm_apply_apply _)
  right_inv _ := Subtype.ext (E.atBar.apply_symm_apply _)

lemma galois_link {n : ℕ} (g : Gℚ) (x y : E.deck n) :
    (E.linkDeck n y).val = g • (E.linkDeck n x).val ↔ y.val = E.act g x.val := by
  change E.atBar y.val = g • E.atBar x.val ↔ _
  rw [← atBar_act,E.atBar.injective.eq_iff]

lemma congruent {E D : Brief ℚ} {p : Nat.Primes} (e : E.deck p ≃+ D.deck p)
    (h : ∀ (g : Gℚ) (x y : E.deck p), y.val = E.act g x.val →
      (e y).val = D.act g (e x).val) :
    Congruent E.ec D.ec p := by
  refine ⟨(E.linkDeck p).symm.trans (e.trans (D.linkDeck p)), ?_⟩
  intro g x y f
  apply (D.galois_link ..).mpr
  apply h g ((E.linkDeck p).symm x) ((E.linkDeck p).symm y)
  rwa [← galois_link, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end Brief

open scoped TorScope in
private lemma invariant_aux {x : Ω} (h : ∀ g : Gℚ, g x = x) :
    ∃ a : ℚ, algebraMap ℚ Ω a = x :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr h

lemma invariant {x : Ω} (h : ∀ g : Gℚ, g x = x) :
    ∃ a : ℚ, algebraMap ℚ Ω a = x :=
  invariant_aux h

structure Frame (E : Brief ℚ) (p : Nat.Primes) where
  r : GRep Gℚ (ZMod p)
  cyclo : r.Cyclo p
  conj : r qbarConj = signMat _
  basis : (Fin 2 → ZMod p) ≃+ E.deck p
  eqv (g : Gℚ) (x) : (basis ((r g).mulVec x)).val = E.act g (basis x).val

lemma frame (E : Brief ℚ) (p : Nat.Primes) (hp : 2 < p.val) : Nonempty (Frame E p) := by
  obtain ⟨r,⟨e,h⟩,c,j⟩ := exists_realizes E.ec p hp
  refine ⟨r,c,j,e.trans (E.linkDeck p).symm, ?_⟩
  intro g x
  simp only [AddEquiv.trans_apply, ← E.galois_link g, AddEquiv.apply_symm_apply]
  exact h g x

namespace Frame

variable {E : Brief ℚ} {p : Nat.Primes} (F : Frame E p)

def G : Two.Image (ZMod p) := Two.ofRep F.r.toMonoidHom ⟨_,F.conj⟩

lemma big_of_good (hp : p.val = 3 ∨ p.val = 5) (h : F.G.Good) : Big E.ec p := by
  obtain ⟨_,_,⟨⟨x,rfl⟩,hx⟩,⟨⟨y,rfl⟩,hy⟩,n⟩ := h.big
  refine ⟨⟨hp,F.r,F.cyclo,F.conj,x,y,hx,hy,n⟩, F.basis.trans (E.linkDeck p), ?_⟩
  exact fun g t => (E.galois_link g ..).mpr (F.eqv g t)

open Brief

def lift : (Fin 2 → ZMod p) →+ E.bar.Pt :=
  (E.deck p).subtype.comp F.basis.toAddMonoidHom

lemma lift_inj : Function.Injective F.lift :=
  Subtype.val_injective.comp F.basis.injective

def axis (i : Fin 2) : E.bar.Pt := F.lift (Pi.single i 1)

lemma axis_ne (i : Fin 2) : F.axis i ≠ 0 := by
  rw [axis, ← map_zero F.lift, Ne, F.lift_inj.eq_iff]
  intro e
  simpa using congrFun e i

lemma axis_distinct : (F.axis 0).X ≠ (F.axis 1).X := by
  rw [Ne,Pt.X_eq (F.axis_ne _) (F.axis_ne _)]
  unfold axis
  rw [← map_neg,F.lift_inj.eq_iff,F.lift_inj.eq_iff]
  rintro (e|e) <;> simpa using congrFun e 0

lemma axis_tors (i : Fin 2) : p.val • F.axis i = 0 :=
  ntors.smul_val (F.basis (Pi.single i 1))

def off (g : Gℚ) (i j : Fin 2) := F.r g (j+1) i = 0

variable {F} {g : Gℚ} {i j : Fin 2}

lemma axis_map (h : F.off g i j) (z : ℤ) (hz : F.r g j i = z) :
    E.act g (F.axis i) = z • F.axis j := by
  have e : E.act g (F.axis i) = F.lift ((F.r g).mulVec (Pi.single i 1)) :=
    (F.eqv g _).symm
  rw [e, Matrix.mulVec_single_one, axis, ← map_zsmul]
  congr 1
  funext k
  change F.r g k i = _
  rw [Pi.smul_apply,Pi.single_apply,zsmul_eq_mul]
  split
  · subst k; rwa [mul_one]
  · rw [mul_zero, (show k = j+1 by fin_cases k <;> fin_cases j <;> simp_all)]
    exact h

lemma pos_map (h : F.off g i j) (z : ℤ)
    (hz : F.r g j i = z ∨ F.r g j i = -z) :
    E.act g (F.axis i) = z • F.axis j ∨ E.act g (F.axis i) = -(z • F.axis j) := by
  rcases hz with e|e
  · exact .inl (axis_map h z e)
  · right
    rw [← neg_smul]
    exact axis_map h _ (by rw [e,Int.cast_neg])

lemma pos_ne (h : F.off g i j) : F.r g j i ≠ 0 := by
  intro n
  have e := axis_map h 0 (by rw [n,Int.cast_zero])
  rw [zero_smul,act,Pt.map_eq_zero] at e
  exact F.axis_ne i e

lemma tri_axis (h : F.G.Tri) : ∃ i, ∀ g, F.G.D (F.r g) → F.off g i i := by
  rcases h with h|h
  · exact ⟨1,fun g => h (F.r g)⟩
  · exact ⟨0,fun g => h (F.r g)⟩

lemma three_off {F : Frame E third} (h : F.off g i j) :
    g (F.axis i).X = (F.axis j).X := by
  have aux : ∀ a : ZMod third.val, a ≠ 0 → a = (↑(1:ℤ)) ∨ a = -(↑(1:ℤ)) := by decide
  rw [← act_X]
  rcases pos_map h 1 (aux _ (pos_ne h)) with e|e <;> simp [e]

lemma small (F : Frame E third) (n : ¬Big E.ec third) : E.Small := by
  have flex (j : Fin 2) : E.bar.Flex (F.axis j).X :=
    Pt.flex (F.axis_ne _) (F.axis_tors _)
  have d (g : Gℚ) : F.G.D (F.r g) := by
    have m : F.G.has (F.r g) := ⟨g,rfl⟩
    have z : ∀ a : ZMod third.val, a ≠ 0 → a = 1 ∨ a = -1 := by decide
    exact ⟨m,z _ (F.G.nz m)⟩
  rcases Two.Three.dichotomy F.G with good|tri|mono
  · exact (n (F.big_of_good (.inl rfl) good)).elim
  · obtain ⟨j,h⟩ := tri_axis tri
    obtain ⟨x,e⟩ := invariant (fun g => three_off (h g (d g)))
    exact .inl ⟨x,(E.flex_map_iff (algebraMap ℚ Ω) x).mp (by rw [e]; exact flex _)⟩
  · let x := (F.axis 0).X
    let y := (F.axis 1).X
    have fixed (g : Gℚ) : g (x+y) = x+y ∧ g (x*y) = x*y := by
      rw [map_add,map_mul]
      rcases mono _ (d g) with ⟨a,b⟩|⟨a,b⟩
      · have ex : g x = x := three_off b
        have ey : g y = y := three_off a
        simp [ex,ey]
      · have ex : g x = y := three_off a
        have ey : g y = x := three_off b
        rw [ex,ey]
        exact ⟨add_comm .., mul_comm ..⟩
    obtain ⟨s,es⟩ := invariant (fun g => (fixed g).1)
    obtain ⟨z,ez⟩ := invariant (fun g => (fixed g).2)
    refine .inr ⟨s,2*z-s^2-2*E.a,(E.coral_map_iff (algebraMap ℚ Ω) ..).mp ?_⟩
    rw [map_sub,map_sub,map_pow,map_mul,map_mul,map_ofNat,es,ez,← mul_assoc]
    exact coral_of_flex (flex _) (flex _) F.axis_distinct

section Five
open scoped Sea

variable (F : Frame E fifth)

lemma five_off (h : F.off g i i) :
    let P := F.axis i
    let Q := P+P
    g (P.X + Q.X) = P.X + Q.X ∧ g ((P.X-Q.X)^2) = (P.X-Q.X)^2 := by
  let P := F.axis i
  change g (P.X + (P+P).X) = _ ∧ g ((P.X-(P+P).X)^2) = _
  rw [map_add,map_pow,map_sub,← act_X,← act_X,map_add]
  have c : (P+P)+(P+P) = -P := by
    rw [← add_eq_zero_iff_eq_neg]
    calc
      _ = (5:ℕ) • P := by abel
      _ = 0 := F.axis_tors i
  have aux : ∀ a : ZMod fifth.val, a ≠ 0 →
      (a = ↑(1:ℤ) ∨ a = -↑(1:ℤ)) ∨ (a = ↑(2:ℤ) ∨ a = -↑(2:ℤ)) := by decide
  rcases aux _ (pos_ne h) with k|k
  · rcases pos_map h 1 k with e|e
    · rw [e,one_smul]
      exact ⟨rfl,rfl⟩
    · rw [e,one_smul,← neg_add,Pt.X_neg,Pt.X_neg]
      exact ⟨rfl,rfl⟩
  · rcases pos_map h 2 k with e|e
    · rw [e,two_smul,c,Pt.X_neg]
      exact ⟨add_comm .., sub_sq_comm ..⟩
    · rw [e,two_smul,← neg_add,Pt.X_neg,Pt.X_neg,c,Pt.X_neg]
      exact ⟨add_comm .., sub_sq_comm ..⟩

def χ (g : Gℚ) : ZMod fifth.val := (F.r g).det ^ 2

lemma χ_mul (g h : Gℚ) : F.χ (g*h) = F.χ g * F.χ h := by
  rw [χ, map_mul,Matrix.det_mul,mul_pow]
  rfl

lemma χ_cases (g : Gℚ) : F.χ g = 1 ∨ F.χ g = -1 :=
  (by decide : ∀ a : ZMod fifth.val, a ≠ 0 → a^2 = 1 ∨ a^2 = -1) _ (F.G.nz ⟨g,rfl⟩)

def K : Subfield Ω where
  carrier := {x | ∀ g : Gℚ, F.χ g = 1 → g x = x}
  zero_mem' g _ := map_zero g
  one_mem' g _ := map_one g
  add_mem' ha hb g h := by rw [map_add,ha g h,hb g h]
  mul_mem' ha hb g h := by rw [map_mul,ha g h,hb g h]
  neg_mem' ha g h := by rw [map_neg,ha g h]
  inv_mem' _ ha g h := by rw [map_inv₀,ha g h]

lemma stable {τ : Gℚ} (h : F.χ τ = -1) {x : Ω} (hx : x ∈ F.K) : τ x ∈ F.K := by
  intro g eq
  apply τ.injective
  change (τ*(g*τ)) x = (τ*τ) x
  rw [hx (τ*(g*τ)) (by rw [χ_mul,χ_mul,h,eq]; ring),
    hx (τ*τ) (by rw [χ_mul,h]; ring)]

lemma mk_five {τ : Gℚ} (h : F.χ τ = -1) (a : Ω) (ha : a ∈ F.K)
    (s : a^2 = 5) (neg : τ a = -a) : Nonempty (Sea.Five F.K) := by
  let i : F.K →+* F.K :=
    (τ.toAlgHom.toRingHom.comp F.K.subtype).codRestrict F.K (fun x => F.stable h x.property)
  refine ⟨⟨⟨a,ha⟩, i, Subtype.ext s, Subtype.ext neg, ?_, ?_⟩⟩
  · intro x
    exact Subtype.ext (x.property (τ*τ) (by rw [χ_mul,h]; ring))
  · intro x e
    have eq : τ x = x := congrArg Subtype.val e
    have all (g : Gℚ) : g x = x := by
      rcases F.χ_cases g with u|u
      · exact x.property g u
      · have v : g (τ x) = x := x.property (g*τ) (by rw [χ_mul,u,h]; ring)
        rwa [eq] at v
    obtain ⟨r,er⟩ := invariant all
    exact ⟨r, F.K.subtype.injective (by rw [eq_ratCast,map_ratCast]; exact er)⟩

lemma root_power (Φ : Frame E p) {z : Ω} (s : IsPrimitiveRoot z p.val) (n : ℕ) (e : (Φ.r g).det = n) :
    g z = z^n := by
  apply (cycMod_unique_nat g (show IsPrimitiveRoot z (p.val^1) from by rwa [pow_one]) n).mp
  rw [Φ.cyclo,← map_natCast (algebraMap ℤ_[p] (ZMod p)),← sub_eq_zero,← map_sub] at e
  change PadicInt.toZMod ((cyc ℚ p g).val - (n : ℤ_[p])) = 0 at e
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p] at e
  rw [← cyc_toZModPow,← map_natCast (PadicInt.toZModPow 1),← sub_eq_zero,
    ← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,pow_one]
  exact e

lemma det_two : ∃ g, (F.r g).det = 2 :=
  Two.det_two F.r F.cyclo (by decide)

lemma five : Nonempty (Sea.Five F.K) := by
  obtain ⟨τ,t⟩ := F.det_two
  obtain ⟨z,s⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω 5
  have p := s.pow_eq_one
  have n := s.ne_one (by decide)
  refine F.mk_five (τ := τ) (by rw [χ,t]; decide) (1+2*(z+z^4)) ?_ ?_ ?_
  · intro g h
    simp only [map_add,map_mul,map_one,map_ofNat,map_pow]
    have c : ∀ d : ZMod fifth.val, d^2 = 1 → d = ↑(1:ℕ) ∨ d = ↑(4:ℕ) := by decide
    rcases c _ h with u|u
    · rw [F.root_power s 1 u,pow_one]
    · rw [F.root_power s 4 u]
      splash [z] using [p,n]
  · splash [z] using [p,n]
  · rw [map_add,map_mul,map_one,map_ofNat,map_add,map_pow,
      F.root_power s 2 (g := τ) (by simpa)]
    splash [z] using [p,n]

lemma pent_sub {L : Subfield Ω} {t s v : Ω} (p : E.bar.Pent t s v)
    (hs : s ∈ L) (hv : v ∈ L) : ∃ x y z, (E.cast L).Pent x y z := by
  have a : E.bar.a ∈ L := by
    show algebraMap ℚ Ω E.a ∈ L
    rw [eq_ratCast]
    rw [← map_ratCast L.subtype]
    exact (E.a : L).property
  have h : t ∈ L := by
    rw [p.t_eq]
    exact L.sub_mem (L.div_mem (L.add_mem
      (L.mul_mem (ofNat_mem L _) (L.pow_mem hs _))
      (L.mul_mem (ofNat_mem L _) a)) hv) (ofNat_mem L _)
  refine ⟨⟨t,h⟩,⟨s,hs⟩,⟨v,hv⟩,(pent_map_iff L.subtype ..).mp ?_⟩
  rw [cast_map]
  exact p

lemma pent (n : ¬Big E.ec fifth) : ∃ t s v, (E.cast F.K).Pent t s v := by
  obtain ⟨τ,t⟩ := F.det_two
  have tri : F.G.Tri := by
    by_contra h
    exact n (F.big_of_good (.inr rfl) (Two.Five.good h ⟨_,⟨τ,rfl⟩,t⟩))
  obtain ⟨k,d⟩ := tri_axis tri
  obtain ⟨u,p⟩ := Pt.pent (F.axis_ne k) (F.axis_tors k)
  have y (g) (h : F.χ g = 1) : F.off g k k :=
    d g ⟨⟨g,rfl⟩,sq_eq_one_iff.mp h⟩
  exact pent_sub p (fun g h => (F.five_off (y g h)).1) (fun g h => (F.five_off (y g h)).2)

end Five

end Frame

theorem small_of_not_big {E : Brief ℚ} (h : ¬Big E.ec third) : E.Small :=
  (frame E third (by decide)).elim fun F => F.small h

theorem exceptional {E : Brief ℚ} (h : ¬Big E.ec third) (k : ¬Big E.ec fifth) :
    E.ShortList := by
  obtain ⟨F⟩ := frame E fifth (by decide)
  obtain ⟨t,s,v,p⟩ := F.pent k
  obtain ⟨K⟩ := F.five
  exact K.shortList (small_of_not_big h) p

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
