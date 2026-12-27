module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeightDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight.Shelf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CharacteristicZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt.AdicLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-!
# Pairings on integral Tate modules

Associate a point of the Cartier dual at every finite layer to a character on
the Tate module. Extend to nilpotent points using the finite pairing; check
compatibility as the layer varies.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight
open Hodge CategoryTheory IsLocalRing
open scoped BSD.LocalIntAlgebra

variable {p : Nat.Primes} (K : Base p) (G : GS (LocalInt K))

structure System where
  div : Function.Surjective (fun x : G.pts (CpInt p) => p.val • x)
  shelf (n : ℕ) : Shelf (G.tors (p.val ^ n))

local notation "a₀" => algebraMap (LocalInt K) (CpInt p)

lemma system_nonempty [G.IsSmooth] [G.Separated]
    (hg : (G.bc (algebraMap _ K)).FiniteHeight)
    (hs : (G.bc (residue _)).FiniteHeight) : Nonempty (System K G) := by
  have : IsAdicComplete (maximalIdeal (LocalInt K)) (LocalInt K) := by
    obtain ⟨x,h⟩ := IsDiscreteValuationRing.exists_irreducible (LocalInt K)
    rw [h.maximalIdeal_eq]
    exact LocalInt.isAdicComplete x (LocalInt.mem_maximalIdeal_iff.mp h.not_isUnit)
  refine ⟨⟨?_, fun n => (shelf_tors K G hg hs (pow_pos p.prop.pos n)).some⟩⟩
  exact nsmul_surjective K G hg hs p.prop.pos (Cp p) a₀ (algebraMap _ _) rfl

namespace System
variable {K G} (s : System K G)

include s in
lemma height :
    ((G.bc (residue _)).tors p.val).finOrder = p.val ^ Module.finrank ℤ_[p] (G.intTate K) := by
  have H : Nonempty (Shelf (G.tors p.val)) := by
    simpa using (Nonempty.intro (s.shelf 1))
  obtain ⟨h⟩ := H
  have e : Nat.card (ntors (G.pts (CpInt p)) p.val) = h.obj.finOrder :=
    (Nat.card_congr (Equiv.ofBijective _ (h.local_bijective a₀)).symm).trans
      (h.obj.cardinal_valuation (Cp p) a₀)
  have : Finite (ntors (G.pts (CpInt p)) p.val) :=
    Nat.finite_of_card_ne_zero (by rw [e]; exact h.obj.finOrder_pos.ne')
  exact h.finOrder.trans (e.symm.trans (by simpa only [pow_one] using Tate.card_ntors s.div 1))

def into (n : ℕ) : (s.shelf n).obj ⟶ G :=
  (s.shelf n).incl ≫ G.torsι _

lemma injective (n : ℕ) {R : Type} [CommRing R] (a : LocalInt K →+* R) :
    Function.Injective ((s.into n).app a) :=
  fun _ _ e => (s.shelf n).injective a (Subtype.ext e)

def equiv (n : ℕ) : (s.shelf n).obj.pt a₀ ≃+ ntors (G.pt a₀) (p.val ^ n) :=
  AddEquiv.ofBijective _ ((s.shelf n).local_bijective a₀)

def proj (n : ℕ) : G.intTate K →+ (s.shelf n).obj.pt a₀ :=
  (s.equiv n).symm.toAddMonoidHom.comp (Tate.proj n)

lemma proj_surj (n : ℕ) : Function.Surjective (s.proj n) :=
  (s.equiv n).symm.surjective.comp (Tate.proj_surjective s.div n)

lemma into_proj (n : ℕ) (t : G.intTate K) : (s.into n).app a₀ (s.proj n t) = t n :=
  congrArg Subtype.val ((s.equiv n).apply_symm_apply (Tate.proj n t))

lemma dual_exists (l : G.TateChar K) (n : ℕ) :
    ∃ d, ∀ t, (s.shelf n).obj.evalPair.app a₀ d (s.proj n t) = l t n := by
  let f := (Tate.eval n).comp l.toAddMonoidHom
  have hf : (s.proj n).ker ≤ f.ker := by
    intro t h
    have ht : t n = 0 := by
      rw [← s.into_proj n t, show s.proj n t = 0 from h, map_zero]
    obtain ⟨u,rfl⟩ := (Tate.apply_eq_zero_iff _ _).mp ht
    exact (Tate.apply_eq_zero_iff (l _) _).mpr ⟨l u,(map_nsmul l _ u).symm⟩
  obtain ⟨d,hd⟩ := ((s.shelf n).obj.pairing_valuation (Cp p) a₀).2
    ((s.proj n).liftOfSurjective (s.proj_surj n) ⟨f,hf⟩)
  refine ⟨d, fun t => ?_⟩
  rw [hd]
  exact congrArg (fun x => x.val t)
    (((s.proj n).liftOfSurjective (s.proj_surj n)).symm_apply_apply ⟨f,hf⟩)

def dual (l : G.TateChar K) (n : ℕ) := (s.dual_exists l n).choose

lemma dual_proj (l : G.TateChar K) (n : ℕ) (t : G.intTate K) :
    (s.shelf n).obj.evalPair.app a₀ (s.dual l n) (s.proj n t) = l t n :=
  (s.dual_exists l n).choose_spec t

lemma dual_ext (n : ℕ) {x y : (s.shelf n).obj.cartier.pt a₀}
    (h : ∀ t, (s.shelf n).obj.evalPair.app a₀ x (s.proj n t) =
      (s.shelf n).obj.evalPair.app a₀ y (s.proj n t)) :
    x = y :=
  ((s.shelf n).obj.pairing_valuation (Cp p) a₀).1
    (AddMonoidHom.ext ((s.proj_surj n).forall.mpr h))

lemma dual_add (l l' : G.TateChar K) (n : ℕ) :
    s.dual (l+l') n = s.dual l n + s.dual l' n := by
  refine s.dual_ext n fun t => ?_
  rw [dual_proj,map_add,AddMonoidHom.add_apply,dual_proj,dual_proj]
  rfl

lemma dual_galois (g : GalAbs K) (l l' : G.TateChar K)
    (hl : ∀ t n, l' (G.intTateAction K g t) n =
      (Units.map (K.actCpInt g).toMonoidHom).toAdditive (l t n))
    (n : ℕ) :
    s.dual l' n = (s.shelf n).obj.cartier.map (K.actCpInt g).toRingHom
      ((K.actCpInt g).comp_algebraMap) (s.dual l n) := by
  have surj : Function.Surjective (G.intTateAction K g) := fun t =>
    ⟨G.intTateAction K g⁻¹ t, by rw [← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel,map_one, Module.End.one_apply]⟩
  refine s.dual_ext n (surj.forall.mpr fun t => ?_)
  let i := (K.actCpInt g).toRingHom
  have e : i.comp a₀ = a₀ := (K.actCpInt g).comp_algebraMap
  have hh : s.proj n (G.intTateAction K g t) = (s.shelf n).obj.map i e (s.proj n t) := by
    apply s.injective n a₀
    rw [into_proj,GS.NatHom.naturality,into_proj]
    rfl
  rw [dual_proj,hl,hh,GS.Bichar.naturality,dual_proj]
  rfl

lemma retreat {A : Type} [AddCommGroup A] (t : Tate p A) (n d : ℕ) :
    (p.val ^ d • t) (n+d) = t n := by
  change p.val ^ d • t (n+d) = _
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ,mul_smul, ← Nat.add_assoc,Tate.step,ih]

lemma transition {n m : ℕ} (h : n ≤ m) :
    ∃ v, v ≫ s.into m = s.into n ∧
      ∀ l, (GS.cartierMap v).app a₀ (s.dual l m) = s.dual l n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨v,hv⟩ := (s.shelf (n+d)).finite_lift
    ((s.shelf n).incl ≫ G.torsIncl (pow_dvd_pow p.val h))
  have he : v ≫ s.into (n+d) = s.into n := by
    rw [into,into,← Category.assoc,hv,Category.assoc,GS.torsIncl_ι]
  refine ⟨v,he, fun l => s.dual_ext n fun t => ?_⟩
  have hh : v.app a₀ (s.proj n t) = s.proj (n+d) (p.val ^ d • t) := by
    apply s.injective (n+d) a₀
    change (v ≫ s.into (n+d)).app a₀ _ = _
    rw [he,into_proj,into_proj,retreat]
  rw [GS.eval_cartierMap,hh,dual_proj,dual_proj,map_nsmul,retreat]

variable {R : Type} [CommRing R] {a : CpInt p →+* R} {b : LocalInt K →+* R}

lemma exists_lift (hp : IsNilpotent (p : R)) (x : Tate.primary p (G.pt b)) :
    ∃ n z, (s.into n).app b z = x.val := by
  rcases x with ⟨x,n,hx⟩
  obtain ⟨z,e⟩ := ((s.shelf n).nil_bijective b (p.val : LocalInt K)
    (by exact_mod_cast p.prop.ne_zero) (by simpa)).2 ⟨x,hx⟩
  exact ⟨n,z,congrArg Subtype.val e⟩

def value (l : G.TateChar K) (h : a.comp a₀ = b) (n : ℕ) :
    (s.shelf n).obj.pt b →+ Additive Rˣ :=
  (s.shelf n).obj.evalPair.app b ((s.shelf n).obj.cartier.map a h (s.dual l n))

lemma value_raise (l : G.TateChar K) (h : a.comp a₀ = b) {n m : ℕ} (e : n ≤ m)
    (z : (s.shelf n).obj.pt b) :
    ∃ w, (s.into m).app b w = (s.into n).app b z ∧
      s.value l h m w = s.value l h n z := by
  obtain ⟨v,hv,hd⟩ := s.transition e
  refine ⟨v.app b z,congrArg (fun u => u.app b z) hv,?_⟩
  erw [value, value, ← GS.eval_cartierMap b v, GS.NatHom.naturality, hd]
  rfl

lemma value_exists (l : G.TateChar K) (h : a.comp a₀ = b) (hp : IsNilpotent (p : R)) :
    ∃ f : Tate.primary p (G.pt b) →+ Additive Rˣ,
    ∀ x n z, (s.into n).app b z = x.val → f x = s.value l h n z := by
  choose n z hz using s.exists_lift (b := b) hp
  let f := fun x => s.value l h (n x) (z x)
  have hf (x) (m) (w) (e : (s.into m).app b w = x.val) : f x = s.value l h m w := by
    obtain ⟨u,hu,fu⟩ := s.value_raise l h (le_max_left (n x) m) (z x)
    obtain ⟨v,hv,fv⟩ := s.value_raise l h (le_max_right (n x) m) w
    have : u = v := s.injective _ b (by rw [hu,hv,e,hz])
    exact fu.symm.trans (by rw [this,fv])
  refine ⟨AddMonoidHom.mk' f (fun x y => ?_),hf⟩
  obtain ⟨u,hu,fu⟩ := s.value_raise l h (le_max_left (n x) (n y)) (z x)
  obtain ⟨v,hv,fv⟩ := s.value_raise l h (le_max_right (n x) (n y)) (z y)
  rw [hf _ _ (u + v) (by rw [map_add,hu,hv,hz,hz]; rfl), map_add,fu,fv]

def readout (l : G.TateChar K) (h : a.comp a₀ = b) (hp : IsNilpotent (p : R)) :=
  (s.value_exists l h hp).choose

lemma readout_eq (l : G.TateChar K) (h : a.comp a₀ = b) (hp : IsNilpotent (p : R))
    {x : Tate.primary p (G.pt b)} (n : ℕ) (z) (e : (s.into n).app b z = x.val) :
    s.readout l h hp x =
      (s.shelf n).obj.evalPair.app b ((s.shelf n).obj.cartier.map a h (s.dual l n)) z :=
  (s.value_exists l h hp).choose_spec x n z e

def packet (l : G.TateChar K) : G.CharPacket K l where
  app _ _ h hp := s.readout l h hp
  naturality := by
    intro R S _ _ a a' b b' h h' hp hp' f e e' x
    obtain ⟨n,z,hz⟩ := s.exists_lift hp x
    subst a'
    rw [readout_eq s l h hp n z hz,
      readout_eq s l h' hp' n ((s.shelf n).obj.map f e' z) (by
        rw [GS.NatHom.naturality,hz]; rfl)]
    have := (s.shelf n).obj.evalPair.naturality f e'
      ((s.shelf n).obj.cartier.map a h (s.dual l n)) z
    rw [GS.map_map] at this
    exact this
  pairing := by
    intro R _ a b h hp t n
    rw [readout_eq s l h hp n ((s.shelf n).obj.map a h (s.proj n t)) (by
      rw [GS.NatHom.naturality,into_proj]; rfl), GS.Bichar.naturality, dual_proj]
    rfl

def pairing : G.CharPairing K where
  packet := s.packet
  add := by
    intro l l' R _ a b h hp x
    obtain ⟨n,z,hz⟩ := s.exists_lift hp x
    change s.readout (l+l') h hp x = s.readout l h hp x + s.readout l' h hp x
    rw [s.readout_eq _ h hp n z hz,s.readout_eq _ h hp n z hz,s.readout_eq _ h hp n z hz,
      dual_add,map_add,map_add,AddMonoidHom.add_apply]
  galois := by
    intro g l l' hl R _ a a' e b h h' hp x
    obtain ⟨n,z,hz⟩ := s.exists_lift hp x
    subst a
    change s.readout l' h' hp x = s.readout l h hp x
    rw [s.readout_eq _ h' hp n z hz,s.readout_eq _ h hp n z hz,
      s.dual_galois g l l' hl n,GS.map_map]

end System

public theorem results [G.IsSmooth] [G.Separated]
    (hg : (G.bc (algebraMap _ K)).FiniteHeight)
    (hs : (G.bc (residue _)).FiniteHeight) :
    G.IntTateResults K :=
  let ⟨s⟩ := system_nonempty K G hg hs
  ⟨s.div,s.height,⟨s.pairing⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight
