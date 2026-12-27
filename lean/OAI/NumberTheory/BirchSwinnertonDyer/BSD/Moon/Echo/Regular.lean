module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Air

/-!
# Regular finite monodromy systems
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
open Function Common Modular.Auto

/-- Finite quotient of monodromy. -/
structure Radio {G : Type} [Group G] [TopologicalSpace G] (i : G → Prop) where
  H : Type
  [group : Group H]
  [ft : Fintype H]
  r : G →* H
  lc : IsLocallyConstant (fun g => r g)
  surj : Surjective r
  inertia ⦃g⦄ : i g → r g = 1

attribute [instance] Radio.group Radio.ft

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G] {i : G → Prop}

namespace Radio

theorem exists_quotient (A : Air p i) [Finite A] :
    ∃ (q : Radio i) (a : q.H →* AddMonoid.End A), ∀ g, a (q.r g) = A.r g := by
  classical
  let r := A.r.toHomUnits

  have : Finite (AddMonoid.End A) := Finite.of_injective
    (fun f : AddMonoid.End A => (f : A → A)) DFunLike.coe_injective
  let q : Radio i := {
    H := r.range
    ft := Fintype.ofFinite _
    r := r.rangeRestrict
    surj := r.rangeRestrict_surjective
    inertia := fun _ h => Subtype.ext (Units.ext (DFunLike.ext _ _ (A.inertia h)))
    lc := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have e (x) := (IsLocallyConstant.iff_eventually_eq _).mp (A.lc x) g
      filter_upwards [Filter.eventually_all.mpr e] with g' h
      exact Subtype.ext (Units.ext (DFunLike.ext _ _ h)) }
  exact ⟨q, (Units.coeHom _).comp r.range.subtype, fun _ => rfl⟩

variable (q : Radio i) (p)

/-- Regular system. -/
@[instance_reducible]
def reg : Air p i where
  carrier := q.H → PMod p
  fin := Cofin.pi fun _ => cofin_pmod
  r := {
    toFun := fun g => AddMonoidHom.mk' (fun x h => x ((q.r g)⁻¹ * h)) (fun _ _ => rfl)
    map_one' := DFunLike.ext _ _ fun x => funext fun h => by
      change x ((q.r 1)⁻¹ * h) = x h
      rw [map_one, inv_one, one_mul]
    map_mul' := fun g k => DFunLike.ext _ _ fun x => funext fun h => by
      change x ((q.r (g * k))⁻¹ * h) = x ((q.r k)⁻¹ * ((q.r g)⁻¹ * h))
      rw [map_mul, mul_inv_rev, mul_assoc] }
  lc x := q.lc.comp (fun g h => x (g⁻¹ * h))

  inertia g hg x := funext fun h => by
    change x ((q.r g)⁻¹ * h) = x h
    rw [q.inertia hg, inv_one, one_mul]

theorem reg_r (g x h) : (q.reg p).r g x h = x ((q.r g)⁻¹ * h) := rfl

theorem div : Divisible (q.reg p) := by
  intro n hn x
  choose y hy using fun h => divisible_pmod n hn (x h)
  exact ⟨y, funext hy⟩

/-- Right translation. Sends coordinate at h to coordinate at h g⁻¹. -/
def rt : q.H →* AddMonoid.End (q.reg p) where
  toFun g := AddMonoidHom.mk' (fun x h => x (h*g)) (fun _ _ => rfl)
  map_one' := DFunLike.ext _ _ fun x => funext fun h => congrArg x (mul_one h)
  map_mul' := fun g k => DFunLike.ext _ _ fun x => funext fun h =>
    congrArg x (mul_assoc h g k).symm

theorem rt_apply (g x h) : q.rt p g x h = x (h*g) := rfl

theorem eq_rt (g) : Equivar (q.reg p) (q.reg p) (q.rt p g) :=
  fun _ x => funext fun _ => congrArg x (mul_assoc ..).symm

theorem normSurj (S : Subgroup q.H) [Fintype S] :
    NormSurj ((q.rt p).comp S.subtype) p := by
  classical
  intro x hx h
  let y : q.reg p := fun g => if g = (g : q.H ⧸ S).out then x g else 0
  refine ⟨y, funext fun g => ?_, funext fun g => ?_⟩
  · change p.val • y g = 0
    unfold y
    split
    · exact congrFun hx g
    · rw [smul_zero]
  · let h₀ := (g : q.H ⧸ S).out
    let t : S := ⟨g⁻¹ * h₀, QuotientGroup.eq.mp (Quotient.out_eq _).symm⟩
    have et : g*t.val = h₀ := mul_inv_cancel_left ..
    have Y (s : S) : y (g*s.val) = if s = t then x (g*s.val) else 0 := by
      have he : (QuotientGroup.mk (g*s.val) : q.H ⧸ S) = QuotientGroup.mk g := by
        symm; rw [QuotientGroup.eq, inv_mul_cancel_left]; exact s.prop
      unfold y
      rw [he, show Quotient.out _ = g*t.val from et.symm, mul_right_inj]
      simp only [Subtype.val_inj]
    change (∑ s : S, fun g => y (g*s.val)) g = x g
    rw [Finset.sum_apply]
    simp_rw [Y, Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true]
    exact congrFun (h t) g

end Radio

namespace Sound

variable (s : Sound p i)
variable {A B : Air p i}

theorem sub {f g : A →+ B} (hf : Equivar A B f) (hg : Equivar A B g) :
    s.m A B (f-g) = s.m A B f - s.m A B g := by
  have h : Equivar A B (f-g) := by
    intro a x
    rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hf, hg, map_sub]
  rw [eq_sub_iff_add_eq, ← s.add h hg, sub_add_cancel]

/-- Transport a finite group action. -/
def act {H : Type} [Group H] (r : H →* AddMonoid.End A)
    (hr : ∀ h, Equivar A A (r h)) : H →* AddMonoid.End (s.E A) where
  toFun h := s.m A A (r h)
  map_one' := by rw [map_one]; exact s.id A
  map_mul' g h := by rw [map_mul]; exact s.comp (hr _) (hr _)

/-- Norm surjectivity transfers, by exactness. -/
theorem normSurj {H : Type} [Group H] [Fintype H] (r : H →* AddMonoid.End A)
    (hr : ∀ h, Equivar A A (r h)) (h : NormSurj r p) :
    NormSurj (s.act r hr) p := by
  let T := A.tor p.val
  let wgt (g : H) : A →+ A := r g
  let N := ∑ g, wgt g
  let f : T →+ A := N.comp (ntors A p.val).subtype
  have hN : Equivar A A N := Equivar.sum _ hr
  have hf : Equivar T A f := hN.comp (A.incl _)

  let z : Option H → A →+ A
    | none => nsmulAddMonoidHom p.val
    | some g => wgt g - AddMonoidHom.id _
  have hz : ∀ j, Equivar A A (z j)
    | none => .scalar A _
    | some g => by
        intro a x
        change (r g) (A.r a x) - _ = A.r a (r g x - x)
        rw [map_sub]
        exact congrArg (· - A.r a x) (hr g a x)
  have w (a) : (∀ j, z j a = 0) ↔ a ∈ Set.range f := by
    constructor
    · intro ha
      obtain ⟨y, hy, e⟩ := h a (ha none) (fun g => sub_eq_zero.mp (ha (some g)))
      exact ⟨⟨y, hy⟩, (AddMonoidHom.finsetSum_apply ..).trans e⟩
    · rintro ⟨x, rfl⟩ (_|g)
      · change p.val • f x = 0
        rw [← map_nsmul, show p.val • x = 0 from ntors.smul x, map_zero]
      · change r g _ - f x = 0
        apply sub_eq_zero.mpr
        change r g (N x.val) = N x.val
        unfold N
        rw [AddMonoidHom.finsetSum_apply, map_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => acts ..
  intro x hx hg
  have e : ∀ j, s.m A A (z j) x = 0
    | none => by unfold z; rw [s.scalar]; exact hx
    | some g => by
      rw [show s.m A A (z (some g)) = _ from s.sub (hr g) Equivar.id, s.id]
      exact sub_eq_zero.mpr (hg g)
  obtain ⟨y, rfl⟩ := s.joint hf hz w x e
  refine ⟨s.enter _ _ y, (s.enter_image ..).mpr ⟨_, rfl⟩, ?_⟩
  unfold f
  rw [s.comp hN (A.incl _)]

  rw [show s.m A A N = _ from s.sum _ hr, AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply]
  rfl

/-- Action by right translations after exact functor. -/
abbrev right (q : Radio i) : q.H →* AddMonoid.End (s.E (q.reg p)) :=
  s.act (q.rt p) (q.eq_rt p)

/-- Average formula on the regular image. -/
theorem avg_phi (q : Radio i) :
    ∃ L, avg (s.right q) L = s.φ (q.reg p) :=
  write_average _ (s.fin _) (s.divisible (q.div p))
    (fun S _ => s.normSurj ((q.rt p).comp S.subtype) (fun _ => q.eq_rt p _) (q.normSurj p S))
    _ (fun g x => DFunLike.congr_fun (s.nat (q.eq_rt p g)).symm x)

end Sound

variable (p) (n : ℕ)
abbrev Mod := ZMod (p.val ^ n)

/-- Coordinate of a torsion element. -/
def tick : Mod p n ≃+ Lvl p n (PMod p) :=
  AddEquiv.ofBijective ((PMod.ι p n).codRestrict _ (fun x => ntors.mem_iff.mpr
    ((PMod.killed_iff_range ..).mpr ⟨x, rfl⟩))) (by
      constructor
      · exact fun _ _ h => PMod.ι_injective n (congrArg Subtype.val h)
      intro y
      obtain ⟨x, hx⟩ := (PMod.killed_iff_range ..).mp (ntors.smul_val y)
      exact ⟨x, Subtype.ext hx⟩)

variable (I : Type)

def typePi : Lvl p n (I → PMod p) ≃+ (I → Mod p n) where
  toFun x j := (tick p n).symm ⟨x.val j, congrFun (ntors.smul_val x) j⟩
  invFun x := ⟨fun j => tick p n (x j), funext fun j => ntors.smul_val (tick p n (x j))⟩
  left_inv x := Subtype.ext (funext fun j => congrArg Subtype.val
    ((tick p n).apply_symm_apply ⟨x.val j, congrFun (ntors.smul_val x) j⟩))
  right_inv x := funext fun j => (tick p n).symm_apply_apply (x j)
  map_add' x y := funext fun j => map_add (tick p n).symm
    ⟨x.val j, congrFun (ntors.smul_val x) j⟩ ⟨y.val j, congrFun (ntors.smul_val y) j⟩

variable {p}

namespace Air

structure Staff (n : ℕ) (A : Air p i) where
  J : Type
  [fin : Fintype J]
  x : J → A.layer n
  y : J → (A.layer n →+ Mod p n)
  all (v) : ∑ j, (y j v).val • x j = v

attribute [instance] Staff.fin

theorem staff (A : Air p i) (d : Divisible A) : Nonempty (Staff n A) := by
  classical
  obtain ⟨J, _, ⟨e⟩⟩ := A.fin.divisible_split d
  let := Fintype.ofFinite J
  let u : A.layer n ≃+ Lvl p n (J → PMod p) :=
    { lev p n e.toAddMonoidHom with
      invFun := lev p n e.symm.toAddMonoidHom
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply v.val) }
  let c := u.trans (typePi p n J)
  exact ⟨{
    J := J
    x := fun j => c.symm (fun k => if k = j then 1 else 0)
    y := fun j => (Pi.evalAddMonoidHom _ j).comp c.toAddMonoidHom
    all := by
      intro v
      change ∑ j, (c v j).val • _ = v
      apply c.injective
      rw [map_sum]
      simp_rw [map_nsmul, AddEquiv.apply_symm_apply]
      funext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_ite, smul_zero]
      simp [Mod]
    }⟩

namespace Staff
variable {n} {A : Air p i} (u : Staff n A)

theorem eval_sum (ψ : A.layer n →+ Mod p n) (v) :
    ∑ j, ψ (u.x j) * u.y j v = ψ v := by
  conv_rhs => rw [← u.all v, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

theorem write (ψ : A.layer n →+ Mod p n) :
    ∑ j, (ψ (u.x j)).val • u.y j = ψ := by
  ext v
  rw [AddMonoidHom.finsetSum_apply]
  refine (Finset.sum_congr rfl ?_).trans (u.eval_sum ψ v)
  intro j _
  change (ψ _).val • u.y j v = _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

def tr (f : A.layer n →+ A.layer n) : Mod p n :=
  ∑ j, u.y j (f (u.x j))

theorem swap (f g : A.layer n →+ A.layer n) : u.tr (f.comp g) = u.tr (g.comp f) := by
  have e (f g : A.layer n →+ A.layer n) :
      ∑ j, ∑ k, u.y j (f (u.x k)) * u.y k (g (u.x j)) = u.tr (f.comp g) :=
    Finset.sum_congr rfl fun j _ => u.eval_sum ((u.y j).comp f) _
  rw [← e, ← e, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm ..

end Staff
end Air
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
