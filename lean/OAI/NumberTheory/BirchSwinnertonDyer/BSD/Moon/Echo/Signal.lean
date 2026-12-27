module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Regular

/-!
# Twisted trace from regular systems
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
open Function Common

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G] {i : G → Prop}

/-- Finite quotient seeing a layer. -/
structure Signal (A : Air p i) (n : ℕ) extends Radio i where
  a : H →* AddMonoid.End (A.layer n)
  act (g) : a (r g) = (A.layer n).r g

theorem exists_signal (A : Air p i) (n : ℕ) : Nonempty (Signal A n) := by
  have : Finite (A.layer n) := A.fin.finite_pow n
  obtain ⟨q, a, h⟩ := Radio.exists_quotient (A.layer n)
  exact ⟨q, a, h⟩

namespace Signal

variable {A : Air p i} {n : ℕ} (q : Signal A n)

abbrev P := q.toRadio.reg p

local notation "M" => A.layer n
local notation "T" => q.P.layer n

theorem commute {f} (hf : Equivar M M f) (h x) : f (q.a h x) = q.a h (f x) := by
  obtain ⟨g, rfl⟩ := q.surj h
  rw [q.act]; exact hf _ _

def slots : T ≃+ (q.H → Mod p n) := typePi p n _

theorem slots_left (g x h) :
    q.slots ((T).r g x) h = q.slots x ((q.r g)⁻¹ * h) := rfl

def spin (g : q.H) : T →+ T := lev p n (q.rt p g)

theorem eq_spin (g) : Equivar T T (q.spin g) := (q.eq_rt p g).restrict _

theorem slots_spin (g x h) : q.slots (q.spin g x) h = q.slots x (h * g) := rfl

/-- Functionals correspond to maps to the regular. -/
def b : (M →+ Mod p n) →+ (M →+ T) :=
  AddMonoidHom.mk' (fun ψ => q.slots.symm.toAddMonoidHom.comp
    (AddMonoidHom.pi fun g => ψ.comp (q.a g⁻¹)))
    (fun _ _ => DFunLike.ext _ _ fun _ => map_add q.slots.symm ..)

theorem b_apply (ψ x h) : q.slots (q.b ψ x) h = ψ (q.a h⁻¹ x) :=
  congrFun (q.slots.apply_symm_apply _) h

theorem eq_b (ψ) : Equivar M T (q.b ψ) := by
  intro g x
  apply q.slots.injective
  funext h
  rw [slots_left, b_apply, b_apply, ← q.act, acts, mul_inv_rev, inv_inv]

theorem spin_b (g ψ) : (q.spin g).comp (q.b ψ) = q.b (ψ.comp (q.a g⁻¹)) := by
  refine DFunLike.ext _ _ fun x => q.slots.injective ?_
  funext h
  rw [AddMonoidHom.comp_apply, slots_spin, b_apply, b_apply,
    AddMonoidHom.comp_apply, mul_inv_rev]
  exact congrArg ψ (acts ..).symm

theorem b_comp (ψ) {f} (hf : Equivar M M f) :
    (q.b ψ).comp f = q.b (ψ.comp f) := by
  refine DFunLike.ext _ _ fun x => q.slots.injective ?_
  funext h
  rw [AddMonoidHom.comp_apply, b_apply, b_apply, AddMonoidHom.comp_apply, q.commute hf]

private theorem scal (a b : Mod p n) (x : M) :
    (a+b).val • x = a.val • x + b.val • x := by
  rw [ZMod.val_add, ← add_smul]
  have h (k : ℕ) : (k % p.val ^ n) • x = k • x := by
    conv_rhs => rw [← Nat.mod_add_div k (p.val ^ n)]
    rw [add_smul, mul_comm, mul_smul, show p.val ^ n • x = 0 from ntors.smul x,
      smul_zero, add_zero]
  exact h _

/-- Evaluation gives a map from the regular. -/
def play (x : M) : T →+ M :=
  AddMonoidHom.mk' (fun w => ∑ g, (q.slots w g).val • q.a g x) (by
    intro y z
    simp_rw [map_add, Pi.add_apply, scal, Finset.sum_add_distrib])

theorem play_apply (x w) : q.play x w = ∑ g, (q.slots w g).val • q.a g x := rfl

theorem eq_play (x) : Equivar T M (q.play x) := by
  intro g w
  rw [play_apply, play_apply, map_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (q.r g)) _ _ fun h => ?_
  rw [map_nsmul, ← q.act, acts, slots_left, Equiv.coe_mulLeft, inv_mul_cancel_left]

theorem round (ψ x) :
    (q.b ψ).comp (q.play x) = ∑ g, (ψ (q.a g x)).val • q.spin g := by
  refine DFunLike.ext _ _ fun w => q.slots.injective ?_
  funext h
  rw [AddMonoidHom.comp_apply, b_apply, play_apply, map_sum, map_sum,
    AddMonoidHom.finsetSum_apply, map_sum, Finset.sum_apply]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  change q.slots ((ψ (q.a g x)).val • q.spin g w) h = _
  rw [Equiv.coe_mulLeft, map_nsmul, Pi.smul_apply, slots_spin,
    map_nsmul, map_nsmul, acts, inv_mul_cancel_left, nsmul_eq_mul, nsmul_eq_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]

variable (s : Sound p i)

def live (g : q.H) := s.m T T (q.spin g)

def tap (x : M) := s.m T M (q.play x)

def get : (M →+ Mod p n) →+ (s.E M →+ s.E T) :=
  AddMonoidHom.mk' (fun ψ => s.m M T (q.b ψ)) (by
    intro ψ ρ
    rw [map_add, s.add (q.eq_b _) (q.eq_b _)])

theorem get_tap (ψ x) :
    (q.get s ψ).comp (q.tap s x) = ∑ g, (ψ (q.a g x)).val • q.live s g := by
  change (s.m ..).comp (s.m ..) = _
  rw [← s.comp (q.eq_b _) (q.eq_play _), round,
    s.sum _ (fun g => (q.eq_spin g).nsmul _)]
  exact Finset.sum_congr rfl fun _ _ => s.nsmul (q.eq_spin _) _

theorem get_shift (g ψ) :
    q.get s (ψ.comp (q.a g)) = (q.live s g⁻¹).comp (q.get s ψ) := by
  change s.m _ _ (q.b _) = (s.m ..).comp (s.m ..)
  rw [← s.comp (q.eq_spin _) (q.eq_b _), spin_b, inv_inv]

theorem get_comp (ψ) {f} (hf : Equivar M M f) :
    (q.get s ψ).comp (s.m M M f) = q.get s (ψ.comp f) := by
  change (s.m ..).comp _ = s.m _ _ (q.b _)
  rw [← s.comp (q.eq_b _) hf, b_comp _ _ hf]

variable (u : A.Staff n)

include u in
theorem detect {x y} (h : ∀ ψ, q.get s ψ x = q.get s ψ y) : x = y := by
  have j := s.joint (Equivar.zero (A := M)) (q.eq_b) (by
    intro v
    constructor
    · intro hv
      have w (ψ : M →+ Mod p n) : ψ v = 0 := by
        have k := q.b_apply ψ v 1
        rw [hv, map_zero, inv_one, map_one] at k
        exact k.symm
      have vz : v = 0 := by rw [← u.all v]; simp [w]
      exact ⟨0, vz.symm⟩
    · rintro ⟨a, rfl⟩ ψ; exact map_zero _)
    (x-y) (fun ψ => by rw [map_sub]; exact sub_eq_zero.mpr (h ψ))
  rw [s.zero] at j
  obtain ⟨_, e⟩ := j
  exact sub_eq_zero.mp e.symm

theorem entered_live (g x) :
    s.enter _ _ (q.live s g x) = s.right q.toRadio g (s.enter _ _ x) :=
  s.enter_map _ (q.eq_rt p g) _

variable (L : s.E q.P →+ s.E q.P)
    (hL : avg (s.right q.toRadio) L = s.φ q.P)

abbrev small := s.band q.P (p.val ^ n) L

include hL

/-- The key identity: on the layer, express φ using L. -/
theorem key :
    s.φ M = ∑ j, (q.tap s (u.x j)).comp ((q.small s L).comp (q.get s (u.y j))) := by
  refine DFunLike.ext _ _ fun v => q.detect s u (fun ψ => ?_)
  rw [AddMonoidHom.finsetSum_apply, map_sum,
    show q.get s ψ (s.φ M v) = s.φ T (q.get s ψ v)
    from DFunLike.congr_fun (s.nat (q.eq_b ψ)) v]
  symm
  trans ∑ j, ∑ g, (ψ (q.a g (u.x j))).val •
    q.live s g (q.small s L (q.get s (u.y j) v))
  · refine Finset.sum_congr rfl fun j _ => ?_
    change ((q.get s ψ).comp (q.tap s (u.x j))) _ = _
    rw [get_tap, AddMonoidHom.finsetSum_apply]
    rfl
  rw [Finset.sum_comm]
  trans ∑ g, q.live s g (q.small s L (q.live s g⁻¹ (q.get s ψ v)))
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [← AddMonoidHom.comp_apply (q.live s g⁻¹), ← q.get_shift, ← u.write (ψ.comp _),
      map_sum, AddMonoidHom.finsetSum_apply, map_sum, map_sum]

    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_nsmul, ← map_nsmul, ← map_nsmul]
    rfl
  · apply s.inj_enter q.P (p.val ^ n)
    rw [map_sum, s.enter_phi, ← hL, avg_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [entered_live, small, s.enter_band, entered_live]

theorem channel (d : Divisible A) {f} (hf : Equivar M M f) :
    s.dye n d ((s.φ M).comp (s.m M M f)) =
      ∑ g, u.tr (f.comp (q.a g)) *
        PadicInt.toZModPow n (ink p ((s.right q.toRadio g).comp L)) := by
  let y := fun j => q.get s ((u.y j).comp f)
  let x := fun j => (q.tap s (u.x j)).comp (q.small s L)
  have e : (s.φ M).comp (s.m M M f) = ∑ j, (x j).comp (y j) := by
    rw [q.key s u L hL]
    refine DFunLike.ext _ _ fun v => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold y
    rw [← q.get_comp s _ hf]
    rfl
  rw [e, map_sum]
  simp_rw [Air.Staff.tr, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  symm
  have dp : Divisible q.P := q.div p
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s.dye_swap n d dp]

  rw [show (y j).comp (x j) =
    ∑ g, (u.y j (f (q.a g (u.x j)))).val • (q.live s g).comp (q.small s L) by
      change ((q.get s _).comp (q.tap s _)).comp (q.small s L) = _
      rw [q.get_tap]
      refine DFunLike.ext _ _ fun v => ?_
      rw [AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply]
      rfl, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, AddMonoidHom.comp_apply]
  congr 1
  exact s.dye_read n dp _ _ (fun v => by
    rw [AddMonoidHom.comp_apply, entered_live, small, s.enter_band, AddMonoidHom.comp_apply])

end Signal

namespace Sound

variable (s : Sound p i)

/-- If twisted regular traces vanish, so do all twisted traces. -/
theorem signal_divisible
    (h : ∀ (q : Radio i) (g : q.H), ink p ((s.right q g).comp (s.φ (q.reg p))) = 0)
    {A : Air p i} (d : Divisible A) {f} (hf : Equivar A A f) :
    ink p ((s.φ A).comp (s.m A A f)) = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let t : A.layer n →+ A.layer n := ntors.map _ f
  have ht : Equivar (A.layer n) (A.layer n) t := hf.restrict _
  obtain ⟨q⟩ := exists_signal A n
  obtain ⟨u⟩ := A.staff n d
  obtain ⟨L, hL⟩ := s.avg_phi q.toRadio
  rw [map_zero, ← s.dye_read n d ((s.φ _).comp (s.m _ _ t)) _
    (by
      intro x
      rw [AddMonoidHom.comp_apply, s.enter_phi, AddMonoidHom.comp_apply]
      exact congrArg _ (s.enter_map _ hf x)), q.channel s u L hL d ht]
  refine crush (s.fin _) _ _ (fun g => by rw [hL]; exact h _ _) n _ (fun g k => ?_)
  change u.tr (t.comp (q.a (g*k))) = u.tr (t.comp (q.a (k*g)))
  rw [map_mul, map_mul]
  change u.tr ((t.comp (q.a g)).comp (q.a k)) = _
  rw [u.swap]
  congr 1
  exact DFunLike.ext _ _ fun x => (q.commute ht k (q.a g x)).symm

theorem signal
    (h : ∀ (q : Radio i) (g : q.H), ink p ((s.right q g).comp (s.φ (q.reg p))) = 0)
    {A : Air p i} {f} (hf : Equivar A A f) :
    ink p ((s.φ A).comp (s.m A A f)) = 0 := by
  obtain ⟨n, d⟩ := A.fin.divisible_image
  let k := p.val ^ n
  let e : A →+ A := nsmulAddMonoidHom k
  let B := A.sub e.range (A.stable_range (.scalar A k))
  have j : Equivar B A e.range.subtype := fun _ _ => rfl
  let g : A →+ B := e.rangeRestrict.comp f
  have hg : Equivar A B g := Equivar.comp
    (fun _ _ => Subtype.ext (Equivar.scalar A k _ _)) hf
  have z := s.signal_divisible h d (hg.comp j)
  rw [s.comp hg j] at z
  have l : k • ((s.φ A).comp (s.m A A f)) =
      (s.m B A e.range.subtype).comp ((s.φ B).comp (s.m A B g)) := by
    change _ = ((s.m _ _ _).comp (s.φ B)).comp (s.m _ _ _)
    rw [s.nat j]
    change _ = (s.φ A).comp ((s.m _ _ _).comp (s.m _ _ _))
    rw [← s.comp j hg, show e.range.subtype.comp g = k • f from rfl, s.nsmul hf]
    exact DFunLike.ext _ _ fun x => (map_nsmul (s.φ A) k (s.m A A f x)).symm

  suffices k • ink p ((s.φ A).comp (s.m A A f)) = 0 from
    (smul_eq_zero.mp this).resolve_left (pow_ne_zero _ p.prop.ne_zero)
  rw [← map_nsmul, l, ink_swap (s.fin _) (s.fin _)]
  exact z

end Sound
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
