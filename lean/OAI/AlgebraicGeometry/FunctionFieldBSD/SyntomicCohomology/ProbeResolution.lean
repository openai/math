module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.ProbeExact

/-!
# Local syntomic resolution

Upgrading exactness modulo p to exactness modulo p^n.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Syn Function
open scoped Matrix

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
  {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
  (c : Package m) (X : Probe p π)


open ModPower

section
variable {F G H : Type} [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]

private lemma upgrade (f : F →+ G) (g : G →+ H) (zero : ∀ x, g (f x) = 0)
    (reg : Injective (fun z : H => p • z))
    (base : ∀ y z, p • z = g y → ∃ x w, p • w = y - f x)
    (n : ℕ) (y z) (e : p ^ n • z = g y) :
    ∃ x w, p ^ n • w = y - f x := by
  induction n generalizing y with
  | zero => exact ⟨0,y,by simp⟩
  | succ n ih =>
    rw [pow_succ', mul_smul] at e
    obtain ⟨x,w,hw⟩ := base _ _ e
    obtain ⟨x',w',hw'⟩ := ih w (reg (by
      dsimp only
      rw [e, ← map_nsmul, hw, map_sub, zero, sub_zero]))
    exact ⟨x + p • x', w', by
      rw [pow_succ', mul_smul, hw', smul_sub, hw, map_add, map_nsmul, sub_sub]⟩

end

namespace Package

variable [Fact p.Prime] (n : ℕ)

lemma botBar_surjective [StrictHenselian X.S] : Surjective (c.botBar X n) := by
  have base : ∀ y, ∃ x w, p • w = y - c.botHom X x := by
    intro y
    obtain ⟨z,hz⟩ := c.ψ_surjective X (X.ν y)
    obtain ⟨x,rfl⟩ := X.ν_surj z
    exact ⟨x,(X.exact_ν _).mp (by rw [map_sub, ν_botHom, hz, sub_self])⟩
  intro y
  obtain ⟨y,rfl⟩ := vmk_surjective p n y
  obtain ⟨x,hx⟩ := upgrade (c.botHom X) 0 (fun _ => rfl)
    (X.injective_p (I := m.Idx)) (fun y _ _ => base y) n y 0 (smul_zero _)
  have e := (exact_vmk p n _).mpr hx
  rw [map_sub, sub_eq_zero, botHom_apply, ← botBar_vmk] at e
  exact ⟨_, e.symm⟩

variable [Cartier] [AS] {t : X.S} (h : PB p t)
  (comm : ∀ a, X.ρ (X.δ a) = h.δ (X.ρ a))

include h in
lemma liftP_injective : Injective (c.liftP X n) := by
  have reg (n : ℕ) : Injective (fun q : c.Q X.s => p^n • q) := by
    induction n with
    | zero => simp [Injective]
    | succ n ih => simp only [pow_succ, mul_smul]; exact ih.comp (c.Q_regular X h)
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨q,rfl⟩ := (c.redLaw X).point_surjective a
  rw [liftP_point, ← map_nsmul, qmk_zero_iff] at ha
  obtain ⟨x,hx⟩ := ha
  exact ((c.redLaw X).exact q).mpr ⟨x, reg n hx⟩

private def pair := (c.d X.s X.σ).prod (c.θ X.s X.δ)
private def diff := (c.nablaHom X).comp (AddMonoidHom.fst ..) -
  (c.botHom X).comp (AddMonoidHom.snd ..)

include comm

lemma liftP_of_zero (q)
    (hd : c.dbar X n q = 0) (hθ : c.θbar X n q = 0) : ∃ a, c.liftP X n a = q := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  rw [dbar_qmk, exact_vmk] at hd
  rw [θbar_qmk, exact_vmk] at hθ
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ := hθ
  obtain ⟨_,v,hv⟩ := upgrade (p := p) (0 : ℤ →+ _) (pair c X)
    (fun _ => map_zero _) (fun _ _ e => Prod.ext
      (X.injective_p (congrArg Prod.fst e)) (X.injective_p (congrArg Prod.snd e)))
    (by
      intro z w hw
      refine ⟨0,?_⟩
      rw [map_zero, sub_zero]
      exact c.exact_left X h comm z
        ((X.exact_ν _).mpr ⟨w.1,congrArg Prod.fst hw⟩)
        ((X.exact_ν _).mpr ⟨w.2,congrArg Prod.snd hw⟩))
    n q (x,y) (Prod.ext hx hy)
  rw [AddMonoidHom.zero_apply, sub_zero] at hv
  exact ⟨c.point _ _ X.comm v, by rw [liftP_point, ← map_nsmul, hv]⟩

variable [StrictHenselian X.S] [AGp.RestrictedV]
  {A' : AGp (Sp k)} {P : AGp.Bi A A'} (dual : AGp.DualPair A A' P)

include dual

lemma lift_cycle (a b) (e : c.nablaBar X n a = c.botBar X n b) :
    ∃ q, c.dbar X n q = a ∧ c.θbar X n q = b := by
  obtain ⟨a,rfl⟩ := vmk_surjective p n a
  obtain ⟨b,rfl⟩ := vmk_surjective p n b
  rw [nablaBar_vmk, botBar_vmk, ← sub_eq_zero, ← map_sub, exact_vmk] at e
  obtain ⟨z,hz⟩ := e
  obtain ⟨q,w,hw⟩ := upgrade (pair c X) (diff c X)
    (fun q => sub_eq_zero.mpr ((c.locLaw X).nabla_d _ X.frob X.rel q)) X.injective_p
    (by
      rintro ⟨x,y⟩ v hv
      have hx : X.ν (c.nabla X.s X.δ x - c.botHom X y) = 0 := (X.exact_ν _).mpr ⟨v,hv⟩
      rw [map_sub, ν_nabla c X h comm, ν_botHom, sub_eq_zero] at hx
      obtain ⟨q,hd,hθ⟩ := c.exact_cycle X h comm dual _ _ hx
      obtain ⟨u,hu⟩ := (X.exact_ν (x - c.d X.s X.σ q)).mp
        ((map_sub ..).trans (sub_eq_zero.mpr hd.symm))
      obtain ⟨t,ht⟩ := (X.exact_ν (y - c.θ X.s X.δ q)).mp
        ((map_sub ..).trans (sub_eq_zero.mpr hθ.symm))
      exact ⟨q,(u,t),Prod.ext hu ht⟩)
    n (a,b) z hz
  refine ⟨c.qmk X n q, ?_, ?_⟩
  · symm
    rw [dbar_qmk, ← sub_eq_zero, ← map_sub, exact_vmk]
    exact ⟨w.1,congrArg Prod.fst hw⟩
  · symm
    rw [θbar_qmk, ← sub_eq_zero, ← map_sub, exact_vmk]
    exact ⟨w.2,congrArg Prod.snd hw⟩

end Package
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
