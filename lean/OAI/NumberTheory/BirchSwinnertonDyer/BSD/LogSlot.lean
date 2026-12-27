module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Bank.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CharacterLoom

/-!
## Slant evaluation of operators
Weight formula for evaluating on a primitive.
C = inverse Segre = alternating Chern polynomial; character via its
logarithmic derivative. When sandwiching around the operator kills
a certain product, this derivative reads off coefficients of C.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate.M

variable {A B C : M.Obj}


theorem log_slot {i : M A B} {o : M B C} {s : M B B}
    (hi : i.Wt 0) (ho : o.Wt 0) (hs : s.IsIso)
    (ann : i ≫ᵐ ((s - 1) * s.inv.δ) ≫ᵐ o = 0)
    (r : ℕ) {m : ℕ} (hm : 0 < m) :
    ((m-1).factorial : ℚ) • (i ≫ᵐ s.wake r ≫ᵐ o).wt m =
       -(i ≫ᵐ s.inv.wt m ≫ᵐ o) := by
  have wt : (r : M B B).Wt 0 := by
    induction r with
    | zero => rw [Nat.cast_zero]; exact .zero
    | succ _ h => rw [Nat.cast_succ]; exact h.add .one
  have minus : s.δ * s.inv = -(s * s.inv.δ) := by
    rw [eq_neg_iff_add_eq_zero,← δ_mul,mul_def,hs.hom_inv]
    simp
  rw [sub_mul,one_mul,sub_comp,comp_sub,sub_eq_zero] at ann
  rw [wake,hi.wt_comp₀,ho.wt_pre₀,wt_scaleW,wt_add,wt.wt_if,_root_.ite_eq_right (by omega),
    zero_add,minus,wt_neg,smul_comp,neg_comp,comp_smul,comp_neg,
    ← ho.wt_pre₀,← hi.wt_comp₀,ann,hi.wt_comp₀,ho.wt_pre₀,wt_δ,smul_comp,comp_smul,
    smul_neg,smul_neg,smul_smul,smul_smul]
  simp [fact]
  rw [mul_comm _ (m:ℚ),← mul_assoc,← Nat.cast_mul,Nat.mul_factorial_pred hm.ne',
    mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _),one_smul]

end BSD.Plate.M

namespace BSD.P6.PathMark.Character

theorem widen {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (R : V → W → Prop)
    (zero : R 0 0)
    (sub : ∀ {x y u v}, R x y → R u v → R (x-u) (y-v))
    (ker : ∀ y, R 0 y → y = 0) :
    ∃ f : V →ₗ[ℚ] W, ∀ x y, R x y → f x = y := by
  have neg {x y} (h : R x y) : R (-x) (-y) := by simpa using sub zero h
  let S : AddSubgroup (V × W) := {
    carrier := {p | R p.1 p.2}
    zero_mem' := zero
    neg_mem' := neg
    add_mem' := fun h k => by
      change R (_ + _) (_ + _)
      simpa using sub h (neg k) }
  let a : S →+ V := (AddMonoidHom.fst _ _).comp S.subtype
  let b : S →+ W := (AddMonoidHom.snd _ _).comp S.subtype
  have inj : Function.Injective a :=
    (injective_iff_map_eq_zero a).mpr (by
      rintro ⟨⟨x,y⟩,h⟩ e
      cases (e : x = 0)
      cases (ker y h)
      rfl)
  let : DivisibleBy W ℤ :=
    ⟨fun x n => (n:ℚ)⁻¹ • x, by simp, fun _ h => by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ (by exact_mod_cast h)]⟩
  obtain ⟨f,h⟩ := (Module.Baer.of_divisible W).extension_property_addMonoidHom a inj b
  exact ⟨f.toRatLinearMap,fun x y r => DFunLike.congr_fun h ⟨(x,y),r⟩⟩

open BSD.Plate Dia
open BSDSpec.RegImage.Slat

structure Obit (S : QP ℚ) (G : Type) [Group G] where
  mark (D : Dia (SingleObj G)) : M (D.here S) (D.here S)
  nat {D E} (f : D ⟶ᵈ E) : (f.pin S).Sync (mark D) (mark E)

namespace Obit

variable {S : QP ℚ} {G H : Type} [Group G] [Group H] {d : ℕ} (p : Obit S G)

def spot (B : Bank G) : B.dia.Ink d →+ M (of S) M.point :=
  AddMonoidHom.mk'
    (fun z => z.pin S ≫ᵐ p.mark B.dia ≫ᵐ B.coda.outro ((Functor.const _).obj S))
    (fun _ _ => by rw [Hom.pin_add,M.add_comp])

theorem spot_eq (B : Bank G) (z : B.dia.Ink d) :
    p.spot B z = z.pin S ≫ᵐ p.mark B.dia ≫ᵐ B.coda.outro ((Functor.const _).obj S) := rfl

theorem transmit {A : Bank H} {B : Bank G} {f : H →* G} (h : A.Into B f)
    (z : A.dia.Ink d) :
    p.spot B (h.transmit z) =
      z.pin S ≫ᵐ p.mark (A.dia.map f.toFunctor) ≫ᵐ
        A.coda.outro ((Functor.const _).obj S) := by
  rw [spot_eq,Bank.Into.transmit,Intro.push,Hom.pin_post,M.assoc]
  erw [(p.nat h.move).after, ← B.coda.fetch_outro, h.fetch]
  rfl

theorem transit_id {A B : Bank G} (h : A.Into B (.id G)) (z : A.dia.Ink d) :
    p.spot B (h.transmit z) = p.spot A z := by
  rw [transmit,spot_eq]
  rfl

theorem widen_spot (d : ℕ) :
    ∃ f : Cycle G d →ₗ[ℚ] M (of S) M.point,
      ∀ (B : Bank G) z, f (B.roll z) = p.spot B z := by
  let R (x : Cycle G d) y := ∃ (B : Bank G), ∃ z, x = B.roll z ∧ y = p.spot B z
  refine (widen R ?_ ?_ ?_).imp (fun _ k B z => k _ _ ⟨B,z,rfl,rfl⟩)
  · obtain ⟨B,-⟩ := Bank.enclose (G := G) Set.finite_empty (by simp)
    exact ⟨B,0,(map_zero _).symm,(map_zero _).symm⟩
  · rintro _ _ _ _ ⟨B,z,rfl,rfl⟩ ⟨A,w,rfl,rfl⟩
    obtain ⟨C,h,j⟩ := B.both A
    refine ⟨C,h.transmit z - j.transmit w,?_,?_⟩
    · rw [map_sub,h.roll_id,j.roll_id]
    · rw [map_sub,p.transit_id,p.transit_id]
  · rintro _ ⟨B,z,e,rfl⟩
    have t : z = 0 := B.roll_inj (by rw [map_zero,e])
    rw [t,map_zero]

/-- Slant evaluation, on bar cycles. -/
def slant : Cycle G d →ₗ[ℚ] M (of S) M.point :=
  (p.widen_spot d).choose

theorem slant_roll (B : Bank G) (z : B.dia.Ink d) :
    p.slant (B.roll z) =
      z.pin S ≫ᵐ p.mark B.dia ≫ᵐ B.coda.outro ((Functor.const _).obj S) :=
  (p.widen_spot d).choose_spec B z

theorem slant_send (A : Bank H) (z : A.dia.Ink d) (f : H →* G) :
    p.slant (pushCycle d f (A.roll z)) =
      z.pin S ≫ᵐ p.mark (A.dia.map f.toFunctor) ≫ᵐ
        A.coda.outro ((Functor.const _).obj S) := by
  obtain ⟨B,h⟩ := A.lands f
  rw [← h.roll_transmit,slant_roll,← spot_eq,p.transmit]

theorem slant_boundary (x : Cycle G d) (hx : x.val ∈ Boundary G d) : p.slant x = 0 := by
  obtain ⟨B,z,h,c,rfl⟩ := Bank.fades x hx
  rw [map_smul,slant_roll,z.pin_fades h,M.zero_comp,smul_zero]

theorem slant_push (q : Obit S H) (f : G →* H)
    (e : ∀ D, p.mark D = q.mark (D.map f.toFunctor)) (x : Cycle G d) :
    q.slant (pushCycle d f x) = p.slant x := by
  induction x using Bank.unroll with
  | roll => rw [slant_send,slant_roll,e]
  | smul _ _ h => rw [map_smul,map_smul,map_smul,h]

def cross (q : Obit S G) : Obit S (G × G) where
  mark D := p.mark (D.map (MonoidHom.fst G G).toFunctor) ≫ᵐ
    q.mark (D.map (MonoidHom.snd G G).toFunctor)
  nat f := (p.nat (f.map (MonoidHom.fst G G).toFunctor)).comp
    (q.nat (f.map (MonoidHom.snd G G).toFunctor))

def Reduced := ∀ D : Dia (SingleObj G), p.mark (D.map (1 : G →* G).toFunctor) = 0

theorem ann_primitive (q : Obit S G) (hp : p.Reduced) (hq : q.Reduced)
    (B : Bank G) (z : B.dia.Ink d) (hz : (B.roll z).val ∈ Primitive G d) :
    z.pin S ≫ᵐ (p.mark B.dia * q.mark B.dia) ≫ᵐ B.coda.outro ((Functor.const _).obj S) = 0 := by
  have e := (p.cross q).slant_boundary
    (pushCycle d (diag G) (B.roll z) - pushCycle d (MonoidHom.inl G G) (B.roll z) -
      pushCycle d (MonoidHom.inr G G) (B.roll z))
    ((mem_primitive.mp hz).2)
  have l : (p.cross q).mark (B.dia.map (MonoidHom.inl G G).toFunctor) = 0 := by
    change p.mark B.dia ≫ᵐ q.mark (B.dia.map (1 : G →* G).toFunctor) = 0
    rw [hq, M.comp_zero]
  have r : (p.cross q).mark (B.dia.map (MonoidHom.inr G G).toFunctor) = 0 := by
    change p.mark (B.dia.map (1 : G →* G).toFunctor) ≫ᵐ q.mark B.dia = 0
    rw [hp, M.zero_comp]
  simp only [map_sub,slant_send,l,r,M.zero_comp,M.comp_zero,sub_zero] at e
  exact e

variable {r : ℕ} {F : VRep ((Functor.const (SingleObj G)).obj S)}
    (a : F.Rank r)

theorem primitive
    (free : F.pre (1 : G →* G).toFunctor ≅ VRep.free _ (Fin r))
    (B : Bank G) (z : B.dia.Ink d) (hz : (B.roll z).val ∈ Primitive G d)
    {m : ℕ} (hm : 0 < m) :
    ((m-1).factorial : ℚ) • (z.pin S ≫ᵐ a.chi B.dia ≫ᵐ
      B.coda.outro ((Functor.const _).obj S)).wt m =
    -(z.pin S ≫ᵐ (a.cAsk B.dia).wt m ≫ᵐ B.coda.outro ((Functor.const _).obj S)) := by
  let p : Obit S G :=
    ⟨fun D => a.segre D - 1, fun f => (a.segre_nat f).sub (.one _)⟩
  let q : Obit S G :=
    ⟨fun D => (a.cAsk D).δ, fun f => (a.cAsk_nat f).δ (f.pure_pin S).weight⟩
  have e (D : Dia (SingleObj G)) :
      a.cAsk (D.map (1 : G →* G).toFunctor) = 1 :=
    (a.cAsk_pre (1 : G →* G).toFunctor D).symm.trans <|
      (a.pre (1 : G →* G).toFunctor).cAsk_free D free
  refine M.log_slot (s := a.segre B.dia) (z.pure_pin S).weight
    (B.coda.pure_outro ((Functor.const _).obj S)).weight
    (a.balcony B.dia).segre_iso (p.ann_primitive q ?_ ?_ B z hz) r hm
  · intro D
    let E := D.map (1 : G →* G).toFunctor
    have t : a.segre E ≫ᵐ a.cAsk E = 1 := (a.balcony E).segre_iso.hom_inv
    rw [e D,M.comp_one] at t
    exact sub_eq_zero.mpr t
  · intro D
    exact (congrArg M.δ (e D)).trans M.δ_one

end Obit
end BSD.P6.PathMark.Character

end OAI.NumberTheory.BirchSwinnertonDyer
