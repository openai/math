module
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import OAI.NumberTheory.EllipticRank.Oscillator.Bulk
public import OAI.NumberTheory.EllipticRank.Oscillator.Wing

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

open scoped Classical
variable {z : Station} {p : z.Scope} {n : ℕˢ}

variable {A B : NSA.Obj.{0}}

/-- Address cube occupying full share, times an arbitrary finite spectator. -/
structure Pier (z : Station) (n : ℕˢ) (A B : NSA.Obj.{0}) where
  loc : HEquiv z.coords (A ×ᵢ B)
  short : z.G.Mod n
  send : Dice n ⟶ᵢ A
  back : A ⟶ᵢ Dice n
  read_send (x) : back (send x) = x
  dense : (hcard (Dice n) : ℝˢ) / (hcard A : ℝˢ) =ₐ[z.G.v] 1

namespace Pier

variable (r : Pier z n A B)

theorem send_inj : Function.Injective r.send :=
  Function.LeftInverse.injective r.read_send

@[internal] def addr (i) := ifst (r.loc i)
@[internal] def guest (i) := isnd (r.loc i)

theorem ext_coord {i j} (e : r.addr i = r.addr j) (g : r.guest i = r.guest j) : i = j := by
  standardize with e g
  exact Equiv.injective _ (Prod.ext e g)

@[internal] def code : z.coords ⟶ᵢ Dice n :=
  ★[l := r.loc, b := r.back](fun i => b (l i).1)

@[internal] def quay : IPred z.coords :=
  ★[l := r.loc, e := r.send,c := r.code](fun i => e (c i) = (l i).1)

theorem code_read (i) : r.code i = r.back (r.addr i) := by standardize; rfl
theorem quay_mem (i) : i ∈ r.quay ↔ r.send (r.code i) = r.addr i := by standardize; rfl

theorem hit {i x} (e : r.addr i = r.send x) :
    i ∈ r.quay ∧ r.code i = x := by simp [quay_mem,code_read,e,r.read_send]

theorem solid [HFinite A] [HFinite B] (p : z.Scope) : p.Solid r.quay :=
  solid_chunk r.loc r.send r.send_inj r.dense fun _ ⟨_,e⟩ => (r.hit e.symm).1

@[internal] def extendBits : HPerm (Dice n) ⟶ᵢ HPerm A :=
  ★[e := r.send,h := r.read_send](fun β =>
    Equiv.Perm.viaEmbedding β ⟨e,Function.LeftInverse.injective h⟩)

theorem extendBits_mul (β γ) :
    r.extendBits (β*γ) = r.extendBits β * r.extendBits γ := by
  standardize
  exact map_mul (Equiv.Perm.viaEmbeddingHom _) β γ

theorem extendBits_send (β x) : r.extendBits β (r.send x) = r.send (β x) := by
  standardize
  exact Equiv.Perm.viaEmbedding_apply ..

@[internal] def boost : HPerm A ⟶ᵢ HPerm z.coords :=
  ★[l := r.loc](fun α => l.symm.permCongr (α.prodCongr (Equiv.refl _)))

theorem addr_boost (α i) : r.addr (r.boost α i) = α (r.addr i) := by standardize; simp
theorem guest_boost (α i) : r.guest (r.boost α i) = r.guest i := by standardize; simp

@[simp] theorem boost_one : r.boost 1 = 1 := by
  exact HEquiv.ext fun i => r.ext_coord (by simp [addr_boost]) (by simp [guest_boost])

theorem boost_mul (α δ) : r.boost (α * δ) = r.boost α * r.boost δ :=
  HEquiv.ext fun _ => r.ext_coord (by simp [addr_boost]) (by simp [guest_boost])

@[internal] def board : HPerm (Dice n) ⟶ᵢ HPerm z.coords :=
  ★[e := r.extendBits, b := r.boost](fun β => b (e β))

theorem board_eq (β) : r.board β = r.boost (r.extendBits β) := by standardize; rfl

theorem board_mul (β γ) : r.board (β*γ) = r.board β * r.board γ := by
  simp only [board_eq,extendBits_mul,boost_mul]

@[simp] theorem board_one : r.board 1 = 1 :=
  let e := r.board_mul 1 1
  mul_left_cancel (e.symm.trans (by rw [mul_one,mul_one]))

theorem board_addr (β) {i} (a : i ∈ r.quay) :
    r.addr (r.board β i) = r.send (β (r.code i)) := by
  rw [board_eq,addr_boost, ← (r.quay_mem i).mp a,extendBits_send]

def wing [HFinite A] [HFinite B] (p : z.Scope) : Wing p n where
  short := r.short
  key := r.code
  core := r.quay
  solid := r.solid p
  hoist := r.board
  hoist_mul := r.board_mul
  key_eq β i a := (r.hit (r.board_addr β a)).2
  core_eq β i := by
    refine ⟨fun h => ?_,fun h => (r.hit (r.board_addr β h)).1⟩
    have a := (r.hit (r.board_addr β⁻¹ h)).1
    rwa [← HPerm.mul_apply,← board_mul,inv_mul_cancel,board_one,HPerm.one_apply] at a
  key_local β γ i a e :=
    r.ext_coord (by rw [r.board_addr _ a,r.board_addr _ a,e])
      (by simp [board_eq,guest_boost])

/-- Patch a permutation across the padding. -/
theorem patch (α : HPerm A) :
    ∃ β : HPerm (Dice n), ∀ x y, α (r.send x) = r.send y → β x = y := by
  have h := r.send_inj
  unfold Function.Injective at h
  std_named [u := r.send] with h
  let D := Fin n → Bool
  let S := {p : D × D // α (u p.1) = u p.2}
  let l (p : S) := p.val.1
  let g (p : S) := p.val.2
  have e (p) : α (u (l p)) = u (g p) := p.property
  have il : Function.Injective l := by
    intro p q v
    have : g p = g q := h (by rw [← e,← e,v])
    exact Subtype.ext (Prod.ext v this)
  have ig : Function.Injective g := by
    intro p q v
    have : l p = l q := h (α.injective (by rw [e,e,v]))
    exact Subtype.ext (Prod.ext this v)
  exact (Equiv.Perm.exists_extending_pair l g il ig).imp fun _ b x y a => b ⟨(x,y),a⟩

end Pier
end OAI.NumberTheory.RankCircuits.Butterfly
