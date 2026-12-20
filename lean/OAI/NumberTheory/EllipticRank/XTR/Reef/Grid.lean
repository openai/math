module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Route
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Focus

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

structure Geo (A K B R I : Type) where
  s : K × A ↪ B
  c : Finset K
  e : R × K ≃ I

/-- Bundles: inject K × A into raw columns B. Using bundle positions
in `on` for blocks; view positions also as extra rows in new data. -/
@[internal] def Grid (A K B R I : NSA.Obj.{0}) : NSA.Obj.{0} := ★(Geo A K B R I)

namespace Grid
open scoped Classical
variable {A K B R I : NSA.Obj.{0}} (w : Grid A K B R I)

@[internal] def site (k : K) (i : A) : B := ★(w.s (k,i))
@[internal] def on : HFinset K := ★(w.c)
@[internal] def row (r : R) (k : K) : I := ★(w.e (r,k))

@[internal] def block (S : HFinset A) : HFinset B := ★((w.c ×ˢ S).map w.s)
@[internal] def push (g : HPerm (Packet A)) : HPerm (Packet B) := ★(Wire.push w.s w.c g)
@[internal] def move (p : HPerm A) : HPerm B := ★(Wire.move w.s p)
@[internal] def read : Tape B R ⟶ᵢ Tape A I := ★(Wire.read w.s w.e)
@[internal] def write (x : Tape A I) : Tape B R := ★(Wire.write w.s w.e x (fun _ _ => false))

theorem balanced : Balanced (read w) := by standardize; exact Wire.balanced ..

theorem card (S) : HFinset.card (block w S) = HFinset.card S * HFinset.card (on w) := by
  standardize; simp [mul_comm]

@[simp] theorem empty : block w ∅ = ∅ := by standardize; simp

theorem mem (S) (j) : j ∈ block w S ↔ ∃ k ∈ on w, ∃ i ∈ S, site w k i = j := by
  standardize; simp; grind

@[simp] theorem mem_site (S k i) : site w k i ∈ block w S ↔ k ∈ on w ∧ i ∈ S := by
  standardize; simp

theorem rect {a b c d} (h : Rect a b c d) : Rect (block w a) (block w b) (block w c) (block w d) := by
  intro j; by_cases g : ∃ k i, site w k i = j
  · obtain ⟨k,i,rfl⟩ := g; simp; specialize h i; tauto
  push Not at g; simp [mem,g]

@[simp] theorem read_site (x r k i) : read w x (row w r k) i = x r (site w k i) := by
  standardize; simp [Wire.read,Wire.packet]

@[simp] theorem write_site (x r k i) : write w x r (site w k i) = x (row w r k) i := by
  standardize; simp [Wire.write]

theorem move_block (p S) : himage (move w p) (block w S) = block w (himage p S) := by
  standardize; apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro j m; obtain ⟨y,v,rfl⟩ := Finset.mem_map.mp m
  obtain ⟨⟨k,i⟩,a,rfl⟩ := Finset.mem_map.mp v
  simpa using a

theorem move_local {S} (h : ∀ k i, site w k i ∈ S) (p) : Local (move w p) S := by
  unfold Local; standardize with h
  intro j m; apply Wire.move_off
  rintro ⟨⟨_,_⟩,rfl⟩; exact m (h ..)

theorem route_move (p x) :
    read w (align (sew (move w p)) x) = align (sew p) (read w x) := by
  standardize; funext r i
  simp [Equiv.arrowCongr_apply,Wire.read,Wire.packet]
  rw [show (Wire.move w.s p).symm (w.s (_,i)) = w.s ((w.e.symm r).2,p.symm i) by
    rw [Equiv.symm_apply_eq]; simp]

theorem route_gate (g x r k i) (h : k ∈ on w) :
    align (push w g) x r (site w k i) = align g (read w x) (row w r k) i := by
  standardize with h
  simp [Equiv.arrowCongr_apply,Wire.push, Wire.run,h, Wire.read]

theorem push_focus {g S} (h : Focus g S) : Focus (push w g) (block w S) := by
  unfold Focus Preserves at *
  standardize with h
  let z := (w.c ×ˢ S).map w.s
  have eq (x y : B → Bool) :
      (∀ j ∈ z, x j = y j) ↔
      (∀ k ∈ w.c, ∀ i ∈ S, Wire.packet w.s k x i = Wire.packet w.s k y i) := by
    constructor
    · exact fun a k m i n => a (w.s (k,i)) (by simp [z,m,n])
    intro a j m; obtain ⟨⟨k,i⟩,b,rfl⟩ := Finset.mem_map.mp m
    exact a k (Finset.mem_product.mp b).1 i (Finset.mem_product.mp b).2
  refine ⟨fun x y => ?_,fun x j m => ?_⟩
  · rw [eq,eq]
    simp +contextual [Wire.push,h.1]
  · change Wire.run w.s w.c g x j = _
    by_cases v : j ∈ Set.range w.s
    · obtain ⟨⟨k,i⟩,rfl⟩ := v
      simp only [Wire.run,Wire.load_site]
      simp at m
      split
      · exact h.2 _ _ (m ‹_›)
      · rfl
    exact Wire.load_off _ v _ _
