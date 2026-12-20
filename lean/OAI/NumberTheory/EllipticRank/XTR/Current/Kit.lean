module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Air
public import OAI.NumberTheory.EllipticRank.XTR.Current.Cycle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

@[trop_trigger hnatCast] theorem base_cast : (base:ℝˢ) = Slack 700000000 := rfl

@[trop_trigger Scale.v] theorem root_cmp :
    (root.v ≼ₐ[(base:ℝˢ)] 1) ∧ ((base:ℝˢ) ≼ₐ[root.v] 1) :=
  SlackS_cmp _


def cols : ℕˢ := base^100
@[trop_trigger hnatCast] theorem cols_cast : (cols:ℝˢ) = (base:ℝˢ)^100 := by
  unfold cols; push_cast; rfl

abbrev Col := HFin cols
instance : Nonempty Col := by
  have a : (0:ℝˢ) < cols := by trop
  unfold Col; standardize with a; exact ⟨⟨0,by exact_mod_cast a⟩⟩

instance : root.Small Col := Scale.small_hFin (by trop)

@[trop_trigger hnatCast] theorem Col_card : (hcard Col:ℝˢ) = cols := by
  unfold Col; rw [hcard_hFin]

def height : ℕˢ := cols^5
@[trop_trigger hnatCast] theorem height_cast : (height:ℝˢ) = (cols:ℝˢ)^5 := by
  unfold height; push_cast; rfl

abbrev Depth := HFin height
instance : Nonempty Depth := by
  have a : (0:ℝˢ) < height := by trop
  unfold Depth; standardize with a; exact ⟨⟨0,by exact_mod_cast a⟩⟩

instance : root.Small Depth := Scale.small_hFin (by trop)

@[trop_trigger hnatCast] theorem Depth_card : (hcard Depth:ℝˢ) = height := by
  unfold Depth; rw [hcard_hFin]

def chunks : ℕˢ := 2^60 * cols^10
@[trop_trigger hnatCast] theorem chunks_cast : (chunks:ℝˢ) = 2^60 * (cols:ℝˢ)^10 := by
  unfold chunks; push_cast; rfl

abbrev Piece := HFin chunks
instance : Nonempty Piece := by
  have a : (0:ℝˢ) < chunks := by trop
  unfold Piece; standardize with a; exact ⟨⟨0,by exact_mod_cast a⟩⟩

instance : root.Small Piece := Scale.small_hFin (by trop)

@[trop_trigger hnatCast] theorem Piece_card : (hcard Piece:ℝˢ) = chunks := by
  unfold Piece; rw [hcard_hFin]

def steps : ℕˢ := cols^11
@[trop_trigger hnatCast] theorem steps_cast : (steps:ℝˢ) = (cols:ℝˢ)^11 := by
  unfold steps; push_cast; rfl

abbrev Iter := HFin steps
instance : Nonempty Iter := by
  have a : (0:ℝˢ) < steps := by trop
  unfold Iter; standardize with a; exact ⟨⟨0,by exact_mod_cast a⟩⟩

instance : root.Small Iter := Scale.small_hFin (by trop)

@[trop_trigger hnatCast] theorem Iter_card : (hcard Iter:ℝˢ) = steps := by
  unfold Iter; rw [hcard_hFin]

abbrev Row := Piece ×ᵢ Depth
/-- Bit matrix. Rows chunked into pieces. -/
abbrev Vertex := Tape Col Row

abbrev SumSeed (I J : NSA.Obj.{0}) := Bit ×ᵢ (I ×ᵢ J)
abbrev Gen := SumSeed (HPerm Col) (SumSeed Col (Piece ×ᵢ Packet Depth))

instance : Nonempty (HPerm Col) := ⟨1⟩

theorem vertex_size : hcard Vertex = 2^(cols * (chunks * height)) := by
  unfold Vertex Tape Packet Col Row Piece Depth Bit
  standardize
  simp [ ← pow_mul]

theorem gen_size : hcard Gen ≤ 2^(3*height) := by
  have b : chunks ≤ 2^height := by
    xrtrop +cash [two_fast height (by trop)]
  have p : 1+cols^2+1+cols+height+height ≤ 3*height := by xrtrop +cash
  unfold Gen SumSeed Col Piece Packet Depth Bit
  generalize cols = k at *
  standardize with b p
  norm_num at *
  apply le_trans _ (Nat.pow_le_pow_right (by decide) p)
  simp [pow_add,mul_assoc]
  gcongr
  · simpa using pen (Fin k)
  · exact Nat.lt_two_pow_self.le

theorem route_size : hcard (Route steps Gen) ≤ 2 ^ ((3*height+1)*steps) := by
  have b := gen_size
  have f : HFinite Gen := inferInstance
  unfold Route Toss Draw Bit
  standardize with b f
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun]
  norm_num at *
  rw [pow_mul _ (_+1),pow_succ,←mul_pow]
  gcongr

theorem room (c : Clock G) (large : ledgerD.v ≼ₐ[(c.q:ℝˢ)] 1) :
    Room c Vertex (Route steps Gen) := by
  refine ⟨_,_,?_,?_,?_,vertex_size,route_size⟩
  · xrtrop +cash
  · unfold ledgerD at *; xrtrop +cash
  · rw [← hnatCast_le (α:=ℝ)]; push_cast
    rw [← mul_assoc (cols:ℝˢ), show (cols:ℝˢ)*chunks = 2^60*steps from by
      rw [chunks_cast, steps_cast]; ring, mul_right_comm ((2:ℝˢ)^60), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by trop); linarith only [show (1:ℝˢ) ≤ height by trop]
