module

import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
public import OAI.NumberTheory.Langlands.BlochKato.SW.TapeRate

/-!
# Cable sockets

Physical and complex row and column selectors, on the panel.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

section
variable {T : Type} {n : ℕ}
  {X Y : Matrix (ReelIx n T) (ReelIx n T) ℂ}

lemma segment_ext (h : ∀ c e, segment X c e = segment Y c e) : X = Y := by
  ext ⟨c,i⟩ ⟨e,j⟩; exact congrFun (congrFun (h c e) i) j

variable (c e : Cable T)

@[simp] lemma segment_adj : segment Xᴴ c e = (segment X e c)ᴴ := rfl

@[simp] lemma segment_zero : segment (n:=n) 0 c e = 0 := rfl

@[simp] lemma segment_add :
    segment (X+Y) c e = segment X c e + segment Y c e := rfl

@[simp] lemma segment_smul (z : ℝ) :
    segment (z • X) c e = z • segment X c e := rfl

@[simp] lemma segment_sub :
    segment (X-Y) c e = segment X c e - segment Y c e := rfl

@[simp] lemma segment_one :
    segment (n:=n) 1 c e = if c = e then 1 else 0 := by
  split <;> ext <;> simp [segment,Matrix.one_apply, *]

@[fun_prop] lemma continuous_segment {α : Type*} [TopologicalSpace α]
    {x : α → Matrix (ReelIx n T) (ReelIx n T) ℂ} (h : Continuous x) :
    Continuous (fun i => segment (x i) c e) := by
  unfold segment; fun_prop

lemma adj_segment [Fintype T] (r : Return n T) :
    (segment r.val c e)ᴴ = segment r.val e c := by rw [← segment_adj]; simp

end

section

variable {T : Type} (n : ℕ)

def plugIndex (c : Cable T) : Sq n ↪ ReelIx n T := ⟨(c,·),fun _ _ e => congrArg Prod.snd e⟩

variable {R : Type} [CommRing R]

def socket (c : Cable T) : Matrix (Sq n) (ReelIx n T) R :=
  (1 : Matrix (ReelIx n T) _ _).submatrix (plugIndex n c) id

def plug (c : Cable T) : Matrix (ReelIx n T) (Sq n) R :=
  (1 : Matrix (ReelIx n T) _ _).submatrix id (plugIndex n c)

variable {n} {m : Type} (c e : Cable T)

@[simp] lemma adj_socket : (socket n c (R:=ℂ))ᴴ = plug n c := by
  rw [socket,conjTranspose_submatrix,conjTranspose_one]; rfl

@[simp] lemma adj_plug : (plug n c (R:=ℂ))ᴴ = socket n c := by
  rw [← adj_socket,conjTranspose_conjTranspose]

variable [Fintype T]

set_option backward.isDefEq.respectTransparency.types false in
lemma socket_mul (A : Matrix (ReelIx n T) m R) :
    socket n c * A = A.submatrix (c, ·) id := by
  ext; simp [socket,Matrix.mul_apply,Matrix.one_apply,plugIndex]

set_option backward.isDefEq.respectTransparency.types false in
lemma mul_plug (A : Matrix m (ReelIx n T) R) :
    A * plug n c = A.submatrix id (c, ·) := by
  ext; simp [plug,Matrix.mul_apply,Matrix.one_apply,plugIndex]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma socket_plug :
    socket n c (R:=R) * plug n e (R:=R) = if c = e then 1 else 0 := by
  rw [socket_mul]
  split <;> ext <;> simp [plug,plugIndex,Matrix.one_apply, *]

set_option backward.isDefEq.respectTransparency.types false in
lemma socket_vec (x : ReelIx n T → R) :
    socket n c *ᵥ x = fun i => x (c,i) := by
  funext; simp [socket,mulVec,dotProduct,Matrix.one_apply,plugIndex]

-- Intentionally not simp (overlap cut API).
lemma socket_cut (A : Matrix (ReelIx n T) (ReelIx n T) ℂ) :
    cut (socket n c) A (socket n e) = segment A c e := by
  rw [cut,adj_socket,socket_mul,mul_plug]; rfl

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type}

variable [Fintype T]

namespace Hall

variable (H : Hall B T) {k : ℕ}

lemma get (l) (x : Tape B T k) (c) :
    (H.head l).get x c = H.sample c (l c.1) *ᵥ x.1 + socket n c *ᵥ x.2 := by
  rw [socket_vec]; rfl

lemma get_dummy (l) (x : Tape B T k) (s) :
    (H.head l).get x (s,true) = socket n (s,true) *ᵥ x.2 := by
  simp [H.get,sample]

lemma get_shift (l) (x : Tape B T k) (v c) :
    (H.head l).get (x.1,x.2+v) c = (H.head l).get x c + socket n c *ᵥ v := by
  rw [H.get,H.get,mulVec_add,add_assoc]

variable [NeZero n]

omit [Fintype T] in
lemma socket_maps (c : Cable T) :
    ((H.seat c.1).stamp B).Maps H.panel.stack (plugIndex n c) := by
  intro x hx
  exact Stack.mem_reindex.mpr
    ⟨_,Stack.mem_sigma.mpr ⟨c,x,hx,rfl⟩,rfl⟩

variable {I : Type} {q : Filter I} {w : I → ℕ} (C : Link B q w)

set_option backward.isDefEq.respectTransparency.types false in
lemma socket_row (c : Cable T) :
    H.panel.Row C ((H.seat c.1).stamp B)
      (fun _ => socket n c) ((H.seat c.1).σ • socket n c) := by
  refine ⟨socket n c,C.projection (H.socket_maps c),?_⟩
  rw [socket_mul]
  ext
  simp [panel,diagonal_apply,socket,plugIndex,Matrix.one_apply,volume]

set_option backward.isDefEq.respectTransparency.types false in
lemma plug_col (c : Cable T) :
    H.panel.Col C ((H.seat c.1).stamp B)
      (fun _ => plug n c) ((H.seat c.1).σ⁻¹ • plug n c) := by
  refine ⟨plug n c,C.inclusion (H.socket_maps c),?_⟩
  rw [mul_plug]
  ext
  simp [panel,diagonal_apply,plug,plugIndex,Matrix.one_apply,volume]
  split; subst_vars; rfl
  rfl

end Hall

lemma tone_triangle {A : Lab finiteKit} {t : Tone A} (h : t.Good)
    (r : ℝ) (hr : 0 ≤ r) (x y z : A)
    (hx : t x y ≤ r) (hz : t y z ≤ r) : t x z ≤ r := by
  obtain ⟨_,_,_,p,s,rfl⟩ := h
  by_cases e : x = z
  · simp [e,hr]
  refine (Tone.ofParts_le _ _ e).mpr fun i hi => ?_
  by_cases he : p.get i x = p.get i y
  · exact (Tone.le_ofParts _ _ (he ▸ hi)).trans hz
  · exact (Tone.le_ofParts _ _ he).trans hx

end OAI.NumberTheory.Langlands.BlochKato.SW
