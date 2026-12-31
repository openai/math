module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomSpace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZRank.ZoomScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Factor

/-!
# Lowering precision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable [Zoom] {S : Space} {k l : ℕ} {a : Mat}

@[simp] lemma len_zStd (p : S.pred a) :
    (zoom S k).len (zStd k p) = ZRank.std k (S.len p) := by
  change (zoom S k).len (zCls k (fun _ => p)) = _
  rw [len_zCls, ZRank.cls_const]

lemma smul_zStd (g : Sym) (p : S.pred a) :
    g • zStd k p = zStd k (g • p) :=
  smul_zCls g (fun _ => p)

variable (S) in
lemma exists_zLower (h : l ≤ k) :
    ∃ f : (zoom S k).Hom (zoom S l), ∀ ⦃a⦄ (p : (zSeq S).pred a), f (zCls k p) = zCls l p := by
  refine exists_factor _ _ (ZRank.lower h) (fun _ => zCls_surj) ?_
  intro a p
  rw [len_zCls, len_zCls, ZRank.lower_cls]

/-- Lower precision. -/
def zLower (h : l ≤ k) : (zoom S k).Hom (zoom S l) :=
  (exists_zLower S h).choose

@[simp] lemma zLower_zCls (h : l ≤ k) (p : (zSeq S).pred a) :
    zLower h (zCls k p) = zCls l p :=
  (exists_zLower S h).choose_spec p

@[simp] lemma len_zLower (h : l ≤ k) (p : (zoom S k).pred a) :
    (zoom S l).len (zLower h p) = ZRank.lower h ((zoom S k).len p) := by
  obtain ⟨p, rfl⟩ := zCls_surj p
  rw [zLower_zCls, len_zCls, len_zCls, ZRank.lower_cls]

@[simp] lemma zLower_zStd (h : l ≤ k) (p : S.pred a) :
    zLower h (zStd k p) = zStd l p :=
  zLower_zCls h (fun _ => p)

lemma smul_zLower (h : l ≤ k) (g : Sym) (p : (zoom S k).pred a) :
    g • zLower h p = zLower h (g • p) := by
  obtain ⟨p, rfl⟩ := zCls_surj p
  rw [zLower_zCls, smul_zCls, smul_zCls, zLower_zCls]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
