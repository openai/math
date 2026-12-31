module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Masks

/-!
# Chaining the columns for each family
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

variable (σ : c.Perm) (τ : c.Tokens)

def dst : c.Layers :=
  fun f i a => c.src τ f i (σ.symm a)

lemma dst_tag (f i a) : c.dst σ τ f i (σ a) = c.src τ f i a := by
  unfold dst; rw [Equiv.symm_apply_apply]

lemma live_dst (f i r) :
    c.dst σ τ f i (c.place (c.dst σ τ f i) r) = c.live τ (f,r) := by
  have e : c.size (c.dst σ τ f i) = c.size (c.src τ f i) := c.size_comp _ σ.symm
  rw [← c.live_src τ f i r]
  apply Bool.eq_iff_iff.mpr
  rw [placed, placed, e]

/-- The row in column j of the path with given head. -/
def rowAt (f : c.Fam) (j : c.Col f) : c.Perm :=
  Fin.induction (Equiv.refl _) (fun i R =>
    R.trans ((c.place (c.src τ f i)).trans
      (σ.trans (c.place (c.dst σ τ f i)).symm))) j

def getArc (z : c.Key) (i : c.Step z.1) : c.Addr :=
  c.place (c.src τ z.1 i) (c.rowAt σ τ z.1 i.castSucc z.2)

lemma rowAt_zero (f) : c.rowAt σ τ f 0 = Equiv.refl _ := rfl

lemma dstArc (f r i) :
    c.place (c.dst σ τ f i) (c.rowAt σ τ f i.succ r) = σ (c.getArc σ τ (f,r) i) := by
  unfold rowAt
  rw [Fin.induction_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rfl

lemma live_rowAt (f j r) :
    c.live τ (f, c.rowAt σ τ f j r) = c.live τ (f,r) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← c.live_dst σ τ f i, dstArc, dst_tag]
    exact (c.live_src τ f i _).trans ih

lemma src_getArc (f r i) :
    c.src τ f i (c.getArc σ τ (f,r) i) = c.live τ (f,r) :=
  (c.live_src τ f i _).trans (c.live_rowAt σ τ f i.castSucc r)

def arcTokens (z : c.Key) : c.PathTok z.1 :=
  fun i => τ (c.getArc σ τ z i)

lemma same_bin (z : c.Key) (hz : c.live τ z = true) :
    sameBin (c.arcTokens σ τ z) := by
  have h i : (c.arcTokens σ τ z i).2.2 = z.1.1 :=
    c.src_bin τ _ _ _ ((c.src_getArc σ τ z.1 z.2 i).trans hz)
  exact fun i j => (h i).trans (h j).symm

variable {M : Type} [CommMonoid M]

@[to_additive]
lemma prod_addr (a : c.Addr) (x : M) :
    (∏ᶠ f, ∏ᶠ i, if c.src τ f i a then x else 1) = x := by
  obtain ⟨f, i, hi⟩ := c.src_exists τ a
  rw [finprod_eq_single _ f, finprod_eq_single _ i, ite_eq_left hi]
  · exact fun j hj => ite_eq_right (fun h => hj (c.src_step τ h hi))
  · intro g hg
    exact (finprod_congr fun j => ite_eq_right (fun h => hg (c.src_fam τ h hi))).trans
      (finprod_one)

@[to_additive]
lemma prod_arcs (x : c.Addr → M) :
    (∏ᶠ z, if c.live τ z then (∏ᶠ i, x (c.getArc σ τ z i)) else 1) = ∏ᶠ a, x a := by
  rw [FS.prod_prod_type]
  calc
    _ = ∏ᶠ f, ∏ᶠ r, ∏ᶠ i, if c.live τ (f,r) then x (c.getArc σ τ (f,r) i) else 1 := by
      apply finprod_congr; intro f; apply finprod_congr; intro r
      cases h : c.live τ (f,r) <;> simp
    _ = ∏ᶠ f, ∏ᶠ a, ∏ᶠ i, if c.src τ f i a then x a else 1 := by
      apply finprod_congr
      intro f
      dsimp only
      rw [FS.prod_comm]
      conv_rhs => rw [FS.prod_comm]
      apply finprod_congr
      intro i
      apply FS.prod_equiv ((c.rowAt σ τ f i.castSucc).trans (c.place (c.src τ f i)))
      intro r
      change _ = if c.src τ f i (c.getArc σ τ (f,r) i) then x (c.getArc σ τ (f,r) i) else 1
      rw [src_getArc]
    _ = ∏ᶠ a, x a := by rw [FS.prod_comm]; exact finprod_congr fun a => c.prod_addr τ a (x a)

end OAI.Geometry.Langlands.EF.Tile.Setup
