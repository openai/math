module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Functor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-! Taking out the rank normalization in the clearance criterion. -/

namespace OAI.NumberTheory.BSD.RADCOM.Paired

open Filter Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Core] [W.Linear KB]
variable {T : Tower}
variable {S : Finset ℕ} {D : Set (HMat ℕ)}

private lemma ForClear.tensR {F : Pen T W.C} {X} {B : W.C.Ob}
    (h : ForClear S D F X) (hb : W.Neutral B) :
    ForClear S D (F.tensR B) (fun u => X u * (W.η.ob B).full) where
  sound :=
    { toEx := h.sound.ex.tensR hb.bundle.flat
      toLinear := h.sound.linear.tensR _
      nonempty := h.sound.nonempty
      all := fun _ hu => (h.sound.all hu).mul hb }
  supp := h.supp
  dom := h.dom
  flat := by
    have e : (F.tensR B).gen = F.gen.tensR (W.η.ob B) := by
      refine Pen.ext rfl rfl (fun _ => W.η.ob_mulT _ _) fun u v s => ?_
      rw [Pen.gen, Pen.gen, Pen.push_map, Pen.tensR_map, Pen.tensR_map, Pen.push_map,
          W.η.arr_mulT, W.η.arr_idT]
    rw [e]
    exact h.flat.pushT (W.η.ob B).tensorRight

variable {L : Filter ℕ} {r : ℕ → ℝ}
variable {B : ℕ → W.C.Ob}

omit [W.Linear KB] in
private lemma AlmostCheap.tensR {A : ℕ → W.C.Ob} {X}
    (h : AlmostCheap L r A X) (hx : ∀ᶠ i in L, X i ≤ (W.η.ob (A i)).full)
    (hb : ∀ᶠ i in L, W.Neutral (B i) ∧ W.r (B i) = (r i)⁻¹) :
    AlmostCheap L 1 (fun i => A i * B i) (fun i => X i * (W.η.ob (B i)).full) := by
  intro ε hε
  obtain ⟨Y,c,d⟩ := h ε hε
  refine ⟨fun i => Y i * (W.η.ob (B i)).full, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [c.reg, hb] with i hy b
    exact hy.mul b.1.bundle.reg_full
  · apply c.tends.congr'
    filter_upwards [c.reg, hb] with i hy b
    dsimp only [Pi.one_apply]
    rw [hy.deg_mul_full b.1.bundle, b.1.eq, b.2, div_one, div_eq_mul_inv]
    ring
  · filter_upwards [hx, c.reg, hb, d] with i x y b di
    rwa [Cut.dist_mul_right x y.le le_rfl, Ob.len_full, W.rk_eta, b.2,
        Pi.one_apply, div_one, ← div_eq_mul_inv]

variable {F : ℕ → Pen T W.C} {X : ℕ → HMat ℕ → W.G.Cut}

omit [W.Core] in
private lemma Clearing.le (h : Clearing L r S D F X) {u} (hu : u ∈ D) :
    ∀ᶠ i in L, X i u ≤ (W.η.ob ((F i).obj u)).full := by
  filter_upwards [h.stage] with i hf
  have : u ∈ (F i).dom := by rwa [hf.dom]
  exact hf.flat.le this

private lemma Clearing.tensR (h : Clearing L r S D F X)
    (hb : ∀ᶠ i in L, W.Neutral (B i) ∧ W.r (B i) = (r i)⁻¹) :
    Clearing L 1 S D (fun i => (F i).tensR (B i))
      (fun i u => X i u * (W.η.ob (B i)).full) where
  pos := Eventually.of_forall fun _ => zero_lt_one
  stage := by
    filter_upwards [h.stage,hb] with i hf b
    exact hf.tensR b.1
  bound hu := by
    apply (h.bound hu).mono_le
    filter_upwards [hb] with i b
    dsimp only [Pi.one_apply]
    rw [Pen.tensR_obj, W.r_mul, b.2, div_one, div_eq_mul_inv]
  cheap := by
    obtain ⟨u,hu,a⟩ := h.cheap
    exact ⟨u,hu,a.tensR (h.le hu) hb⟩

public lemma Clearing.shows_of_one [W.Scaled] {U : Ultrafilter ℕ}
    (h : Clearing U r S D F X)
    (one : ∀ (F : ℕ → Pen T W.C) X, Clearing U 1 S D F X → Shows U 1 S D F X) :
    Shows U r S D F X := by
  have pick (i : ℕ) : ∃ B, 0 < r i → W.Neutral B ∧ W.r B = (r i)⁻¹ := by
    by_cases hp : 0 < r i
    · obtain ⟨B, _, _, n, _, e, _⟩ := Scaled.exists_scale (W := W) _ (inv_pos.mpr hp)
      exact ⟨B, fun _ => ⟨n,e⟩⟩
    · exact ⟨0, fun hi => (hp hi).elim⟩
  choose B hb using pick
  have hb' := h.pos.mono hb
  obtain ⟨G,g,s,d,t⟩ := one _ _ (h.tensR hb')
  refine ⟨G,g,s,d, fun u hu => (t u hu).congr' ?_⟩
  filter_upwards [h.le hu,hb'] with i x b
  dsimp only [Pi.one_apply]
  rw [Pen.tensR_obj, W.r_mul, Cut.len_mul x le_rfl, Ob.len_full, W.rk_eta,
      b.2, div_one, ← sub_mul, div_eq_mul_inv]

end OAI.NumberTheory.BSD.RADCOM.Paired
