module

public import OAI.NumberTheory.Langlands.AG.GD.Temple
public import OAI.NumberTheory.Langlands.AG.GD.Floor
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.GD.Floor.PixelFloor
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Locally

/-!
# A finite cartesian move between tiled groupoids preserves temple factorization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Space k}
  {G : GD X} {H : GD Y} {I : GD Z} {f : X ⟶ Y}
  {g : Z ⟶ X} {a : Map G H f} {b : Map I G g}

lemma Map.Temple.congr {u : X ⟶ Y} {c : Map G H u}
    (h : a.Temple) (e : f = u) (d : a.arr = c.arr) : c.Temple := by
  subst u; cases a; cases c; cases d; exact h

variable [ChartedAPI k] [TileAPI k]

lemma Floor.ample_cart (h : H.Floor) (ha : a.Cart) (hx : Charted X)
    (L : ELine G) (hp : RelAmple f L.val) : G.Floor :=
  ⟨hx,⟨fun sq => h.airy.base (sq.paste_horiz ha.sq)⟩,h.tiled.transfer h.base a ha hx L
    (TileAPI.tileAmple_of_relAmple hp h.chart hx H),h.flat.base ha.sq⟩

lemma Floor.exists_pos (h : H.Floor) : ∃ L : ELine H, EPicR.cls L ∈ H.positive := by
  obtain ⟨r,t⟩ := h.tiled
  obtain ⟨n,hn,a,e⟩ := t.rational
  induction a using EPic.inductionOn with
  | cls L =>
    refine ⟨L,?_⟩
    rw [EPicR.cls, ← e, ← Nat.cast_smul_eq_nsmul ℝ]
    exact H.positive.smul_mem (by exact_mod_cast hn) (t.positive h.base)

variable [AmpleAPI]

lemma Floor.affine_cart (h : H.Floor) (ha : a.Cart) (hx : Charted X)
    (hf : Affine f) : G.Floor :=
  h.ample_cart ha hx (.one _) (hf.quasiAffine.relAmple _)

lemma Map.Temple.post_affine [TempleAPI k]
    (h : b.Temple) (hh : H.Floor) (ha : a.Cart) (hx : Charted X) (hf : Affine f) :
    (b.trans a).Temple := by
  obtain ⟨L,hL⟩ := hh.exists_pos
  refine h.post a L ?_
  rw [← EPicR.pull_cls]
  exact hh.tiled.positive_of_one hh.base a ha hx
    (TileAPI.tileAmple_of_relAmple (hf.quasiAffine.relAmple _) hh.chart hx H) hL

lemma Floor.temple_finite [TempleAPI k]
    (hh : H.Floor) (ha : a.Cart) (hx : Charted X) (hf : FiniteMap f) :
    (b.trans a).Temple ↔ b.Temple :=
  ⟨fun h => h.projective hx hh.chart ha (.one _) (hf.affine.quasiAffine.relAmple _)
    hf.universallyClosed,
    fun h => h.post_affine hh ha hx hf.affine⟩

end OAI.NumberTheory.Langlands.AG.GD
