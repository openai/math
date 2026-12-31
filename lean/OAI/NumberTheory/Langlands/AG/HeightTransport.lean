module

public import OAI.NumberTheory.Langlands.AG.HeightBasic

/-!
# Transport of heights along modifications
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {t : Parameter G}

/-- As far as the relevant valuation spectrum is concerned, `f` is bijective.
Applies to modifications with good properness properties. -/
def Parameter.Transport (t : Parameter G) (f : Y ⟶ X) : Prop :=
  ∀ (A : ValEnv k) (x : X A.R), t.val x ≠ 0 → ∃! y, f.app y = x

variable {f : Y ⟶ X}

namespace Parameter.Transport

open VHeight

lemma injective (hf : t.Transport f) : Function.Injective (fun h : VHeight t => h.over f) := by
  intro h h' e
  funext A ⟨x, hx⟩
  obtain ⟨y, rfl, -⟩ := hf A x hx
  exact congrFun (congrFun e A) ⟨y, hx⟩

lemma surjective (hf : t.Transport f) : Function.Surjective (fun h : VHeight t => h.over f) := by
  choose g ge gu using hf
  intro h
  refine ⟨fun A x => h A ⟨g A x.1 x.2, show t.val (f.app _) ≠ 0 from by rw [ge]; exact x.2⟩, ?_⟩
  funext A ⟨y, hy⟩
  exact congrArg (h A) (Subtype.ext (gu A _ _ y rfl).symm)

lemma regular_iff (hf : t.Transport f) (h : VHeight t) :
    (h.over f).Regular ↔ h.Regular := by
  refine ⟨fun hb => ⟨?_, ?_⟩, fun hb => hb.pull _⟩
  · intro A B e x hx hx'
    obtain ⟨y, rfl, -⟩ := hf A x hx
    rw [← f.naturality] at hx'
    exact (hb.ext e y hx hx').trans (congrArg (h B) (Subtype.ext (f.naturality _ y)))
  · intro A x hx hu
    obtain ⟨y, rfl, -⟩ := hf A x hx
    exact hb.unit y hx hu

end Parameter.Transport

namespace VHeight

open QC.Line

lemma regular_ofDiv (d : VDiv t) : Regular (ofDiv t d) := by
  induction d with | div L =>
  constructor
  · intro A B e x hx hx'
    obtain ⟨c⟩ := Frame.nonempty L.line.val x
    have eq : A.ι ≫ e.j = e.r ≫ B.ι := by ext a; exact (e.comm a).symm
    let xa := X.map A.ι x
    let y := X.map e.r x
    let yb := X.map B.ι y
    have e' : X.map e.j xa = yb := by
      rw [show xa = _ from rfl, ← X.map_comp, eq, X.map_comp]
    let ha := t.unit A rfl hx
    let hb := t.unit B rfl hx'
    let d := c.map e.r (rfl : _ = y)
    have ed : (c.map A.ι (rfl : _ = xa)).map e.j e' = d.map B.ι (rfl : _ = yb) := by
      unfold d
      rw [Frame.map_map, Frame.map_map]
      congr 1
    change L.height A x hx = L.height B y hx'
    rw [L.height_eq A hx c (rfl : _ = xa), L.height_eq B hx' d (rfl : _ = yb),
      ← ed, ← L.map e.j e' ha hb, Frame.coeff_map]
    exact (e.val ((c.map A.ι rfl).ratio (L.frame _ ha)).ne_zero).symm
  · intro A x hx hu
    let c := L.frame x hu
    change L.height A x hx = 0
    rw [L.height_eq A hx c rfl, ← L.map A.ι rfl hu _, Frame.coeff_map,
      show (L.frame x hu) = c from rfl, c.coeff_vec, show A.ι 1 = 1 from A.ι.hom.map_one, A.val_one]


lemma regular_ofDivR (d : VDivR t) : Regular (ofDivR t d) := by
  induction d using RealCoeff.inductionOn with
  | of' d => rw [ofDivR_of]; exact regular_ofDiv d
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | smul r x hx => rw [map_smul]; exact hx.smul r

lemma Represented.regular {h : VHeight t} (hh : h.Represented) : h.Regular := by
  obtain ⟨n, hn, d, e⟩ := hh
  have : Regular (n • h) := e ▸ (regular_ofDiv d).pull
    (f := 𝟙 _) (t := t) (fun _ _ h => h)
  have := this.smul (n : ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)] at this

end VHeight

end OAI.NumberTheory.Langlands.AG
