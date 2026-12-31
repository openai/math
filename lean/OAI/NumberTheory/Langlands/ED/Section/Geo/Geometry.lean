module

public import OAI.NumberTheory.Langlands.ED.Section.Geo.QC
public import OAI.NumberTheory.Langlands.ED.Section.Completion
public import OAI.NumberTheory.Langlands.ED.GeometryAPI

/-!
# Elliptic division tower deck

Here we use GeometryLaw. Copresentation input `HasEmbeddings` via
global generation separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

namespace Geo

open scoped Ac
open AG CategoryTheory
open LineData Division Division.Laws

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {d : Type} [Fintype d] [IsScheme (TE d)]

def line : Diagram d (Cat (TE d)) where
  obj W := (L W).sheaf
  map f := realize f

lemma vb_line (W : Width d) : vb (line W) := (L W).isLine.isBundle

def HasEmbeddings (d : Type) [Fintype d] [IsScheme (TE d)] : Prop :=
  ∀ (M : Cat (TE d)), vb M → ∀ W,
    ∃ (n k : ℕ) (i : Mor M (copies (line (W + n • ample d)) k))
      (N : Cat (TE d)) (p : Mor _ N), vb N ∧ ShortExactA i p

lemma rescale (d : Type) [Fintype d] [IsScheme (TE d)] (a : ℚ) :
    ∃ F : AF (Cat (TE d)) (Cat (TE d)), Preserves vb F ∧
      ∀ W, Nonempty (IsoA (F (line W)) (line ((a^2) • W))) := by
  classical
  let T := a • (1 : Matrix d d GaussRat)
  refine ⟨base (TE.change T), base_preserves _, fun W => ?_⟩
  have h : W.pull T = (a^2) • W := by
    apply Subtype.ext
    change _ = (a^2) • W.val
    simp [Width.pull_val, T, sq, mul_smul]
  rw [← h]
  exact ⟨iso (pullIso T W)⟩

def mul (W V : Width d) :
    IsoA (ten (line W) (line V)) (line (W+V)) :=
  iso (mulIso W V)

def unit (M : Cat (TE d)) : IsoA (ten M (line 0)) M :=
  iso (QC.tensorIso (Iso.refl (q M)) (unitIso d).symm ≪≫ QC.tensorRid _)

lemma mul_nat (W : Width d) {U V} (f : Arrow U V) :
    (ten (line W)).map (line.map f) ≫ₐ (mul W V).hom =
      (mul W U).hom ≫ₐ line.map (tensor (Division.id W) f) := by
  change QC.tensorHom (𝟙 _) (realize f) ≫ (mulIso W V).hom =
    (mulIso W U).hom ≫ realize _
  rw [realize_tensor, Iso.hom_inv_id_assoc, realize_id]

lemma scalar_line (a) (W : Width d) :
    line.map (a • Division.id W) = (scalar (TE d) a).app (line W) := by
  change realize (a • _) = a • 𝟙 (L W).sheaf
  rw [map_smul, realize_id]

variable [Laws] [FiberLaw] [GeometryLaw]

lemma power_square (x : d → GaussRat) (n : ℕ)
    {U V W} (f g : Arrow U V) (h k : Arrow V W)
    (hf : symbol f = symbol (sqS 0 x) ^ n)
    (hg : symbol g = symbol (sqT 0 x) ^ n)
    (hh : symbol h = symbol f)
    (hk : symbol k = symbol g) :
    ShortExactA (bip.lift (line.map f) (line.map g))
      (bip.desc (-line.map k) (line.map h)) := by
  apply pair_short (vb_line _) (vb_line _) (vb_line _)
  · change realize f ≫ realize k = realize g ≫ realize h
    rw [← realize_comp, ← realize_comp]
    congr 1
    exact symbol_injective (by rw [symbol_comp, symbol_comp, hk, hh, mul_comm])
  · intro K _ _ y
    have : IsLocalRing (CommAlgCat.of K0 K) := inferInstanceAs (IsLocalRing K)
    rcases GeometryLaw.basefree y 0 x with a|a
    · have u : IsUnit (value y (symbol f)) := by rw [hf, map_pow]; exact a.pow _
      exact .inl ⟨bijective_app u, bijective_app (f := h) (by rwa [hh])⟩
    · have u : IsUnit (value y (symbol g)) := by rw [hg, map_pow]; exact a.pow _
      exact .inr ⟨bijective_app u, bijective_app (f := k) (by rwa [hk])⟩

lemma efface {M N P : Cat (TE d)} (hm : vb M) (hp : vb P)
    {i : Mor (ten M (line 0)) N} {p : Mor N P} (s : ShortExactA i p)
    (z : Sec d) (hz : z.width = ample d) :
    ∃ (n : ℕ) (f : Arrow 0 (n • ample d)), symbol f = z^n ∧
      ∃ g, i ≫ₐ g = (ten M).map (line.map f) := by
  have h := bshort ((preserves hm).obj (vb_line _)) hp s
  obtain ⟨n,g,e⟩ := GeometryLaw.efface z (hz.symm ▸ ample_positive d)
    hm h.mid (m i) (fun x => h.exists_retraction x)
  use n
  have a : n • ample d = (z ^ n).width := by rw [width_pow, hz]
  rw [a]
  exact ⟨_, symbol_arr _, g,e⟩

def deck (em : HasEmbeddings d) : Deck d (Cat (TE d)) where
  vb := vb
  closed := closed _
  line := line
  vb_line := vb_line
  bijective _ _ := realize.bijective
  line_id := realize_id
  line_comp := realize_comp
  line_add := map_add realize
  scalar := scalar (TE d)
  scalar_line := scalar_line
  power_square := power_square
  tensor := ten
  preserves := preserves
  exchange := exchange
  unit := unit
  mul := mul
  mul_nat := mul_nat
  rescale := rescale d
  embed := em _
  efface := efface

end Geo

end OAI.NumberTheory.Langlands.ED.Section
