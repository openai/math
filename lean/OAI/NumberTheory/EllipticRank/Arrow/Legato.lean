module
public import OAI.NumberTheory.RankCircuits.HX.Factor
public import OAI.NumberTheory.EllipticRank.HX.Lucid
public import OAI.NumberTheory.RankCircuits.HX.Weight

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X Y Z T : C.Obj}
variable {f : X ⟶ₕ Y} {g : Y ⟶ₕ Z} {r : Z ⟶ₕ T}
variable {a : X ⟶ₕ X} {b : Y ⟶ₕ Y} {c : Z ⟶ₕ Z} {d : T ⟶ₕ T}

/-- The hom intertwines two operators. -/
def Links (f : X ⟶ₕ Y) (a : X ⟶ₕ X) (b : Y ⟶ₕ Y) := f.comp a = b.comp f

namespace Links

theorem app (h : f.Links a b) {s} (x : X.El s) : f (a x) = b (f x) := by
  simpa using Hom.congr h x

theorem comp (h : g.Links b c) (k : f.Links a b) : (g.comp f).Links a c := by
  unfold Links; ext; simp [h.app,k.app]

theorem of_comp_mono (h : g.Links b c) (hg : g.Injective)
    (k : (g.comp f).Links a c) : f.Links a b := by
  unfold Links; ext x
  apply hg
  simpa [h.app] using k.app x

theorem prod (h : f.Links a b) (k : r.Links c d) :
    (f.prod r).Links (a.prod c) (b.prod d) := by
  unfold Links; ext <;> simp [h.app,k.app]

theorem image (h : f.Links a b) {U : X.Sub} (k : a.image U ≤ U) :
    b.image (f.image U) ≤ f.image U := by
  rw [← Hom.image_comp, ← h, Hom.image_comp]
  exact f.image_mono k

theorem preimage (h : f.Links a b) {U : Y.Sub} (k : b.image U ≤ U) :
    a.image (f.preimage U) ≤ f.preimage U := by
  rw [Hom.image_le_iff]
  intro x hx
  rw [Hom.mem_preimage,h.app]
  exact k (b.mem_image_of_mem (Hom.mem_preimage.mp hx))

theorem graph (h : f.Links a b) :
    (a.prod b).image f.graph ≤ f.graph := by
  rw [Hom.image_le_iff]
  simp [El.forall_pair,h.app]

theorem of_graph (h : (a.prod b).image f.graph ≤ f.graph) : f.Links a b := by
  unfold Links; ext x
  simpa using (image_le_iff.mp h (show x.pair (f x) ∈ₕ f.graph by simp))

theorem epi_graph (h : f.Links a b) (hf : f.Surjective) :
    (f.prod f).image a.graph = b.graph := by
  ext t; simp [El.exists_pair, mem_image, h.app, El.ext_iff]
  constructor
  · rintro ⟨x,e,k⟩; rwa [← e]
  · intro k; obtain ⟨x,e⟩ := hf t.fst; exact ⟨x,e,e ▸ k⟩

end Links

theorem byMap_prod [X.Whole] [Y.Whole] [Z.Whole] [T.Whole]
    (i : kx.Arr X.wire Y.wire) (j : kx.Arr Z.wire T.wire) :
    (X ×ₕ Z).byMap (Y ×ₕ T) (i.prod j) = (X.byMap Y i).prod (Z.byMap T j) := by
  apply Hom.ext; intro x; apply El.raw_inj.mp; simp

variable {w : ∀ {A}, C.Zone A → G.R}

theorem Links.weight_epi [X.Whole] [Y.Whole] {i : kx.Arr X.wire Y.wire}
    (h : (X.byMap Y i).Links a b) (hf : (X.byMap Y i).Surjective)
    (hw : IsWeight (@w)) :
    w b.graph.zone ≤ w a.graph.zone := by
  rw [← h.epi_graph hf, ← byMap_prod, zone_byMap_image]
  exact hw.image_le ..

theorem weight_byMap [X.Whole] [Y.Whole] (i : kx.Arr X.wire Y.wire) (hw : IsWeight (@w)) :
    w (X.byMap Y i).graph.zone ≤ w X.num := by
  let g := X.byMap (X ×ₕ Y) ((Knobs.id _).pair i)
  have e : g = (Hom.id _).pair (X.byMap Y i) := by
    apply Hom.ext; intro; apply El.raw_inj.mp; simp [g]
  have t : g.image ⊤ = (X.byMap Y i).graph := by
    rw [e]; ext; rw [mem_image]; simp [El.ext_iff]
  rw [← t, zone_byMap_image]
  exact hw.image_le ..

end OAI.NumberTheory.RankCircuits.HX.Hom
