module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cost

/-!
# Price bundles

Some additional ordinary-price API, then ordinary and affordable bounds
packaged together.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {I J C : Type*} [Category* C] [Preadditive C]
variable {X Y Z : I → C} {u v : I → ℝ} {f g : ∀ i, X i ⟶ Y i}

section
variable [Price C]

lemma Ordinary.sub (h : Ordinary u f) (k : Ordinary u g) :
    Ordinary u (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma Ordinary.congr (h : Ordinary u f) (e : ∀ i, f i = g i) :
    Ordinary u g := (funext e) ▸ h

lemma Ordinary.cases (p : I → Prop)
    (h : Ordinary (fun i : {i // p i} => u i) (fun i => f i))
    (k : Ordinary (fun i : {i // ¬p i} => u i) (fun i => f i)) :
    Ordinary u f := by
  refine ordinary_iff_pad.mpr (.cases (fun i => p i.1) ?_ ?_)
  · exact (ordinary_iff_pad.mp h).reindex
      (fun i : {i : I × ℝ // p i.1} => (⟨i.val.1,i.2⟩,i.val.2))
  · exact (ordinary_iff_pad.mp k).reindex
      (fun i : {i : I × ℝ // ¬p i.1} => (⟨i.val.1,i.2⟩,i.val.2))

lemma Ordinary.zsmul (h : Ordinary u f) {n : I → ℤ}
    (hn : Moderate u (fun i => (n i : ℝ))) :
    Ordinary u (fun i => n i • f i) := by
  rw [ordinary_iff_pad_poly hn.poly_inflate (lin_inflate _ _).poly]
  exact (ordinary_iff_pad.mp (h.mono (lin_inflate _ _).poly)).zsmul
    (((inflate_expLin _ _).comp Prod.fst).mono (lin_padded _))

/-- Ordinary and affordable. -/
structure Deal (R : Rate) (u : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop where
  ordinary : Ordinary u f
  affordable : Affordable R u f

namespace Deal
variable {R : Rate}

lemma reindex (h : Deal R u f) (r : J → I) :
    Deal R (fun j => u (r j)) (fun j => f (r j)) :=
  ⟨h.ordinary.reindex r,h.affordable.reindex r⟩

lemma rescale (h : Deal R u f) (h₁ : Lin v u) (h₂ : Lin u v) : Deal R v f :=
  ⟨h.ordinary.mono h₁.poly,h.affordable.rescale h₁ h₂⟩

lemma congr (h : Deal R u f) (e : ∀ i, f i = g i) : Deal R u g :=
  (funext e) ▸ h

lemma of_lin (h : Deal .lin u f) : Deal R u f :=
  ⟨h.ordinary,h.affordable.of_cheap⟩

lemma zero : Deal R u (fun i => (0 : X i ⟶ Y i)) := ⟨.zero,.zero⟩

lemma id (X : I → C) : Deal R u (fun i => 𝟙 (X i)) := ⟨.id _,.id _⟩

lemma neg (h : Deal R u f) : Deal R u (fun i => -f i) :=
  ⟨h.ordinary.neg,h.affordable.neg⟩

lemma add (h : Deal R u f) (k : Deal R u g) : Deal R u (fun i => f i + g i) :=
  ⟨h.ordinary.add k.ordinary,h.affordable.add k.affordable⟩

lemma sub (h : Deal R u f) (k : Deal R u g) : Deal R u (fun i => f i - g i) :=
  ⟨h.ordinary.sub k.ordinary,h.affordable.sub k.affordable⟩

lemma comp {g : ∀ i, Y i ⟶ Z i}
    (h : Deal R u f) (k : Deal R u g) : Deal R u (fun i => f i ≫ g i) :=
  ⟨h.ordinary.comp k.ordinary,h.affordable.comp k.affordable⟩

lemma sum {K : I → Type*} [∀ i, Fintype (K i)] {f : ∀ i, K i → (X i ⟶ Y i)}
    (hc : ExpLin u (fun i => (Fintype.card (K i) : ℝ)))
    (h : Deal R (fun p : Sigma K => u p.1) (fun p => f p.1 p.2)) :
    Deal R u (fun i => ∑ j, f i j) :=
  ⟨.sum hc.moderate h.ordinary,.sum hc h.affordable⟩

lemma cases (p : I → Prop)
    (h : Deal R (fun i : {i // p i} => u i) (fun i => f i))
    (k : Deal R (fun i : {i // ¬p i} => u i) (fun i => f i)) :
    Deal R u f :=
  ⟨.cases p h.ordinary k.ordinary,.cases p h.affordable k.affordable⟩

lemma zsmul (h : Deal R u f) {n : I → ℤ}
    (hn : ExpLin u (fun i => (n i : ℝ))) :
    Deal R u (fun i => n i • f i) :=
  ⟨h.ordinary.zsmul hn.moderate,h.affordable.zsmul hn⟩

end Deal
end

open P3.Vol
variable [CostCat C] {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]

lemma Ordinary.smul (h : Ordinary u f) {c : I → 𝕜}
    (hc : Moderate u (fun i => ‖c i‖)) :
    Ordinary u (fun i => c i • f i) := by
  rw [ordinary_iff_pad_poly hc.poly_inflate (lin_inflate _ _).poly]
  exact (ordinary_iff_pad.mp (h.mono (lin_inflate _ _).poly)).smul
    (((inflate_expLin _ _).comp Prod.fst).mono (lin_padded _))

lemma Deal.smul {R : Rate} (h : Deal R u f) {c : I → 𝕜}
    (hc : ExpLin u (fun i => ‖c i‖)) :
    Deal R u (fun i => c i • f i) :=
  ⟨h.ordinary.smul hc.moderate,h.affordable.smul hc⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
