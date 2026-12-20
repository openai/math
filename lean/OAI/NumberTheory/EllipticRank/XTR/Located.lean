module
public import OAI.NumberTheory.EllipticRank.XTR.Cube

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth
set_option synthInstance.maxSize 4096

variable {U R : Obj.{0}} {G : Scale} {κ : HX.Sig G} {C : HX G κ} [HFinite U] [HFinite R]

/-- Normalized expectations divide by W.dim.
D: bounds, L: local cost tier, T: flatness tier.
steps A b: want excess tail at b tiny through A.
-/
structure Located (D L T : Scale) (steps : Scale → ℝˢ → Prop)
    (W : C.Obj) (menu : Menu U) (X : HFinset U → Tape U R → W.Flag) :
    Prop where
  mass : D.Mod W.dim.val
  large : ¬ D.Tiny W.dim.val
  legal_X : Legal X
  reads (S) (x y) (h : ∀ r i, i ∈ S → x r i = y r i) : X S x = X S y
  zero (x) : X ∅ x = 0
  gate (S) (g) (hg : g ∈ menu) (ok : Pure g S) :
    T.Tiny (ravg (fun x => (X S x).d (X S (align g x)) ^ 2) / W.dim).val
  perm (S) (p : HPerm U) :
    T.Tiny (ravg (fun x => (X S x).d (X (himage p S) (align (sew p) x)) ^ 2) / W.dim).val
  flat : Flat T W.dim X
  signal (i : U) : ¬ L.Tiny (ravg (fun x => (X {i} x).d 0 ^ 2) / W.dim).val
  growth (S) : ((ravg (fun x => (X S x).d 0 ^ 2) / W.dim).val) ^ 2
    ≼ₐ[L.v] ((HFinset.card S : ℝˢ) + 1)^3
  tails (S) {A b} (step : steps A b) (small : A.Mod (HFinset.card S)) :
    A.Tiny (ravg (fun x => (X S x).excess 0 (G.res b)) / W.dim).val

end OAI.NumberTheory.RankCircuits.XTR
