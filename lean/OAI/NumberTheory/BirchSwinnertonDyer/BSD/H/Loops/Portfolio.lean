module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Gen

/-!
# Local paths for Approx
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open _root_.Filter Filter Topology CAT P2.Count P2 Model Approx Sync H2 Ink

variable {σ : Scale} {F : Level} {S : Finset (FPlace F)}

abbrev assignment (σ : Scale) (F : Level) : Assignment (G F) σ where
  F := labels σ F
  count _ := rfl

abbrev Path (S : Finset (FPlace F)) (A : Label σ) :=
  Trail σ S ((labels σ F).obj A)

structure Law {A : Label σ} (x : Path S A) (r : ℝ) : Prop where
  zero (v z) : x v z 0 = 0
  vol (v z t) (ht : 0 ≤ t) : vol (x v z t) = 0
  dist : ∃ f : ℕ → ℝ, Tendsto f σ.f (𝓝 r) ∧
    ∀ v z t u, 0 ≤ t → 0 ≤ u → dist (x v z t) (x v z u) ^ 2 = f z.n * (t-u)^2

/-- Gaussian box trails, anchor trails, and emission targets in site rows. -/
structure Portfolio (t : Tariff) (σ : Scale) (F : Level) (S : Finset (FPlace F)) where
  anchor (A : Label σ) : Path S A
  coil (v : S) (z : Site v.val) :
    Device.Coil (X := (assignment σ F).dev (stage σ z).geo)
      (Set.Ici 0) (fun h A => anchor A v z h)
  anchor_law A : Law (anchor A) A.rate
  anchor_gen A : Gen (anchor A) 0

  page (v : S) (z : Site v.val) {D : CountCat σ} (f : Trace v.val.p D) :
    (stage σ z).geo.pt ((labels σ F).obj (tag D))
  page_vol (v : S) (z : Site v.val) {D : CountCat σ} (f : Trace v.val.p D) :
    vol (page v z f) = 0
  page_dist (v : S) {D : CountCat σ} (f g : Trace v.val.p D) :
    ∃ a : ℕ → ℝ, Tendsto a σ.f (𝓝 (f.energy g)) ∧
      ∀ z, dist (page v z f) (page v z g)^2 = a z.n
  page_full (v : S) (z : Site v.val) {D : CountCat σ} (d : ∀ n, Dies v.val.p (D n))
      {h : ℝ} (hh : 0 ≤ h) :
    page v z (Trace.full d h) = anchor (tag D) v z h
  page_emit (v : S) (z : Site v.val) {D E : CountCat σ} (f : Trace v.val.p D)
      (g : Trace v.val.p E) (e : ∀ n, D n →+ E n)
      (h : ∀ r ∈ belt v.val.p,
        f.ker z.n r ≤ (g.ker z.n r).comap (Bits.map v.val.p (e z.n))) :
    (assignment σ F).emits (page v z f) (asTag D E fun n => e n) (page v z g)

  box (r : Request σ F) (w : ℝ) :
    ∃ M : Radix σ, w ≤ M.width ∧ ∃ x : Path S (tag (r.reel M)),
      Law x r.rank ∧
      Gen x (r.price t M.width) ∧
      ∀ (v : S) (z : Site v.val) (h : ℝ), 0 < h →
        (assignment σ F).emits (x v z h) (fun _ => id) (anchor _ v z 0) ∧
        (assignment σ F).emits (x v z h) (r.readTag v.val M h) (page v z (r.mask v.val h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
