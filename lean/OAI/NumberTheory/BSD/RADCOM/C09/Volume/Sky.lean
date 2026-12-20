module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Error
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Biscale
public import OAI.NumberTheory.BSD.RADCOM.ST.Full

/-!
# Numerical restriction volumes
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

open MeasureTheory Filter
open scoped Topology Classical
variable {ι κ : Type} {G : QGroup} {a : ℕ}

namespace Edges

def profile (B : Edges ι Packet) (G : QGroup) : Edges ι (Profile G) :=
  B.map (Packet.profile G) (Packet.profile_zero G) (Packet.profile_star G)

def cost (E : Edges ι (Profile G)) (i : ι) := ∑ᶠ j, (E j i).mass

def Lsc (E : Edges ι (Profile G)) := E.All Profile.Lsc

def rescale (B : Edges ι Packet) (r : ι → ℝ) : Edges ι Packet where
  toFun i j := (B i j).biscale (r i) (r j)
  diag _ := by simp
  flip _ _ := by rw [Packet.star_biscale, flip]

end Edges

structure Sky (G : QGroup) (a : ℕ) where
  /-- Volume in effective widths. -/
  vol {ι : Type} [Finite ι] : Edges ι (Profile G) → (ι → ℝ) → ℝ
  regular : Profile G → Prop
  /-- At actual width; used on regular profiles only. -/
  price : ℝ → Profile G → ℝ
  /-- Layer slope measure, actual width. -/
  layer : ℝ → Profile G → Profile G → Measure ℝ
  C : ℝ

namespace Sky
variable (S : Sky G a)

def energy (p : Packet) (t : ℝ) := S.price (t+p.mass) (p.profile G) - t*p.comass

def raw [Finite ι] (E : Edges ι (Profile G)) (w : ι → ℝ) :=
  S.vol E (w - E.cost)

def v [Finite ι] (B : Edges ι Packet) := S.vol (B.profile G)

def probeLoss [Finite ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p : ι → Packet) (t : ℝ) :=
  t * S.v B k - S.v (B.aug p) (vaug k t)

/-- Basic volume rules and wave energy. -/
class Basic (S : Sky G a) : Prop where
  full' : G.Full
  pos' : 0 < a
  C_nonneg' : 0 ≤ S.C

  nonneg {ι : Type} [Finite ι] (E : Edges ι (Profile G)) (k) :
    0 ≤ S.vol E k
  bound {ι : Type} [Fintype ι] {E : Edges ι (Profile G)} (h : E.Lsc) (k) :
    S.vol E k ≤ ∏ i, max (k i) 0
  zero {ι : Type} [Fintype ι] (k : ι → ℝ) :
    S.vol 0 k = ∏ i, max (k i) 0
  secant {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (h : E.Lsc) (k) (i : ι)
      {s : ℝ} (hs : 0 ≤ s) :
    S.vol E (k + atOne i s) - S.vol E k ∈
      Set.Icc 0 (s * S.vol (E.erase i) (verase k i))
  convex {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (h : E.Lsc) (k) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.vol E (k + atOne i s))
  reindex {ι κ : Type} [Finite ι] [Finite κ] {E : Edges ι (Profile G)} (h : E.Lsc)
      (f : κ ≃ ι) (k) :
    S.vol (E.submatrix f) (k ∘ f) = S.vol E k
  block {ι κ : Type} [Finite ι] [Finite κ]
      {E : Edges ι (Profile G)} {F : Edges κ (Profile G)} (h : E.Lsc) (h' : F.Lsc)
      (k l) :
    S.vol (E.block F 0) (Sum.elim k l) = S.vol E k * S.vol F l
  raw_le {ι : Type} [Finite ι] {E F : Edges ι (Profile G)}
      (h : E.Lsc) (h' : F.Lsc) (hle : ∀ i j, E i j ≤ F i j) (w) :
    S.raw F w ≤ S.raw E w
  scale {ι : Type} [Fintype ι] (B : Edges ι Packet) (k r : ι → ℝ) :
    S.v (B.rescale r) (fun i => Real.exp (r i) * k i) =
      Real.exp (∑ i, r i) * S.v B k

  energy_est (p : Packet) {t : ℝ} (ht : 0 < t) :
    S.energy p t - a * ‖p.q‖ ^ 2 ∈ Set.Icc 0 (S.C * p.δ ^ 2)
  regular_lsc {P} (h : S.regular P) : P.Lsc
  regular_profile (p : Packet) : S.regular (p.profile G)
  chain {P Q} (h : S.regular P) (h' : S.regular Q) (hle : P ≤ Q)
      {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ g : ℕ → Profile G, g 0 = P ∧ g n = Q ∧
      ∀ i < n, g i ≤ g (i+1) ∧ S.regular (g i) ∧ ∃ z, (g (i+1)-g i).ThinAt z ε
  layer_law {P Q} (h : S.regular P) (h' : S.regular Q) (hle : P ≤ Q)
      {w : ℝ} (hw : Q.mass < w) :
    IsFiniteMeasure (S.layer w P Q) ∧
    (S.layer w P Q).real Set.univ = Q.mass - P.mass ∧
    Integrable id (S.layer w P Q) ∧
    (∫ x, x ∂S.layer w P Q) = S.price w Q - S.price w P

/-- Single layer inequality and width comparison. -/
class Layered (S : Sky G a) : Prop where
  project {ι : Type} [Finite ι] (i : ι)
      (E F : Edges ι (Profile G))
      (hE : E.All S.regular) (hF : F.Lsc) (hEF : (E + F).All S.regular)
      (hoff : F.erase i = 0)
      (p p' : ι → Profile G) (hp : ∀ j, S.regular (p j)) (hp' : S.regular (p' i))
      (hsame : ∀ j, j ≠ i → p' j = p j)
      (hle : p i ≤ p' i)
      (hrect : ∀ j, j ≠ i → (p j).Rect (F i j) (p' i - p i))
      (w) {W : ℝ} (hW : (p' i).mass < W) :
    S.raw (E.aug p) (vaug w W) - S.raw (E.aug p') (vaug w W) ≤
      ∫ x, S.raw (E + F) (w + atOne i x) ∂S.layer W (p i) (p' i)
  width {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ)
      {x y : ι} (hne : x ≠ y) (hy : 0 < k y)
      (p : Packet) {t : ℝ} (ht : 0 < t) :
    S.v B (k - atOne x (S.energy p t / t)) / k y ≤
      S.v (B + Edges.single x y p) (k + atOne y t) / (k y + t)

/-- Full raw inequalities. -/
class Laws (S : Sky G a) : Prop extends Basic S, Layered S where
  zeroCenter {ι : Type} [Finite ι]
      (B : Edges ι Packet) (k : ι → ℝ) (r : ι → ℕ)
      (A : ℕ → Edges ι Packet) (he : Tendsto (fun n => (A n).err r) atTop (𝓝 0))
      (hzero : ∀ n i j, (A n i j).q = 0) :
    Tendsto (fun n => S.v (B + A n) k) atTop (𝓝 (S.v B k))

  projectTwo {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ) (x : ι)
      (p : ι → Packet) {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    S.v (B.aug p) (vaug (k + atOne x s) T) - S.v (B.aug p) (vaug k T) ≤
      (T-t) * (S.v B (k + atOne x s) - S.v B k) +
        s * S.v ((B.erase x).aug (verase p x)) (vaug (verase k x) t)

  probeSplit {ι : Type} [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
      (p p' p'' : ι → Packet)
      (hdisj : ∀ i, Disjoint ((p' i).profile G).support ((p'' i).profile G).support)
      {t T : ℝ}
      (h' : (∑ i, (p' i).mass) ≤ t) (h'' : (∑ i, (p'' i).mass) ≤ t) (hT : t ≤ T) :
    let u := fun i => (p' i).comass
    let v := fun i => (p'' i).comass
    S.probeLoss B k p T - S.probeLoss B k p t ≤
      S.probeLoss B (k-u) (p+p') (T-∑ i, (p' i).mass) +
      S.probeLoss B (k-v) (p+p'') (T-∑ i, (p'' i).mass) +
      (T-t) * (S.v B k - S.v B (k-u) - S.v B (k-v) + S.v B (k-u-v))

  probeDouble {ι : Type} [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
      (p q : ι → Packet) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let w := s + ∑ i, (p i).mass
    let u := t + ∑ i, (q i).mass
    u * S.v (B.aug p) (vaug k s) + w * S.v (B.aug q) (vaug k t)
        - w * u * S.v B k ≤
      S.v ((B.aug p).aug (vaug q 0)) (vaug (vaug k s) t)

  three {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ) (hk : ∀ i, 0 < k i)
      (x y : ι) (hne : x ≠ y) (hcover : ∀ i, i = x ∨ i = y)
      (p : ι → Packet) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) :
    let k' := k + fun i => (p i).comass
    let k'' := verase (k + fun i => (B x i).mass) x
    k y * (S.v (B.aug p) (vaug (k + atOne x s) T) - S.v (B.aug p) (vaug k T)) ≤
      (S.v B (k' + atOne x s) - S.v B k') *
        S.v ((B.erase x).aug (verase p x)) (vaug k'' T)

  internal {ι κ : Type} [Fintype ι] [Fintype κ]
      (B : Edges (ι ⊕ κ) Packet) (k : ι ⊕ κ → ℝ) (hk : ∀ i, 0 < k i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (p : ι ⊕ κ → Packet) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) :
    let B' := B + A.block 0 0
    let k' := k - Sum.elim d 0
    let c := ∑ i : ι, (p (.inl i)).mass
    let w := fun i : ι => k (.inl i) + B.fee (.inl i) + (p (.inl i)).comass
    let E := (B.aug p).submatrix (Sum.map (Sum.inr (α := ι)) id)
    let l := fun j : κ => k (.inr j) + ∑ i : ι, (B (.inl i) (.inr j)).mass
    S.v (B.aug p) (vaug k t) - S.v (B'.aug p) (vaug k' t) ≤
      (t+c-b) * (S.v B k - S.v B' k') +
        budget w * S.v E (vaug l b)

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
