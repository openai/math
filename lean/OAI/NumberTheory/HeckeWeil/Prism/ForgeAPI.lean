module

public import OAI.NumberTheory.HeckeWeil.Prism.Stock
public import OAI.NumberTheory.HeckeWeil.T.System

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

namespace Feature

open T Filter Topology

variable {K : Type} [Field K] {T : Tariff K}
variable {R : Type}

/-- Volume of a multiplex, with radius for extra tagging. -/
def blend (F G : Packet K R) (P : Price Site T) (m : R → ℝ) (r : ℝ) : ℝ :=
  ⨆ t : {t : Finset Site // ∀ a ∈ t, ‖a‖ ≤ r}, (F.mux G t.val).book P m

/-- Eligible including shortness. -/
structure Lot (F : Packet K R) (T : Tariff K) (r : ℝ) : Prop extends F.Stock T where
  short : F.Short r

/-- Book and fee identities and inequalities. -/
class BookRules (P : Price Site T) (R : Type) : Prop where
  run_fee [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T) (J w) :
    F.run P (podium K J w) = F.fee P J w

  book_le [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T) {m} (hm : Gibbs m) (J) :
    F.book P m ≤ F.normFee P m J

  book_limit [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T) {m} (hm : Gibbs m) :
    Tendsto (F.normFee P m) atTop (𝓝 (F.book P m))

  book_score [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T)
      {m} (hm : Gibbs m) (w : R → ℝ) :
    Tendsto (fun J => F.fee P J fun i => J * Real.log (m i) + w i)
      atTop (𝓝 (F.book P m + ∑ᶠ i, m i * w i))

  book_fair [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T) :
    F.book P (fair R) = F.vol P

  fee_const [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T) (J) (w : R → ℝ) (c : ℝ) :
    F.fee P J (fun i => w i + c) = F.fee P J w + c

  fee_shift [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T) (J w c) :
    (F.shift c).fee P J w = F.fee P J w + c

  book_shift [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T) {m} (hm : Gibbs m) (c : ℝ) :
    (F.shift c).book P m = F.book P m + c

  book_mono [Finite R] [Nonempty R] {F G : Packet K R}
      (h : F.Stock T) (k : G.Stock T) {m} (hm : Gibbs m)
      (l : bell P F ≤ bell P G) :
    F.book P m ≤ G.book P m

  book_chord [Finite R] [Nonempty R] {F : ℝ → Packet K R} (p : Moves F)
      {t} (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (a : (F 0).Stock T) (b : (F 1).Stock T) (c : (F t).Stock T) {m} (hm : Gibbs m) :
    (F t).book P m ≤ (1 - t) * (F 0).book P m + t * (F 1).book P m

  book_tensor [Finite R] [Nonempty R] {S : Type} [Finite S] [Nonempty S]
      {F : Packet K R} {G : Packet K S}
      (h : F.Stock T) (k : G.Stock T) {m} (hm : Gibbs m) {n} (hn : Gibbs n) :
    (F.tensor G).book P (fun i => m i.1 * n i.2) = F.book P m + G.book P n

  book_rows [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T) {m} (hm : Gibbs m)
      {S : Type} (e : S ≃ R) :
    (F.rows e).book P (m ∘ e) = F.book P m

  fee_stretch [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T)
      (I : Type) [Fintype I] (J) (w : R → ℝ) :
    (F.stretch I).fee P J (fun i => ∑ x, w (i x)) = Fintype.card I * F.fee P J w

  book_stretch [Finite R] [Nonempty R] {F : Packet K R} (h : F.Stock T) {m} (hm : Gibbs m)
      (I : Type) [Fintype I] :
    (F.stretch I).book P (fun i => ∏ x, m (i x)) = Fintype.card I * F.book P m

/-- Two-packet switch volume laws. -/
class BlendRules (P : Price Site T) (R : Type) : Prop where
  book_le_blend [Finite R] [Nonempty R] {F G : Packet K R} {r} (hr : 0 ≤ r)
      (f : F.Lot T r) (g : G.Lot T r) {m} (hm : Gibbs m) :
    F.book P m ≤ F.blend G P m r

  blend_symm [Finite R] [Nonempty R] {F G : Packet K R} (r) {m} (hm : Gibbs m)
      (f : F.Stock T) (g : G.Stock T) :
    F.blend G P m r = G.blend F P m r

  blend_shift [Finite R] [Nonempty R] {F G : Packet K R} {r} (hr : 0 ≤ r)
      (f : F.Lot T r) (g : G.Lot T r) {m} (hm : Gibbs m) (c) :
    (F.shift c).blend (G.shift c) P m r = F.blend G P m r + c

  blend_mono [Finite R] [Nonempty R] {F G U V : Packet K R} {r} (hr : 0 ≤ r)
      (f : F.Lot T r) (g : G.Lot T r) (u : U.Lot T r) (v : V.Lot T r)
      {m} (hm : Gibbs m) (a : bell P F ≤ bell P U) (b : bell P G ≤ bell P V) :
    F.blend G P m r ≤ U.blend V P m r

  blend_triangle [Finite R] [Nonempty R] {F G H : Packet K R} {r} (hr : 0 ≤ r)
      (f : F.Lot T r) (g : G.Lot T r) (h : H.Lot T r) {m} (hm : Gibbs m) :
    F.blend H P m r + G.book P m ≤ F.blend G P m r + G.blend H P m r

  blend_tensor [Finite R] [Nonempty R] {S : Type} [Finite S] [Nonempty S]
      {F G : Packet K R} {H : Packet K S}
      {r} (hr : 0 ≤ r) (f : F.Lot T r) (g : G.Lot T r) (h : H.Lot T r)
      {m} (hm : Gibbs m) {n} (hn : Gibbs n) :
    (F.tensor H).blend (G.tensor H) P (fun i => m i.1 * n i.2) r =
      F.blend G P m r + H.book P n

  blend_rows [Finite R] [Nonempty R] {F G : Packet K R} (f : F.Stock T) (g : G.Stock T)
      {m} (hm : Gibbs m) (r) {S : Type} (e : S ≃ R) :
    (F.rows e).blend (G.rows e) P (m ∘ e) r = F.blend G P m r

  blend_chord [Finite R] [Nonempty R] {F G : ℝ → Packet K R} (p : Moves F) (q : Moves G)
      {t} (ht : t ∈ Set.Icc (0 : ℝ) 1)
      {r} (hr : 0 ≤ r)
      (a : (F 0).Lot T r) (b : (F 1).Lot T r) (c : (F t).Lot T r)
      (x : (G 0).Lot T r) (y : (G 1).Lot T r) (z : (G t).Lot T r)
      {m} (hm : Gibbs m) :
    (F t).blend (G t) P m r ≤
      (1 - t) * (F 0).blend (G 0) P m r + t * (F 1).blend (G 1) P m r

  blend_mux [Finite R] [Nonempty R] {F G : Packet K R} {r} (hr : 0 ≤ r)
      (f : F.Lot T r) (g : G.Lot T r) {m} (hm : Gibbs m)
      {t} (ht : ∀ a ∈ t, ‖a‖ ≤ r) :
    (F.mux G t).book P m ≤ F.blend G P m r ∧
      F.blend G P m r ≤ (F.mux G t).book P m + 10 * r

  blend_radius [Finite R] [Nonempty R] {F G : Packet K R} {r} (hr : 0 ≤ r)
      (f : F.Lot T r) (g : G.Lot T r) {m} (hm : Gibbs m) {s} (hs : r ≤ s) :
    F.blend G P m r ≤ F.blend G P m s ∧
      F.blend G P m s ≤ F.blend G P m r + 10 * s

  blend_self [Finite R] [Nonempty R] {F : Packet K R} {r} (hr : 0 ≤ r)
      (f : F.Lot T r) {m} (hm : Gibbs m) :
    F.blend F P m r ≤ F.book P m + 10 * r

  blend_fee [Finite R] [Nonempty R] {F G : Packet K R} {r} (hr : 0 ≤ r)
      (f : F.Lot T r) (g : G.Lot T r) {m} (hm : Gibbs m) {J} (hJ : 0 ≤ J) :
    F.blend G P m r ≤ max (F.normFee P m J) (G.normFee P m J) +
      (J + 10 * r) * Real.log 2

  blend_fair [Finite R] [Nonempty R] {F G : Packet K R} (f : F.Stock T) (g : G.Stock T) (r σ) :
    F.blend (G.shift (-σ)) P (fair R) r = F.gap G P r σ + F.vol P

export BookRules (run_fee book_le book_limit book_score book_fair fee_const fee_shift
  book_shift book_mono book_chord book_tensor book_rows fee_stretch book_stretch)
export BlendRules (book_le_blend blend_symm blend_shift blend_mono blend_triangle blend_tensor
  blend_rows blend_chord blend_mux blend_radius blend_self blend_fee blend_fair)

end Feature

open T

/-- Packet pricing theorem. -/
class ForgeAPI : Prop where
  book {K : Type} [Field K] {T : Tariff K} [Quiet T]
      (P : Price Site T) (R : Type) : Feature.BookRules P R
  blend {K : Type} [Field K] {T : Tariff K} [Quiet T]
      (P : Price Site T) (R : Type) : Feature.BlendRules P R
  book_bounded {K : Type} [Field K] {T : Tariff K} [Quiet T]
      {R : Type} [Finite R] [Nonempty R]
      {F : Packet K R} (f : F.Stock T) {m} (hm : Gibbs m) :
    OAI.NumberTheory.HeckeWeil.T.Bounded (fun P : Price Site T => F.book P m)

  blend_bounded {K : Type} [Field K] {T : Tariff K} [Quiet T]
      {R : Type} [Finite R] [Nonempty R]
      {F G : Packet K R} {r} (hr : 0 ≤ r)
      (f : F.Lot T r) (g : G.Lot T r) {m} (hm : Gibbs m) :
    OAI.NumberTheory.HeckeWeil.T.Bounded (fun P : Price Site T => F.blend G P m r)

attribute [instance] ForgeAPI.book ForgeAPI.blend

namespace Feature

export ForgeAPI (book_bounded blend_bounded)

end Feature

end OAI.NumberTheory.HeckeWeil.Prism
