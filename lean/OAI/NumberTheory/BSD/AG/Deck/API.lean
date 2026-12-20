module

public import OAI.NumberTheory.BSD.AG.Deck.Defs
public import OAI.NumberTheory.BSD.AG.Deck.Width
public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.AG.Widths.PullOK

/-!
# API for ordinary marker deck translations

See `DeckWidth` (width divisibility) and `deck`.
-/

noncomputable section

set_option autoImplicit false

-- For performance of Kalg instance synthesis, as in Marks.Encode
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo Pt)
open AG

@[expose] public section

class DeckAPI : Prop where
  deck_mem {k : ℕ} {V : Width} {T : Axis → Pt}
      (hv : DeckWidth k V) (ht : k • T = 0) (E : Geo) (s : MarkVal) :
    deck E V T s ∈ sections E false V
  deck_zero {E : Geo} {V : Width} {s : MarkVal}
      (hv : RawWidth false V) (hs : s ∈ sections E false V) :
    deck E V 0 s = s
  deck_add {k : ℕ} {V : Width} {T T' : Axis → Pt}
      (hv : DeckWidth k V) (ht : k • T = 0) (ht' : k • T' = 0) (E : Geo) (s : MarkVal) :
    deck E V (T + T') s = deck E V T (deck E V T' s)
  deck_congr {k : ℕ} {V : Width} {T T' : Axis → Pt} {J : Scope}
      (hv : DeckWidth k V) (ht : k • T = 0) (ht' : k • T' = 0)
      (hj : V.In J) (he : ∀ i ∈ J, T i = T' i) (E : Geo) :
    deck E V T = deck E V T'
  deck_one {k : ℕ} {T : Axis → Pt} (hk : k ≠ 0) (ht : k • T = 0) (E : Geo) :
    deck E 0 T 1 = 1
  deck_mul {E : Geo} {k : ℕ} {V W : Width} {T : Axis → Pt} {s t : MarkVal}
      (hv : DeckWidth k V) (hw : DeckWidth k W) (ht : k • T = 0)
      (hs : s ∈ sections E false V) (ht' : t ∈ sections E false W) :
    deck E (V + W) T (s * t) = deck E V T s * deck E W T t
  deck_pow {E : Geo} {k : ℕ} {V : Width} {T : Axis → Pt} {s : MarkVal}
      (hv : DeckWidth k V) (ht : k • T = 0)
      (hs : s ∈ sections E false V) (n : ℕ) :
    deck E (n • V) T (s ^ n) = deck E V T s ^ n
  pullM_deck {E : Geo} {k : ℕ} {W A : Width} {T T' : Axis → Pt} {I J : Scope} {s : MarkVal}
      (hw : RawWidth false W) (hj : W.In J) (hk : k ≠ 0) (ht : k • T = 0) (ht' : k • T' = 0)
      (hs : s ∈ sections E false (k^2 • W)) (ha : AGSubst false false A)
      (hi : A.Cols I) (hp : PullOK false false A W)
      (hshift : (stage.shift E ShaFiniteness.alg J T').comp (stage.sub E Kalg.I false I false J A) =
        (stage.sub E Kalg.I false I false J A).comp (stage.shift E ShaFiniteness.alg I T)) :
    pullM A (deck E (k^2 • W) T' s) = deck E (k^2 • pullW A W) T (pullM A s)
  deck_pullM {E : Geo} {k : ℕ} {W : Width} {T : Axis → Pt} {J : Scope} {s : MarkVal}
      (hw : RawWidth false W) (hj : W.In J) (hk : k ≠ 0) (ht : k • T = 0)
      (hs : s ∈ sections E false W) :
    deck E (k^2 • W) T (pullM (k • projW J) s) = pullM (k • projW J) s
  deck_encode {E : Geo} {k : ℕ} {W : Width} {T : Axis → Pt} {J : Scope}
      {x : Val (stage E Kalg false J)} (hw : RawWidth false W)
      (hj : W.In J) (hk : k ≠ 0) (ht : k • T = 0) (hx : (deckLine E J k W).Section x) :
    deck E (k^2 • W) T (encode (deckLine E J k W) x) =
      encode (deckLine E J k W) ((stage.shift E ShaFiniteness.alg J T).val x)
  decode_deck (E : Geo) {k : ℕ} {W : Width} {T : Axis → Pt} {J : Scope}
      (hw : RawWidth false W) (hj : W.In J) (hk : k ≠ 0) (ht : k • T = 0) (s : MarkVal) :
    decode (deckLine E J k W) (deck E (k^2 • W) T s) =
      (stage.shift E ShaFiniteness.alg J T).val (decode (deckLine E J k W) s)
  exists_decode_deck {E : Geo} {k : ℕ} {V : Width} {T : Axis → Pt} {J : Scope}
      {L : Line (stage E Kalg false J)}
      (hv : DeckWidth k V) (ht : k • T = 0)
      (hj : V.In J) (hL : stage.Rel L (stage.line E Kalg.I false J V)) :
    ∃ e : (L.pull (stage.shift E ShaFiniteness.alg J T)).Iso L, ∀ s : MarkVal,
      decode L (deck E V T s) = e.val * (stage.shift E ShaFiniteness.alg J T).val (decode L s)

export DeckAPI (deck_mem deck_zero deck_add deck_congr deck_one deck_mul deck_pow
  pullM_deck deck_pullM deck_encode decode_deck exists_decode_deck)

variable [DeckAPI] {E : Geo} {k : ℕ} {V : Width} {T : Axis → Pt} {s : MarkVal}

lemma deck_neg_deck (hv : DeckWidth k V) (ht : k • T = 0) (hs : s ∈ sections E false V) :
    deck E V (-T) (deck E V T s) = s := by
  have hn : k • (-T) = 0 := by rw [smul_neg, ht, neg_zero]
  rw [← deck_add hv hn ht, neg_add_cancel, deck_zero hv.raw hs]

lemma deck_deck_neg (hv : DeckWidth k V) (ht : k • T = 0) (hs : s ∈ sections E false V) :
    deck E V T (deck E V (-T) s) = s := by
  have hn : k • (-T) = 0 := by rw [smul_neg, ht, neg_zero]
  rw [← deck_add hv ht hn, add_neg_cancel, deck_zero hv.raw hs]

end
end OAI.NumberTheory.BSD
