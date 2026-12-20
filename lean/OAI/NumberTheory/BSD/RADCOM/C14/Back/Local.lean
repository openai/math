module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Reduction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh}

namespace BackLocalData

class RedRules (W : Coh) : Prop where
  tor_bred {h : ℝ} (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob) :
    W.Tor (v.bred h A).front
  strict_bred {h : ℝ} (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob) :
    W.bmass.Strict (v.bred h A).full
  bmass_bred {h : ℝ} {A : W.C.Ob} (v : W.Place) (hh : 0 ≤ h) (a : W.Bundle A) :
    W.bmass (v.bred h A).full = v.weight * h * W.r A
  shortExact_bredArr (v : W.Place) {h} (hh : 0 ≤ h) {f g : W.C.Back.Arr}
      (p : ShortExact f g) (a : W.Bundle f.src.front)
      (b : W.Bundle f.tgt.front) (d : W.Bundle g.tgt.front) :
    ShortExact (v.bredArr h f) (v.bredArr h g)
  empty_bred (v : W.Place) (A : W.C.Ob) :
    v.bred 0 A = 0
  bline_central (v : W.Place) (s : ℝ) :
    (v.bline s).Central
  bred_mul_left {h : ℝ} (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob) (B : W.C.Ob) :
    v.bred h (A * B) = A.back * v.bred h B
  bred_mul {h : ℝ} (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob) (B : W.C.Ob) :
    v.bred h (A * B) = v.bred h A * v.bred h B
  apart_bred {h : ℝ} {A B : W.C.Ob} (v : W.Place) (hh : 0 ≤ h) (ap : A.Apart B) :
    (v.bred h A).Apart (v.bred h B)
  bredArr_mul_left {h : ℝ} (v : W.Place) (hh : 0 ≤ h) (f : W.C.Back.Arr) (g : W.C.Back.Arr) :
    v.bredArr h (f * g) = f * v.bredArr h g
  bredArr_mul {h : ℝ} (v : W.Place) (hh : 0 ≤ h) (f : W.C.Back.Arr) (g : W.C.Back.Arr) :
    v.bredArr h (f * g) = v.bredArr h f * v.bredArr h g
  bredArr_swap {h : ℝ} (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob) (B : W.C.Ob) :
    v.bredArr h (A.back.swap B.back) = (v.bred h A).swap (v.bred h B)
  bredArr_local {h : ℝ} {A B : W.C.Ob} {f : W.C.Back.Arr} (v : W.Place) (hh : 0 ≤ h)
      (rf : f :ₒ v.bred h A ⟶ v.bred h B) :
    v.bredArr h f = f
  rmul_full_bred {h : ℝ} {A : W.C.Ob} {U : W.C.Back.Cut} (v : W.Place) (hh : 0 ≤ h)
      (hu : U ≤ (v.bred h A).full) (B : W.C.Ob) :
    U ⊛ B.back.full = U ⊛ (v.bred h B).full
  full_bred_rmul {h : ℝ} {B : W.C.Ob} {V : W.C.Back.Cut} (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob)
      (hv : V ≤ (v.bred h B).full) :
    A.back.full ⊛ V = (v.bred h A).full ⊛ V

class BarRules (W : Coh) : Prop where
  bmass_bar {v : W.Place} {h : ℝ} {A : W.C.Ob} {X : W.G.Back.Cut} (e : v.Extended) (hh : 0 ≤ h)
      (x : W.BHost A X) :
    W.bmass (v.bar h A X) = v.weight * h * len X
  bar_inf_le {v : W.Place} {h : ℝ} {A : W.C.Ob} {X Y : W.G.Back.Cut} (e : v.Extended) (hh : 0 ≤ h)
      (x : W.BHost A X) (ya : W.BHost A Y) :
    v.bar h A (X ⊓ Y) ≤ v.bar h A X ⊓ v.bar h A Y
  le_bar_sup {v : W.Place} {h : ℝ} {A : W.C.Ob} {X Y : W.G.Back.Cut} (e : v.Extended) (hh : 0 ≤ h)
      (x : W.BHost A X) (ya : W.BHost A Y) :
    v.bar h A X ⊔ v.bar h A Y ≤ v.bar h A (X ⊔ Y)
  gap_bar_le {v : W.Place} {h : ℝ} {A : W.C.Ob} {X Y : W.G.Back.Cut} (e : v.Extended) (hh : 0 ≤ h)
      (x : W.BHost A X) (ya : W.BHost A Y) :
    W.bmass.gap (v.bar h A X) (v.bar h A Y) ≤ v.weight * h * gap X Y
  map_bar_of_iso {v : W.Place} {h : ℝ} {A B : W.C.Ob} {X : W.G.Back.Cut} {f : W.C.Back.Arr}
      (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) (b : W.Bundle B) (hf : f :ₒ A.back ⟶ B.back)
      (i : f.Iso) :
    (v.bredArr h f).map (v.bar h A X) = v.bar h B ((W.Harr f).map X)
  comap_bar_of_iso {v : W.Place} {h : ℝ} {A B : W.C.Ob} {Y : W.G.Back.Cut} {f : W.C.Back.Arr}
      (e : v.Extended) (hh : 0 ≤ h) (a : W.Bundle A) (y : W.BHost B Y) (hf : f :ₒ A.back ⟶ B.back)
      (i : f.Iso) :
    (v.bredArr h f).comap (v.bar h B Y) = v.bar h A ((W.Harr f).comap Y)
  epi_bredArr_bproj {h : ℝ} {A : W.C.Ob} {X : W.G.Back.Cut} (v : W.Place) (hh : 0 ≤ h)
      (rx : W.Regular A X) :
    (v.bredArr h (W.bproj A X)).Epi
  map_bar_binc {v : W.Place} (e : v.Extended) {h} (hh : 0 ≤ h) {A X Y}
      (x : W.Regular A X) (y : W.BHost (W.bpre A X) Y) :
    (v.bredArr h (W.binc A X)).map (v.bar h (W.bpre A X) Y) =
      v.bar h A (((W.H A).incl X).map Y)
  comap_bar_bproj {v : W.Place} (e : v.Extended) {h} (hh : 0 ≤ h) {A X Y}
      (x : W.Regular A X) (y : W.BHost (W.bpost A X) Y) :
    (v.bredArr h (W.bproj A X)).comap (v.bar h (W.bpost A X) Y) =
      v.bar h A (((W.H A).proj X).comap Y)

class NormalRules (W : Coh) : Prop where
  bmass_bred {v : W.Place} {h : ℝ} {A : W.C.Ob} (n : v.Normal) (hh : 0 ≤ h) (a : W.Bundle A) :
    W.bmass (v.bred h A).full = h * W.r A
  bmass_bar {v : W.Place} {h : ℝ} {A : W.C.Ob} {X : W.G.Back.Cut} (n : v.Normal) (hh : 0 ≤ h)
      (x : W.BHost A X) :
    W.bmass (v.bar h A X) = h * len X
  gap_bar_le {v : W.Place} {h : ℝ} {A : W.C.Ob} {X Y : W.G.Back.Cut} (n : v.Normal) (hh : 0 ≤ h)
      (x : W.BHost A X) (ya : W.BHost A Y) :
    W.bmass.gap (v.bar h A X) (v.bar h A Y) ≤ h * gap X Y

class ProductRules (W : Coh) : Prop where
  bmass_bar_rmul {v : W.Place} {h : ℝ} {A B : W.C.Ob} {X : W.G.Back.Cut} {V : W.C.Back.Cut}
      (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) (b : W.Bundle B)
      (hv : V ≤ (v.bred h B).full) :
    W.bmass (v.bar h A X ⊛ V) = len X * W.bmass V
  bmass_rmul_bar {v : W.Place} {h : ℝ} {A B : W.C.Ob} {Y : W.G.Back.Cut} {U : W.C.Back.Cut}
      (e : v.Extended) (hh : 0 ≤ h) (a : W.Bundle A) (hu : U ≤ (v.bred h A).full)
      (y : W.BHost B Y) :
    W.bmass (U ⊛ v.bar h B Y) = W.bmass U * len Y
  bar_rmul_sup {v : W.Place} {h : ℝ} {A B : W.C.Ob} {X : W.G.Back.Cut} {V V' : W.C.Back.Cut}
      (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) (b : W.Bundle B)
      (hv : V ≤ (v.bred h B).full) (hv' : V' ≤ (v.bred h B).full) :
    v.bar h A X ⊛ (V ⊔ V') = v.bar h A X ⊛ V ⊔ v.bar h A X ⊛ V'
  sup_rmul_bar {v : W.Place} {h : ℝ} {A B : W.C.Ob} {Y : W.G.Back.Cut} {U V : W.C.Back.Cut}
      (e : v.Extended) (hh : 0 ≤ h) (a : W.Bundle A) (hu : U ≤ (v.bred h A).full)
      (hva : V ≤ (v.bred h A).full) (y : W.BHost B Y) :
    (U ⊔ V) ⊛ v.bar h B Y = U ⊛ v.bar h B Y ⊔ V ⊛ v.bar h B Y
  map_bar_rmul {v : W.Place} {h : ℝ} {A B D : W.C.Ob} {X : W.G.Back.Cut} {V : W.C.Back.Cut}
      {g : W.C.Back.Arr} (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) (b : W.Bundle B)
      (d : W.Bundle D) (rg : g :ₒ v.bred h B ⟶ v.bred h D) (hv : V ≤ (v.bred h B).full) :
    ((v.bred h A).id * g).map (v.bar h A X ⊛ V) = v.bar h A X ⊛ g.map V
  map_rmul_bar {v : W.Place} {h : ℝ} {A B D : W.C.Ob} {Y : W.G.Back.Cut} {U : W.C.Back.Cut}
      {f : W.C.Back.Arr} (e : v.Extended) (hh : 0 ≤ h) (a : W.Bundle A) (d : W.Bundle D)
      (rfd : f :ₒ v.bred h A ⟶ v.bred h D) (hu : U ≤ (v.bred h A).full) (y : W.BHost B Y) :
    (f * (v.bred h B).id).map (U ⊛ v.bar h B Y) = f.map U ⊛ v.bar h B Y
  bar_mul {v : W.Place} {h : ℝ} {A B : W.C.Ob} {X Y : W.G.Back.Cut} (e : v.Extended) (hh : 0 ≤ h)
      (x : W.BHost A X) (y : W.BHost B Y) :
    v.bar h (A * B) (X * Y) = v.bar h A X ⊛ v.bar h B Y
  bar_cross {v : W.Place} {h : ℝ} {A B : W.C.Ob} {X Y : W.G.Back.Cut} (e : v.Extended)
      (hh : 0 ≤ h) (x : W.BHost A X) (y : W.BHost B Y) :
    v.bar h (A * B) ((W.H A).cross (W.H B) X Y) =
      v.bar h A X ⊛ (v.bred h B).full ⊔ (v.bred h A).full ⊛ v.bar h B Y

class SliceRules (W : Coh) : Prop where
  src_paste {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) :
    (v.paste s h A).src = v.bred s A
  tgt_paste {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) :
    (v.paste s h A).tgt = v.bred h A
  src_tail {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) :
    (v.tail s h A).src = v.bred h A
  tgt_tail {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) :
    (v.tail s h A).tgt = v.bline s * v.bred (h-s) A
  paste_on {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) :
    v.paste s h A :ₒ v.bred s A ⟶ v.bred h A
  tail_on {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) :
    v.tail s h A :ₒ v.bred h A ⟶ v.bline s * v.bred (h-s) A
  shortExact_paste {s h : ℝ} {A : W.C.Ob} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h)
      (a : W.Bundle A) :
    ShortExact (v.paste s h A) (v.tail s h A)
  mono_paste {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) :
    (v.paste s h A).Mono
  epi_tail {s h : ℝ} {A : W.C.Ob} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (a : W.Bundle A) :
    (v.tail s h A).Epi
  paste_nat {s h : ℝ} {A B : W.C.Ob} {f : W.C.Back.Arr} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h)
      (hf : f :ₒ A.back ⟶ B.back) :
    v.bredArr h f ⊚ v.paste s h A = v.paste s h B ⊚ v.bredArr s f
  tail_nat {s h : ℝ} {A B : W.C.Ob} {f : W.C.Back.Arr} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h)
      (hf : f :ₒ A.back ⟶ B.back) :
    v.tail s h B ⊚ v.bredArr h f = (v.bline s).id * v.bredArr (h-s) f ⊚ v.tail s h A
  paste_mul_right {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) (B : W.C.Ob) :
    v.paste s h (A*B) = v.paste s h A * B.back.id
  tail_mul_right {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) (B : W.C.Ob) :
    v.tail s h (A*B) = v.tail s h A * B.back.id
  paste_mul_left {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) (B : W.C.Ob) :
    v.paste s h (A*B) = A.back.id * v.paste s h B
  tail_mul_left {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) (B : W.C.Ob) :
    v.tail s h (A*B) = A.back.id * v.tail s h B
  paste_self {h : ℝ} (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob) :
    v.paste h h A = (v.bred h A).id
  paste_comp {s t h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lst : s ≤ t) (lth : t ≤ h) (A : W.C.Ob) :
    v.paste t h A ⊚ v.paste s t A = v.paste s h A

class PartRules (W : Coh) : Prop where
  frontPart_le {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) (U : W.C.Back.Cut) :
    v.frontPart s h A U ≤ (v.bred s A).full
  tailPart_le {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) (U : W.C.Back.Cut) :
    v.tailPart s h A U ≤ (v.bred (h-s) A).full
  tailPre_le {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) (V : W.C.Back.Cut) :
    v.tailPre s h A V ≤ (v.bred h A).full
  frontPart_mono (v : W.Place) (s : ℝ) (h : ℝ) (A : W.C.Ob) :
    Monotone (v.frontPart s h A)
  tailPart_mono (v : W.Place) (s : ℝ) (h : ℝ) (A : W.C.Ob) :
    Monotone (v.tailPart s h A)
  tailPre_mono (v : W.Place) (s : ℝ) (h : ℝ) (A : W.C.Ob) :
    Monotone (v.tailPre s h A)
  map_frontPart (v : W.Place) (s : ℝ) (h : ℝ) (A : W.C.Ob) (U : W.C.Back.Cut) :
    (v.paste s h A).map (v.frontPart s h A U) = (v.paste s h A).im ⊓ U
  map_tail {s h : ℝ} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h) (A : W.C.Ob) (U : W.C.Back.Cut) :
    (v.tail s h A).map U = (v.bline s).full ⊛ v.tailPart s h A U
  tailPart_le_iff {s h : ℝ} {A : W.C.Ob} {U V : W.C.Back.Cut} (v : W.Place) (hs : 0 ≤ s)
      (lsh : s ≤ h) (hu : U ≤ (v.bred h A).full) (hvk : V ≤ (v.bred (h-s) A).full) :
    v.tailPart s h A U ≤ V ↔ U ≤ v.tailPre s h A V
  tailPre_tailPart {s h : ℝ} {A : W.C.Ob} {U : W.C.Back.Cut} (v : W.Place) (hs : 0 ≤ s)
      (lsh : s ≤ h) (a : W.Bundle A) (hu : U ≤ (v.bred h A).full) :
    v.tailPre s h A (v.tailPart s h A U) = (v.paste s h A).im ⊔ U
  tailPart_tailPre {s h : ℝ} {A : W.C.Ob} {V : W.C.Back.Cut} (v : W.Place) (hs : 0 ≤ s)
      (lsh : s ≤ h) (a : W.Bundle A) (hvk : V ≤ (v.bred (h-s) A).full) :
    v.tailPart s h A (v.tailPre s h A V) = V
  bmass_split {s h : ℝ} {A : W.C.Ob} {U : W.C.Back.Cut} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h)
      (a : W.Bundle A) (hu : U ≤ (v.bred h A).full) :
    W.bmass (v.frontPart s h A U) + W.bmass (v.tailPart s h A U) = W.bmass U
  frontPart_comap {s h : ℝ} {A B : W.C.Ob} {f : W.C.Back.Arr} (v : W.Place) (hs : 0 ≤ s)
      (lsh : s ≤ h) (hf : f :ₒ A.back ⟶ B.back) (V : W.C.Back.Cut) :
    v.frontPart s h A ((v.bredArr h f).comap V) =
      (v.bredArr s f).comap (v.frontPart s h B V)
  tailPart_map {s h : ℝ} {A B : W.C.Ob} {f : W.C.Back.Arr} (v : W.Place) (hs : 0 ≤ s)
      (lsh : s ≤ h) (hf : f :ₒ A.back ⟶ B.back) (U : W.C.Back.Cut) :
    v.tailPart s h B ((v.bredArr h f).map U) =
      (v.bredArr (h-s) f).map (v.tailPart s h A U)
  tailPre_comap (v : W.Place) {s h} (hs : 0 ≤ s) (lsh : s ≤ h) {A B : W.C.Ob}
      {f} (hf : f :ₒ A.back ⟶ B.back) {V} (hv : V ≤ (v.bred (h-s) B).full) :
    v.tailPre s h A ((v.bredArr (h-s) f).comap V) =
      (v.bredArr h f).comap (v.tailPre s h B V)
  map_frontPart_le (v : W.Place) {s h} (hs : 0 ≤ s) (lsh : s ≤ h) {A B : W.C.Ob}
      {f} (hf : f :ₒ A.back ⟶ B.back)
      {U} (hu : U ≤ (v.bred h A).full) {V} (l : (v.bredArr h f).map U ≤ V) :
    (v.bredArr s f).map (v.frontPart s h A U) ≤ v.frontPart s h B V

class PrefixRules (W : Coh) : Prop where
  prefix_bound {s h : ℝ} {A : W.C.Ob} {U : W.C.Back.Cut} (v : W.Place) (hs : 0 ≤ s) (lsh : s ≤ h)
      (a : W.Bundle A) (hu : U ≤ (v.bred h A).full) :
    s * W.bmass U ≤ h * W.bmass (v.frontPart s h A U)
  map_im_paste_le {s h : ℝ} {A B : W.C.Ob} {f : W.C.Back.Arr} (v : W.Place) (hs : 0 ≤ s)
      (lsh : s ≤ h) (rf : f :ₒ v.bred h A ⟶ v.bred h B) :
    f.map (v.paste s h A).im ≤ (v.paste s h B).im

class RestrictRules (W : Coh) : Prop where
  frontPart_bar {v : W.Place} {s h : ℝ} {A : W.C.Ob} {X : W.G.Back.Cut} (e : v.Extended)
      (hs : 0 ≤ s) (lsh : s ≤ h) (x : W.BHost A X) :
    v.frontPart s h A (v.bar h A X) = v.bar s A X
  tailPart_bar {v : W.Place} {s h : ℝ} {A : W.C.Ob} {X : W.G.Back.Cut} (e : v.Extended)
      (hs : 0 ≤ s) (lsh : s ≤ h) (x : W.BHost A X) :
    v.tailPart s h A (v.bar h A X) = v.bar (h-s) A X
  frontPart_rmul {s h : ℝ} {A B : W.C.Ob} {U V : W.C.Back.Cut} (v : W.Place) (hs : 0 ≤ s)
      (lsh : s ≤ h) (hu : U ≤ (v.bred h A).full) (hv : V ≤ (v.bred h B).full) :
    v.frontPart s h (A*B) (U ⊛ V) =
      v.frontPart s h A U ⊛ v.frontPart s h B V
  tailPart_rmul_le {s h : ℝ} {A B : W.C.Ob} {U V : W.C.Back.Cut} (v : W.Place) (hs : 0 ≤ s)
      (lsh : s ≤ h) (a : W.Bundle A) (b : W.Bundle B) (hu : U ≤ (v.bred h A).full)
      (hv : V ≤ (v.bred h B).full) :
    v.tailPart s h (A*B) (U ⊛ V) ≤
      v.tailPart s h A U ⊛ v.tailPart s h B V
  tailPart_bar_rmul {v : W.Place} {s h : ℝ} {A B : W.C.Ob} {X : W.G.Back.Cut} {V : W.C.Back.Cut}
      (e : v.Extended) (hs : 0 ≤ s) (lsh : s ≤ h) (x : W.BHost A X) (b : W.Bundle B)
      (hv : V ≤ (v.bred h B).full) :
    v.tailPart s h (A*B) (v.bar h A X ⊛ V) =
      v.bar (h-s) A X ⊛ v.tailPart s h B V
  tailPart_rmul_bar {v : W.Place} {s h : ℝ} {A B : W.C.Ob} {Y : W.G.Back.Cut} {U : W.C.Back.Cut}
      (e : v.Extended) (hs : 0 ≤ s) (lsh : s ≤ h) (a : W.Bundle A) (hu : U ≤ (v.bred h A).full)
      (y : W.BHost B Y) :
    v.tailPart s h (A*B) (U ⊛ v.bar h B Y) =
      v.tailPart s h A U ⊛ v.bar (h-s) B Y

class ChargeRules (W : Coh) : Prop where
  charge_many {ι : Type} {A B X Y}
      (x : W.Regular A X) (y : W.Regular B Y) {f} (hf : f :ₒ A.back ⟶ B.back)
      (I : Finset ι) (v : ι → W.Place)
      (cop : Set.Pairwise ↑I (fun i j => (v i).Coprime (v j)))
      (r : ι → ℝ) (hr : ∀ i ∈ I, 0 ≤ r i)
      (U : ι → W.C.Back.Cut) (hu : ∀ i ∈ I, U i ≤ (v i).bar (r i) A X) :
    (∑ i ∈ I,
      (W.bmass.gap (U i) ((v i).bar (r i) A (X ⊓ (W.Harr f).comap Y)) -
        W.bmass.gap (((v i).bredArr (r i) f).map (U i)) ((v i).bar (r i) B Y))) ≤
      W.cost A X - W.cost A (X ⊓ (W.Harr f).comap Y) +
        W.cost B Y - W.cost B (Y ⊔ (W.Harr f).map X)
  charge {h : ℝ} {A B : W.C.Ob} {X Y : W.G.Back.Cut} {U : W.C.Back.Cut} {f : W.C.Back.Arr}
      (rx : W.Regular A X) (ry : W.Regular B Y) (hf : f :ₒ A.back ⟶ B.back) (v : W.Place)
      (hh : 0 ≤ h) (hub : U ≤ v.bar h A X) :
    W.bmass.gap U (v.bar h A (X ⊓ (W.Harr f).comap Y)) -
      W.bmass.gap ((v.bredArr h f).map U) (v.bar h B Y) ≤
    W.cost A X - W.cost A (X ⊓ (W.Harr f).comap Y) +
      W.cost B Y - W.cost B (Y ⊔ (W.Harr f).map X)
  charge_map {h : ℝ} {A B : W.C.Ob} {X : W.G.Back.Cut} {f : W.C.Back.Arr} (rx : W.Regular A X)
      (b : W.Bundle B) (hf : f :ₒ A.back ⟶ B.back) (v : W.Place) (hh : 0 ≤ h) :
    W.bmass.gap (v.bar h B ((W.Harr f).map X))
        ((v.bredArr h f).map (v.bar h A X)) ≤
      W.cost A X - W.cost A (X ⊓ (W.Harr f).ker) -
        W.cost B ((W.Harr f).map X)
  charge_inf {h : ℝ} {A : W.C.Ob} {X Y : W.G.Back.Cut} (rx : W.Regular A X) (rya : W.Regular A Y)
      (v : W.Place) (hh : 0 ≤ h) :
    W.bmass.gap (v.bar h A X ⊓ v.bar h A Y) (v.bar h A (X ⊓ Y)) ≤
      W.cost A X - W.cost A (X ⊓ Y) + W.cost A Y - W.cost A (X ⊔ Y)
  charge_sup {h : ℝ} {A : W.C.Ob} {X Y : W.G.Back.Cut} (rx : W.Regular A X) (rya : W.Regular A Y)
      (v : W.Place) (hh : 0 ≤ h) :
    W.bmass.gap (v.bar h A (X ⊔ Y)) (v.bar h A X ⊔ v.bar h A Y) ≤
      W.cost A X - W.cost A (X ⊓ Y) + W.cost A Y - W.cost A (X ⊔ Y)
  bar_inf {h : ℝ} {A : W.C.Ob} {X Y : W.G.Back.Cut} (fx : W.Free A X) (fya : W.Free A Y)
      (v : W.Place) (hh : 0 ≤ h) :
    v.bar h A (X ⊓ Y) = v.bar h A X ⊓ v.bar h A Y
  bar_sup {h : ℝ} {A : W.C.Ob} {X Y : W.G.Back.Cut} (fx : W.Free A X) (fya : W.Free A Y)
      (v : W.Place) (hh : 0 ≤ h) :
    v.bar h A (X ⊔ Y) = v.bar h A X ⊔ v.bar h A Y
  bar_map {h : ℝ} {A B : W.C.Ob} {X : W.G.Back.Cut} {f : W.C.Back.Arr} (fx : W.Free A X)
      (nb : W.Neutral B) (hf : f :ₒ A.back ⟶ B.back) (v : W.Place) (hh : 0 ≤ h) :
    v.bar h B ((W.Harr f).map X) = (v.bredArr h f).map (v.bar h A X)
  bar_comap {h : ℝ} {A B : W.C.Ob} {Y : W.G.Back.Cut} {f : W.C.Back.Arr} (fy : W.Free B Y)
      (na : W.Neutral A) (hf : f :ₒ A.back ⟶ B.back) (v : W.Place) (hh : 0 ≤ h) :
    v.bar h A ((W.Harr f).comap Y) = (v.bredArr h f).comap (v.bar h B Y)

class TowardRules (W : Coh) : Prop where
  bundle_toward {h : ℝ} {A : W.C.Ob} {U : W.C.Back.Cut} (v : W.Place) (hh : 0 ≤ h)
      (a : W.Bundle A) (hu : U ≤ (v.bred h A).full) :
    W.Bundle (v.toward h A U)
  below_toward {h : ℝ} {A : W.C.Ob} {U : W.C.Back.Cut} (v : W.Place) (hh : 0 ≤ h) (a : W.Bundle A)
      (hu : U ≤ (v.bred h A).full) :
    W.Below A (v.toward h A U)
  H_toward {h : ℝ} {A : W.C.Ob} {U : W.C.Back.Cut} (v : W.Place) (hh : 0 ≤ h) (a : W.Bundle A)
      (hu : U ≤ (v.bred h A).full) :
    W.H (v.toward h A U) = W.H A
  r_toward {h : ℝ} {A : W.C.Ob} {U : W.C.Back.Cut} (v : W.Place) (hh : 0 ≤ h) (a : W.Bundle A)
      (hu : U ≤ (v.bred h A).full) :
    W.r (v.toward h A U) = W.r A
  regular_toward {h : ℝ} {A : W.C.Ob} {U : W.C.Back.Cut} (v : W.Place) (hh : 0 ≤ h)
      (a : W.Bundle A) (hu : U ≤ (v.bred h A).full) (X : W.G.Back.Cut) :
    W.Regular (v.toward h A U) X ↔ W.Regular A X
  cost_toward {h : ℝ} {A : W.C.Ob} {X : W.G.Back.Cut} {U : W.C.Back.Cut} (v : W.Place)
      (hh : 0 ≤ h) (rx : W.Regular A X) (hu : U ≤ (v.bred h A).full) :
    W.cost (v.toward h A U) X = W.cost A X + W.bmass.gap (v.bar h A X) U
  toward_full {h : ℝ} {A : W.C.Ob} (v : W.Place) (hh : 0 ≤ h) (a : W.Bundle A) :
    v.toward h A (v.bred h A).full = A
  toward_mul_right {h : ℝ} {A B : W.C.Ob} {U : W.C.Back.Cut} (v : W.Place) (hh : 0 ≤ h)
      (a : W.Bundle A) (hu : U ≤ (v.bred h A).full) (b : W.Bundle B) :
    v.toward h (A*B) (U ⊛ (v.bred h B).full) = v.toward h A U * B
  toward_mul_left {h : ℝ} {A B : W.C.Ob} {V : W.C.Back.Cut} (v : W.Place) (hh : 0 ≤ h)
      (a : W.Bundle A) (b : W.Bundle B) (hv : V ≤ (v.bred h B).full) :
    v.toward h (A*B) ((v.bred h A).full ⊛ V) = A * v.toward h B V
  exists_toward_arr {h : ℝ} {A B : W.C.Ob} {U V : W.C.Back.Cut} {f : W.C.Back.Arr} (v : W.Place)
      (hh : 0 ≤ h) (a : W.Bundle A) (hu : U ≤ (v.bred h A).full) (b : W.Bundle B)
      (hv : V ≤ (v.bred h B).full) (hf : f :ₒ A.back ⟶ B.back) :
    (v.bredArr h f).map U ≤ V →
      ∃ f', (f' :ₒ (v.toward h A U).back ⟶ (v.toward h B V).back) ∧ W.Harr f' = W.Harr f

attribute [wt]
  RedRules.strict_bred RedRules.bred_mul RedRules.apart_bred BarRules.epi_bredArr_bproj
      SliceRules.src_paste SliceRules.tgt_paste SliceRules.src_tail SliceRules.tgt_tail
      SliceRules.mono_paste SliceRules.epi_tail PartRules.frontPart_le PartRules.tailPart_le
      PartRules.tailPre_le TowardRules.bundle_toward TowardRules.H_toward

end BackLocalData
open BackLocalData

namespace Place
export RedRules (
  tor_bred strict_bred bmass_bred shortExact_bredArr empty_bred bline_central bred_mul_left
      bred_mul apart_bred bredArr_mul_left bredArr_mul bredArr_swap bredArr_local rmul_full_bred
      full_bred_rmul)
export BarRules (
  epi_bredArr_bproj)
export SliceRules (
  src_paste tgt_paste src_tail tgt_tail paste_on tail_on shortExact_paste mono_paste epi_tail
      paste_nat tail_nat paste_mul_right tail_mul_right paste_mul_left tail_mul_left paste_self
      paste_comp)
export PartRules (
  frontPart_le tailPart_le tailPre_le frontPart_mono tailPart_mono tailPre_mono map_frontPart
      map_tail tailPart_le_iff tailPre_tailPart tailPart_tailPre bmass_split frontPart_comap
      tailPart_map tailPre_comap map_frontPart_le)
export PrefixRules (
  prefix_bound map_im_paste_le)
export RestrictRules (
  frontPart_rmul tailPart_rmul_le)
export TowardRules (
  bundle_toward below_toward H_toward r_toward regular_toward cost_toward toward_full
      toward_mul_right toward_mul_left exists_toward_arr)
end Place

namespace Place.Extended
export BarRules (
  bmass_bar bar_inf_le le_bar_sup gap_bar_le map_bar_of_iso comap_bar_of_iso map_bar_binc
      comap_bar_bproj)
export ProductRules (
  bmass_bar_rmul bmass_rmul_bar bar_rmul_sup sup_rmul_bar map_bar_rmul map_rmul_bar bar_mul
      bar_cross)
export RestrictRules (
  frontPart_bar tailPart_bar tailPart_bar_rmul tailPart_rmul_bar)
end Place.Extended

namespace Place.Normal
export NormalRules (
  bmass_bred bmass_bar gap_bar_le)
end Place.Normal

namespace Regular
export ChargeRules (
  charge_many charge charge_map charge_inf charge_sup)
end Regular

namespace Free
export ChargeRules (
  bar_inf bar_sup bar_map bar_comap)
end Free

/-- Local dual arithmetic laws. -/
class BackLocal : Prop where
  redRules (W : Coh) [W.Strict] : RedRules W
  barRules (W : Coh) [W.Strict] : BarRules W
  normalRules (W : Coh) [W.Strict] : NormalRules W
  productRules (W : Coh) [W.Strict] : ProductRules W
  sliceRules (W : Coh) [W.Strict] : SliceRules W
  partRules (W : Coh) [W.Strict] : PartRules W
  prefixRules (W : Coh) [W.Strict] : PrefixRules W
  restrictRules (W : Coh) [W.Strict] : RestrictRules W
  chargeRules (W : Coh) [W.Strict] : ChargeRules W
  towardRules (W : Coh) [W.Strict] : TowardRules W

attribute [instance]
  BackLocal.redRules BackLocal.barRules BackLocal.normalRules BackLocal.productRules
      BackLocal.sliceRules BackLocal.partRules BackLocal.prefixRules BackLocal.restrictRules
      BackLocal.chargeRules BackLocal.towardRules

end OAI.NumberTheory.BSD.RADCOM.Coh
