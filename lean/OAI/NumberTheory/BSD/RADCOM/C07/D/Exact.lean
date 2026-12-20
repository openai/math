module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Motion
public import OAI.NumberTheory.BSD.RADCOM.C07.D.LocalCarrier

/-!
# Decoded permanent cells; exact specialization
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig
open Sheet Arr

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)
variable {j : ℕ} {A A' : HMat ℕ} {B B' : Box} {u v : ℝ}

variable {r}

lemma Built.decoded [Decoder] (hb : r.Built) (ha : A.DP (r.y j)) (B u) :
    (r.cell j A B u).Decoded :=
  Decoder.decoded (hb.good ha ..)

lemma Built.decoded_extra [Decoder] (hb : r.Built) {t} (ht : r.Extra A t) (B u) :
    (r.extra A B u t).Decoded :=
  Decoder.decoded (hb.good_extra ht ..)

lemma Built.exact (hb : r.Built) (ha : A.DP (r.y j)) {p d} (hp : p ∈ P) (hd : 0 ≤ d)
    (B u) :
    Carrier.Exact (r.cell j A B u) (r.arena j A B u).slot p d where
  nonneg := hd
  good := hb.good ha ..
  bundle := (r.rf_full ..).bundle_S ..
  host := rfl
  expr := r.furnished.spec (hb.cell ha ..) hp hd

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
