module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Ops

public section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet

/-- Transport laws for packet systems. -/
class Transport : Prop where
  -- Isomorphic systems
  basic_iso {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q q' : PacketRF W P E} {s c f} :
    q.Basic s c → q'.Typed s → q.Iso s q' f →
    q'.Basic s c
  price_iso {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q q' : PacketRF W P E} {s c f} :
    q.Basic s c → q'.Typed s → q.Iso s q' f → ∀ {r : PRTest E}, r.Valid s →
    q'.price s r = q.price s r
  mark_iso {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q q' : PacketRF W P E} {T : Tower} [T.BasicLaws] {m m' : MarkMap T (W.R P)}
    {s G D f} :
    q.MarkedOn s G D m → (WallDom.rat s).MarkClosed G →
    q.Typed s → q'.Typed s → q.Iso s q' f → q'.MarkTyped (.rat s) G m' →
    m.Intertwine (.rat s) G m' f →
    q'.MarkedOn s G D m'
  -- Direct sums
  basic_plus {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q q' : PacketRF W P E} {s c c'} :
    q.Basic s c → q'.Basic s c' →
    (q.plus q').Basic s (c + c')
  price_plus {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q q' : PacketRF W P E} {s c c'} :
    q.Basic s c → q'.Basic s c' → ∀ {r : PRTest E}, r.Valid s →
    (q.plus q').price s r = q.price s r + q'.price s r
  mark_plus {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q q' : PacketRF W P E} {T : Tower} [T.BasicLaws] {m m' : MarkMap T (W.R P)}
    {s G D c c'} :
    q.MarkedOn s G D m → q'.MarkedOn s G D m' → (WallDom.rat s).MarkClosed G →
    q.Basic s c → q'.Basic s c' →
    (q.plus q').MarkedOn s G D (m.plus m')
  -- Neutral factor
  basic_right {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c} :
    q.Basic s c → ∀ Y : W.N.Ob,
    (q.right Y).Basic s (c * Y.rk)
  price_right {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c} :
    q.Basic s c → ∀ (Y : W.N.Ob) {r : PRTest E}, r.Valid s →
    (q.right Y).price s r = q.price s r * Y.rk
  mark_right {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {T : Tower} [T.BasicLaws] {m : MarkMap T (W.R P)}
    {s G D} :
    q.MarkedOn s G D m → (WallDom.rat s).MarkClosed G → q.Typed s →
    ∀ Y : W.N.Ob, (q.right Y).MarkedOn s G D (m.right Y)
  iso_right {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q q' : PacketRF W P E} {s f} :
    q.Iso s q' f → q.Typed s → q'.Typed s → ∀ Y : W.N.Ob,
    (q.right Y).Iso s (q'.right Y) (fun A => f A ⋆[W.ract P] Y.id)
  -- Axis relabeling
  basic_preRen {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s t : Finset ℕ} {c} {f : ℕ → ℕ} :
    q.Basic t c → Set.BijOn f s t →
    (q.preRen f).Basic s c
  full_preRen {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s t : Finset ℕ} {c K} {f : ℕ → ℕ} :
    q.Full t c K → Set.BijOn f s t →
    (q.preRen f).Full s c K
  -- Padding/freezing
  basic_pad {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s t : Finset ℕ} {c} {B : HMat ℕ} :
    q.Basic t c → s ⊆ t → (WallDom.rat (t \ s)).Valid B → B.PosDefOn (t \ s) → B.Diagonal →
    (q.shift B).Basic s (c * (B.restr (t \ s)).detP)
  full_pad {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s t : Finset ℕ} {c K} {B : HMat ℕ} :
    q.Full t c K → s ⊆ t → (WallDom.rat (t \ s)).Valid B → B.PosDefOn (t \ s) → B.Diagonal →
    (q.shift B).Full s (c * (B.restr (t \ s)).detP) K
  marked_pad {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {T : Tower} {m : MarkMap T (W.R P)} {s t} {B : HMat ℕ} :
    q.Marked t m → s ⊆ t → (WallDom.rat (t \ s)).Valid B →
    (q.shift B).Marked s (m.shift B)
  -- Strong extension
  basic_map_iff [RFTransport] {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {U : Coh} [U.Coords] [U.RRegular P] (F : W.Strong U) [F.Coords]
    {q : PacketRF W P E} {s c} :
    q.Typed s →
    ((q.map F).Basic s c ↔ q.Basic s c)
  price_map [RFTransport] {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {U : Coh} [U.Coords] [U.RRegular P] (F : W.Strong U) [F.Coords]
    {q : PacketRF W P E} {s c} :
    q.Basic s c → ∀ {r : PRTest E}, r.Valid s →
    (q.map F).price s r = q.price s r
  mark_map_iff [RFTransport] {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {U : Coh} [U.Coords] [U.RRegular P] (F : W.Strong U) [F.Coords]
    {q : PacketRF W P E} {T : Tower} [T.BasicLaws] {m : MarkMap T (W.R P)}
    {s G D} :
    (WallDom.rat s).MarkClosed G → q.Typed s → q.MarkTyped (.rat s) G m →
    ((q.map F).MarkedOn s G D (m.map (F.rf P)) ↔ q.MarkedOn s G D m)
  iso_map_iff [RFTransport] {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {U : Coh} [U.Coords] [U.RRegular P] (F : W.Strong U) [F.Coords]
    {q q' : PacketRF W P E} {s} {f : HMat ℕ → (W.R P).Arr} :
    q.Typed s → q'.Typed s →
    (∀ ⦃A⦄, (WallDom.rat s).Valid A → f A :ₒ q.X A ⟶ q'.X A) →
    ((q.map F).Iso s (q'.map F) (fun A => (F.rf P).arr (f A)) ↔ q.Iso s q' f)

alias Basic.iso := Transport.basic_iso
alias Basic.price_iso := Transport.price_iso
alias MarkedOn.iso := Transport.mark_iso
alias Basic.plus := Transport.basic_plus
alias Basic.price_plus := Transport.price_plus
alias MarkedOn.plus := Transport.mark_plus
alias Basic.right := Transport.basic_right
alias Basic.price_right := Transport.price_right
alias MarkedOn.right := Transport.mark_right
alias Iso.right := Transport.iso_right
alias Basic.preRen := Transport.basic_preRen
alias Full.preRen := Transport.full_preRen
alias Basic.pad := Transport.basic_pad
alias Full.pad := Transport.full_pad
alias Marked.pad := Transport.marked_pad
alias Basic.price_map := Transport.price_map

end OAI.NumberTheory.BSD.RADCOM.PacketRF
