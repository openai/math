module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MapDefs

/-!
# Wall shortening and detection through a packet

The wall of label zero in the packet direction has exact preimage of
the packet. This remains true in reductions. The packets at fixed site
and depth and varying widths form a sub-system of translated determinant
type; in the presence of a marker structure, marker pencils jointly detect
membership in the packet.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PacketRF

class Shortening : Prop where
  shorten {W : Coh} [W.Zonal] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c A v t} :
    q.Core s c → (WallDom.rat s).Valid A → PacketRow s v →
    RatReal t → 0 ≤ t → ∀ B w g b,
    ((W.gv P (.slot B w)).arr (q.d ⟨v, 0, t⟩ A)).comap
        (q.cut (A + t • v.sq) B w v g b) =
      q.cut A B w v g b
  shorten_spec {W : Coh} [W.Zonal] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c A v t} {p : Nat.Primes} {d : ℝ} :
    q.Core s c → (WallDom.rat s).Valid A → PacketRow s v →
    RatReal t → 0 ≤ t → p ∈ P → 0 ≤ d → ∀ B w g b,
    ((W.place p).redArr d ((W.vertex P (.slot B w)).arr (q.d ⟨v, 0, t⟩ A))).comap
        (q.spec p d (A + t • v.sq) B w v g b) =
      q.spec p d A B w v g b
  through {W : Coh} [W.Zonal] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c v b} :
    q.Core s c → PacketRow s v → 0 ≤ b → ∀ B w g,
    ∃ (N : WallRep W.G ℤ) (f : HMat ℕ → W.G.Arr),
      N.Laws (.rat s) ∧ N.Cover (.rat s) ∧
      (∀ ⦃A⦄, (WallDom.rat s).Valid A →
        (N.X A).rk = c * B.mass * ((-(b • v.sq) + A).restr s).detP) ∧
      N.Hom (.rat s) (q.toWallRep.map (W.gv P (.slot B w))) f ∧
      (∀ ⦃A⦄, (WallDom.rat s).Valid A → (f A).im = q.cut A B w v g b)
  detect {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {T : Tower} [T.BasicLaws] {m : MarkMap T (W.R P)}
    {s c A v H x y} :
    q.Core s c → q.Marked s m → (WallDom.rat s).Valid A → PacketRow s v →
    (WallDom.rat s).Valid H → H.Step → T.Pencil H x y →
    ∀ B w g b,
    ((W.gv P (.slot B w)).arr (m H A x)).comap (q.cut (A + H) B w v g b) ⊓
      ((W.gv P (.slot B w)).arr (m H A y)).comap (q.cut (A + H) B w v g b) =
      q.cut A B w v g b
  detect_spec {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {T : Tower} [T.BasicLaws] {m : MarkMap T (W.R P)}
    {s c A v H x y} {p : Nat.Primes} {d : ℝ} :
    q.Core s c → q.Marked s m → (WallDom.rat s).Valid A → PacketRow s v →
    (WallDom.rat s).Valid H → H.Step → T.Pencil H x y →
    p ∈ P → 0 ≤ d → ∀ B w g b,
    ((W.place p).redArr d ((W.vertex P (.slot B w)).arr (m H A x))).comap
        (q.spec p d (A + H) B w v g b) ⊓
      ((W.place p).redArr d ((W.vertex P (.slot B w)).arr (m H A y))).comap
        (q.spec p d (A + H) B w v g b) =
      q.spec p d A B w v g b

alias Core.shorten := Shortening.shorten
alias Core.shorten_spec := Shortening.shorten_spec
alias Core.through := Shortening.through
alias Core.detect := Shortening.detect
alias Core.detect_spec := Shortening.detect_spec

end OAI.NumberTheory.BSD.RADCOM.PacketRF
