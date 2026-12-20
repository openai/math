module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Noon
public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Climb

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Stage
open Sheet OAI.NumberTheory.ShaFiniteness Mix Translation Terrain
open Finset (univ)

variable {T : Tower} {W : Coh} {a d : ℕ} {p : Param} {E : Curve}

/-- Horizontal axis index. -/
def spike (k : Fin d → Post a) (i : Fin d) : ℕ := (k i).z

theorem mark_eq (k : Fin d → Post a) :
    (frames k).mark = univ.image (spike k) := frames_mark _

theorem spike_inj {k : Fin d → Post a} (hk : Spread k) :
    Function.Injective (spike k) := hk.z_injective

/-- Horizontal rectangle family. -/
def backdrop (M : Mix T W a) (k : Fin d → Post a)
    (b : Frame a) (q : HMat ℕ) : Duo.Hz W d T.E.dyadic where
  E := M.obj b q
  rect g y := fmeet (W.H (M.obj b q)).full univ fun i =>
    M.bpacket b q (spike k i) (g i) (y i)

theorem represents_backdrop [W.Metric] (M : Mix T W a) (k : Fin d → Post a)
    (b : Frame a) (q : HMat ℕ) :
    Duo.Represents W (backdrop M k b q).E (backdrop M k b q).rect
      (fun i => M.hpacket b q (spike k i)) :=
  ⟨fun _ _ _ => M.packet_le .., fun _ _ => rfl⟩

/-- Actual frame at width A. -/
def actual (M : Mix T W a) (p : Param) (k : Fin p.d → Post a) (t : Fin p.d → ℚ) :
    Hz W p T.E.dyadic := backdrop M k (frames k) (rays k t p.A0)

/-- Parameters to translation. -/
def off (k : Fin p.d → Post a) (r : Labels E p) : ℕ → E.dyadic :=
  Function.extend (spike k) (E.stageSites p r) (fun _ => 0)

theorem off_spike {k : Fin p.d → Post a} (hk : Spread k) (r : Labels E p) (i) :
    off k r (spike k i) = E.stageSites p r i :=
  (spike_inj hk).extend_apply ..

def primal {R : Type} (L : Lodge W R) (r : R) : W.G.Cut :=
  (W.η.ob (L.pkt * L.sep)).orth (L.K r)

structure Secure [W.Here] (M : Mix T W a) (p : Param) (k : Fin p.d → Post a)
    (t : Fin p.d → ℚ) (pr : Nat.Primes) (L : Lodge W (Labels T.E p)) : Prop where
  lodge : L.Good (W.place pr)
  site : Site L (actual M p k t) (T.E.stageSites p)
  budget : Budget M (frames k).mark p.A0 (L.pkt * L.sep) univ
    (off k) (primal L) (gate p) 3

class Shelf : Prop where
  secure {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords]
    {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer]
    (sat : W.IsoSat W.place)
    (p : Param) (k : Fin p.d → Post a) (hk : Spread k) (t : Fin p.d → ℚ)
    (pr : Nat.Primes) (hp : T.E.Good pr)
    (L : Lodge W (Labels T.E p)) (hz : L.Z = M.stageZ p k t) (hn : Noon T.E p L) :
    Secure M p k t pr L

end OAI.NumberTheory.BSD.RADCOM.C14.Stage
