module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Cableway
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RecoveryAPI.KraftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Mist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

variable [PlaceBridgeAPI]

theorem hook (p : Passage c.U (ebb A c) S) (v : A.Place) :
    ∃ w, Nonempty (PlaceBridge p (lock c v) w) :=
  PlaceBridgeAPI.paired p _ v.weight_pos tendsto_const_nhds

theorem hook_coprime {v v' : A.Place} {w w' : S.Place}
    (br : PlaceBridge p (lock c v) w) (br' : PlaceBridge p (lock c v') w')
    (h : v.Coprime v') : w.Coprime w' :=
  PlaceBridgeAPI.coprime br br' (Eventually.of_forall fun _ =>
    ((v.scales_scale _).coprime_iff (v'.scales_scale _)).mpr h)

def Shoal (A : Arith) : Prop :=
  ∃ x : ℕ → A.Place, Pairwise (fun i j => (x i).Coprime (x j))

theorem hook_shoal (p : Passage c.U (ebb A c) S) : Shoal A → Shoal S := by
  rintro ⟨x,h⟩
  choose y br using fun i => hook p (x i)
  exact ⟨y, fun i j h' => hook_coprime (br i).some (br j).some (h h')⟩

variable [Full A] [BandAPI A]

def Replete (J : Ribbon A.B) (c : Clock I) (m : ℕ) : Prop :=
  ∃ (S : Arith) (_ : Full S) (_ : Trimmed S)
    (p : Passage c.U (ebb A c) S) (F : Frame c S.B),
    Nonempty (Spring J p F) ∧ HasRecovery F m

def Striate (A : Arith) [Full A] : Prop :=
  ∃ _ : LengthComplete A.N, Separating A.N

theorem nursery [RecoveryAPI] [RealizationAPI] (j : J.Valid)
    (a : Shoal A) (s : ∀ i, Striate (ebb A c i))
    {T L : Arith} [Full T] [Trimmed T] {r : Map T L}
    (l : ALim c.U (ebb A c) r)
    {m : ℕ} (hm : 0 < m) : Replete J c m := by
  have j' (i) : (J.push (flow A c i)).Valid :=
    ⟨fun e => (gentle_current A _).neutral _ (j.neutral e), j.rank⟩
  obtain ⟨F, h, z⟩ := RealizationAPI.realize c j' l
  obtain ⟨x,hx⟩ := hook_shoal l.pass a
  obtain ⟨S,f,t,g,hg,reg,z',recov⟩ := RecoveryAPI.recover s j' x hx l h z.some m hm
  obtain ⟨jacket⟩ := (Swim.standard z'.some).float
  exact ⟨S,f,t,l.passAlong g hg reg,_, spring_exists j jacket, recov⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
