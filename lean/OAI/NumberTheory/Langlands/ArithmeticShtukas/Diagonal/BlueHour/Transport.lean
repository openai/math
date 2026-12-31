module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Sail
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
import OAI.NumberTheory.Langlands.Stored.Active

/-!
# Fair-span tests are invariant across bands
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

open Filter
open scoped Ac Topology

variable {A : Cloud} {L X Y : A.N} {t d : ℝ}

local notation "I" => tUnit A.N
local notation "ℓ" => len A.C
local notation "cf" f:max => A.W.coeff f t
local notation "act" => A.R.active

variable {X' Y' : A.N} {i : Sail A X X'} {j : Sail A Y Y'}
variable {f : A.W.Mat X Y} {f' : A.W.Mat X' Y'}
  {h : A.W.Mat (X ⊗ₒ L) (Y ⊗ₒ L)} {h' : A.W.Mat (X' ⊗ₒ L) (Y' ⊗ₒ L)}
  {s : Span A L}

abbrev aft (i : Sail A X X') (L : A.N) : Sail A (X ⊗ₒ L) (X' ⊗ₒ L) :=
  (act).wrIso i L

theorem aft_band {a : A.W.Mat L Y} (ha : A.R.stored.Supports ⊥ a) (i : Sail A X X') :
    Band (aft i L) (aft i Y) ((act).wl X a) ((act).wl X' a) :=
  (ha.commute_all i.hom).symm.eq

theorem on_left (hs : s.Fair t d) (i : Sail A X X') (k : ℕ) :
    blown (aft i L) (s.onLeft t X k) = s.onLeft t X' k :=
  (aft_band (hs.high_supports k) i).ker_coeff t

theorem filtered (hs : s.Fair t d) (bh : Band (aft i L) (aft j L) h h')
    (m : s.Filtered t h') : s.Filtered t h := by
  intro k hk
  apply blown_le (aft j L)
  rw [bh.push_coeff, on_left hs, on_left hs]
  exact m k hk

theorem Band.aft' (b : Band i j f f') (Y : A.N) :
    Band (aft i Y) (aft j Y) ((act).wr f Y) ((act).wr f' Y) := by
  rw [Band, aft, aft, Active.wrIso_hom, Active.wrIso_hom, ← Active.wr_seq, ← Active.wr_seq, b]

private theorem band_len (b : Band i j f f') (x : Sb (A.W.eval t X)) :
    (ℓ).sb ((cf f).push x) = (ℓ).sb ((cf f').push (blown i x)) := by
  rw [← b.push_coeff, blown_len]

theorem flaw (hs : s.Fair t d) (b : Band i j f f') (bh : Band (aft i L) (aft j L) h h')
    (k : ℕ) : s.flaw t f h k = s.flaw t f' h' k := by
  have a := (bh.seq (aft_band (hs.port_supports k) _)).sub
      ((aft_band (hs.port_supports k) _).seq (b.aft' (s.V k)))
  have e := band_len a (s.onLeft t X (k+1))
  rw [on_left hs] at e
  exact e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
