module

public import OAI.NumberTheory.Langlands.AG.QcqsScheme.Qcqs
public import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus

/-!
# Clearing denominators on qcqs schemes

See `ExtensionClosure` for `extensionAPI`.
-/

public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG

open Space QC

class ExtensionAPI : Prop where
  kill {k : Type} [CommRing k] {X Y : Space k} [IsScheme X] [CompactSpace X.Pt]
    {j : Y ⟶ X} {L : Line X} {M : QC X}
    (s : L.sheaf.Sec) (hj : OpenImm j) (hr : Set.range (ptMap j) = s.nonvanishing)
    {v : M.Sec} (hv : v.pull j = 0) :
    ∀ᶠ n : ℕ in atTop, v.tensor (L.powSec s n) = 0
  extend {k : Type} [CommRing k] {X Y : Space k} [QcqsScheme X]
    {j : Y ⟶ X} {L : Line X} {M : QC X}
    (s : L.sheaf.Sec) (hj : OpenImm j) (hr : Set.range (ptMap j) = s.nonvanishing)
    (u : ((pull j).obj M).Sec) :
    ∀ᶠ n : ℕ in atTop, ∃ v : (M.tensor (L.pow n).sheaf).Sec,
      v.pull j = u.tensor ((L.powSec s n).pull j)
  kill_function {k : Type} [CommRing k] {X Y : Space k} [IsScheme X] [CompactSpace X.Pt]
    {j : Y ⟶ X} {M : QC X}
    (s : (unit X).Sec) (hj : OpenImm j) (hr : Set.range (ptMap j) = s.nonvanishing)
    {v : M.Sec} (hv : v.pull j = 0) :
    ∀ᶠ n : ℕ in atTop, v.map ((s ^ n).scaleEnd M) = 0
  extend_function {k : Type} [CommRing k] {X Y : Space k} [QcqsScheme X]
    {j : Y ⟶ X} {M : QC X}
    (s : (unit X).Sec) (hj : OpenImm j) (hr : Set.range (ptMap j) = s.nonvanishing)
    (u : ((pull j).obj M).Sec) :
    ∀ᶠ n : ℕ in atTop, ∃ v : M.Sec,
      v.pull j = u.map (((s ^ n).pullUnit j).scaleEnd _)

end OAI.NumberTheory.Langlands.AG

/-! ## Nonvanishing of powers
-/

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X : Space k}

lemma Line.nonvanishing_powSec (L : Line X) (s : L.sheaf.Sec) {n : ℕ} (hn : 0 < n) :
    (L.powSec s n).nonvanishing = s.nonvanishing := by
  have h : (L.powSec s 1).nonvanishing = s.nonvanishing :=
    congrArg Sec.nonvanishing (L.powSec_one s)
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [L.powSec_add, Sec.nonvanishing_map_iso,
      Sec.nonvanishing_tensor _ _ (Line.isLine _).isBundle, ih, h, Set.inter_self]

end OAI.NumberTheory.Langlands.AG.QC
