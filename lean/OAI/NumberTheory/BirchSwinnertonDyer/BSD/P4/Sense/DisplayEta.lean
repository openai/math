module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LampAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Char
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-!
# Display via η

Display does not depend on clearance. Here we give direct formulas
for using it with the splices `S.eta`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : Wrd I} {ps : List (Cut (STw p I))} {d : STw p I}
variable {r : WZone I} {k : WKey I}

namespace Sense
open P3 Patch

section
variable (S) (x)

/-- η output coordinates on a slot. -/
abbrev η (ps : List (Cut (STw p I))) (k : I → ℕ) (hk : (S.basis x).Clears k)
    (a : x.ι) :
    Sat (S.slot x ps) (S.slot 1 ps) (S.net.cost k).val :=
  ((S.eta x).out k hk a).qslot ps

variable (ps) (k l : I → ℕ) (hk : (S.basis x).Clears k) (hl : (S.basis x).Clears l)
variable (a : x.ι)

lemma η_nil :
    S.η x [] k hk a = (S.eta x).out k hk a :=
  Sat.qslot_nil _

lemma descend_η {qs} (h : S.Restr ps qs) :
    (S.η x ps k hk a).descend (h x) (h 1) = S.η x qs k hk a :=
  Sat.descend_qslot ..

lemma relax_η (h : k ≤ l) :
    (S.η x ps k hk a).relax (S.net.cost_mono h) = S.η x ps l (hk.mono h) a := by
  rw [η, ← Sat.relax_qslot, Splice.relax_out _ h]

lemma η_refines :
    (S.η x ps k hk a).Refines (S.η x ps l hl a) (S.net.cost l) := by
  refine .ctor (le_add_of_nonneg_left (S.net.cost k).2) ?_
  have hk' : k ≤ k+l := le_self_add
  have hl' : l ≤ k+l := le_add_self
  have h := (S.relax_η x ps k (k+l) hk a hk').trans (S.relax_η x ps l (k+l) hl a hl').symm
  have hle : (S.net.cost (k+l)).val ≤ ((S.net.cost k)+(S.net.cost l)).val :=
    by rw [S.net.cost_add]
  exact (Sat.relax_relax (S.η x ps k hk a) (S.net.cost_mono hk') hle).symm.trans
    ((congrArg (Sat.relax · hle) h).trans (Sat.relax_relax ..))

lemma raysOut_refines_η :
    (S.raysOut x ps a).Refines (S.η x ps k hk a) (S.net.cost k) := by
  rw [raysOut, S.lamp_eq]
  obtain ⟨l,hl,h',e⟩ := S.etaLamp_spec x
  rw [← e]
  exact S.η_refines x ps l k hl hk a

lemma η_refines_raysOut :
    (S.η x ps k hk a).Refines (S.raysOut x ps a) (S.lamp x).d := by
  rw [raysOut, S.lamp_eq]
  obtain ⟨l,hl,h',e⟩ := S.etaLamp_spec x
  rw [← e]
  exact S.η_refines x ps k l hk hl a

end

variable {f : Sat (S.slot x ps) (S.slot y ps) d}
variable {f₀ : Sat (S.X x) (S.X y) d}
variable {M : Matrix y.ι x.ι (ZMod (p.val ^ S.n))}

lemma display_iff_η {k l} (hk : (S.basis x).Clears k) (hl : (S.basis y).Clears l) :
    S.Display f M ↔ f.ReadsMod (STw.fog p I) (S.η x ps k hk) (S.η y ps l hl) M :=
  ⟨fun h =>
    (Sat.ReadsMod.source h (S.fog_cost k)
      (le_add_of_nonneg_left (S.lamp x).d.2) (S.raysOut_refines_η x ps k hk)).target
      (S.lamp y).fog (le_add_of_nonneg_left (S.net.cost l).2) (S.η_refines_raysOut y ps l hl),
   fun h =>
    (h.source (S.lamp x).fog
      (le_add_of_nonneg_left (S.net.cost k).2) (S.η_refines_raysOut x ps k hk)).target
      (S.fog_cost l) (le_add_of_nonneg_left (S.lamp y).d.2) (S.raysOut_refines_η y ps l hl)⟩

lemma displayX_iff_η {k l} (hk : (S.basis x).Clears k) (hl : (S.basis y).Clears l) :
    S.DisplayX f₀ M ↔ f₀.ReadsMod (STw.fog p I)
      ((S.eta x).out k hk) ((S.eta y).out l hl) M := by
  rw [displayX_iff, display_iff_η hk hl, funext (S.η_nil x k hk), funext (S.η_nil y l hl)]

variable {N : Matrix y.ι x.ι ℤ}

lemma Display.eq_relax (h : S.Display f (N.map (Int.castRingHom _)))
    (hb : S.Bright ps)
    {k l} (hk : (S.basis x).Clears k) (hl : (S.basis y).Clears l)
    {e} (hd : d + (S.net.cost l).val ≤ e) (he : (S.net.cost k).val ≤ e) (j : y.ι) :
    (f.comp (S.η y ps l hl j)).relax hd = (∑ i, N j i • S.η x ps k hk i).relax he :=
  (((display_iff_η hk hl).mp h).lift N rfl (fun _ => S.sat_nsmul _)).eq_of_reg
    (hb.reg _) hd he j

lemma Display.eq (h : S.Display f (N.map (Int.castRingHom _)))
    (hb : S.Bright ps) (hd : 0 ≤ d)
    {k} (hx : (S.basis x).Clears k) (hy : (S.basis y).Clears k) (j : y.ι) :
    f.comp (S.η y ps k hy j) =
      (∑ i, N j i • S.η x ps k hx i).relax (le_add_of_nonneg_left hd) :=
  h.eq_relax hb hx hy le_rfl _ j

lemma DisplayX.eq_relax (h : S.DisplayX f₀ (N.map (Int.castRingHom _)))
    (hb : S.Bright [])
    {k l} (hk : (S.basis x).Clears k) (hl : (S.basis y).Clears l)
    {e} (hd : d + (S.net.cost l).val ≤ e) (he : (S.net.cost k).val ≤ e) (j : y.ι) :
    (f₀.comp ((S.eta y).out l hl j)).relax hd =
      (∑ i, N j i • (S.eta x).out k hk i).relax he := by
  simpa only [S.η_nil] using! (displayX_iff.mp h).eq_relax hb hk hl hd he j

lemma DisplayX.eq (h : S.DisplayX f₀ (N.map (Int.castRingHom _)))
    (hb : S.Bright []) (hd : 0 ≤ d)
    {k} (hx : (S.basis x).Clears k) (hy : (S.basis y).Clears k) (j : y.ι) :
    f₀.comp ((S.eta y).out k hy j) =
      (∑ i, N j i • (S.eta x).out k hx i).relax (le_add_of_nonneg_left hd) :=
  h.eq_relax hb hx hy le_rfl _ j

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
