module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Seal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Sandwich

/-!
# Lattice interpolation limit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open IsLocalRing Filter

namespace BSD.P4.Disk.Pairs

variable {C K : Type} [Field C] [Field K] {p : ℕ} [Fact p.Prime]
    {O : ValuationSubring C} {V : ValuationSubring K}
    {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Accuracy parameter. On residue modulo Verschiebung it divides every
nonunit (for suitable index). -/
structure Accuracy (d : ℕ → W p O) : Prop where
  shift : ∀ n, phi (d (n+1)) = d n
  divides : ∀ a ∈ maximalIdeal O, ∃ n, (d n).coeff 0 ∣ a

section

variable {d : ℕ → W p O} (hd : Accuracy d) (g : C →+* K) (hg : Sharp O V g)

include hd hg in
private lemma accuracy_scalar (x : W p K)
    (h : ∀ n, x * wm g (wi O (d n)) ∈ Set.range (wi V)) :
    x ∈ Set.range (wi V) := by
  let D n := wm g (wi O (d n))
  have shift n : phi (D (n+1)) = D n := by
    unfold D wi; rw [← wm_phi, ← wm_phi, hd.shift]
  let P (x : W p K) := ∀ n, x * D n ∈ (wi V).range
  have base (x) (hx : P x) : x.coeff 0 ∈ V := by
    apply hg.tight
    intro a ha
    let a' : O := ⟨a,ValuationSubring.nonunits_subset ha⟩
    obtain ⟨n,b,hb⟩ := hd.divides a' (ValuationSubring.coe_mem_nonunits_iff.mp ha)
    have t := (mem_wi ..).mp (hx n) 0
    rw [WittVector.mul_coeff_zero] at t
    change g (incl O a') * _ ∈ V
    rw [hb,map_mul,map_mul,mul_comm _ (x.coeff 0),← mul_assoc]
    exact mul_mem t (hg.above.maps _ b.property)
  have tail (x) (hx : P x) : P (drop x) := by
    have t : WittVector.teichmuller p (x.coeff 0) ∈ (wi V).range :=
      ⟨_, WittVector.map_teichmuller p (incl V) ⟨_,base x hx⟩⟩
    intro n
    have z : WittVector.verschiebung (drop x * D n) ∈ (wi V).range := by
      rw [← shift]
      unfold phi
      rw [WittVector.verschiebung_mul_frobenius, ← eq_drop, sub_mul]
      exact sub_mem (hx _) (mul_mem t ⟨wm (cut g hg.above.maps) (d (n+1)),rfl⟩)
    refine (mem_wi ..).mpr fun k => ?_
    rw [← WittVector.verschiebung_coeff_succ]
    exact (mem_wi ..).mp z _
  have all (x) (hx : P x) (k) : x.coeff k ∈ V := by
    induction k generalizing x with
    | zero => exact base _ hx
    | succ _ ih => exact ih _ (tail _ hx)
  exact (mem_wi ..).mpr (all x h)

omit [Fintype ι] [DecidableEq ι] in
include hd hg in
private lemma accuracy_matrix (M : Matrix ι ι (W p K))
    (h : ∀ n, (wm g (wi O (d n)) • M).Descends (wi V)) :
    M.Descends (wi V) := by
  refine .of_entry fun i j => accuracy_scalar hd g hg _ fun n => ?_
  rw [mul_comm]; exact (h n).entry i j

end

/-- Solution in an extension. -/
def Solves (d : ℕ → W p O) (L : ℕ → MIso ι ι (W p C))
    (V : ValuationSubring K) (g : C →+* K) (B : MIso ι ι (W p K)) : Prop :=
  ∀ n, Sandwich (wi V) (wm g (wi O (d n))) ((L n).map (wm g)) B

namespace Solves

variable {d : ℕ → W p O} {L : ℕ → MIso ι ι (W p C)}
    {g : C →+* K} {B : MIso ι ι (W p K)}

lemma map {F : Type} [Field F] {U : ValuationSubring F}
    (h : Solves d L V g B) (x : K →+* F) (hx : ∀ z ∈ V, x z ∈ U) :
    Solves d L U (x.comp g) (B.map (wm x)) :=
  fun n => (h n).transport (wm x) fun _ => descW_map _ hx

lemma unique (hd : Accuracy d) (hg : Sharp O V g)
    {B' : MIso ι ι (W p K)} (h : Solves d L V g B) (h' : Solves d L V g B') :
    B.SameLattice (wi V) B' :=
  sameW V (accuracy_matrix hd g hg _ fun n => (h n).compare (h' n))
    (accuracy_matrix hd g hg _ fun n => (h' n).compare (h n))

lemma stable (hd : Accuracy d) (hg : Sharp O V g) (h : Solves d L V g B)
    (c : W p O) (hc : Strong c)
    (step : ∀ n, Sandwich (wi O) (wi O c) (L n) ((L (n+1)).map phi)) :
    Stable (wm (cut g hg.above.maps) c) B := by
  have s (n) : Sandwich (wi V) (wm g (wi O (d n)) * wm g (wi O c))
      ((L n).map (wm g)) (B.map phi) := by
    have a := (step n).transport (wm g) fun _ => descW_map _ hg.above.maps
    have b := (h (n+1)).map_phi
    have eq : ((L (n+1)).map phi).map (wm g) = ((L (n+1)).map (wm g)).map phi :=
      MIso.ext (wm_phi_matrix ..)
    rw [eq] at a
    have z : phi (wm g (wi O (d (n+1)))) = wm g (wi O (d n)) := by
      unfold wi
      rw [← wm_phi, ← wm_phi, hd.shift]
    rw [z] at b
    exact a.trans b
  constructor
  · exact hc.map _
  · refine accuracy_matrix hd g hg _ fun n => ?_
    have e := (h n).compare (s n)
    exact e
  · refine accuracy_matrix hd g hg _ fun n => ?_
    rw [smul_smul]
    have e := (s n).compare (h n)
    exact e

lemma to_base [CharP C p] [IsAlgClosed C] (hm : maximalIdeal O ≠ ⊥)
    (hd : Accuracy d) (hg : Sharp O V g) (h : Solves d L V g B)
    {c : W p V} (hs : Stable c B) :
    ∃ A, ∀ n, Sandwich (wi O) (wi O (d n)) (L n) A := by
  obtain ⟨A,s⟩ := descend_sharp hm g hg c B hs (by
    intro F _ _ R x y hx hy e hf
    have a := h.map x hx.maps
    have b := h.map y hy.maps
    rw [e] at b
    exact unique hd hf a b)
  exact ⟨A, fun n => Sandwich.reflect (wm g)
    (fun _ => descW_reflect _ fun z => (hg.above z).mp) ((h n).replace_right s)⟩

end Solves

/-- Interpolation limit with bounded Frobenius modification. -/
lemma complete [IsAlgClosed C] [CharP C p] (hm : maximalIdeal O ≠ ⊥)
    (d : ℕ → W p O) (hd : Accuracy d) (c : W p O) (hc : Strong c)
    (L : ℕ → MIso ι ι (W p C))
    (nest : ∀ n m, n < m → Sandwich (wi O) (wi O (d n)) (L n) (L m))
    (step : ∀ n, Sandwich (wi O) (wi O c) (L n) ((L (n+1)).map phi)) :
    ∃ B, (∀ n, Sandwich (wi O) (wi O (d n)) (L n) B) ∧
      Sandwich (wi O) (wi O c) B (B.map phi) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have h : Solves d L (upVal u O) (diag u) (packIso u L) := by
    intro n
    have e : ∀ᶠ m in u.toFilter, n < m := Ultrafilter.of_le _ (eventually_gt_atTop n)
    rw [← packIso_const]
    constructor
    · rw [pack_inv,pack_val, ← pack_mul]
      exact pack_desc _ _ _ (e.mono fun _ lt => (nest _ _ lt).upper)
    · rw [pack_inv,pack_val, ← pack_mul, ← pack_smul]
      exact pack_desc _ _ _ (e.mono fun _ lt => (nest _ _ lt).lower)
  obtain ⟨U,le,hu⟩ := Above.coarsen (show Above O _ _ from diag_mem u O)
  have hu' : Solves d L U (diag u) (packIso u L) := h.map (.id _) fun _ hz => le hz
  obtain ⟨B,hB⟩ := hu'.to_base hm hd hu (hu'.stable hd hu c hc step)
  have k := Solves.stable (V := O) (g := .id _) (B := B) hd
    ⟨fun _ => .rfl,tight_self⟩ hB c hc step
  exact ⟨B,hB,k.upper,k.lower⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
