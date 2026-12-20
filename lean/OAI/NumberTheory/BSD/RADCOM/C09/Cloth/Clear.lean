module

public import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Net
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Link
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.StarTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Weaver
open Sheet Ob Arr Cut Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}


namespace Cloth
variable (c : L.Cloth ι)

variable {a : ℕ} {S : Sky G a} {R : Rotor W G}

theorem normal (h : L.Normal R) (i) : (c.slot i).Normal R := h.normal ..

theorem reg_slot (h : L.Link R S) (i) {P} (hp : S.regular P) :
    W.Reg (c.slot i).obj ((c.slot i).ker P) :=
  h.reg _ _ hp

theorem clear_shade [L.Shaded] (i P) :
    W.Clear (c.slot i).obj ((c.shade i).ker P) :=
  Shaded.clear_shade ..

theorem reg_needle (h : L.Link R S) (b : Bool) (i) {P} (hp : b = false → S.regular P) :
    W.Reg (c.slot i).obj (c.needle b i P) := by
  cases b
  · exact c.reg_slot h i (hp rfl)
  have := h.shaded
  exact (c.clear_shade i P).reg

section
variable [L.Ready]

theorem r_slot (i) : W.r (c.slot i).obj = max (c.width i) 0 := by
  rw [(c.basic i).rank, c.slot_width, c.slot_ρ, one_mul]

theorem len_needle (b : Bool) [L.Mode b] (i P) :
    len (c.needle b i P) = max (c.width i - P.mass) 0 := by
  rw [show len (c.needle b i P) = 1 * max (max (c.width i) 0 - P.mass) 0
    from (c.basic_needle b i).len_ker P, one_mul, ← max_sub_sub_right,
    max_assoc, max_eq_right (sub_nonpos.mpr P.mass_nonneg)]

theorem len_slot_ker (i P) :
    len ((c.slot i).ker P) = max (c.width i - P.mass) 0 := c.len_needle false i P

theorem neutral_slot (i) : W.Neutral (c.slot i).obj := (c.basic i).neutral

theorem clear_diag (i j P) :
    W.Clear ((c.slot i).obj * (c.slot j).obj) ((c.slot i).diag (c.slot j) P) :=
  Ready.clear_diag ..

theorem r_obj [Finite ι] : W.r c.obj = ∏ i ∈ indices ι, max (c.width i) 0 := by
  rw [obj, batch, Finset.map_ten' _ W.r_one W.r_mul, Finset.ten_eq_prod]
  simp_rw [c.r_slot]

theorem r_obj_univ [Fintype ι] : W.r c.obj = ∏ i, max (c.width i) 0 := by
  rw [c.r_obj, indices_univ]

end

variable [Finite ι]

theorem len_full : len c.full = W.r c.obj := rfl

theorem reg_batch {u} (h : ∀ i, W.Reg (c.slot i).obj (u i)) :
    W.Reg c.obj (batch u) :=
  Coh.reg_ten fun i _ => h i

theorem reg_kernels_of {F} (h : ∀ i, W.Reg (c.slot i).obj ((c.slot i).ker (F i))) :
    W.Reg c.obj (c.kernels F) :=
  c.reg_batch h

theorem reg_kernels (h : L.Link R S) {F} (hF : ∀ i, S.regular (F i)) :
    W.Reg c.obj (c.kernels F) :=
  c.reg_batch fun i => c.reg_slot h i (hF i)

theorem reg_kAll (h : L.Link R S) (b : Bool) {F} (hF : b = false → ∀ i, S.regular (F i)) :
    W.Reg c.obj (c.kAll b F) :=
  c.reg_batch fun i => c.reg_needle h b i (fun e => hF e i)

variable [W.Metric] [W.TensorCompat]

theorem clear_batch {u} (h : ∀ i, W.Clear (c.slot i).obj (u i)) :
    W.Clear c.obj (batch u) :=
  Coh.clear_ten fun i _ => h i

theorem clear_shades [L.Shaded] (F) : W.Clear c.obj (c.shades F) :=
  c.clear_batch fun i => c.clear_shade i (F i)

section
variable [L.Ready]

theorem neutral : W.Neutral c.obj := Coh.neutral_ten fun i _ => c.neutral_slot i

theorem bundle : W.Bundle c.obj := c.neutral.bundle

theorem clear_full : W.Clear c.obj c.full := c.neutral.clear_full

theorem reg_cyl {i U} (h : W.Reg (c.slot i).obj U) : W.Reg c.obj (c.cyl i U) := by
  rw [c.obj_peel (removesSubtype i)]
  exact h.mul (c.erase i).clear_full.reg

theorem clear_cyl {i U} (h : W.Clear (c.slot i).obj U) : W.Clear c.obj (c.cyl i U) := by
  rw [c.obj_peel (removesSubtype i)]
  exact h.mul (c.erase i).clear_full

theorem clear_kAt [L.Shaded] (i P) : W.Clear c.obj (c.kAt true i P) :=
  c.clear_cyl (c.clear_shade i P)

theorem clear_edge {i j} (h : i ≠ j) (P) : W.Clear c.obj (c.edge i j P) := by
  rw [c.obj_peel_pair h]
  exact (c.clear_diag i j P).mul (c.erase₂ i j).clear_full

theorem clear_sec (E) : W.Clear c.obj (c.sec E) :=
  c.clear_full.meets fun ij => c.clear_edge ij.2 _

theorem reg_sec (E) : W.Reg c.obj (c.sec E) := (c.clear_sec E).reg

theorem clear_incident_of {T : Kernel W G} (P)
    (hT : W.Neutral T.obj)
    (h : ∀ i, W.Clear (T.obj * (c.slot i).obj) (T.diag (c.slot i) (P i))) :
    W.Clear (T.obj * c.obj) (c.incident T P) := by
  rw [incident_meets]
  refine (hT.clear_full.mul c.clear_full).meets fun i => ?_
  rw [c.obj_peel (removesSubtype i), ← mul_assoc]
  exact (h i).mul (c.erase i).clear_full

theorem clear_incident (r w P) :
    W.Clear ((L.tape r w).obj * c.obj) (c.incident (L.tape r w) P) :=
  c.clear_incident_of P (Ready.basic r w).neutral fun _ => Ready.clear_diag ..

variable {M : W.G.Cut}

theorem neutral_net_side (M i) : W.Neutral ((c.net M).side i) :=
  (c.erase i).neutral

theorem basic_net (hm : W.Reg c.obj M) : (c.net M).Basic where
  mask := hm
  tape i := c.basic i
  side i := (c.erase i).bundle
  arrow i := by
    change W.Integral c.obj ((c.slot i).obj * (c.erase i).obj) c.baseOb.id
    have e : c.obj = (c.slot i).obj * (c.erase i).obj :=
      c.obj_peel (removesSubtype i)
    rw [← e]
    exact W.integral_id c.bundle

theorem clear_net (hm : W.Clear c.obj M) : (c.net M).Clear where
  mask := hm
  side i := c.neutral_net_side M i

theorem input_net (h : L.Normal R) (hm : W.Reg c.obj M) : (c.net M).Input R where
  toBasic := c.basic_net hm
  input i := (c.normal h i).toInput

end

theorem reg_kAt (h : L.Link R S) (b : Bool) (i) {P} (hp : b = false → S.regular P) :
    W.Reg c.obj (c.kAt b i P) := by
  have := h.ready
  exact c.reg_cyl (c.reg_needle h b i hp)

end Cloth
end Weaver
end OAI.NumberTheory.BSD.RADCOM.C09
