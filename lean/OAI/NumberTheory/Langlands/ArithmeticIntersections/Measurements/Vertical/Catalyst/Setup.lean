module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Slab
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Add
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyConvex

/-!
# Wide banks and fresh vehicle preparation
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

noncomputable section

namespace Catalyst

open Oscillator Literal

abbrev Pieces := Bool × Bool

variable {p : ℕ} [Fact p.Prime] {N L L' : Type} {c : LocalScene p N} {K : Kit c.s p N L}
    {K' : Kit c.s p N L'} {t s d W : ℝ}
    {X Y : Signal p L} {r : Bool}

abbrev sum2 (D : Pieces → Signal p L) (a : Bool) :=
  D (a, false) + D (a, true)

variable (c K t s d W) in
@[expose] def Present (D : Pieces → Signal p L) : Prop :=
  ∀ j, Endpoints c K t s d W j.2 (D j)

theorem present_of_split (hx : Split c K t s d W X) (hy : Split c K t s d W Y) :
    ∃ D, X = sum2 D false ∧ Y = sum2 D true ∧ Present c K t s d W D := by
  obtain ⟨x,x',_,_,rfl⟩ := hx
  obtain ⟨y,y',_,_,rfl⟩ := hy
  refine ⟨fun j => (if j.1 then (if j.2 then y' else y) else (if j.2 then x' else x)),
    rfl, rfl, ?_⟩
  rintro ⟨_ | _, _ | _⟩ <;> assumption

variable {D : Pieces → Signal p L}

theorem Present.pull (h : Present c K t s d W D) (hk : K.Good) (g : L' → L)
    (hk' : K'.Good) (hsub : (K.pull g).Sub K') :
    Present c K' t s d W (fun j ↦ D j ∘ g) := by
  intro j
  have l {w} (hw : K.Live w (D j)) := (hw.pull g).extend hsub (hk.pull g) hk'
  have f {x b} (hb : K.Full c.frame x (D j) b) : K'.Full c.frame x (D j ∘ g) b := by
    rintro _ ⟨q,rfl⟩
    exact hsub.stock ⟨_,hb ⟨q,rfl⟩,rfl⟩
  exact ⟨l (h j).live_left,l (h j).live_left',l (h j).live_center,
    l (h j).live_right',l (h j).live_right, f (h j).left,f (h j).right, f (h j).center⟩

variable [Finite L] {P : Probe c.D.data L}

theorem Bank.extend (h : Bank c P K t d X) {H} (hs : K.Sub H) (hk : K.Good) (hh : H.Good) :
    Bank c P H t d X :=
  ⟨h.1.extend hs hk hh,h.2.extend hs hh⟩

theorem Wide.extend (h : Wide c P K t s d W X) {H} (hs : K.Sub H) (hk : K.Good) (hh : H.Good) :
    Wide c P H t s d W X :=
  ⟨h.center.extend hs hk hh,h.left.extend hs hk hh,h.right.extend hs hk hh⟩

variable [Nontrivial N]

section
variable [GateAPI]

theorem Bank.add (h : Bank c P K t d X) (h' : Bank c P K t d Y) : Bank c P K t d (X+Y) :=
  ⟨h.1.add h'.1, h.2.add h'.2 h.1 h'.1⟩

theorem Wide.add (h : Wide c P K t s d W X) (h' : Wide c P K t s d W Y) :
    Wide c P K t s d W (X+Y) :=
  ⟨h.center.add h'.center,h.left.add h'.left,h.right.add h'.right⟩

end

variable [Process] [Helpers]

private theorem make_wide (h : Bank c P K t d X) (hl : K.Live (t-s) X) (hr : K.Live (t+s) X)
    (sl : Supply c P K (0,t-2*s) X (d-2*s*W))
    (sr : Supply c P K (0,t+2*s) X (d-2*s*W)) :
    Wide c P K t s d W X := by
  have mid : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have l := h.2.vertical_interp sl mid
  have r := h.2.vertical_interp sr mid
  refine ⟨h, ⟨hl, ?_⟩, ⟨hr, ?_⟩⟩
  · ring_nf at l ⊢; exact l
  · ring_nf at r ⊢; exact r

theorem Endpoints.wide (h : Endpoints c K t s d W r X) (hk : K.Good)
    (hs : 0 < s) (hW : 0 < W) : Wide c P K t s d W X := by
  have le : d-2*s*W ≤ d+1 := by nlinarith
  exact make_wide ⟨h.live_center, Charge.of_stock hk h.center⟩ h.live_left' h.live_right'
    (Supply.lower (Charge.of_stock hk h.left) (by split <;> first | assumption | exact le_rfl))
    (Supply.lower (Charge.of_stock hk h.right) (by split <;> first | assumption | exact le_rfl))

theorem Present.wide [GateAPI] (h : Present c K t s d W D) (hk : K.Good)
    (hs : 0 < s) (hW : 0 < W) (a : Bool) : Wide c P K t s d W (sum2 D a) :=
  ((h _).wide hk hs hW).add ((h _).wide hk hs hW)

private def Covers (t s d W : ℝ) (R : Port) :=
  R.cut = t ∧ R.bRow = d+1 ∧ R.bPower = d-2*s*W ∧
    ((R.row = t-2*s ∧ R.power = t+2*s) ∨
      (R.row = t+2*s ∧ R.power = t-2*s))

omit [Nontrivial N] [Process] [Helpers] in
private theorem mount (h : Endpoints c K t s d W r X) (hk : K.Good)
    (hs : 0 < s) : ∃ R, Covers t s d W R ∧ Pad.Mounted c K R d X := by
  have e : t ∈ Set.Ioo (min (t-2*s) (t+2*s)) (max (t-2*s) (t+2*s)) :=
    ⟨min_lt_of_left_lt (by linarith),lt_max_of_lt_right (by linarith)⟩
  cases r
  · obtain ⟨_,_,g⟩ := h.live_center.exists_ready hk e (d+1) (d-2*s*W)
    exact ⟨_, by exact ⟨rfl,rfl,rfl, .inl ⟨rfl,rfl⟩⟩,
      g, h.live_left, h.live_right, h.left, h.right, h.center⟩
  · rw [min_comm,max_comm] at e
    obtain ⟨_,_,g⟩ := h.live_center.exists_ready hk e (d+1) (d-2*s*W)
    exact ⟨_, by exact ⟨rfl,rfl,rfl, .inr ⟨rfl,rfl⟩⟩,
      g, h.live_right, h.live_left, h.right, h.left, h.center⟩

omit [Process] [Helpers] in
private theorem Covers.sides (hs : 0 < s) {R} (f : Covers t s d W R) :
    R.Active (t-s) ∧ R.Active (t+s) := by
  have l : R.lo = t-2*s ∧ R.hi = t+2*s := by
    have e : t-2*s ≤ t+2*s := by linarith
    rcases f.2.2.2 with h | h <;> rw [Port.lo, Port.hi, h.1, h.2]
    · exact ⟨min_eq_left e,max_eq_right e⟩
    · exact ⟨min_eq_right e,max_eq_left e⟩
  rw [Port.Active,Port.Active,l.1,l.2]
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩

variable [GateAPI]

private theorem wide_coord {A : Pad Pieces} (j : Pieces) (ha : A.Good)
    (f : Covers A.time s d W (A.port j)) (hc : A.center j = d)
    (hs : 0 < s) (hw : 0 < W) :
    Wide c P (A.kit c L) A.time s d W (A.coords j) := by
  have g := ha.kit c (L := L)
  have mem : A.name j ∈ (A.kit c L).osc.dom := A.name_mem j
  have sl := (GateAPI.law c P _).supply_row g mem
  have sr := (GateAPI.law c P _).supply_power g mem
  rw [Pad.kit_osc, Pad.osc_port] at sl sr
  rw [f.2.1] at sl
  have sl' := sl.lower (show d-2*s*W ≤ d+1 by nlinarith)
  have p : (A.osc p L).power (A.name j) = A.coords j := by
    funext l; simp [Osc.power, Pad.coords]
  rw [f.2.2.1, p] at sr
  have a : Supply c P (A.kit c L) (0,A.time) (A.coords j) d := by
    rw [← hc]; exact Charge.of_stock g (A.kit_full c j)
  obtain ⟨l,r⟩ := f.sides hs
  refine make_wide ⟨ha.live c j (ha.active j), a⟩ (ha.live c j l) (ha.live c j r) ?_ ?_
    <;> rcases f.2.2.2 with h | h <;>
        rw [h.1] at sl' <;> rw [h.2] at sr
  · exact sl'
  · exact sr
  · exact sr
  · exact sl'

variable (c K D t s d W) in
structure Station (A : Pad Pieces) : Prop where
  time : A.time = t
  fresh : A.Fresh K
  vehicle : Pad.Vehicle c K A D
  wide_old {P : Probe c.D.data L} (a : Bool) : Wide c P K t s d W (sum2 D a)
  wide_pad {M : Type} [Finite M] {P : Probe c.D.data M} (a : Bool) :
    Wide c P (A.kit c M) t s d W (sum2 A.coords a)

theorem Present.station (h : Present c K t s d W D) (hk : K.Good)
    (hs : 0 < s) (hw : 0 < W) :
    ∃ A, Station c K t s d W D A := by
  choose R f m using fun j ↦ mount (h j) hk hs
  obtain ⟨n,fresh⟩ := Pad.exists_names Pieces K.osc.dom
  let A : Pad Pieces := ⟨n,R,t,fun _ ↦ d⟩
  have g j := (m j).ready.port
  have hp : A.Good := by
    constructor
    · exact g
    · intro j; change (R j).Active t; exact (f j).1 ▸ (g j).active
    · intro j; change (R j).bPower < (R j).bRow
      rw [(f j).2.1,(f j).2.2.1]; nlinarith
    · intro j; change d < (R j).bRow
      rw [(f j).2.1]; linarith
  refine ⟨A, rfl, Pad.fresh_iff.mpr fresh, ⟨hp, fun j ↦ (f j).1,m⟩,
    h.wide hk hs hw, ?_⟩
  intro M _ P a
  exact (wide_coord _ hp (f _) rfl hs hw).add (wide_coord _ hp (f _) rfl hs hw)

end Catalyst

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
