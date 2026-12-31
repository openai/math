module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc.Extend

/-!
Transport under labels, variable permutations and translation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open MvPolynomial

namespace Osc

variable {p : ℕ} [Fact p.Prime] {L : Type} {M : Osc p L} {R : ℝ → L → L → Prop}
variable {o a : Var} {l : L} {t : ℝ} {b : Bool} {P : Poly p Var}

variable {Z : L → Poly p Var} {r : L → L → Prop}

section Pull
variable {L' : Type} (f : L' → L) {l' : L'}

@[simp] lemma pull_active : (M.pull f).active = M.active := rfl

@[simp] lemma pull_prior : (M.pull f).prior = M.prior := rfl

@[simp] lemma pull_base : (M.pull f).base = M.base := rfl

@[simp] lemma pull_row : (M.pull f).row o = M.row o ∘ f := rfl

@[simp] lemma pull_power : (M.pull f).power o = M.power o ∘ f := rfl

@[simp] lemma pull_coord : (M.pull f).coord t b o = M.coord t b o ∘ f := rfl

@[simp] lemma pull_fromSide :
    (M.pull f).fromSide t b l' = M.fromSide t b (f l') := rfl

@[simp] lemma pull_chartSide :
    (M.pull f).chartSide t b l' = M.chartSide t b (f l') := rfl

@[simp] lemma pull_fromChart :
    (M.pull f).fromChart t l' = M.fromChart t (f l') := rfl

@[simp] lemma pull_chart :
    (M.pull f).chart t l' = M.chart t (f l') := rfl

@[simp] lemma pull_here :
    (M.pull f).Here t l' P ↔ M.Here t (f l') P := Iff.rfl

lemma Live.pull (h : M.Live t r Z) :
    (M.pull f).Live t (fun i j ↦ r (f i) (f j)) (Z ∘ f) :=
  ⟨fun _ ↦ h.here _, fun hr ↦ h.control hr⟩

lemma Valid.pull (h : M.Valid) : (M.pull f).Valid :=
  ⟨h.good, fun o l ↦ h.prior o (f l), fun o l ↦ h.gauss o (f l), fun o l ↦ h.here o (f l)⟩

lemma Good.pull (h : M.Good R) :
    (M.pull f).Good (fun t i j ↦ R t (f i) (f j)) :=
  ⟨h.toValid.pull f, fun o _ _ hr ↦ h.control o hr⟩

lemma Ready.pull {r : Port} (h : M.Ready R r Z) :
    (M.pull f).Ready (fun t i j ↦ R t (f i) (f j)) r (Z ∘ f) :=
  ⟨h.port, fun l ↦ h.prior (f l), fun l ↦ h.gauss (f l), h.live.pull f⟩

end Pull

section Shift
variable (u : ℝ)

@[simp] lemma shift_active : (M.shift u).active (t+u) = M.active t := by
  ext o
  simp only [active, Set.mem_ofPred_eq, shift_dom]
  by_cases h : o ∈ M.dom
  · rw [shift_port _ h, Port.shift_active]
  · simp [h]

@[simp] lemma shift_level : ((M.shift u).port o).level = (M.port o).level := by
  by_cases h : o ∈ M.dom
  · rw [shift_port _ h,Port.shift_level]
  · rw [port_outside (M := M.shift u) h,port_outside h]

@[simp] lemma shift_prior : (M.shift u).prior = M.prior := by
  funext o
  simp [prior]

@[simp] lemma shift_base : (M.shift u).base = M.base := by
  funext o
  unfold base
  by_cases h : o ∈ M.dom
  · rw [shift_port _ h,Port.shift_base]
  · rw [port_outside (M := M.shift u) h,port_outside h]

@[simp] lemma shift_row : (M.shift u).row = M.row := rfl

@[simp] lemma shift_power : (M.shift u).power = M.power := rfl

@[simp] lemma shift_coord :
    (M.shift u).coord (t+u) b = M.coord t b := by
  funext o l
  by_cases h : o ∈ M.dom
  · simp [coord,shift_port _ h]
  · rw [coord_outside (M := M.shift u) h, coord_outside h]

@[simp] lemma shift_fromSide : (M.shift u).fromSide (t+u) b l = M.fromSide t b l := by
  simp [fromSide]

@[simp] lemma shift_chartSide : (M.shift u).chartSide (t+u) b l = M.chartSide t b l := by
  classical
  exact congrArg (fun f : PolyEnd p Var ↦
    if h : Function.Bijective f then (AlgEquiv.ofBijective f h).symm.toAlgHom
    else .id _ _) (shift_fromSide u)

@[simp] lemma shift_fromChart : (M.shift u).fromChart (t+u) l = M.fromChart t l :=
  shift_fromSide u

@[simp] lemma shift_chart : (M.shift u).chart (t+u) l = M.chart t l :=
  shift_chartSide u

@[simp] lemma shift_here : (M.shift u).Here (t+u) l P ↔ M.Here t l P := by simp [Here]

lemma Live.shift (h : M.Live t r Z) : (M.shift u).Live (t+u) r Z where
  here _ := (shift_here u).mpr (h.here _)
  control hr := by simpa using h.control hr

lemma Ready.shift {r : Port} (h : M.Ready R r Z) :
    (M.shift u).Ready (fun t ↦ R (t-u)) (r.shift u) Z where
  port := h.port.shift _
  prior _ := by simpa using h.prior _
  gauss _ := by simpa using h.gauss _
  live := by simpa using h.live.shift u

lemma Valid.shift (h : M.Valid) : (M.shift u).Valid where
  good _ ho := by
    rw [shift_port (M := M) _ ho]
    exact (h.good _ ho).shift _
  prior o l := by simpa using h.prior o l
  gauss o l := by simpa using h.gauss o l
  here o l := by
    by_cases ho : o ∈ M.dom
    · simpa [shift_port _ ho] using h.here o l
    · rw [delta_outside (M := M.shift u) ho]
      exact here_zero

lemma Good.shift (h : M.Good R) : (M.shift u).Good (fun t ↦ R (t-u)) where
  toValid := h.toValid.shift _
  control o := by
    by_cases ho : o ∈ M.dom
    · simpa [shift_port _ ho] using @h.control o
    · simp [delta_outside ho]

end Shift

section Rename
variable (e : Equiv.Perm Var)

local notation "ren" => MvPolynomial.rename

@[simp] lemma mem_rename_active :
    o ∈ (M.rename e).active t ↔ e.symm o ∈ M.active t := by simp [active]

@[simp] lemma mem_rename_prior :
    a ∈ (M.rename e).prior o ↔ e.symm a ∈ M.prior (e.symm o) := by simp [prior]

@[simp] lemma rename_base : (M.rename e).base o = M.base (e.symm o) := rfl

@[simp] lemma rename_row :
    (M.rename e).row o = (fun l ↦ ren e (M.row (e.symm o) l)) := by
  funext; simp [row]

@[simp] lemma rename_power :
    (M.rename e).power o = (fun l ↦ ren e (M.power (e.symm o) l)) := by
  funext; simp [power]

@[simp] lemma rename_coord :
    (M.rename e).coord t b o = (fun l ↦ ren e (M.coord t b (e.symm o) l)) := by
  funext l
  simp only [coord,rename_port,rename_power,rename_row]
  split <;> rfl

lemma rename_fromSide :
    (M.rename e).fromSide t b l (ren e P) = ren e (M.fromSide t b l P) := by
  have he : ((M.rename e).fromSide t b l).comp (ren e) =
      (ren e).comp (M.fromSide t b l) := by
    apply MvPolynomial.algHom_ext
    simp
  exact DFunLike.congr_fun he P

lemma rename_fromChart :
    (M.rename e).fromChart t l (ren e P) = ren e (M.fromChart t l P) :=
  rename_fromSide e

lemma Lower.rename (h : M.Lower) : (M.rename e).Lower := by
  intro o l
  simp only [rename_delta]
  exact (h _ _).rename fun _ hx ↦ by simpa using hx

lemma Lower.rename_chartSide (h : M.Lower) :
    (M.rename e).chartSide t b l (ren e P) = ren e (M.chartSide t b l P) := by
  apply ((h.rename e).triangular (t := t) (b := b) (l := l)).injective
  rw [(h.rename e).from_chartSide,rename_fromSide,h.from_chartSide]

lemma Lower.rename_chart (h : M.Lower) :
    (M.rename e).chart t l (ren e P) = ren e (M.chart t l P) :=
  h.rename_chartSide e

lemma rename_gauss {c : ℝ} (h : Gauss M.base P c) :
    Gauss (M.rename e).base (ren e P) c :=
  h.rename fun _ ↦ by simp

lemma Here.rename (h : M.Here t l P) (hm : M.Valid) :
    (M.rename e).Here t l (ren e P) := by
  rw [Here, hm.lower.rename_chart]
  exact Uses.rename h fun _ hx ↦ by simpa using hx

lemma Live.rename (h : M.Live t r Z) (hm : M.Valid) :
    (M.rename e).Live t r (fun l ↦ ren e (Z l)) where
  here l := (h.here l).rename e hm
  control hr := by rw [hm.lower.rename_chart,hm.lower.rename_chart,h.control hr]

lemma Valid.rename (h : M.Valid) : (M.rename e).Valid where
  good _ ho := h.good _ ((mem_rename_dom e).mp ho)
  prior := h.lower.rename e
  gauss _ _ := rename_gauss e (h.gauss _ _)
  here _ _ := (h.here _ _).rename e h

lemma Good.rename (h : M.Good R) : (M.rename e).Good R where
  toValid := h.toValid.rename e
  control o := ((h.delta_live (e.symm o)).rename e h.toValid).control

lemma Ready.rename {r : Port} (h : M.Ready R r Z) (hm : M.Valid) :
    (M.rename e).Ready R r (fun l ↦ ren e (Z l)) where
  port := h.port
  prior l := (h.prior l).rename fun _ hx ↦ by simpa using hx
  gauss l := rename_gauss e (h.gauss l)
  live := h.live.rename e hm

lemma Lower.rename_congr (h : M.Lower) {e e' : Equiv.Perm Var}
    (he : Set.EqOn e e' M.dom) : M.rename e = M.rename e' := by
  apply ext_dom
  · rw [rename_dom,rename_dom]
    ext
    simp only [Finset.mem_map]
    exact ⟨fun ⟨o,ho,h⟩ ↦ ⟨o,ho,(he ho).symm.trans h⟩,
      fun ⟨o,ho,h⟩ ↦ ⟨o,ho,(he ho).trans h⟩⟩
  intro o ho
  have ho' := (mem_rename_dom e).mp ho
  have heo : e.symm o = e'.symm o :=
    e'.injective (by rw [← he ho', e.apply_symm_apply, e'.apply_symm_apply])
  rw [rename_port,rename_port,rename_delta,rename_delta,heo]
  exact ⟨rfl, funext fun _ ↦ h.delta_dom.rename_congr he⟩

lemma Lower.rename_self (h : M.Lower) (he : Set.EqOn e id M.dom) : M.rename e = M :=
  (h.rename_congr (e' := 1) he).trans rename_one

end Rename

end Osc
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
