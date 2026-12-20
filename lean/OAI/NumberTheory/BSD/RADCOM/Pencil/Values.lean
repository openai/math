module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cover
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Map

/-!
# Copresentation and value closure

A covering column is not only mono but presents the kernel of the
Koszul compatibility map, in another finite column object of
values at the next width. This copresents each value in terms of
higher values. By embedding the last column in a further column we
can use any cofinal family of widths.

Hence for a Lex module, object-value properties closed under finite
sums and kernels (see `KClosed`) propagate from any cofinal set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet}
variable {ι : Type} [Finite ι]
variable {F : Pen T C} {u v w d : HMat ℕ} {c : ι → T.A} {S : Finset ℕ}

section
variable (F v w c)

/-- Koszul compatibility on a tuple; component i,j is
`cᵢ yⱼ - cⱼ yᵢ`. -/
def obstruction : C.Arr :=
  ((F.obj w).colsStack (ι × ι)).lift ((F.obj v).cols ι)
    (fun ij => (F.map v w (c ij.1) ⊚ ((F.obj v).colsStack ι).pr ij.2) -
      (F.map v w (c ij.2) ⊚ ((F.obj v).colsStack ι).pr ij.1))

@[simp, wt] theorem src_obstruction :
    (F.obstruction v w c).src = (F.obj v).cols ι := rfl

@[simp, wt] theorem tgt_obstruction :
    (F.obstruction v w c).tgt = (F.obj w).cols (ι × ι) := rfl

theorem pr_obstruction_apply (i j : ι) (y : C.El) :
    ((F.obj w).colsStack (ι × ι)).pr (i,j) (F.obstruction v w c y) =
      F.map v w (c i) (((F.obj v).colsStack ι).pr j y) -
      F.map v w (c j) (((F.obj v).colsStack ι).pr i y) := by
  rw [obstruction, Stack.pr_lift_apply, Arr.sub_apply]
  · rfl
  · simp
  · intro _
    constructor <;> simp

theorem obstruction_zero_iff (y : C.El) :
    F.obstruction v w c y = 0 ↔
    ∀ i j, F.map v w (c i) (((F.obj v).colsStack ι).pr j y) =
      F.map v w (c j) (((F.obj v).colsStack ι).pr i y) := by
  constructor
  · intro h i j
    rw [← sub_eq_zero, ← pr_obstruction_apply, h, map_zero]
  · intro h
    apply ((F.obj w).colsStack (ι × ι)).el_ext ((F.obstruction ..).apply_mem _) (Cut.zero_mem _)
    rintro ⟨i,j⟩
    rw [map_zero, pr_obstruction_apply, h, sub_self]

end

theorem Cover.exact (hc : Cover T S d c)
    (hf : F.Lex) (hs : S ⊆ F.supp) (hu : u ∈ F.dom) (he : v-u = d) :
    Exact (F.column u v c) (F.obstruction v (v+d) c) := by
  have hv : v ∈ F.dom := by
    rw [sub_eq_iff_eq_add.mp he, add_comm]
    exact hf.add hu (hc.width.mono hs) hc.nonneg
  have hw := hf.add hv (hc.width.mono hs) hc.nonneg
  apply Exact.of_el (by wt)
  · intro x _
    rw [obstruction_zero_iff]
    intro i j
    rw [pr_column_apply, pr_column_apply]
    exact hf.map_square_apply hu hv hv hw (he.symm ▸ hc.mem j) (he.symm ▸ hc.mem i) (by simp [he]) x
  · intro y hy e
    rw [obstruction_zero_iff] at e
    let k := (F.obj v).colsStack ι
    obtain ⟨x,hx,h⟩ := hc.lift hf hs hu he (fun i => k.pr i y)
      (fun i => by simpa [k] using (k.pr i).apply_mem y) e
    refine ⟨x, hx, ?_⟩
    have hm := (F.column u v c).apply_mem x
    rw [tgt_column] at hm
    rw [src_obstruction] at hy
    exact k.el_ext hm hy (fun i => (F.pr_column_apply u v c i x).trans (h i))

/-- The column has cokernel embeddable into copies of a further
value, at any sufficiently high width. -/
theorem Cover.exists_exact [T.Laws] [Laws] (hc : Cover T S d c)
    (hf : F.Lex) (hs : S ⊆ F.supp) (hu : u ∈ F.dom) (he : v-u = d)
    (hw : w ∈ F.dom) (hle : v+d ≤ w) :
    ∃ g : C.Arr, g.tgt = ((F.obj w).cols (Fin (2 ^ F.supp.card))).cols (ι × ι) ∧
      Exact (F.column u v c) g := by
  have hv : v ∈ F.dom := by
    rw [sub_eq_iff_eq_add.mp he, add_comm]
    exact hf.add hu (hc.width.mono hs) hc.nonneg
  obtain ⟨c', _, hm⟩ := hf.exists_column (hf.add hv (hc.width.mono hs) hc.nonneg) hw hle
  let x := (F.obj (v+d)).colsStack (ι × ι)
  let y := ((F.obj w).cols (Fin (2 ^ F.supp.card))).colsStack (ι × ι)
  have mono : (x.diag y (fun _ => F.column (v+d) w c')).Mono :=
    x.mono_diag y (fun _ => ⟨rfl,rfl⟩) (fun _ => hm)
  exact ⟨_, rfl, (hc.exact hf hs hu he).post mono rfl⟩

variable {P : C.Ob → Prop}

namespace KClosed

theorem of_iso (hp : KClosed P) {f : C.Arr} (hi : f.Iso) (h : P f.tgt) : P f.src :=
  hp.kernel hi.mono (g := f.tgt.zero 0) ⟨rfl, by simp [hi.epi.im]⟩ h hp.zero

theorem iso (hp : KClosed P) {f : C.Arr} (hi : f.Iso) (h : P f.src) : P f.tgt := by
  simpa using hp.of_iso hi.inv (by simpa using h)

theorem additiveDomain (hp : KClosed P) : AdditiveDomain P :=
  ⟨hp.zero, hp.plus, hp.iso⟩

theorem total (hp : KClosed P) {κ : Type*} [Finite κ] (k : C.Stack κ)
    (h : ∀ i, P (k.part i)) : P k.total :=
  let := hp.additiveDomain
  AdditiveDomain.total P k h

theorem cols (hp : KClosed P) {X : C.Ob} (hx : P X) (κ : Type*) [Finite κ] :
    P (X.cols κ) :=
  hp.total (X.colsStack κ) (fun _ => hx)

end KClosed

variable [T.Laws] [Laws] {D : Set (HMat ℕ)}

/-- If a cofinal collection of values belongs to a kernel-closed class, all do. -/
theorem Lex.all_of_cofinal (hf : F.Lex) (hp : KClosed P)
    (hd : D ⊆ F.dom) (hc : Cofinal F.supp D)
    (h : ∀ u ∈ D, P (F.obj u)) : F.All P := by
  intro u hu
  obtain ⟨v, hv, hv', hle⟩ := hc u (hf.width hu)
  have hwid := hv'.sub (hf.width hu)
  obtain ⟨w, hw, _, hle'⟩ := hc _ (hv'.add hwid)
  obtain ⟨c, hc⟩ := exists_cover T hwid (sub_nonneg.mpr hle)
  obtain ⟨g, eg, e⟩ := hc.exists_exact hf (Finset.Subset.refl _) hu rfl (hd hw) hle'
  have h₁ : P g.src := e.mid ▸ hp.cols (h v hv) _
  have h₂ : P g.tgt := by rw [eg]; exact hp.cols (hp.cols (h w hw) _) _
  exact hp.kernel (hc.mono hf (Finset.Subset.refl _) hu rfl) e h₁ h₂

theorem Lex.all_of_high (hf : F.Lex) (hp : KClosed P)
    (h : ∀ u ∈ F.dom, ∃ v ∈ F.dom, u ≤ v ∧ P (F.obj v)) : F.All P := by
  intro u hu
  refine hf.all_of_cofinal hp (D := {v | v ∈ F.dom ∧ P (F.obj v)})
    (fun _ hv => hv.1) ?_ (fun _ hv => hv.2) hu
  intro w hw
  obtain ⟨v, hv, _, hle⟩ := hf.cofinal ⟨u, hu⟩ w hw
  obtain ⟨z, hz, hvz, hp⟩ := h v hv
  exact ⟨z, ⟨hz, hp⟩, hf.width hz, hle.trans hvz⟩

variable [C.Reg]

theorem RawLex.fill_all (hf : F.RawLex) (hp : KClosed P)
    (h : F.All P) (hne : F.dom.Nonempty) : F.fill.All P :=
  hf.fill_lex.all_of_cofinal hp hf.subset_all (hf.cofinal hne)
    (fun _ hu => by rw [hf.fill_eqOn.obj hu]; exact h hu)

theorem RawLex.up_all (hf : F.RawLex) (hp : KClosed P)
    (h : F.All P) : F.up.All P := by
  intro v hv
  obtain ⟨u, hu, _⟩ := hv.2
  exact hf.fill_all hp h ⟨u, hu⟩ hv.1

theorem RawLex.all_of_cofinal (hf : F.RawLex) (hp : KClosed P)
    (hd : D ⊆ F.dom) (hc : Cofinal F.supp D)
    (h : ∀ u ∈ D, P (F.obj u)) : F.All P := by
  have h' : F.fill.All P := hf.fill_lex.all_of_cofinal hp
    (hd.trans hf.subset_all) hc (fun _ hu => by rw [hf.fill_eqOn.obj (hd hu)]; exact h _ hu)
  intro u hu
  rw [← hf.fill_eqOn.obj hu]
  exact h' (hf.subset_all hu)

end OAI.NumberTheory.BSD.RADCOM.Pen
