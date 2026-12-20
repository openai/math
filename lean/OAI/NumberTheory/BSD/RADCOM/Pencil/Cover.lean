module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Basic

/-!
# Finite detection and generation

Two flavors:

* `Cover` (see Core). Detects by mapping up, and says more: the
  resulting column has image prescribed by compatibility relations.
  A uniform size suffices regardless of width difference.
* `GenCover`. Generates by mapping up. Uniform in a lower reserve:
  given a PSD difference `d` and reserve `q`, the same sections work
  from all widths admitting that reserve.

Both statements are universal in the module, and still work in a
larger axis set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

/-- Sections `c` universally generating with lower reserve `q`. -/
structure GenCover (T : Tower) (S : Finset ℕ) (q : ℚ) (d : HMat ℕ)
    {ι : Type} [Fintype ι] (c : ι → T.A) : Prop where
  pos : 0 < q
  width : d.Width S
  nonneg : 0 ≤ d
  mem (i) : c i ∈ T.H d
  surj {C : Sheet} {F : Pen T C} {u v} : F.Ex → S ⊆ F.supp →
    u - q • HMat.diagId S ∈ F.dom → v-u = d →
    ∀ y ∈ (F.obj v).full, ∃ x : ι → C.El, (∀ i, x i ∈ (F.obj u).full) ∧
      ∑ i, F.map u v (c i) (x i) = y

variable {T : Tower} {C : Sheet} {F : Pen T C}
  {S : Finset ℕ} {u v d : HMat ℕ} {q : ℚ}
  {ι : Type} {c : ι → T.A}

open HMat in
theorem Grid.of_reserve {R D} (h : Grid R D) (hs : S ⊆ R) (hq : 0 ≤ q)
    (hl : u - q • diagId S ∈ D) : u ∈ D := by
  simpa using h.add_diag_subset hl hs hq

namespace GenCover

theorem one (T : Tower) [T.BasicLaws] (S) (hq : 0 < q) :
    GenCover T S q 0 (fun _ : Unit => 1) where
  pos := hq
  width := .zero
  nonneg := le_rfl
  mem _ := T.one_mem
  surj := by
    intro C F u v hf hs hl e
    obtain rfl := sub_eq_zero.mp e
    have hu := hf.grid.of_reserve hs hq.le hl
    intro y hy
    exact ⟨fun _ => y, fun _ => hy, by rw [Fintype.sum_unique, hf.map_one hu,
      Ob.id_apply hy]⟩

variable [T.BasicLaws] [Fintype ι]

open HMat in
theorem step (hc : GenCover T S q d c)
    {a s t} (ha : HMat.On a S) (hs : a.Step) (hle : a ≤ q • diagId S)
    (hp : T.Pencil a s t) :
    GenCover T S q (d+a)
      (Sum.elim (fun i => s * c i) (fun i => t * c i)) where
  pos := hc.pos
  width := hc.width.add (hs.width ha)
  nonneg := add_nonneg hc.nonneg hs.nonneg
  mem := by
    rintro (i|i)
    · rw [add_comm]
      exact T.mul_mem hp.left (hc.mem i)
    · rw [add_comm]
      exact T.mul_mem hp.right (hc.mem i)
  surj := by
    intro C F u v hf hS hl e
    have ev : v = u+d+a := by rw [sub_eq_iff_eq_add.mp e]; abel
    subst v
    intro y hy
    have hu := hf.grid.of_reserve hS hc.pos.le hl
    have hm := hf.add hu (hc.width.mono hS) hc.nonneg
    have hon := ha.mono hS
    have hv := hf.add_step hm hon hs
    have hw := hf.upper hl ((hf.width hm).sub (hs.width hon))
      (sub_le_sub (le_add_of_nonneg_right hc.nonneg) hle)
    have hrow := row_epi_iff.mp (hf.epi hw hon hs hp)
    rw [sub_add_cancel] at hrow
    obtain ⟨z, hz, z', hz', rfl⟩ := hrow y hy
    obtain ⟨x, hx, rfl⟩ := hc.surj hf hS hl (add_sub_cancel_left u d) z hz
    obtain ⟨x', hx', rfl⟩ := hc.surj hf hS hl (add_sub_cancel_left u d) z' hz'
    refine ⟨Sum.elim x x', ?_, ?_⟩
    · rintro (i|i)
      · exact hx i
      · exact hx' i
    · have hm' i : c i ∈ T.H (u + d - u) := by simpa using hc.mem i
      rw [Fintype.sum_sum_type, map_sum, map_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => (hf.map_comp_apply hu hm hv (hm' i)
          (hp.left_at _) (x i)).symm)
        (Finset.sum_congr rfl fun i _ => (hf.map_comp_apply hu hm hv (hm' i)
          (hp.right_at _) (x' i)).symm)

end GenCover

theorem exists_genCover (T : Tower) [T.Laws] [Steps]
    (hq : 0 < q) (hd : d.Width S) (hn : 0 ≤ d) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → T.A), GenCover T S q d c := by
  refine Steps.walk (P := fun d => ∃ (ι : Type) (_ : Fintype ι) (c : ι → T.A),
    GenCover T S q d c) .zero hd hn hq ⟨_, inferInstance, _, GenCover.one T S hq⟩ ?_
  rintro u a _ hon hs hle _ _ ⟨ι, _, c, hc⟩
  obtain ⟨s,t,hp⟩ := T.exists_pencil hs
  exact ⟨_, inferInstance, _, hc.step hon hs hle hp⟩

/-! ## Column and row arrows -/

section
variable [Finite ι] (F u v c)

/-- Column of section actions. -/
def column : C.Arr :=
  ((F.obj v).colsStack ι).lift (F.obj u) (fun i => F.map u v (c i))

@[simp, wt] theorem src_column : (F.column u v c).src = F.obj u := rfl
@[simp, wt] theorem tgt_column : (F.column u v c).tgt = (F.obj v).cols ι := rfl

theorem pr_column (i) :
    ((F.obj v).colsStack ι).pr i ⊚ F.column u v c = F.map u v (c i) :=
  Stack.pr_lift _ (fun _ => F.map_on ..) _

theorem pr_column_apply (i) (x) :
    ((F.obj v).colsStack ι).pr i (F.column u v c x) = F.map u v (c i) x :=
  Arr.congr_apply (pr_column ..) _

theorem column_apply (x) :
    F.column u v c x = ((F.obj v).colsStack ι).pack (fun i => F.map u v (c i) x) :=
  Stack.lift_apply _ (fun _ => F.map_on ..) x

/-- Row of section actions. -/
def spanRow : C.Arr :=
  ((F.obj u).colsStack ι).desc (F.obj v) (fun i => F.map u v (c i))

@[simp, wt] theorem src_spanRow : (F.spanRow u v c).src = (F.obj u).cols ι := rfl
@[simp, wt] theorem tgt_spanRow : (F.spanRow u v c).tgt = F.obj v := rfl

theorem spanRow_inc (i) :
    F.spanRow u v c ⊚ ((F.obj u).colsStack ι).inc i = F.map u v (c i) :=
  Stack.desc_inc _ (fun _ => F.map_on ..) _

end

section
variable [Fintype ι] (F u v c)

theorem spanRow_apply (x) :
    F.spanRow u v c x = ∑ i, F.map u v (c i) (((F.obj u).colsStack ι).pr i x) :=
  Stack.desc_apply _ (fun _ => F.map_on ..) x

theorem spanRow_pack (x : ι → C.El) :
    F.spanRow u v c (((F.obj u).colsStack ι).pack x) = ∑ i, F.map u v (c i) (x i) :=
  Stack.desc_pack _ (fun _ => F.map_on ..) x

end

theorem column_mono_iff [Finite ι] :
    (F.column u v c).Mono ↔
      ∀ x ∈ (F.obj u).full, (∀ i, F.map u v (c i) x = 0) → x = 0 := by
  rw [Arr.mono_iff, src_column]
  constructor
  · intro h x hx hz
    apply h hx
    rw [column_apply, funext hz, Stack.pack_zero]
  · intro h x hx hz
    apply h x hx
    intro i
    rw [← pr_column_apply, hz, map_zero]

theorem spanRow_epi_iff [Fintype ι] :
    (F.spanRow u v c).Epi ↔ ∀ y ∈ (F.obj v).full,
      ∃ x : ι → C.El, (∀ i, x i ∈ (F.obj u).full) ∧ ∑ i, F.map u v (c i) (x i) = y := by
  rw [Arr.epi_iff, src_spanRow, tgt_spanRow]
  let k := (F.obj u).colsStack ι
  constructor
  · intro h y hy
    obtain ⟨x,_,rfl⟩ := h hy
    exact ⟨fun i => k.pr i x, fun i => by simpa [k] using (k.pr i).apply_mem x,
      (spanRow_apply ..).symm⟩
  · intro h y hy
    obtain ⟨x,_,rfl⟩ := h y hy
    exact ⟨_, k.pack_mem x, spanRow_pack ..⟩

theorem Cover.mono [Finite ι] (hc : Cover T S d c)
    (hf : F.Lex) (hs : S ⊆ F.supp) (hu : u ∈ F.dom) (he : v-u = d) :
    (F.column u v c).Mono :=
  column_mono_iff.mpr (hc.inj hf hs hu he)

theorem GenCover.epi [Fintype ι] (hc : GenCover T S q d c)
    (hf : F.Ex) (hs : S ⊆ F.supp) (hu : u - q • HMat.diagId S ∈ F.dom)
    (he : v-u = d) : (F.spanRow u v c).Epi :=
  spanRow_epi_iff.mpr (hc.surj hf hs hu he)

/-! ## Joint detection and generation between given widths -/

variable [T.Laws]

theorem exists_cover (T : Tower) [T.Laws] [Laws] (hd : d.Width S) (hn : 0 ≤ d) :
    ∃ c : Fin (2 ^ S.card) → T.A, Cover T S d c :=
  Laws.cover hd hn

theorem Lex.exists_column [Laws] (hf : F.Lex)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v) :
    ∃ c : Fin (2 ^ F.supp.card) → T.A,
      (∀ i, c i ∈ T.H (v-u)) ∧ (F.column u v c).Mono := by
  obtain ⟨c, hc⟩ := exists_cover T ((hf.width hv).sub (hf.width hu)) (sub_nonneg.mpr hle)
  exact ⟨c, hc.mem, hc.mono hf (Finset.Subset.refl _) hu rfl⟩

theorem Ex.exists_spanRow [Steps] (hf : F.Ex)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → T.A),
      (∀ i, c i ∈ T.H (v-u)) ∧ (F.spanRow u v c).Epi := by
  obtain ⟨q, hq, hl⟩ := hf.lower hu
  obtain ⟨ι, hi, c, hc⟩ := exists_genCover T hq ((hf.width hv).sub (hf.width hu))
    (sub_nonneg.mpr hle)
  exact ⟨ι, hi, c, hc.mem, hc.epi hf (Finset.Subset.refl _) hl rfl⟩

theorem Ex.exists_gen [Steps] (hf : F.Ex)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → T.A),
      (∀ i, c i ∈ T.H (v-u)) ∧ ∀ y ∈ (F.obj v).full,
        ∃ x : ι → C.El, (∀ i, x i ∈ (F.obj u).full) ∧ ∑ i, F.map u v (c i) (x i) = y := by
  obtain ⟨ι, hi, c, hm, he⟩ := hf.exists_spanRow hu hv hle
  exact ⟨ι, hi, c, hm, spanRow_epi_iff.mp he⟩

theorem Lex.eq_zero_of_map [Laws] (hf : F.Lex)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v)
    {x : C.El} (hx : x ∈ (F.obj u).full)
    (h : ∀ s ∈ T.H (v-u), F.map u v s x = 0) : x = 0 := by
  obtain ⟨c, hm, hi⟩ := hf.exists_column hu hv hle
  exact column_mono_iff.mp hi x hx (fun i => h _ (hm i))

theorem Lex.eq_of_map [Laws] (hf : F.Lex)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v)
    {x y : C.El} (hx : x ∈ (F.obj u).full) (hy : y ∈ (F.obj u).full)
    (h : ∀ s ∈ T.H (v-u), F.map u v s x = F.map u v s y) : x = y :=
  sub_eq_zero.mp (hf.eq_zero_of_map hu hv hle (Cut.sub_mem _ hx hy)
    (fun s hs => by rw [map_sub, h s hs, sub_self]))

theorem Lex.map_ext [Laws] (hf : F.Lex)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v)
    {X : C.Ob} {f g : C.Arr} (tf : f :ₒ X ⟶ F.obj u) (tg : g :ₒ X ⟶ F.obj u)
    (h : ∀ s ∈ T.H (v-u), F.map u v s ⊚ f = F.map u v s ⊚ g) : f = g :=
  Arr.ext (by wt) (by wt) fun x =>
    hf.eq_of_map hu hv hle (by wt) (by wt) (fun s hs => Arr.congr_apply (h s hs) x)

theorem Ex.ext_map [Steps] (hf : F.Ex)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v)
    {X : C.Ob} {f g : C.Arr} (tf : f :ₒ F.obj v ⟶ X) (tg : g :ₒ F.obj v ⟶ X)
    (h : ∀ s ∈ T.H (v-u), f ⊚ F.map u v s = g ⊚ F.map u v s) : f = g := by
  apply Arr.ext_mem (by wt)
  rw [tf.src]
  intro y hy
  obtain ⟨ι, _, c, hm, he⟩ := hf.exists_gen hu hv hle
  obtain ⟨x, _, rfl⟩ := he y hy
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => Arr.congr_apply (h _ (hm i)) (x i)

end OAI.NumberTheory.BSD.RADCOM.Pen
